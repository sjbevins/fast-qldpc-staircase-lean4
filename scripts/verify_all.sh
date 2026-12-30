#!/usr/bin/env bash
set -euo pipefail

# Reproducibility script for the Lean 4 formalization of Theorem 1 (FastQLDPC)
# Usage:
#   ./scripts/verify_all.sh                     # Full Lean build + axiom check + source scan + optional external checkers
#   ./scripts/verify_all.sh --skip-build        # Skip lake build (used after CI build step)
#   ./scripts/verify_all.sh --skip-leanchecker  # Skip leanchecker (when CI already runs it)
#   ./scripts/verify_all.sh --require-nanoda    # Fail if leanexport/nanoda_bin are unavailable
#   ./scripts/verify_all.sh --skip-external     # Skip both leanchecker and nanoda
#   ./scripts/verify_all.sh --with-python       # Also run the 6 companion Python verification scripts

SKIP_BUILD=0
SKIP_LEANCHECKER=0
SKIP_NANODA=0
REQUIRE_NANODA=0
WITH_PYTHON=0
for arg in "$@"; do
  case "$arg" in
    --skip-build) SKIP_BUILD=1 ;;
    --skip-leanchecker) SKIP_LEANCHECKER=1 ;;
    --require-nanoda) REQUIRE_NANODA=1 ;;
    --skip-external) SKIP_LEANCHECKER=1; SKIP_NANODA=1 ;;
    --with-python) WITH_PYTHON=1 ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== [1/6] Lean Source Headers, Challenge Caps & Metadata ==="
python3 scripts/check_lean_sources.py

echo "=== [2/6] Spec.lean & Challenge.lean Checksums ==="
EXPECTED_SPEC_SHA="27fda30f7c3ae4bfa3557e66a81241ddde4277ad8e2a351daf23c3788152ea7a"
EXPECTED_CHALLENGE_SHA="a36c657120e40af6a81cb3f6b87996befc34c530289cb5d77e0c8c35c4ac3494"
if command -v sha256sum >/dev/null 2>&1; then
  ACTUAL_SPEC_SHA="$(sha256sum FastQLDPC/Spec.lean | awk '{print $1}')"
  ACTUAL_CHALLENGE_SHA="$(sha256sum Challenge.lean | awk '{print $1}')"
else
  ACTUAL_SPEC_SHA="$(shasum -a 256 FastQLDPC/Spec.lean | awk '{print $1}')"
  ACTUAL_CHALLENGE_SHA="$(shasum -a 256 Challenge.lean | awk '{print $1}')"
fi
echo "Spec.lean SHA-256:      $ACTUAL_SPEC_SHA"
echo "Challenge.lean SHA-256: $ACTUAL_CHALLENGE_SHA"
if [ "$ACTUAL_SPEC_SHA" != "$EXPECTED_SPEC_SHA" ]; then
  echo "ERROR: FastQLDPC/Spec.lean SHA-256 mismatch (expected $EXPECTED_SPEC_SHA)" >&2
  exit 1
fi
if [ "$ACTUAL_CHALLENGE_SHA" != "$EXPECTED_CHALLENGE_SHA" ]; then
  echo "ERROR: Challenge.lean SHA-256 mismatch (expected $EXPECTED_CHALLENGE_SHA)" >&2
  exit 1
fi
echo "PASS: Spec.lean and Challenge.lean digests match expected checksums."

echo "=== [3/6] Checking for sorry, admit, axiom, opaque, implemented_by, unsafe ==="
python3 - <<'PY'
import pathlib, re, sys

def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

proof_files = (
    [pathlib.Path("FastQLDPC.lean"), pathlib.Path("Solution.lean")]
    + sorted(pathlib.Path("FastQLDPC").rglob("*.lean"))
)
patterns = [
    r"\bsorry\b",
    r"\badmit\b",
    r"^\s*(?:(?:private|protected|noncomputable|local)\s+)*axiom\b",
    r"^\s*(?:(?:private|protected|noncomputable|local)\s+)*opaque\b",
    r"\bimplemented_by\b",
    r"\bunsafe\b",
]
hits = []
for f in proof_files:
    cleaned = strip_lean_comments(f.read_text(encoding="utf-8"))
    for tok in patterns:
        if re.search(tok, cleaned, flags=re.M):
            hits.append((f.as_posix(), tok))

chal_clean = strip_lean_comments(pathlib.Path("Challenge.lean").read_text(encoding="utf-8"))
chal_sorries = re.findall(r"\bsorry\b", chal_clean)
if len(chal_sorries) != 1:
    hits.append(("Challenge.lean", f"expected exactly 1 sorry, found {len(chal_sorries)}"))
for tok in patterns[1:]:
    if re.search(tok, chal_clean, flags=re.M):
        hits.append(("Challenge.lean", tok))

if hits:
    print("FAIL: forbidden declarations found:", hits, file=sys.stderr)
    sys.exit(1)
print(
    f"PASS: 0 forbidden declarations across {len(proof_files)} proof/library files; "
    f"Challenge.lean has exactly 1 sorry (unproved main_theorem statement) and 0 other forbidden tokens."
)
PY

if [ "$SKIP_BUILD" -eq 0 ]; then
  echo "=== [4/6] Lake Cache & Build ==="
  lake exe cache get || true
  lake build
else
  echo "=== [4/6] Skipping lake build (--skip-build) ==="
fi

echo "=== [5/6] Axiom Audit (#print axioms FastQLDPC.main_theorem) ==="
AXIOM_OUT="$(lake env lean --stdin <<'EOF'
import FastQLDPC.Main
#print axioms FastQLDPC.main_theorem
EOF
)"
echo "$AXIOM_OUT"
EXPECTED_AXIOMS="'FastQLDPC.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]"
if ! printf '%s\n' "$AXIOM_OUT" | grep -Fq "$EXPECTED_AXIOMS"; then
  echo "ERROR: Unexpected axiom footprint!" >&2
  exit 1
fi
echo "PASS: Axiom footprint strictly within [propext, Classical.choice, Quot.sound]."

echo "=== [6/6] Independent Kernel Checkers ==="
if [ "$SKIP_LEANCHECKER" -eq 0 ]; then
  if command -v leanchecker >/dev/null 2>&1 || lake env sh -c 'command -v leanchecker' >/dev/null 2>&1; then
    echo "Running leanchecker --fresh FastQLDPC..."
    lake env leanchecker --fresh FastQLDPC
  elif command -v lean4checker >/dev/null 2>&1 || lake env sh -c 'command -v lean4checker' >/dev/null 2>&1; then
    echo "Running lean4checker --fresh FastQLDPC..."
    lake env lean4checker --fresh FastQLDPC
  else
    echo "INFO: leanchecker / lean4checker not on PATH; skipping C++ replay."
  fi
else
  echo "INFO: skipping leanchecker (--skip-leanchecker)."
fi

if [ "$SKIP_NANODA" -eq 0 ]; then
  if (command -v leanexport >/dev/null 2>&1 || lake env sh -c 'command -v leanexport' >/dev/null 2>&1) && \
     (command -v nanoda_bin >/dev/null 2>&1 || lake env sh -c 'command -v nanoda_bin' >/dev/null 2>&1); then
    TMP_EXPORT="$(mktemp "${TMPDIR:-/tmp}/fast_qldpc.XXXXXX.export")"
    TMP_CFG="$(mktemp "${TMPDIR:-/tmp}/fast_qldpc_nanoda.XXXXXX.json")"
    trap 'rm -f "$TMP_EXPORT" "$TMP_CFG"' EXIT
    echo "Exporting FastQLDPC.main_theorem (closed transitive cone) via leanexport..."
    lake env leanexport FastQLDPC -- FastQLDPC.main_theorem > "$TMP_EXPORT"
    echo "Export size: $(wc -c < "$TMP_EXPORT") bytes ($(wc -l < "$TMP_EXPORT") lines)"
    cat > "$TMP_CFG" <<EOF
{
  "export_file_path": "$TMP_EXPORT",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
    echo "Running nanoda_bin (strict standard axioms only)..."
    lake env nanoda_bin "$TMP_CFG"
  elif [ "$REQUIRE_NANODA" -eq 1 ]; then
    echo "ERROR: leanexport or nanoda_bin unavailable (--require-nanoda)." >&2
    exit 1
  else
    echo "INFO: leanexport / nanoda_bin not on PATH; skipping Rust nanoda replay."
  fi
else
  echo "INFO: skipping Rust nanoda (--skip-external)."
fi

if [ "$WITH_PYTHON" -eq 1 ]; then
  echo "=== [Optional] Running 6 Companion Python Verification Scripts (-W error) ==="
  (
    cd python_verification
    for sc in \
      verify_spectral.py \
      verify_algebra_and_finite_examples.py \
      verify_constituents_puncturing.py \
      verify_psl2_indexing.py \
      certify_explicit_primes.py \
      verify_cone5.py; do
      echo ">>> Running $sc ..."
      python3 -B -W error "$sc"
    done
  )
fi

echo "=== ALL VERIFICATION CHECKS PASSED ==="
