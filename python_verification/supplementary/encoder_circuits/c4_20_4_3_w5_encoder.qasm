// Exact +1-sign ancilla-free Clifford encoder for [[20, 4, 3; 5]] C_4 staircase code
OPENQASM 2.0;
include "qelib1.inc";
qreg q[20];
// Stage 0: Initial Hadamard layer on A_X
h q[4];
h q[5];
h q[6];
h q[7];
h q[12];
h q[13];
h q[14];
h q[15];
barrier q;
// CNOT Layer 1 (4 parallel disjoint CNOTs)
cx q[12], q[16];
cx q[13], q[17];
cx q[14], q[18];
cx q[15], q[19];
barrier q;
// CNOT Layer 2 (8 parallel disjoint CNOTs)
cx q[4], q[0];
cx q[5], q[1];
cx q[6], q[2];
cx q[7], q[3];
cx q[12], q[8];
cx q[13], q[9];
cx q[14], q[10];
cx q[15], q[11];
barrier q;
// CNOT Layer 3 (8 parallel disjoint CNOTs)
cx q[4], q[3];
cx q[5], q[0];
cx q[6], q[1];
cx q[7], q[2];
cx q[12], q[11];
cx q[13], q[8];
cx q[14], q[9];
cx q[15], q[10];
barrier q;
// CNOT Layer 4 (8 parallel disjoint CNOTs)
cx q[0], q[8];
cx q[1], q[9];
cx q[2], q[10];
cx q[3], q[11];
cx q[4], q[12];
cx q[5], q[13];
cx q[6], q[14];
cx q[7], q[15];
barrier q;
// CNOT Layer 5 (8 parallel disjoint CNOTs)
cx q[0], q[9];
cx q[1], q[10];
cx q[2], q[11];
cx q[3], q[8];
cx q[4], q[13];
cx q[5], q[14];
cx q[6], q[15];
cx q[7], q[12];
barrier q;
