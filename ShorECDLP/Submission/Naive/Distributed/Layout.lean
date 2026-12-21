import ShorECDLP.Framework.Distributed
import ShorECDLP.Submission.Naive.Correctness.EndToEnd

/-!
# 3-QPU distributed wire layout for secp256k1 Shor's algorithm

Partitions the 207,140 physical qubits across three QPUs:
* QPU 0 (`oracleQpu`, 206,624 qubits, wires `0..206623`): holds the oracle
  registers (`bitcoinAReg`, `bitcoinBReg`, `bitcoinPointReg`, `scalarMulWork`)
  and communication ancilla `comm0 = 1025`.
* QPU 1 (`aQpu`, 258 qubits, wires `206624..206881`): holds `remoteAReg`,
  `remoteQFTAncA = 206880`, and communication ancilla `comm1 = 206881`.
* QPU 2 (`bQpu`, 258 qubits, wires `206882..207139`): holds `remoteBReg`,
  `remoteQFTAncB = 207138`, and communication ancilla `comm2 = 207139`.
-/

namespace ShorECDLP.NaiveDistributed

open ShorECDLP.Distributed ShorECDLP.Secp256k1

/-- QPU 0: oracle QPU (`0..206623`). -/
def oracleQpu : List Wire := List.range 206624

/-- Communication ancilla on QPU 0 (shares wire 1025, idle during oracle execution). -/
def comm0 : Wire := 1025

/-- Remote `a` phase register on QPU 1 (`206624..206879`). -/
def remoteAReg : List Wire := List.range' 206624 256

/-- Inverse-QFT ancilla on QPU 1. -/
def remoteQFTAncA : Wire := 206880

/-- Communication ancilla on QPU 1. -/
def comm1 : Wire := 206881

/-- QPU 1: `a`-register QPU (`206624..206881`). -/
def aQpu : List Wire := List.range' 206624 258

/-- Remote `b` phase register on QPU 2 (`206882..207137`). -/
def remoteBReg : List Wire := List.range' 206882 256

/-- Inverse-QFT ancilla on QPU 2. -/
def remoteQFTAncB : Wire := 207138

/-- Communication ancilla on QPU 2. -/
def comm2 : Wire := 207139

/-- QPU 2: `b`-register QPU (`206882..207139`). -/
def bQpu : List Wire := List.range' 206882 258

/-- The 3-QPU distributed hardware partition. -/
def distributedQpus : QpuLayout := [oracleQpu, aQpu, bQpu]

/-- Dense envelope of all 207,140 physical wires across the three QPUs. -/
def allDistributedWires : List Wire := List.range 207140

theorem distributedQpus_flatten : distributedQpus.flatten = allDistributedWires := by
  simp only [distributedQpus, oracleQpu, aQpu, bQpu, allDistributedWires,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.range_eq_range']
  rw [show (207140 : Nat) = 206624 + (258 + 258) from rfl,
    List.range'_append, List.range'_append]

theorem distributedQpus_nodup : distributedQpus.flatten.Nodup := by
  rw [distributedQpus_flatten]
  exact List.nodup_range

theorem distributedQpus_nonempty : distributedQpus ≠ [] := by
  simp [distributedQpus]

theorem distributedQpus_length : distributedQpus.length = 3 := rfl

theorem distributedQpus_peak : peakQubits distributedQpus = 206624 := by
  simp only [distributedQpus, peakQubits, oracleQpu, aQpu, bQpu,
    List.length_range, List.length_range']
  omega

@[simp] theorem mem_oracleQpu (w : Wire) : w ∈ oracleQpu ↔ w < 206624 := by
  simp [oracleQpu]

@[simp] theorem mem_aQpu (w : Wire) : w ∈ aQpu ↔ 206624 ≤ w ∧ w < 206882 := by
  simp only [aQpu, List.mem_range'_1]

@[simp] theorem mem_bQpu (w : Wire) : w ∈ bQpu ↔ 206882 ≤ w ∧ w < 207140 := by
  simp only [bQpu, List.mem_range'_1]

@[simp] theorem mem_allDistributedWires (w : Wire) : w ∈ allDistributedWires ↔ w < 207140 := by
  simp [allDistributedWires]

@[simp] theorem remoteAReg_length : remoteAReg.length = 256 := by
  simp [remoteAReg]

@[simp] theorem remoteBReg_length : remoteBReg.length = 256 := by
  simp [remoteBReg]

@[simp] theorem mem_remoteAReg (w : Wire) : w ∈ remoteAReg ↔ 206624 ≤ w ∧ w < 206880 := by
  simp only [remoteAReg, List.mem_range'_1]

@[simp] theorem mem_remoteBReg (w : Wire) : w ∈ remoteBReg ↔ 206882 ≤ w ∧ w < 207138 := by
  simp only [remoteBReg, List.mem_range'_1]

@[simp] theorem mem_bitcoinAReg (w : Wire) : w ∈ bitcoinAReg ↔ w < 256 := by
  simp [bitcoinAReg]

@[simp] theorem mem_bitcoinBReg (w : Wire) : w ∈ bitcoinBReg ↔ 256 ≤ w ∧ w < 512 := by
  simp only [bitcoinBReg, List.mem_range'_1]

theorem remoteAReg_nodup : remoteAReg.Nodup := List.nodup_range'
theorem remoteBReg_nodup : remoteBReg.Nodup := List.nodup_range'

theorem comm0_mem_oracleQpu : comm0 ∈ oracleQpu := by simp [comm0]
theorem comm1_mem_aQpu : comm1 ∈ aQpu := by simp [comm1]
theorem comm2_mem_bQpu : comm2 ∈ bQpu := by simp [comm2]
theorem remoteQFTAncA_mem_aQpu : remoteQFTAncA ∈ aQpu := by simp [remoteQFTAncA]
theorem remoteQFTAncB_mem_bQpu : remoteQFTAncB ∈ bQpu := by simp [remoteQFTAncB]

theorem remoteQFTAncA_not_mem_remoteAReg : remoteQFTAncA ∉ remoteAReg := by
  simp [remoteQFTAncA]

theorem remoteQFTAncB_not_mem_remoteBReg : remoteQFTAncB ∉ remoteBReg := by
  simp [remoteQFTAncB]

theorem distributedQpus_get_0 : distributedQpus[0]'(by rw [distributedQpus_length]; omega) = oracleQpu := by
  simp only [distributedQpus, List.getElem_cons_zero]

theorem distributedQpus_get_1 : distributedQpus[1]'(by rw [distributedQpus_length]; omega) = aQpu := by
  simp only [distributedQpus, List.getElem_cons_succ, List.getElem_cons_zero]

theorem distributedQpus_get_2 : distributedQpus[2]'(by rw [distributedQpus_length]; omega) = bQpu := by
  simp only [distributedQpus, List.getElem_cons_succ, List.getElem_cons_zero]

end ShorECDLP.NaiveDistributed
