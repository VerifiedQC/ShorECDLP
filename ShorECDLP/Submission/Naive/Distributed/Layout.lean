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

/-- Every QPU in `distributedQpus` is non-empty. -/
theorem distributedQpus_all_nonempty : ∀ ws ∈ distributedQpus, ws ≠ [] := by
  intro ws hws
  have h1 : oracleQpu.length = 206624 := by rw [oracleQpu, List.length_range]
  have h2 : aQpu.length = 258 := by rw [aQpu, List.length_range']
  have h3 : bQpu.length = 258 := by rw [bQpu, List.length_range']
  simp only [distributedQpus, List.mem_cons, List.not_mem_nil, or_false] at hws
  rcases hws with h | h | h
  · rw [h]; intro he; have := congrArg List.length he; rw [h1] at this; exact absurd this (by decide)
  · rw [h]; intro he; have := congrArg List.length he; rw [h2] at this; exact absurd this (by decide)
  · rw [h]; intro he; have := congrArg List.length he; rw [h3] at this; exact absurd this (by decide)

theorem distributedQpus_total : totalQubits distributedQpus = 207140 := by
  rw [totalQubits, distributedQpus_flatten, allDistributedWires, List.length_range]

/-- Communication ports on QPU 0: `comm0` plus the direct teleport target registers `bitcoinAReg ++ bitcoinBReg`. -/
def oracleCommPorts : List Wire := comm0 :: (bitcoinAReg ++ bitcoinBReg)

/-- Communication ports on QPU 1: `comm1` plus `remoteAReg`. -/
def aCommPorts : List Wire := comm1 :: remoteAReg

/-- Communication ports on QPU 2: `comm2` plus `remoteBReg`. -/
def bCommPorts : List Wire := comm2 :: remoteBReg

/-- Per-QPU dedicated communication port layout for the 3-QPU Naive baseline (`513, 257, 257`). -/
def distributedCommPorts : QpuLayout := [oracleCommPorts, aCommPorts, bCommPorts]

theorem distributedCommPorts_length : distributedCommPorts.length = 3 := rfl

theorem distributedCommPorts_peak : peakQubits distributedCommPorts = 513 := by
  have hba : bitcoinAReg.length = 256 := by rw [bitcoinAReg, List.length_range']
  have hbb : bitcoinBReg.length = 256 := by rw [bitcoinBReg, List.length_range']
  simp only [distributedCommPorts, peakQubits, oracleCommPorts, aCommPorts, bCommPorts,
    List.length_cons, List.length_append, hba, hbb, remoteAReg_length, remoteBReg_length]
  omega

theorem distributedCommPorts_subset :
    ∀ i : Fin distributedQpus.length,
      distributedCommPorts[i.val]'(by rw [distributedCommPorts_length, ← distributedQpus_length]; exact i.isLt) ⊆
        distributedQpus[i] := by
  intro ⟨iv, hiv⟩
  have hiv3 : iv < 3 := by simpa [distributedQpus_length] using hiv
  match iv, hiv3 with
  | 0, _ =>
    intro w hw
    change w ∈ distributedQpus[0]'hiv
    rw [distributedQpus_get_0]
    simp only [distributedCommPorts, List.getElem_cons_zero, oracleCommPorts,
      List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | h | h
    · exact comm0_mem_oracleQpu
    · have h' := (mem_bitcoinAReg w).mp h; exact (mem_oracleQpu w).mpr (by dsimp only [Wire] at h' ⊢; omega)
    · have h' := (mem_bitcoinBReg w).mp h; exact (mem_oracleQpu w).mpr (by dsimp only [Wire] at h' ⊢; omega)
  | 1, _ =>
    intro w hw
    change w ∈ distributedQpus[1]'hiv
    rw [distributedQpus_get_1]
    simp only [distributedCommPorts, List.getElem_cons_succ, List.getElem_cons_zero, aCommPorts,
      List.mem_cons] at hw
    rcases hw with rfl | h
    · exact comm1_mem_aQpu
    · have h' := (mem_remoteAReg w).mp h; exact (mem_aQpu w).mpr (by dsimp only [Wire] at h' ⊢; omega)
  | 2, _ =>
    intro w hw
    change w ∈ distributedQpus[2]'hiv
    rw [distributedQpus_get_2]
    simp only [distributedCommPorts, List.getElem_cons_succ, List.getElem_cons_zero, bCommPorts,
      List.mem_cons] at hw
    rcases hw with rfl | h
    · exact comm2_mem_bQpu
    · have h' := (mem_remoteBReg w).mp h; exact (mem_bQpu w).mpr (by dsimp only [Wire] at h' ⊢; omega)

end ShorECDLP.NaiveDistributed
