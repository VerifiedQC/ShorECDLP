import ShorECDLP.Submission.«2607_13816».Challenge.CompleteSupport
import ShorECDLP.Submission.«2607_13816».Challenge.BatchSupport
import ShorECDLP.Submission.«2607_13816».Window.StreamTightSupport

/-!
# Wire roles of the batched challenge allocation

`completeBatchedSupport` is the 3,932-label static allocation behind
`batchedOuter_qubits_le_3932`. This file gives every label one role and ties each role to the
definitions that the programs use. It changes no program.

* The paper's 835-wire point-addition wrapper `paperCore`: `ctrl` (836), `X` (263–518),
  `Y` (580–835), `A` (7–262) and the 66-wire `S`. `X`, `A` and `S` are slices of the EEA
  register map `indexedStepProductionRegisters`, and `X`, `Y` are the accumulator words of
  `pointCorrectionX` and `pointCorrectionYInf`.
* Two EEA remainder-repair lanes (578, 579), the zero-divisor flag (837) and the accumulator's
  infinity flag (838).
* The window bank (855–870): the 15 relocated address wires of `pointLookupAddress` and the
  sign wire 854, relocated by `windowAddressPerm 855`. These are the plan's 16 Fourier wires.
* Five resident 513-bit endpoint words (1024–3588) and the comparator: the equality flag
  `batchFlag 1024` (4102) with its 511 ancillas `batchScratch 1024` (4103–4613). The sixth raw
  word of the correction (raw 3589–4101) is placed on the accumulator by `batchPlacement`.

So `3932 = 835 + 2 + 1 + 1 + 16 + 5 * 513 + 512 = 855 + 5 * 513 + 512`. The list `resetWires`
is the legacy 854-wire allocation `streamTightAllocation`. The batched reset list adds the
endpoint words and the comparator to it, and omits only 837 from the allocation.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration.WireRoles
open ShorECDLP Quantum ShorECDLP.Challenge

/-! ## Roles -/

/-- `ctrl`: set by `X 836` at the start of `OuterPlan.round` and cleared before its reset.
It is the `q` of `signedAddressCircuit 836 854`, the control of every table lookup, and the
control of `modularAddProgram`, `xNegateProgram` and `pointSquareProgram`. -/
def ctrl : List Wire := [836]
/-- `X`: the accumulator's first coordinate. -/
def coordX : List Wire := List.range' 263 256
/-- `Y`: the accumulator's second coordinate. -/
def coordY : List Wire := List.range' 580 256
/-- `A`: the shared field-arithmetic workspace; every coordinate lookup loads into it. -/
def workA : List Wire := List.range' 7 256
/-- `work2_tail`: the three `work2` wires above `X`. -/
def work2Tail : List Wire := List.range' 519 3
/-- `work1_tail`: the three `work1` wires below `A`. -/
def work1Tail : List Wire := List.range' 4 3
/-- `Phase1`, `Phase2`, `Iter`, `Sign` of the EEA. -/
def phaseIterSign : List Wire := List.range 4
/-- The four 9-bit EEA length registers `l_t`, `l_q`, `l_s`, `l_r'`. -/
def lengths : List Wire := List.range' 522 36
/-- The pinned 20-wire `Aux` bank. -/
def aux : List Wire := List.range' 558 20
/-- The paper's 66-wire `S`, in the order of `REFERENCE.md`. -/
def stateS : List Wire := work2Tail ++ work1Tail ++ phaseIterSign ++ lengths ++ aux
/-- The paper's 835-wire point-addition wrapper: `ctrl`, `X`, `Y`, `A`, `S`. -/
def paperCore : List Wire := ctrl ++ coordX ++ coordY ++ workA ++ stateS
/-- The two repair-only lanes appended after `Aux` (`remainderRepairScratch`). -/
def remainderRepair : List Wire := [578, 579]
/-- The zero-divisor flag of `fig15ZeroPrepare` and `fig15ZeroRestore`. -/
def zeroDivisorFlag : List Wire := [837]
/-- The accumulator's infinity flag, the last wire of `pointCorrectionYInf`. -/
def infinityFlag : List Wire := [838]
/-- The 15 address wires of the window bank. -/
def windowAddress : List Wire := List.range' 855 15
/-- The sign wire of the window bank. -/
def windowSign : List Wire := [870]
/-- The reused 16-wire window bank: address, then sign. -/
def windowBank : List Wire := windowAddress ++ windowSign
/-- The five resident 513-bit endpoint words of the exceptional correction. -/
def endpointBank : List Wire := List.range' 1024 2565
/-- The comparator: the equality flag, then its 511 ancillas. -/
def comparator : List Wire := List.range' 4102 512
/-- The whole role table, in table order. -/
def table : List Wire :=
  paperCore ++ remainderRepair ++ zeroDivisorFlag ++ infinityFlag ++ windowBank ++
    endpointBank ++ comparator

theorem role_lengths :
    ctrl.length = 1 ∧ coordX.length = 256 ∧ coordY.length = 256 ∧ workA.length = 256 ∧
      stateS.length = 66 ∧ paperCore.length = 835 ∧ remainderRepair.length = 2 ∧
      windowBank.length = 16 ∧ endpointBank.length = 5 * 513 ∧ comparator.length = 511 + 1 ∧
      table.length = 855 + 5 * 513 + 512 := by
  decide +kernel

/-! ## Sources of the core roles -/

theorem eea_allWires : indexedStepProductionRegisters.allWires = List.range 580 := by
  decide +kernel

theorem eea_phaseIterSign :
    [indexedStepProductionRegisters.phase1, indexedStepProductionRegisters.phase2,
      indexedStepProductionRegisters.iter, indexedStepProductionRegisters.sign] =
        phaseIterSign := by
  decide +kernel

theorem eea_work1 : indexedStepProductionRegisters.work1 = work1Tail ++ workA := by
  decide +kernel

theorem eea_work2 : indexedStepProductionRegisters.work2 = coordX ++ work2Tail := by
  decide +kernel

theorem eea_lengths :
    indexedStepProductionRegisters.lengthT ++ indexedStepProductionRegisters.lengthQ ++
      indexedStepProductionRegisters.lengthS ++ indexedStepProductionRegisters.lengthRPrime =
        lengths := by
  decide +kernel

theorem eea_aux : indexedStepProductionRegisters.aux = aux ++ remainderRepair ∧
    indexedStepProductionRegisters.remainderRepairScratch = remainderRepair := by
  decide +kernel

theorem accumulator_words : pointCorrectionX = coordX ∧
    pointCorrectionYInf = coordY ++ infinityFlag ∧
    pointLogicalWires = coordX ++ coordY ++ infinityFlag := by
  decide +kernel

/-- The point-lookup path wires borrow `work2_tail`, `l_t` and the low bits of `l_q`; the
first window's 16-wire path takes one more `l_q` bit. -/
theorem lookupPaths :
    pointLookupPath = work2Tail ++ indexedStepProductionRegisters.lengthT ++
      indexedStepProductionRegisters.lengthQ.take 3 ∧
    List.range' 519 16 = work2Tail ++ indexedStepProductionRegisters.lengthT ++
      indexedStepProductionRegisters.lengthQ.take 4 := by
  decide +kernel

/-- `paperCore` and the repair lanes are exactly the core labels `0..836`. -/
theorem range837_perm : (List.range 837).Perm (paperCore ++ remainderRepair) := by
  apply (List.subperm_of_subset List.nodup_range _).perm_of_length_le (by decide +kernel)
  intro w hw
  simp only [List.mem_range] at hw
  simp only [paperCore, stateS, ctrl, coordX, coordY, workA, work2Tail, work1Tail,
    phaseIterSign, lengths, aux, remainderRepair, List.mem_append, List.mem_cons,
    List.mem_range, List.mem_range'_1, List.not_mem_nil]
  omega

/-! ## Sources of the window, endpoint and comparator roles -/

theorem windowBank_relocated :
    pointLookupAddress.map (windowAddressPerm 855 (by decide)) = windowAddress ∧
      [windowAddressPerm 855 (by decide) 854] = windowSign := by
  decide +kernel

/-- The 16 Fourier wires of the plan are the window bank, newest bit first. -/
theorem batchedOuterPlan_fourier : batchedOuterPlan.wires.toList = windowBank.reverse := by
  simp only [batchedOuterPlan, standardOuterPlan, windowBank, windowAddress, windowSign,
    Vector.toList_mk]
  decide +kernel

theorem batchedOuterPlan_reset : batchedOuterPlan.reset = batchedResetWires := by
  simp only [batchedOuterPlan, standardOuterPlan]

theorem legacy_streamAddress : streamAddress = windowBank := by
  decide +kernel

theorem endpointBank_words :
    (List.ofFn fun j : Fin 5 => List.ofFn fun i : Fin 513 => batchWord 1024 j.castSucc i).flatten =
      endpointBank := by
  decide +kernel

theorem comparator_words : batchFlag 1024 :: batchScratch 1024 = comparator := by
  decide +kernel

/-- The raw correction bank is five resident words, the data word and the comparator. -/
theorem batchRaw_banks :
    List.range' 1024 3590 =
      endpointBank ++ (List.ofFn fun i : Fin 513 => batchWord 1024 5 i) ++ comparator := by
  decide +kernel

/-- `batchPlacement` puts the sixth raw word on the accumulator, bit for bit. -/
theorem dataWord_placed :
    (List.ofFn fun i : Fin 513 => batchPlacement (batchWord 1024 5 i)) = pointLogicalWires := by
  decide +kernel

/-! ## The allocation, role by role -/

theorem resetWires_eq_legacy : resetWires = streamTightAllocation := by
  simp only [resetWires, streamTightAllocation, streamAddress, List.append_assoc,
    List.singleton_append]

theorem completeBatchedSupport_eq :
    completeBatchedSupport = zeroDivisorFlag ++ resetWires ++ endpointBank ++ comparator := by
  simp only [completeBatchedSupport, batchedResetWires, zeroDivisorFlag, endpointBank,
    comparator, List.cons_append, List.nil_append, List.append_assoc]

theorem completeBatchedSupport_nodup : completeBatchedSupport.Nodup := by
  have h1 : (List.range' 855 16).Nodup := List.nodup_range'
  have h2 : (List.range' 1024 2565).Nodup := List.nodup_range'
  have h3 : (List.range' 4102 512).Nodup := List.nodup_range'
  simp only [completeBatchedSupport, batchedResetWires, resetWires, List.nodup_cons,
    List.nodup_append, List.nodup_range, List.mem_append, List.mem_range,
    List.mem_singleton, List.mem_range'_1, List.not_mem_nil, List.nodup_nil, h1, h2, h3,
    not_false_eq_true]
  dsimp only [Wire] at *
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | omega

theorem mem_completeBatchedSupport (w : Wire) : w ∈ completeBatchedSupport ↔
    w < 839 ∨ (855 ≤ w ∧ w < 871) ∨ (1024 ≤ w ∧ w < 3589) ∨
      (4102 ≤ w ∧ w < 4614) := by
  simp only [completeBatchedSupport, batchedResetWires, resetWires, List.mem_cons,
    List.mem_append, List.mem_range, List.mem_range'_1, List.not_mem_nil, or_false]
  dsimp only [Wire] at *
  constructor <;> intro h <;> omega

/-- The static allocation has exactly 3,932 distinct labels. -/
theorem completeBatchedSupport_card : completeBatchedSupport.toFinset.card = 3932 := by
  rw [List.toFinset_card_of_nodup completeBatchedSupport_nodup, completeBatchedSupport_length]

/-- The role table is a permutation of the static allocation. -/
theorem completeBatchedSupport_perm_table : completeBatchedSupport.Perm table := by
  apply (List.subperm_of_subset completeBatchedSupport_nodup _).perm_of_length_le
    (by decide +kernel)
  intro w hw
  rw [mem_completeBatchedSupport] at hw
  simp only [table, paperCore, stateS, ctrl, coordX, coordY, workA, work2Tail, work1Tail,
    phaseIterSign, lengths, aux, remainderRepair, zeroDivisorFlag, infinityFlag, windowBank,
    windowAddress, windowSign, endpointBank, comparator, List.mem_append, List.mem_cons,
    List.mem_range, List.mem_range'_1, List.not_mem_nil]
  dsimp only [Wire] at *
  omega

theorem table_nodup : table.Nodup :=
  completeBatchedSupport_perm_table.nodup_iff.mp completeBatchedSupport_nodup

/-- Every wire of the repeated batched program has a role in the table. -/
theorem batchedOuter_wires_subset_table (count start : Nat)
    (read : ConstantBit 983040 → Bool) (history : Fin start → Bool) :
    ((batchedOuterPlan.repeat count start).instantiate read history).wires ⊆ table :=
  fun _ hw => completeBatchedSupport_perm_table.subset
    (batchedOuter_support_static count start read history hw)

/-- The legacy 854-wire allocation is the paper core, the repair lanes, the infinity flag and
the window bank. -/
theorem resetWires_perm :
    resetWires.Perm (paperCore ++ remainderRepair ++ infinityFlag ++ windowBank) := by
  have hn : resetWires.Nodup := by
    have h := (List.nodup_cons.mp completeBatchedSupport_nodup).2
    simp only [batchedResetWires] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  apply (List.subperm_of_subset hn _).perm_of_length_le (by decide +kernel)
  intro w hw
  simp only [resetWires, List.mem_append, List.mem_range, List.mem_cons, List.mem_range'_1,
    List.not_mem_nil, or_false] at hw
  simp only [paperCore, stateS, ctrl, coordX, coordY, workA, work2Tail, work1Tail,
    phaseIterSign, lengths, aux, remainderRepair, infinityFlag, windowBank, windowAddress,
    windowSign, List.mem_append, List.mem_cons, List.mem_range, List.mem_range'_1,
    List.not_mem_nil]
  dsimp only [Wire] at *
  omega

/-- Labels below 4,614 that the allocation leaves free: the source address bank 839–854
(vacated by `windowAddressPerm 855`), the gap 871–1023 and the raw data-word labels 3589–4101
(vacated by `batchPlacement`). -/
theorem unused_labels (w : Wire) (hw : w ∈ completeBatchedSupport) :
    w < 4614 ∧ ¬ (839 ≤ w ∧ w < 855) ∧ ¬ (871 ≤ w ∧ w < 1024) ∧
      ¬ (3589 ≤ w ∧ w < 4102) := by
  rw [mem_completeBatchedSupport] at hw
  dsimp only [Wire] at *
  omega

end ShorECDLP.Paper2607_13816.ChallengeMigration.WireRoles
