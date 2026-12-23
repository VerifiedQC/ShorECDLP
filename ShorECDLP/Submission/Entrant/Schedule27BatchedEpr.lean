import ShorECDLP.Submission.Entrant.Schedule27
import ShorECDLP.Submission.Entrant.BatchedCompiler
import ShorECDLP.Submission.Entrant.ArithmeticEpr
import ShorECDLP.Submission.Entrant.CbitsBounds
import ShorECDLP.Submission.Entrant.PhaseSynthesis
import ShorECDLP.Submission.Entrant.BatchedLifting

/-!
# Partition-Generic Batched Entanglement & Certificate Assembly for `Schedule27`

Proves the tight shared-control cat-state batched entanglement bound and provides a one-call
distributed certificate constructor for **any** `≤ 8`-QPU topology `(topo : DistTopology)` with
`topo.dataLimit = 1355` and hub QPU `(q0 : Fin topo.numQpus)` satisfying `HubQpuAssumptions topo q0`:

- `batchedEpr_entry27_of_hub`:
  ```lean
  batchedEpr topo Schedule27Actual.entry.program ≤ 369000000 + 24462 * R
  ```
  where `R` bounds `pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0`.
- `schedule27_certificate_of_hub`:
  One-call constructor producing a formally verified `DistributedCertificate` for any
  `DistributedLimits` and any hub-QPU partition of `Schedule27`.
-/

namespace ShorECDLP.Entrant.Schedule27BatchedEpr

open Quantum Challenge Distributed Secp256k1
open DistributedCompiler BatchedCompiler
open ShorECDLP.Entrant.ArithmeticEpr
open ShorECDLP.Entrant.CbitsBounds
open ShorECDLP.Entrant.PhaseSynthesis
open ShorECDLP.Entrant.BatchedLifting
open ShorECDLP.Entrant.AndGadget
open ShorECDLP.Entrant.ConditionalCatalyst
open ShorECDLP.Entrant.ApproximatePhase34
open ShorECDLP.Entrant.LocalFour
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
open ShorECDLP.Entrant.YBlindingEndToEnd
open ShorECDLP.Entrant.PMFusedWalk
open ShorECDLP.Entrant.LowQPeripherals
open ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.R0Blinding
open ShorECDLP.Entrant.SignWrappedBody
open ShorECDLP.Entrant.Width16Schedule.Specialization
open ShorECDLP.Entrant.Schedule27
open ShorECDLP.Paper2607_13816
open ShorECDLP.Paper2607_13816.ChallengeMigration

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

attribute [local irreducible]
  Single.axis Single.fixedEntry CatAxis.axisCat
  Readout5.suffix5 Readout6.suffix6 resetProgram
  ConditionalCatalyst.compile AndGadget.lower AndGadget.added AndGadget.residue compileLower
  r0Prepare r0Compute r0TotalLen r0ComputeLen
  signedBodyCore1355 signedBodyDet1355 bodyDet1355 bodyCoreLen bodyDetLen sampleUniformBits
  loadRSubClear256 loadRSubLen ss2Compiled ss3Compiled ss2Fin ss3Fin rows1355 compileProgFixed compileProgLen
  SS2R.swapNet SS3R.swapNet SS2R.selPorts SS3R.selPorts Bridge.translate WEX.literalT
  MeasuredClear.hotPrepare8 MeasuredClear.hotPrepare9
  MeasuredClear.eraseNetwork signEncode signDecode
  rawFixup16 compiledFixup16 rawFixup17 compiledFixup17 tree8_16 tree9_17 fixupBackend
  yBlindDivPre yBlindMulPost yBlindOneChunk yBlindChunksLoop yBlindExactRSub yBlindAddConst
  exactRSubMeas exactRSubProg winAddMeas chunkStepLen chunksTotalLen yBlindDivPreLen yBlindMulPostLen split6_4
  clQromLoad clQromClear winAddProg clChunkTableP clMul2PowModP clNegModP clDotTableP
  pmDivPhys pmMulPhys lowQSquare lowQXRSub lowQYRSub lowQCondNegY
  progEpr exactRSub windowedModAdd
  rawEntry27Cat fullProgram27Cat program27Cat readout27Cat entryTrim18 specializeEntry27
  leftHeadCatWin27 rightHeadCatWin27 bodyCatWin27
  Schedule27Actual.entry Schedule27Actual.layout
  BatchedCompiler.compileBatchedEntry BatchedCompiler.remapBatchedLayout

/-! ## Section 1. Partition-Generic Arithmetic & Peripheral EPR Bounds -/

private theorem hub_owner_qy {topo : DistTopology} {q0 : Fin topo.numQpus}
    (h : HubQpuAssumptions topo q0) : topo.owner qWire = topo.owner yWire :=
  h.qWire_owner.trans h.yWire_owner.symm

private theorem compiledEpr_pmDivPhys_le {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (R : Nat)
    (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R) (s : Nat) :
    compiledEpr topo (compileProgFixed (n := n) pmDivPhys s) ≤ 4840000 + 453 * R := by
  rw [compiledEpr_compileProgFixed_eq topo pmDivPhys s (hub_owner_qy h), h.qWire_owner]
  have h1 := progEpr_pmDivPhys_le topo.owner q0
  omega

private theorem compiledEpr_pmMulPhys_le {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (R : Nat)
    (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R) (s : Nat) :
    compiledEpr topo (compileProgFixed (n := n) pmMulPhys s) ≤ 4840000 + 453 * R := by
  rw [compiledEpr_compileProgFixed_eq topo pmMulPhys s (hub_owner_qy h), h.qWire_owner]
  have h1 := progEpr_pmMulPhys_le topo.owner q0
  omega

private theorem compiledEpr_lowQSquare_le {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (s : Nat) :
    compiledEpr topo (compileProgFixed (n := n) lowQSquare s) ≤ 1950000 := by
  rw [compiledEpr_compileProgFixed_eq topo lowQSquare s (hub_owner_qy h), h.qWire_owner]
  exact progEpr_lowQSquare_le topo.owner q0

private theorem compiledEpr_lowQCondNegY_le {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (ctrl : Wire) (s : Nat) :
    compiledEpr topo (compileProgFixed (n := n) (lowQCondNegY ctrl) s) ≤ 5400 := by
  rw [compiledEpr_compileProgFixed_eq topo (lowQCondNegY ctrl) s (hub_owner_qy h), h.qWire_owner]
  exact progEpr_lowQCondNegY_le topo.owner q0 ctrl

private theorem compiledEpr_lowQXRSub_le {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (s : Nat) :
    compiledEpr topo (compileProgFixed (n := n) lowQXRSub s) ≤ 12900 := by
  rw [compiledEpr_compileProgFixed_eq topo lowQXRSub s (hub_owner_qy h), h.qWire_owner]
  exact progEpr_lowQXRSub_le topo.owner q0

private theorem compiledEpr_lowQYRSub_le {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (s : Nat) :
    compiledEpr topo (compileProgFixed (n := n) lowQYRSub s) ≤ 12900 := by
  rw [compiledEpr_compileProgFixed_eq topo lowQYRSub s (hub_owner_qy h), h.qWire_owner]
  exact progEpr_lowQYRSub_le topo.owner q0

private theorem compiledEpr_r0Prepare {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (start : Nat) :
    compiledEpr topo (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) = 0 := by
  unfold r0Prepare
  rw [compiledEpr_castStraight, compiledEpr_append, compiledEpr_append, compiledEpr_append]
  rw [compiledEpr_sampleUniformBits, compiledEpr_clLoadWord, compiledEpr_clLoadWord]
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) 2 3 (by decide) (start + 256)
    (slotVec 256 start 0 1 (start + 256) (fun i => by omega))).exists_eval
  have hcomp : compiledEpr topo (r0Compute (n := n) 2 3 (start + 256)
      (slotVec 256 start 0 1 (start + 256) (fun i => by omega))) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo q0 ([2, 3])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact h.lo 2 (by decide)
        · exact h.lo 3 (by decide))
      _ hsd.wires
  omega

private theorem startsStrongBarrier_r0Prepare {n : Nat} (start : Nat) :
    StartsStrongBarrier (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) ∧
    IsNonEmpty (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) := by
  unfold r0Prepare
  have hne := (endsStrongBarrier_sampleUniformBits (n := n) 2 256 (by decide) start).2
  refine ⟨startsStrongBarrier_castStraight _ _
    (startsStrongBarrier_append _ _
      (startsStrongBarrier_append _ _ (startsStrongBarrier_sampleUniformBits 2 256 start) hne)
      (isNonEmpty_append_left _ _ hne)),
    isNonEmpty_castStraight _ _ (isNonEmpty_append_left _ _ (isNonEmpty_append_left _ _ hne))⟩

/-! ## Section 2. Batched Select-Swap QROM (`ss2Compiled`, `ss3Compiled`, `loadRSubClear256`) -/

/-- Batched EPR bound for `ss2Compiled`: `≤ 123,000` (`k=16`) or `≤ 238,000` (`k=17`) for any
    hub-QPU topology with `≤ 8` QPUs and `dataLimit = 1355`. -/
private theorem batchedEpr_ss2Compiled_le {n₂ : Nat} {k : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (hk : k = 16 ∨ k = 17) (T : StraightTransform (2 ^ k) n₂) (field : PointField) (s : Nat) :
    batchedEpr topo (T.apply (ss2Compiled hk field s)) ≤
      if k = 16 then 123000 else 238000 := by
  unfold ss2Compiled
  rw [T.apply_castStraight, batchedEpr_castStraight]
  have hg := ss2Lo_geo hk field
  unfold SS2R.loadProg
  obtain ⟨hfc, hpc⟩ := compileLower_castFinish qWire yWire _ _ s Fin.elim0
  rw [hpc, T.apply_castFinish, batchedEpr_castFinish]
  obtain ⟨hfa, hpa⟩ := compileLower_append qWire yWire _ _ s Fin.elim0
  rw [hpa, T.apply_castFinish, batchedEpr_castFinish]
  have hcomp_eq : WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root
      (ss2Lo k field).selCode 0 =
      NaiveChallenge.castFinish (by simp [SS2R.selCode, WEX.codeRecords, WEX.lookupRoot])
        (lookupProgram (2 ^ k) (WEX.portOps (ss2Lo k field).selPorts (ss2Lo k field).selBits
          (ss2Lo k field).selPaths (ss2Lo k field).guard) 0) := by
    simp [SS2R.selCode, WEX.compile, WEX.lookupRoot, straight_append_done]
  have hselLen : (ss2Lo k field).selBits.length = k - 2 := by
    rcases hk with rfl | rfl <;> simp [ss2Lo, bitsW_len]
  have hsel_bits : ∃ b bs, (ss2Lo k field).selBits = b :: bs := by
    rcases h' : (ss2Lo k field).selBits with _ | ⟨b, bs⟩
    · simp [h'] at hselLen; rcases hk with rfl | rfl <;> omega
    · exact ⟨b, bs, rfl⟩
  have hsel_paths : ∃ p0 ps, (ss2Lo k field).selPaths = p0 :: ps := by
    have hplen := hg.selLen
    rcases h' : (ss2Lo k field).selPaths with _ | ⟨p0, ps⟩
    · simp [h'] at hplen; rcases hk with rfl | rfl <;> omega
    · exact ⟨p0, ps, rfl⟩
  obtain ⟨b, bs, hbs⟩ := hsel_bits
  obtain ⟨p0, ps, hps⟩ := hsel_paths
  have heb_left : EndsStrongBarrier (compileLower qWire yWire
      (WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root
        (ss2Lo k field).selCode 0) s Fin.elim0).program := by
    rw [hcomp_eq]
    obtain ⟨hf0, hp0⟩ := compileLower_naiveCastFinish qWire yWire _ _ s Fin.elim0
    rw [hp0]; apply endsStrongBarrier_castFinish
    rw [hbs, hps]
    exact (endsStrongBarrier_compileLower_portOps qWire yWire _ b bs p0 ps _ 0 s Fin.elim0).1
  rw [T.batchedEpr_append_of_endsStrong topo _ _ heb_left]
  have hleft_le : batchedEpr topo (T.apply (compileLower qWire yWire
      (WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root
        (ss2Lo k field).selCode 0) s Fin.elim0).program) ≤ 7 * 2 ^ (k - 2) := by
    rw [hcomp_eq]
    obtain ⟨hf0, hp0⟩ := compileLower_naiveCastFinish qWire yWire _ _ s Fin.elim0
    rw [hp0, T.apply_castFinish, batchedEpr_castFinish]
    have hselBits_qpu0 : ∀ w ∈ (ss2Lo k field).selBits, topo.owner w = q0 := by
      intro w hw
      have hsub : w ∈ bankW k := by
        have h1 : w ∈ (ss2Lo k field).bits := by
          rw [hg.bitsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
        rcases hk with rfl | rfl <;> (simp only [ss2Lo, bitsW, bankW, List.mem_range'_1] at h1 ⊢; omega)
      rw [bankW, List.mem_range'_1] at hsub
      rcases hk with rfl | rfl <;> exact h.ctrl w (by omega) (by omega)
    have hselPaths_lt : ∀ w ∈ (ss2Lo k field).selPaths, w < topo.dataLimit := by
      intro w hw
      have h1 := hg.pathsSub w hw
      simp only [ss2Lo, pathBank15, List.mem_range'_1] at h1
      dsimp only [Wire] at h1 ⊢; omega
    have hselPaths_qpu0 : ∀ w ∈ (ss2Lo k field).selPaths, topo.owner w = q0 := by
      intro w hw
      have h1 := hg.pathsSub w hw
      simp only [ss2Lo, pathBank15, List.mem_range'_1] at h1
      exact h.ctrl w (by omega) (by omega)
    have hports_lt : ∀ p ∈ (ss2Lo k field).selPorts, p.target < topo.dataLimit := by
      intro p hp
      have hm : p.target ∈ WEX.portTargets (ss2Lo k field).selPorts := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [SS2R.selPorts_targets _ hg] at hm
      have hcd : p.target ∈ cleanData806 := by
        rcases List.mem_append.mp hm with hm1 | hm2
        · have : p.target ∈ cWordLo := by
            simp only [ss2Lo, fieldPorts_targets] at hm1
            exact hm1
          simp only [cWordLo, cWord] at this
          exact List.mem_of_mem_take (List.mem_of_mem_take this)
        · simp only [SS2R.garb, ss2Lo, List.mem_append] at hm2
          rcases hm2 with (hm2 | hm2) | hm2
          · exact List.mem_of_mem_drop (List.mem_of_mem_take hm2)
          · exact List.mem_of_mem_drop (List.mem_of_mem_take hm2)
          · exact List.mem_of_mem_drop (List.mem_of_mem_take hm2)
      simp only [cleanData806, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hcd
      dsimp only [Wire] at hcd ⊢
      rcases hcd with ((h1 | h1) | (h1 | h1)) | h1 <;> omega
    have hdisj : ∀ p ∈ (ss2Lo k field).selPorts,
        p.target ≠ (ss2Lo k field).guard ∧ p.target ∉ (ss2Lo k field).selPaths := by
      intro p hp
      have hm : p.target ∈ WEX.portTargets (ss2Lo k field).selPorts := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [SS2R.selPorts_targets _ hg] at hm
      refine ⟨fun heq => hg.selDisj (by simp [heq]) hm,
              fun hmp => hg.selDisj (by simp [hmp]) hm⟩
    have hbd := batchedEpr_compileLower_portOps_le topo q0 qWire yWire h.qWire_owner h.yWire_owner
      T (ss2Lo k field).selPorts (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).guard
      hg.selLen.ge hg.selNodup
      (by rw [hdata]; simp [ss2Lo, guardWire])
      (by simp [ss2Lo, guardWire]; exact h.ctrl 837 (by decide) (by decide))
      hselPaths_lt hselPaths_qpu0 hselBits_qpu0 hports_lt hdisj 0 s Fin.elim0
    rw [hselLen] at hbd
    exact hbd.trans (Nat.mul_le_mul_right _ h.numQpus_sub_one_le)
  refine (Nat.add_le_add hleft_le (show batchedEpr topo _ ≤ 8000 from ?_)).trans ?_
  · refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    unfold WEX.literalFixed
    obtain ⟨hfc', hpc'⟩ := compileLower_naiveCastFinish qWire yWire _ _ _ _
    rw [hpc', compiledEpr_castFinish]
    set k0 := 0 + WEX.codeRecords (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root (ss2Lo k field).selCode
    have hres : AndGadget.residue (Bridge.translate (WEX.literalT (n := 2 ^ k) (ss2Lo k field).swapNet) k0) = 0 :=
      WEXCredit.literal_residue _ k0
    refine (compiledEpr_compileLower_same_qy_le topo qWire yWire (hub_owner_qy h) _ hres _ _).trans ?_
    have h2 := compiledEprNoCCX_literalT_le (n := 2 ^ k) topo (ss2Lo k field).swapNet k0
    have hadd : AndGadget.added (Bridge.translate (WEX.literalT (n := 2 ^ k) (ss2Lo k field).swapNet) k0) =
        ECDSAAdd.toffoliCount (ss2Lo k field).swapNet := by
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := WEX.literal_program_tCount (n := 2 ^ k) (ss2Lo k field).swapNet k0 (fun _ => false) (fun _ => false)
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
    have htoff : ECDSAAdd.toffoliCount (ss2Lo k field).swapNet = 3 * 196 := by
      have h' := SS2R.swapNet_toff _ hg
      have hl : (ss2Lo k field).ports.length = 196 := by simp [ss2Lo, fieldPorts_length, cWordLo_len]
      omega
    have hsl : ECDSAAdd.Challenge.gateSlots (ss2Lo k field).swapNet ≤ 3 * 3 * 196 := by
      have h' := SS2R.swapNet_slots _ hg
      have hl : (ss2Lo k field).ports.length = 196 := by simp [ss2Lo, fieldPorts_length, cWordLo_len]
      omega
    omega
  · rcases hk with rfl | rfl <;> decide

/-- Batched EPR bound for `ss3Compiled`: `≤ 63,000` (`k=16`) or `≤ 121,000` (`k=17`) for any
    hub-QPU topology with `≤ 8` QPUs and `dataLimit = 1355`. -/
private theorem batchedEpr_ss3Compiled_le {n₂ : Nat} {k : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (hk : k = 16 ∨ k = 17) (T : StraightTransform (2 ^ k) n₂) (field : PointField) (s : Nat) :
    batchedEpr topo (T.apply (ss3Compiled hk field s)) ≤
      if k = 16 then 63000 else 121000 := by
  unfold ss3Compiled
  rw [T.apply_castStraight, batchedEpr_castStraight]
  have hg := ss3Hi_geo hk field
  unfold SS3R.loadProg
  obtain ⟨hfc, hpc⟩ := compileLower_castFinish qWire yWire _ _ s Fin.elim0
  rw [hpc, T.apply_castFinish, batchedEpr_castFinish]
  obtain ⟨hfa, hpa⟩ := compileLower_append qWire yWire _ _ s Fin.elim0
  rw [hpa, T.apply_castFinish, batchedEpr_castFinish]
  have hcomp_eq : WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root
      (ss3Hi k field).selCode 0 =
      NaiveChallenge.castFinish (by simp [SS3R.selCode, WEX.codeRecords, WEX.lookupRoot])
        (lookupProgram (2 ^ k) (WEX.portOps (ss3Hi k field).selPorts (ss3Hi k field).selBits
          (ss3Hi k field).selPaths (ss3Hi k field).guard) 0) := by
    simp [SS3R.selCode, WEX.compile, WEX.lookupRoot, straight_append_done]
  have hselLen : (ss3Hi k field).selBits.length = k - 3 := by
    rcases hk with rfl | rfl <;> simp [ss3Hi, bitsW_len]
  have hsel_bits : ∃ b bs, (ss3Hi k field).selBits = b :: bs := by
    rcases h' : (ss3Hi k field).selBits with _ | ⟨b, bs⟩
    · simp [h'] at hselLen; rcases hk with rfl | rfl <;> omega
    · exact ⟨b, bs, rfl⟩
  have hsel_paths : ∃ p0 ps, (ss3Hi k field).selPaths = p0 :: ps := by
    have hplen := hg.selLen
    rcases h' : (ss3Hi k field).selPaths with _ | ⟨p0, ps⟩
    · simp [h'] at hplen; rcases hk with rfl | rfl <;> omega
    · exact ⟨p0, ps, rfl⟩
  obtain ⟨b, bs, hbs⟩ := hsel_bits
  obtain ⟨p0, ps, hps⟩ := hsel_paths
  have heb_left : EndsStrongBarrier (compileLower qWire yWire
      (WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root
        (ss3Hi k field).selCode 0) s Fin.elim0).program := by
    rw [hcomp_eq]
    obtain ⟨hf0, hp0⟩ := compileLower_naiveCastFinish qWire yWire _ _ s Fin.elim0
    rw [hp0]; apply endsStrongBarrier_castFinish
    rw [hbs, hps]
    exact (endsStrongBarrier_compileLower_portOps qWire yWire _ b bs p0 ps _ 0 s Fin.elim0).1
  rw [T.batchedEpr_append_of_endsStrong topo _ _ heb_left]
  have hleft_le : batchedEpr topo (T.apply (compileLower qWire yWire
      (WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root
        (ss3Hi k field).selCode 0) s Fin.elim0).program) ≤ 7 * 2 ^ (k - 3) := by
    rw [hcomp_eq]
    obtain ⟨hf0, hp0⟩ := compileLower_naiveCastFinish qWire yWire _ _ s Fin.elim0
    rw [hp0, T.apply_castFinish, batchedEpr_castFinish]
    have hselBits_qpu0 : ∀ w ∈ (ss3Hi k field).selBits, topo.owner w = q0 := by
      intro w hw
      have hsub : w ∈ bankW k := by
        have h1 : w ∈ (ss3Hi k field).bits := by
          rw [hg.bitsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
        rcases hk with rfl | rfl <;> (simp only [ss3Hi, bitsW, bankW, List.mem_range'_1] at h1 ⊢; omega)
      rw [bankW, List.mem_range'_1] at hsub
      rcases hk with rfl | rfl <;> exact h.ctrl w (by omega) (by omega)
    have hselPaths_lt : ∀ w ∈ (ss3Hi k field).selPaths, w < topo.dataLimit := by
      intro w hw
      have h1 := hg.pathsSub w hw
      simp only [ss3Hi, pathBank15, List.mem_range'_1] at h1
      dsimp only [Wire] at h1 ⊢; omega
    have hselPaths_qpu0 : ∀ w ∈ (ss3Hi k field).selPaths, topo.owner w = q0 := by
      intro w hw
      have h1 := hg.pathsSub w hw
      simp only [ss3Hi, pathBank15, List.mem_range'_1] at h1
      exact h.ctrl w (by omega) (by omega)
    have hports_lt : ∀ p ∈ (ss3Hi k field).selPorts, p.target < topo.dataLimit := by
      intro p hp
      have hm : p.target ∈ WEX.portTargets (ss3Hi k field).selPorts := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [SS3R.selPorts_targets _ hg] at hm
      have hcd : p.target ∈ cleanData806 := by
        rcases List.mem_append.mp hm with hm1 | hm2
        · have : p.target ∈ cWordHi := by
            simp only [ss3Hi, fieldPorts_targets] at hm1
            exact hm1
          simp only [cWordHi, cWord] at this
          exact List.mem_of_mem_take (List.mem_of_mem_drop this)
        · simp only [SS3R.garb, ss3Hi, List.mem_append] at hm2
          rcases hm2 with ((((((hm2 | hm2) | hm2) | hm2) | hm2) | hm2) | hm2) <;>
            exact List.mem_of_mem_drop (List.mem_of_mem_take hm2)
      simp only [cleanData806, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hcd
      dsimp only [Wire] at hcd ⊢
      rcases hcd with ((h1 | h1) | (h1 | h1)) | h1 <;> omega
    have hdisj : ∀ p ∈ (ss3Hi k field).selPorts,
        p.target ≠ (ss3Hi k field).guard ∧ p.target ∉ (ss3Hi k field).selPaths := by
      intro p hp
      have hm : p.target ∈ WEX.portTargets (ss3Hi k field).selPorts := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [SS3R.selPorts_targets _ hg] at hm
      refine ⟨fun heq => hg.selDisj (by simp [heq]) hm,
              fun hmp => hg.selDisj (by simp [hmp]) hm⟩
    have hbd := batchedEpr_compileLower_portOps_le topo q0 qWire yWire h.qWire_owner h.yWire_owner
      T (ss3Hi k field).selPorts (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).guard
      hg.selLen.ge hg.selNodup
      (by rw [hdata]; simp [ss3Hi, guardWire])
      (by simp [ss3Hi, guardWire]; exact h.ctrl 837 (by decide) (by decide))
      hselPaths_lt hselPaths_qpu0 hselBits_qpu0 hports_lt hdisj 0 s Fin.elim0
    rw [hselLen] at hbd
    exact hbd.trans (Nat.mul_le_mul_right _ h.numQpus_sub_one_le)
  refine (Nat.add_le_add hleft_le (show batchedEpr topo _ ≤ 5200 from ?_)).trans ?_
  · refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    unfold WEX.literalFixed
    obtain ⟨hfc', hpc'⟩ := compileLower_naiveCastFinish qWire yWire _ _ _ _
    rw [hpc', compiledEpr_castFinish]
    set k0 := 0 + WEX.codeRecords (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root (ss3Hi k field).selCode
    have hres : AndGadget.residue (Bridge.translate (WEX.literalT (n := 2 ^ k) (ss3Hi k field).swapNet) k0) = 0 :=
      WEXCredit.literal_residue _ k0
    refine (compiledEpr_compileLower_same_qy_le topo qWire yWire (hub_owner_qy h) _ hres _ _).trans ?_
    have h2 := compiledEprNoCCX_literalT_le (n := 2 ^ k) topo (ss3Hi k field).swapNet k0
    have hadd : AndGadget.added (Bridge.translate (WEX.literalT (n := 2 ^ k) (ss3Hi k field).swapNet) k0) =
        ECDSAAdd.toffoliCount (ss3Hi k field).swapNet := by
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := WEX.literal_program_tCount (n := 2 ^ k) (ss3Hi k field).swapNet k0 (fun _ => false) (fun _ => false)
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
    have htoff : ECDSAAdd.toffoliCount (ss3Hi k field).swapNet = 7 * 60 := by
      have h' := SS3R.swapNet_toff _ hg
      have hl : (ss3Hi k field).ports.length = 60 := by simp [ss3Hi, fieldPorts_length, cWordHi_len]
      omega
    have hsl : ECDSAAdd.Challenge.gateSlots (ss3Hi k field).swapNet ≤ 3 * 7 * 60 := by
      have h' := SS3R.swapNet_slots _ hg
      have hl : (ss3Hi k field).ports.length = 60 := by simp [ss3Hi, fieldPorts_length, cWordHi_len]
      omega
    omega
  · rcases hk with rfl | rfl <;> decide

private theorem ss2Lo_garb_ne (k : Nat) (field : PointField) : (ss2Lo k field).garb ≠ [] := by
  intro h; have hl := congrArg List.length h; simp [SS2R.garb, ss2Lo, cleanData806_len] at hl

attribute [local irreducible] ss2Lo ss3Hi xMeasureReg cWord

private theorem loadRSubClear256_barriers {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (rsubProg : ECDSAAdd.Program) (s : Nat) :
    StartsStrongBarrier (loadRSubClear256 hk field rsubProg s) ∧
    EndsStrongBarrier (loadRSubClear256 hk field rsubProg s) ∧
    IsNonEmpty (loadRSubClear256 hk field rsubProg s) := by
  unfold loadRSubClear256
  have hcne_all : ∀ s', EndsStrongBarrier (xMeasureReg (n := 2 ^ k) cWord s') ∧
      IsNonEmpty (xMeasureReg (n := 2 ^ k) cWord s') := fun s' =>
    endsStrongBarrier_xMeasureReg (n := 2 ^ k) cWord
      (by intro h; have := cWord_len; simp [h] at this) s'
  refine ⟨startsStrongBarrier_castStraight _ _ trivial, ?_, isNonEmpty_castStraight _ _ trivial⟩
  apply endsStrongBarrier_castStraight
  apply endsStrongBarrier_append
  · apply endsStrongBarrier_castStraight; exact (hcne_all _).1
  · apply isNonEmpty_castStraight; exact (hcne_all _).2

/-- Batched EPR bound for `loadRSubClear256`: `≤ 200,000` (`k=16`) or `≤ 373,000` (`k=17`). -/
private theorem batchedEpr_loadRSubClear256_le {n₂ : Nat} {k : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (hk : k = 16 ∨ k = 17) (T : StraightTransform (2 ^ k) n₂) (field : PointField)
    (rsubProg : ECDSAAdd.Program) (hr : rsubProg = lowQXRSub ∨ rsubProg = lowQYRSub) (s : Nat) :
    batchedEpr topo (T.apply (loadRSubClear256 hk field rsubProg s)) ≤
      if k = 16 then 200000 else 373000 := by
  unfold loadRSubClear256
  rw [T.apply_castStraight, batchedEpr_castStraight]
  have htog_eb : ∀ s', EndsStrongBarrier
      (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X rootWire))
        (.gate (.literal (.X guardWire)) .done)) := fun _ => trivial
  have htog_sb : ∀ s', StartsStrongBarrier
      (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X rootWire))
        (.gate (.literal (.X guardWire)) .done)) := fun _ => trivial
  have htog_ne : ∀ s', IsNonEmpty
      (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X rootWire))
        (.gate (.literal (.X guardWire)) .done)) := fun _ => trivial
  have hxm2_res := endsStrongBarrier_xMeasureReg (n := 2 ^ k) (ss2Lo k field).garb
    (ss2Lo_garb_ne k field) (s + ss2Fin k)
  rw [T.batchedEpr_append_of_startsStrong topo _ _ (startsStrongBarrier_castStraight _ _ (startsStrongBarrier_xMeasureReg cWord _)),
      T.batchedEpr_append_of_endsStrong topo _ _ (endsStrongBarrier_append _ _ (htog_eb _) (htog_ne _)),
      T.batchedEpr_append_of_startsStrong topo _ _ (htog_sb _),
      T.batchedEpr_append_of_startsStrong topo _ _ (startsStrongBarrier_castStraight _ _ (startsStrongBarrier_xMeasureReg _ _)),
      T.batchedEpr_append_of_endsStrong topo _ _ (endsStrongBarrier_append _ _
        (endsStrongBarrier_castStraight _ _ hxm2_res.1) (isNonEmpty_castStraight _ _ hxm2_res.2)),
      T.batchedEpr_append_of_startsStrong topo _ _ (startsStrongBarrier_castStraight _ _ (startsStrongBarrier_xMeasureReg _ _)),
      T.batchedEpr_append_of_endsStrong topo _ _ (htog_eb _)]
  have hss2 := batchedEpr_ss2Compiled_le topo q0 h hdata hk T field s
  have hss3 := batchedEpr_ss3Compiled_le topo q0 h hdata hk T field (s + ss2Fin k + 588)
  have hcp : batchedEpr topo (T.apply (compileProgFixed (n := 2 ^ k) rsubProg
      (s + ss2Fin k + 588 + ss3Fin k + 420))) ≤ 12900 := by
    refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    rcases hr with rfl | rfl
    · exact compiledEpr_lowQXRSub_le topo q0 h _
    · exact compiledEpr_lowQYRSub_le topo q0 h _
  have ht0 : ∀ s', batchedEpr topo (T.apply (Straight.gate (n := 2 ^ k) (start := s')
      (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done))) = 0 := fun s' =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (by rfl))
  have hxm0 : ∀ {e'} (ws : List Wire) s' (hc : s' + ws.length = e'),
      batchedEpr topo (T.apply (castStraight hc (xMeasureReg (n := 2 ^ k) ws s'))) = 0 := fun ws s' hc =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans
      (by rw [compiledEpr_castStraight, compiledEpr_xMeasureReg]))
  rw [ht0, ht0, hxm0, hxm0, hxm0]
  rcases hk with rfl | rfl
  · simp only [↓reduceIte] at hss2 hss3 ⊢; omega
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceIte] at hss2 hss3 ⊢; omega

/-! ## Section 3. Partition-Generic Batched Y-Blinding (`≤ 420,000` EPR) -/

private theorem ybTmp_ne_nil : ybTmp ≠ [] := by
  intro h; have hl := ybTmp_len; simp [h] at hl

private theorem compiledEpr_yBlindExactRSub_le {n s : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (kVec : ClVec 256 s) :
    compiledEpr topo (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ≤ 12900 := by
  unfold yBlindExactRSub exactRSubProg
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_clLoadWord, compiledEpr_clLoadWord,
      compiledEpr_castStraight, compiledEpr_compileProg_eq topo qWire yWire (hub_owner_qy h),
      h.qWire_owner]
  have h1 := progEpr_exactRSub_le topo.owner q0
    (rsubLayout ybTmp pointY ybCarry ybCout ybCin ybZpad)
    ⟨ybTmp_len, pointY_len, ybCarry_len⟩
  omega

private theorem yBlindExactRSub_barriers {n s : Nat} (kVec : ClVec 256 s) :
    StartsStrongBarrier (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ∧
    EndsStrongBarrier (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ∧
    IsNonEmpty (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) := by
  unfold yBlindExactRSub
  have h1 := clLoadWord_barriers (n := n) ybTmp ybTmp_ne_nil (vec256ToTmp ybTmp_len kVec)
  have h2 := clLoadWord_barriers (n := n) ybTmp ybTmp_ne_nil
    (castVec (show s ≤ s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad by omega)
      (vec256ToTmp ybTmp_len kVec))
  exact ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ h1.1 h1.2.2)
           (isNonEmpty_append_left _ _ h1.2.2),
         endsStrongBarrier_append _ _ h2.2.1 h2.2.2,
         isNonEmpty_append_right _ _ h2.2.2⟩

private theorem compiledEpr_winAddProg_le {n s : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0) :
    compiledEpr topo (winAddProg (n := n) (s := s) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad) ≤ 7100 := by
  unfold winAddProg
  rw [compiledEpr_castStraight, compiledEpr_compileProg_eq topo qWire yWire (hub_owner_qy h),
      h.qWire_owner]
  exact progEpr_windowedModAdd_le topo.owner q0 ybTmp pointY ybCarry ybCout ybCin ybZpad
    ybTmp_len pointY_len ybCarry_len

private theorem compiledEpr_yBlindAddConst_le {n s : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (kVec : ClVec ybTmp.length s) :
    compiledEpr topo (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ≤ 7100 := by
  unfold yBlindAddConst
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_clLoadWord, compiledEpr_clLoadWord]
  have h1 := compiledEpr_winAddProg_le (n := n) (s := s) topo q0 h
  omega

private theorem yBlindAddConst_barriers {n s : Nat} (kVec : ClVec ybTmp.length s) :
    StartsStrongBarrier (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ∧
    EndsStrongBarrier (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ∧
    IsNonEmpty (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) := by
  unfold yBlindAddConst
  have h1 := clLoadWord_barriers (n := n) ybTmp ybTmp_ne_nil kVec
  have h2 := clLoadWord_barriers (n := n) ybTmp ybTmp_ne_nil
    (castVec (show s ≤ s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad by omega) kVec)
  exact ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ h1.1 h1.2.2)
           (isNonEmpty_append_left _ _ h1.2.2),
         endsStrongBarrier_append _ _ h2.2.1 h2.2.2,
         isNonEmpty_append_right _ _ h2.2.2⟩

private theorem compiledEpr_clQromClear_le {n s : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (a : Wire) (rest : List Wire) (hr : rest.length ≤ 5)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec ybTmp.length s) :
    compiledEpr topo (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest
      (ybCarry.take rest.length) ybTmp tbl) ≤ 744 := by
  unfold clQromClear
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_xMeasureReg]
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) (s + ybTmp.length)
    (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec ybTmp.length s 0 1 (s + ybTmp.length) (fun i => by omega))).exists_eval
  have hdot : compiledEpr topo (clDotTableP (n := n) ybCl0 ybCl1 (2 ^ (rest.length + 1))
      (s + ybTmp.length) (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec ybTmp.length s 0 1 (s + ybTmp.length) (fun i => by omega))) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact h.ybCl0
        · exact h.ybCl1)
      _ hsd.wires
  have hlen : (ybCarry.take rest.length).length = rest.length := by
    rw [List.length_take, ybCarry_len]; omega
  unfold unaryIterRoot
  rw [compiledEpr_castStraight, compiledEpr_append]
  have hleaf0 : ∀ (cur : Nat) (hle : s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) ≤ cur)
      (ctrl : Wire) (idx : Nat),
      compiledEpr topo (if hidx : idx < 2 ^ (rest.length + 1) then
        clZGate (n := n) (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ (rest.length + 1))
          (s + ybTmp.length) idx hidx)) ctrl
      else .done) = 0 := by
    intro cur hle ctrl idx
    split_ifs
    · simp [clZGate, compiledEpr, gateEprCost]
    · rfl
  have hL := compiledEpr_unaryIterSome_zeroLeaf_le topo qWire yWire (hub_owner_qy h)
    _ hleaf0 a rest (ybCarry.take rest.length) hlen 0
    (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1)) le_rfl
  have hR := compiledEpr_unaryIterSome_zeroLeaf_le topo qWire yWire (hub_owner_qy h)
    _ hleaf0 a rest (ybCarry.take rest.length) hlen
    (2 ^ rest.length)
    (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) + 2 * (2 ^ rest.length - 1))
    (by omega)
  have hpow : 2 ^ rest.length ≤ 32 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (by decide)
  simp only [compiledEpr, templateSlotGate, gateEprCost, Nat.zero_add] at hL hR ⊢
  omega

private theorem clQromLoad_barriers {n s : Nat} (a : Wire) (rest ancs tmp : List Wire)
    (hr : 1 ≤ rest.length) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    StartsStrongBarrier (clQromLoad (n := n) qWire yWire a rest ancs tmp tbl) ∧
    EndsStrongBarrier (clQromLoad (n := n) qWire yWire a rest ancs tmp tbl) ∧
    IsNonEmpty (clQromLoad (n := n) qWire yWire a rest ancs tmp tbl) := by
  cases rest with
  | nil => simp at hr
  | cons a' rest' =>
    cases ancs with
    | nil => simp at hlen
    | cons t' ancs' =>
      unfold clQromLoad unaryIterRoot
      have hbR := unaryIterSome_barriers (n := n) qWire yWire
        (fun cur hle ctrl idx =>
          if hidx : idx < 2 ^ ((a' :: rest').length + 1) then
            clCXWord ctrl tmp (castVec hle (tbl idx hidx))
          else .done)
        a a' rest' t' ancs' (2 ^ (a' :: rest').length) (s + 2 * (2 ^ (a' :: rest').length - 1)) (by omega)
      refine ⟨startsStrongBarrier_castStraight _ _ (startsStrongBarrier_append _ _ trivial trivial),
              endsStrongBarrier_castStraight _ _
                (endsStrongBarrier_append _ _ (endsStrongBarrier_gate_of _ _ hbR.2.1 hbR.2.2) trivial),
              isNonEmpty_castStraight _ _ (isNonEmpty_append_left _ _ trivial)⟩

private theorem clQromClear_barriers {n s : Nat} (a : Wire) (rest ancs : List Wire)
    (hr : 1 ≤ rest.length) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec ybTmp.length s) :
    StartsStrongBarrier (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest ancs ybTmp tbl) ∧
    EndsStrongBarrier (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest ancs ybTmp tbl) ∧
    IsNonEmpty (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest ancs ybTmp tbl) := by
  cases rest with
  | nil => simp at hr
  | cons a' rest' =>
    cases ancs with
    | nil => simp at hlen
    | cons t' ancs' =>
      unfold clQromClear
      have hxm_sb := startsStrongBarrier_xMeasureReg (n := n) ybTmp s
      have hxm_ne := (endsStrongBarrier_xMeasureReg (n := n) ybTmp ybTmp_ne_nil s).2
      have hu_end : EndsStrongBarrier (unaryIterRoot (n := n) qWire yWire
          (fun cur hle ctrl idx =>
            if hidx : idx < 2 ^ ((a' :: rest').length + 1) then
              clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ ((a' :: rest').length + 1))
                (s + ybTmp.length) idx hidx)) ctrl
            else .done)
          a (a' :: rest') (t' :: ancs')
          (s + ybTmp.length + 2 ^ ((a' :: rest').length + 1) * (2 * ybTmp.length + 1)) le_rfl) ∧
          IsNonEmpty (unaryIterRoot (n := n) qWire yWire
          (fun cur hle ctrl idx =>
            if hidx : idx < 2 ^ ((a' :: rest').length + 1) then
              clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ ((a' :: rest').length + 1))
                (s + ybTmp.length) idx hidx)) ctrl
            else .done)
          a (a' :: rest') (t' :: ancs')
          (s + ybTmp.length + 2 ^ ((a' :: rest').length + 1) * (2 * ybTmp.length + 1)) le_rfl) := by
        unfold unaryIterRoot
        have hbR := unaryIterSome_barriers (n := n) qWire yWire
          (fun cur hle ctrl idx =>
            if hidx : idx < 2 ^ ((a' :: rest').length + 1) then
              clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ ((a' :: rest').length + 1))
                (s + ybTmp.length) idx hidx)) ctrl
            else .done)
          a a' rest' t' ancs' (2 ^ (a' :: rest').length)
          (s + ybTmp.length + 2 ^ ((a' :: rest').length + 1) * (2 * ybTmp.length + 1) +
            2 * (2 ^ (a' :: rest').length - 1)) (by omega)
        exact ⟨endsStrongBarrier_castStraight _ _
                (endsStrongBarrier_append _ _ (endsStrongBarrier_gate_of _ _ hbR.2.1 hbR.2.2) trivial),
               isNonEmpty_castStraight _ _ (isNonEmpty_append_left _ _ trivial)⟩
      exact ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ hxm_sb hxm_ne)
               (isNonEmpty_append_left _ _ hxm_ne),
             endsStrongBarrier_append _ _ hu_end.1 hu_end.2,
             isNonEmpty_append_right _ _ hu_end.2⟩

private theorem batchedEpr_clQromLoad_le {n₁ n₂ s : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (T : StraightTransform n₁ n₂)
    (a : Wire) (rest : List Wire) (hr : rest.length ≤ 5)
    (ha_lt : a < 1355) (ha_not : a ∉ ybTmp) (ha_not_car : a ∉ ybCarry.take rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec ybTmp.length s) :
    batchedEpr topo (T.apply (clQromLoad (n := n₁) qWire yWire a rest
      (ybCarry.take rest.length) ybTmp tbl)) ≤ 1200 := by
  have hpool_lt : ∀ w ∈ cleanPool823, w < topo.dataLimit := by
    intro w hw
    simp only [cleanPool823, List.mem_append, List.mem_range'_1] at hw
    dsimp only [Wire] at hw ⊢
    rcases hw with ((h1 | h1) | h1) | h1 <;> omega
  have htmp_lt : ∀ w ∈ ybTmp, w < topo.dataLimit := fun w hw => hpool_lt w (List.mem_of_mem_take hw)
  have hancs_lt : ∀ w ∈ ybCarry.take rest.length, w < topo.dataLimit := fun w hw =>
    hpool_lt w (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hw)))
  have hdisj_tmp_car : ∀ w ∈ ybCarry, w ∉ ybTmp := by
    have hnd := yb_nodup
    have hcnt := List.nodup_iff_count.mp hnd
    intro w hw hwt
    have hc := hcnt w
    have h1 : 1 ≤ ybTmp.count w := List.count_pos_iff.mpr hwt
    have h2 : 1 ≤ ybCarry.count w := List.count_pos_iff.mpr hw
    simp only [List.count_cons, List.count_append] at hc
    omega
  have hancs_not : ∀ w ∈ ybCarry.take rest.length, w ∉ ybTmp := fun w hw =>
    hdisj_tmp_car w (List.mem_of_mem_take hw)
  have hcar_nd : (ybCarry.take rest.length).Nodup := by
    have hnd := yb_nodup
    have hcar : ybCarry.Nodup := by
      have h1 : (pointX ++ ybTmp ++ pointY ++ ybCarry).Nodup :=
        (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
          (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
            (List.nodup_cons.mp hnd).2).2).2).2).2).2).2
      exact (List.nodup_append.mp h1).2.1
    exact hcar.sublist (List.take_sublist _ _)
  have hnd : (a :: ybCarry.take rest.length).Nodup := List.nodup_cons.mpr ⟨ha_not_car, hcar_nd⟩
  have hlen : (ybCarry.take rest.length).length = rest.length := by
    rw [List.length_take, ybCarry_len]; omega
  unfold clQromLoad unaryIterRoot
  rw [T.apply_castStraight, batchedEpr_castStraight]
  rw [T.batchedEpr_append_of_startsStrong topo _ _ (by trivial)]
  have hx_split : ∀ {e' s' : Nat} (u : Straight n₁ s' e'),
      batchedEpr topo (T.apply (.gate (.literal (.X a)) u)) = batchedEpr topo (T.apply u) := by
    intro e' s' u
    have heq : Straight.gate (n := n₁) (.literal (.X a)) u =
        (Straight.gate (.literal (.X a)) .done).append u := rfl
    rw [heq, T.batchedEpr_append_of_endsStrong topo (.gate (.literal (.X a)) .done) u trivial]
    have hx0 : batchedEpr topo (T.apply (Straight.gate (n := n₁) (start := s') (.literal (.X a)) .done)) = 0 :=
      Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (by rfl))
    rw [hx0, Nat.zero_add]
  rw [hx_split, hx_split]
  have ha_lim : a < topo.dataLimit := hdata ▸ ha_lt
  have hL := batchedEpr_unaryIterSome_clCXWord_le topo qWire yWire (hub_owner_qy h) T
    ybTmp htmp_lt (2 ^ (rest.length + 1)) tbl
    a rest (ybCarry.take rest.length) hlen ha_lim ha_not hancs_lt hancs_not hnd 0 s le_rfl
  have hR := batchedEpr_unaryIterSome_clCXWord_le topo qWire yWire (hub_owner_qy h) T
    ybTmp htmp_lt (2 ^ (rest.length + 1)) tbl
    a rest (ybCarry.take rest.length) hlen ha_lim ha_not hancs_lt hancs_not hnd
    (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)
  have hpow : 2 ^ rest.length ≤ 32 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (by decide)
  have hmul : (topo.numQpus - 1) * 2 ^ rest.length ≤ 7 * 32 :=
    Nat.mul_le_mul h.numQpus_sub_one_le hpow
  omega

private theorem batchedEpr_yBlindChunksLoop_wrap_le {n₁ n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (T : StraightTransform n₁ n₂)
    (chunks : List (Wire × List Wire))
    (hch : ∀ ch ∈ chunks, 1 ≤ ch.2.length ∧ ch.2.length ≤ 5 ∧
      ch.1 < 1355 ∧ ch.1 ∉ ybTmp ∧ ch.1 ∉ ybCarry) :
    ∀ {s0 s e : Nat} (pref : Straight n₁ s0 s), compiledEpr topo pref = 0 →
      ∀ (base : ClVec 256 s)
      (suff : Straight n₁ (s + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad chunks) e),
      compiledEpr topo suff = 0 →
      batchedEpr topo (T.apply ((pref.append (yBlindChunksLoop (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW
        ybTmp pointY ybCarry ybCout ybCin ybZpad chunks s base)).append suff)) ≤
        9100 * chunks.length := by
  have hcl_qpu : ∀ w ∈ ([ybCl0, ybCl1] : List Wire), topo.owner w = q0 := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h.ybCl0
    · exact h.ybCl1
  induction chunks with
  | nil =>
    intro s0 s e pref hpref base suff hsuff
    unfold yBlindChunksLoop
    have hcs_app : ∀ {a b c₁ c₂ d : Nat} (h' : c₁ = c₂) (p : Straight n₁ a b)
        (q : Straight n₁ b c₁) (r : Straight n₁ c₂ d),
        (p.append (castStraight h' q)).append r = (p.append q).append (h' ▸ r) := by
      rintro _ _ _ _ _ rfl _ _ _; rfl
    rw [hcs_app, straight_append_done]
    refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    rw [compiledEpr_append, hpref, Nat.zero_add]
    have htr : ∀ {c₁ c₂ : Nat} (h' : c₁ = c₂) (r : Straight n₁ c₂ e),
        compiledEpr topo (h' ▸ r) = compiledEpr topo r := by rintro _ _ rfl _; rfl
    rw [htr (by unfold chunksTotalLen; simp) suff, hsuff]; simp
  | cons ch cs ih =>
    intro s0 s e pref hpref base suff hsuff
    rcases ch with ⟨a, rest⟩
    have hca := hch (a, rest) List.mem_cons_self
    dsimp only at hca
    have hlen : (ybCarry.take rest.length).length = rest.length := by
      rw [List.length_take, ybCarry_len]; omega
    unfold yBlindChunksLoop
    dsimp only
    have hcs_loop : ∀ {a' b' c₁ c₂ d' : Nat} (h' : c₁ = c₂) (p : Straight n₁ a' b')
        (q : Straight n₁ b' c₁) (r : Straight n₁ c₂ d'),
        (p.append (castStraight h' q)).append r = (p.append q).append (h' ▸ r) := by
      rintro _ _ _ _ _ rfl _ _ _; rfl
    rw [hcs_loop]
    have hlen_cons : s + chunkStepLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length +
        chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad cs =
      s + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad ((a, rest) :: cs) := by
      rw [show chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad ((a, rest) :: cs) =
        chunkStepLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length +
        chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad cs by rw [chunksTotalLen]]
      omega
    set suff' := hlen_cons ▸ suff
    have hsuff' : compiledEpr topo suff' = 0 := by
      have htr : ∀ {c₁ c₂ : Nat} (h' : c₁ = c₂) (r : Straight n₁ c₂ e),
          compiledEpr topo (h' ▸ r) = compiledEpr topo r := by rintro _ _ rfl _; rfl
      exact (htr hlen_cons suff).trans hsuff
    unfold yBlindOneChunk
    dsimp only
    have hcs_mid : ∀ {a' b' c₁ c₂ d' e' : Nat} (h' : c₁ = c₂) (u : Straight n₁ a' b')
        (v : Straight n₁ b' c₁) (w : Straight n₁ c₂ d') (z : Straight n₁ d' e'),
        (u.append ((castStraight h' v).append w)).append z =
          (u.append v).append ((h' ▸ w).append z) := by
      rintro _ _ _ _ _ _ rfl u v w z
      dsimp only [castStraight]
      rw [← straight_append_assoc u v w, straight_append_assoc (u.append v) w z]
    rw [hcs_mid]
    let s1 := s + 256 + 3589 * 2 ^ (rest.length + 1)
    let s2 := s1 + 4 * (2 ^ rest.length - 1)
    let s3 := s2 + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s4 := s3 + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) + 4 * (2 ^ rest.length - 1)
    set p1 := clChunkTableP (n := n₁) ybCl0 ybCl1 (2 ^ (rest.length + 1)) s base
    set p2 := clQromLoad (n := n₁) qWire yWire a rest (ybCarry.take rest.length) ybTmp
      (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)
    set p3 := winAddProg (n := n₁) (s := s2) qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
    set p4 := clQromClear (n := n₁) (s := s3) qWire yWire ybCl0 ybCl1 a rest (ybCarry.take rest.length) ybTmp
      (fun v hv => castVec (show s1 ≤ s3 by omega)
        (fun i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))
    set p5 := clMul2PowModP (n := n₁) ybCl0 ybCl1 (rest.length + 1) s4 (castVec (show s ≤ s4 by omega) base)
    rw [← straight_append_assoc pref ((((p1.append p2).append p3).append p4)) p5,
        straight_append_assoc (pref.append (((p1.append p2).append p3).append p4)) p5 _,
        ← straight_append_assoc p5 _ suff']
    have hp4b : StartsStrongBarrier p4 ∧ EndsStrongBarrier p4 ∧ IsNonEmpty p4 :=
      clQromClear_barriers (n := n₁) a rest (ybCarry.take rest.length) hca.1 hlen _
    have hp2b : StartsStrongBarrier p2 ∧ EndsStrongBarrier p2 ∧ IsNonEmpty p2 :=
      clQromLoad_barriers (n := n₁) a rest (ybCarry.take rest.length) ybTmp hca.1 hlen _
    rw [T.batchedEpr_append_of_endsStrong topo _ _
          (endsStrongBarrier_append _ _ (endsStrongBarrier_append _ _ hp4b.2.1 hp4b.2.2)
            (isNonEmpty_append_right _ _ hp4b.2.2))]
    obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n₁) ybCl0 ybCl1 ybCl0_ne_ybCl1
      (rest.length + 1) s4 (castVec (show s ≤ s4 by omega) base)).exists_eval
    have hp5_epr : compiledEpr topo p5 = 0 :=
      compiledEpr_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl_qpu _ hsd5.wires
    have hstep_eq : s4 + 3589 * (rest.length + 1) =
        s + chunkStepLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length := by
      unfold chunkStepLen; dsimp only [s4, s3, s2, s1]; ring
    have hcast_eq : ∀ {a' c₁ c₂ d' : Nat} (h' : c₁ = c₂) (u : Straight n₁ a' c₁)
        (q : Straight n₁ c₂ d') (v : Straight n₁ d' e),
        batchedEpr topo (T.apply ((u.append (h'.symm ▸ q)).append v)) =
          batchedEpr topo (T.apply (((castStraight h' u).append q).append v)) := by
      rintro _ _ _ _ rfl _ _ _; rfl
    rw [hcast_eq hstep_eq]
    have htail := ih (fun c' hc' => hch c' (List.mem_cons_of_mem _ hc'))
      (castStraight hstep_eq p5) (by rw [compiledEpr_castStraight]; exact hp5_epr)
      (yBlindOneChunkBaseOut ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length s base)
      suff' hsuff'
    rw [← straight_append_assoc pref ((p1.append p2).append p3) p4,
        ← straight_append_assoc pref (p1.append p2) p3,
        ← straight_append_assoc pref p1 p2,
        T.batchedEpr_append_of_startsStrong topo _ p4 hp4b.1,
        T.batchedEpr_append_of_endsStrong topo _ p3 (endsStrongBarrier_append _ _ hp2b.2.1 hp2b.2.2),
        T.batchedEpr_append_of_startsStrong topo _ p2 hp2b.1]
    obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n₁) ybCl0 ybCl1 ybCl0_ne_ybCl1
      (2 ^ (rest.length + 1)) s base).exists_eval
    have hp1_epr : compiledEpr topo p1 = 0 :=
      compiledEpr_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl_qpu _ hsd1.wires
    have hpref1 : batchedEpr topo (T.apply (pref.append p1)) = 0 :=
      Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans
        (by rw [compiledEpr_append, hpref, hp1_epr]))
    have hp2_b : batchedEpr topo (T.apply p2) ≤ 1200 :=
      batchedEpr_clQromLoad_le topo q0 h hdata T a rest hca.2.1 hca.2.2.1 hca.2.2.2.1
        (fun hm => hca.2.2.2.2 (List.mem_of_mem_take hm)) _
    have hp3_b : batchedEpr topo (T.apply p3) ≤ 7100 :=
      (T.batchedEpr_le_compiledEpr topo p3).trans (compiledEpr_winAddProg_le topo q0 h)
    have hp4_b : batchedEpr topo (T.apply p4) ≤ 744 :=
      (T.batchedEpr_le_compiledEpr topo p4).trans (compiledEpr_clQromClear_le topo q0 h a rest hca.2.1 _)
    simp only [List.length_cons]
    omega

private theorem batchedEpr_yBlindDivPre_le {n₁ n₂ s : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (T : StraightTransform n₁ n₂) (kVec k0Vec : ClVec 256 s) :
    batchedEpr topo (T.apply (yBlindDivPre (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec)) ≤ 420000 := by
  unfold yBlindDivPre
  rw [T.apply_castStraight, batchedEpr_castStraight]
  let s1 := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s2 := s1 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have hb1 := yBlindExactRSub_barriers (n := n₁) k0Vec
  have hb4 := yBlindAddConst_barriers (n := n₁) (vec256ToTmp ybTmp_len (clNegModPOut s2))
  rw [T.batchedEpr_append_of_startsStrong topo _ _ hb4.1,
      straight_append_assoc,
      T.batchedEpr_append_of_endsStrong topo _ _ hb1.2.1]
  have h1 : batchedEpr topo (T.apply (yBlindExactRSub (n := n₁) qWire yWire ybTmp pointY ybCarry
      ybCout ybCin ybZpad ybTmp_len k0Vec)) ≤ 12900 :=
    (T.batchedEpr_le_compiledEpr topo _).trans (compiledEpr_yBlindExactRSub_le topo q0 h k0Vec)
  have h4 : batchedEpr topo (T.apply (yBlindAddConst (n := n₁) qWire yWire ybFK ybFW ybTmp pointY
      ybCarry ybCout ybCin ybZpad (vec256ToTmp ybTmp_len (clNegModPOut s2)))) ≤ 7100 :=
    (T.batchedEpr_le_compiledEpr topo _).trans (compiledEpr_yBlindAddConst_le topo q0 h _)
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n₁) ybCl0 ybCl1 ybCl0_ne_ybCl1 s2
    (castVec (show s ≤ s2 by omega) k0Vec)).exists_eval
  have h3 : compiledEpr topo (clNegModP (n := n₁) ybCl0 ybCl1 s2 (castVec (show s ≤ s2 by omega) k0Vec)) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact h.ybCl0
        · exact h.ybCl1)
      _ hsd3.wires
  have h23 := batchedEpr_yBlindChunksLoop_wrap_le topo q0 h hdata T (split6_4 pointX) split6_4_pointX_props
    (.done : Straight n₁ s1 s1) rfl (castVec (show s ≤ s1 by omega) kVec)
    (clNegModP (n := n₁) ybCl0 ybCl1 s2 (castVec (show s ≤ s2 by omega) k0Vec)) h3
  have hlen : (split6_4 pointX).length ≤ 43 := split6_4_length_le pointX
  have h23' : batchedEpr topo (T.apply ((yBlindChunksLoop (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW
      ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX) s1 (castVec (show s ≤ s1 by omega) kVec)).append
      (clNegModP (n := n₁) ybCl0 ybCl1 s2 (castVec (show s ≤ s2 by omega) k0Vec)))) ≤ 9100 * 43 :=
    h23.trans (Nat.mul_le_mul_left 9100 hlen)
  dsimp only [s1, s2] at h23' h4 ⊢
  omega

private theorem yBlindDivPre_endsStrongBarrier {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    EndsStrongBarrier (yBlindDivPre (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) := by
  unfold yBlindDivPre
  let s1 := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s2 := s1 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have hb4 := yBlindAddConst_barriers (n := n) (vec256ToTmp ybTmp_len (clNegModPOut s2))
  exact endsStrongBarrier_castStraight _ _ (endsStrongBarrier_append _ _ hb4.2.1 hb4.2.2)

private theorem batchedEpr_yBlindMulPost_le {n₁ n₂ s : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (T : StraightTransform n₁ n₂) (kVec k0Vec : ClVec 256 s) :
    batchedEpr topo (T.apply (yBlindMulPost (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec)) ≤ 420000 := by
  unfold yBlindMulPost
  rw [T.apply_castStraight, batchedEpr_castStraight]
  let s1 := s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s2 := s1 + 3330
  let s3 := s2 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have hb1 := yBlindAddConst_barriers (n := n₁) (vec256ToTmp ybTmp_len k0Vec)
  have hb4 := yBlindExactRSub_barriers (n := n₁) (castVec (show s ≤ s3 by omega) k0Vec)
  rw [T.batchedEpr_append_of_startsStrong topo _ _ hb4.1,
      straight_append_assoc,
      T.batchedEpr_append_of_endsStrong topo _ _ hb1.2.1]
  have h1 : batchedEpr topo (T.apply (yBlindAddConst (n := n₁) qWire yWire ybFK ybFW ybTmp pointY
      ybCarry ybCout ybCin ybZpad (vec256ToTmp ybTmp_len k0Vec))) ≤ 7100 :=
    (T.batchedEpr_le_compiledEpr topo _).trans (compiledEpr_yBlindAddConst_le topo q0 h _)
  have h4 : batchedEpr topo (T.apply (yBlindExactRSub (n := n₁) qWire yWire ybTmp pointY ybCarry
      ybCout ybCin ybZpad ybTmp_len (castVec (show s ≤ s3 by omega) k0Vec))) ≤ 12900 :=
    (T.batchedEpr_le_compiledEpr topo _).trans (compiledEpr_yBlindExactRSub_le topo q0 h _)
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n₁) ybCl0 ybCl1 ybCl0_ne_ybCl1 s1
    (castVec (show s ≤ s1 by omega) kVec)).exists_eval
  have h2 : compiledEpr topo (clNegModP (n := n₁) ybCl0 ybCl1 s1 (castVec (show s ≤ s1 by omega) kVec)) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact h.ybCl0
        · exact h.ybCl1)
      _ hsd2.wires
  have h23 := batchedEpr_yBlindChunksLoop_wrap_le topo q0 h hdata T (split6_4 pointX) split6_4_pointX_props
    (clNegModP (n := n₁) ybCl0 ybCl1 s1 (castVec (show s ≤ s1 by omega) kVec)) h2
    (clNegModPOut s1) (.done : Straight n₁ s3 s3) rfl
  rw [straight_append_done] at h23
  have hlen : (split6_4 pointX).length ≤ 43 := split6_4_length_le pointX
  have h23' : batchedEpr topo (T.apply ((clNegModP (n := n₁) ybCl0 ybCl1 s1 (castVec (show s ≤ s1 by omega) kVec)).append
      (yBlindChunksLoop (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
        (split6_4 pointX) s2 (clNegModPOut s1)))) ≤ 9100 * 43 :=
    h23.trans (Nat.mul_le_mul_left 9100 hlen)
  dsimp only [s1, s2, s3] at h23' h4 ⊢
  omega

private theorem yBlindMulPost_startsStrongBarrier {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    StartsStrongBarrier (yBlindMulPost (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) := by
  unfold yBlindMulPost
  have hb1 := yBlindAddConst_barriers (n := n) (vec256ToTmp ybTmp_len k0Vec)
  exact startsStrongBarrier_castStraight _ _
    (startsStrongBarrier_append _ _
      (startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ hb1.1 hb1.2.2)
        (isNonEmpty_append_left _ _ hb1.2.2))
      (isNonEmpty_append_left _ _ (isNonEmpty_append_left _ _ hb1.2.2)))

/-! ## Section 4. Batched `compiledFixup16` & `compiledFixup17` (`≤ 25,000` EPR) -/

private theorem batchedEpr_fixupCore_le {n₁ n₂ cur : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (T : StraightTransform n₁ n₂)
    (prep : Circuit) (hot0 : Wire) (hotBank : List Wire) (hhb_ne : hotBank ≠ [])
    (ports : List (MeasuredClear.RecordPort n₁ cur))
    (tree : UnaryActionTree) (paths : List Wire)
    (hl : tree.Layout rootWire paths)
    (hpaths_lt : ∀ w ∈ paths, w < topo.dataLimit) (hpaths : ∀ w ∈ paths, topo.owner w = q0)
    (hpaths_scr : ∀ w ∈ paths, w ≠ fixScratch_1355)
    (hidx : ∀ w ∈ tree.indexWires, topo.owner w = q0)
    (hports_lt : ∀ p ∈ ports, p.target < topo.dataLimit)
    (hdisj : ∀ p ∈ ports, p.target ≠ rootWire ∧ p.target ≠ fixScratch_1355 ∧ p.target ∉ paths)
    {eFin eFin2 : Nat} (hfin_eq : eFin = eFin2)
    (eraseProg : Straight n₁ (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree rootWire paths)) eFin)
    (hprep_res : AndGadget.residue (literalProgram (n := n₁) (s := cur) prep) = 0)
    (herase_res : AndGadget.residue eraseProg = 0)
    (hprep_len : prep.length ≤ 2000) (hprep_add : AndGadget.added (literalProgram (n := n₁) (s := cur) prep) ≤ 550)
    (herase_sl : eraseProg.gateSlots ≤ 6000) (herase_add : AndGadget.added eraseProg ≤ 550) :
    batchedEpr topo (T.apply (compileLower qWire yWire
      ((literalProgram (n := n₁) (s := cur) prep).append
        ((literalProgram (hotBank.map Gate.H)).append
          ((MeasuredClear.recordLookupProgram ports fixScratch_1355
              (MeasuredClear.recordUnaryOps tree rootWire paths) cur le_rfl).append
            ((literalProgram (Circuit.adjoint (hotBank.map Gate.H))).append
              (castFinish hfin_eq (eraseProg.append (literalProgram [.X hot0])))))))
      cur id).program) ≤ 21000 + 7 * tree.leaves := by
  have hMapH : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      let r := compileLower (n := n₁) qWire yWire (literalProgram (hotBank.map Gate.H)) st' rc'
      StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧ IsNonEmpty r.program ∧ compiledEpr topo r.program = 0 :=
    fun rc' => compileLower_mapH_props (n := n₁) topo qWire yWire hotBank hhb_ne _ rc'
  have hAdj : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      let r := compileLower (n := n₁) qWire yWire (literalProgram (Circuit.adjoint (hotBank.map Gate.H))) st' rc'
      StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧ IsNonEmpty r.program ∧ compiledEpr topo r.program = 0 :=
    fun rc' => compileLower_adjMapH_props (n := n₁) topo qWire yWire hotBank hhb_ne _ rc'
  obtain ⟨hf1, hp1⟩ := compileLower_append qWire yWire (literalProgram (n := n₁) (s := cur) prep) _ cur id
  rw [hp1, T.apply_castFinish, batchedEpr_castFinish]
  obtain ⟨hf2, hp2⟩ := compileLower_append qWire yWire (literalProgram (hotBank.map Gate.H)) _ _ _
  rw [hp2,
      T.batchedEpr_append_of_startsStrong topo _ _
        (startsStrongBarrier_castFinish _ _ (startsStrongBarrier_append _ _ (hMapH _).1 (hMapH _).2.2.1)),
      T.apply_castFinish, batchedEpr_castFinish,
      T.batchedEpr_append_of_endsStrong topo _ _ (hMapH _).2.1]
  obtain ⟨hf3, hp3⟩ := compileLower_append qWire yWire
    (MeasuredClear.recordLookupProgram ports fixScratch_1355
      (MeasuredClear.recordUnaryOps tree rootWire paths) cur le_rfl) _ _ _
  rw [hp3, T.apply_castFinish, batchedEpr_castFinish]
  obtain ⟨hf4, hp4⟩ := compileLower_append qWire yWire (literalProgram (Circuit.adjoint (hotBank.map Gate.H))) _ _ _
  rw [hp4,
      T.batchedEpr_append_of_startsStrong topo _ _
        (startsStrongBarrier_castFinish _ _ (startsStrongBarrier_append _ _ (hAdj _).1 (hAdj _).2.2.1)),
      T.apply_castFinish, batchedEpr_castFinish,
      T.batchedEpr_append_of_endsStrong topo _ _ (hAdj _).2.1]
  have hMapH0 : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      batchedEpr topo (T.apply (compileLower (n := n₁) qWire yWire
        (literalProgram (hotBank.map Gate.H)) st' rc').program) = 0 := fun rc' =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (hMapH rc').2.2.2.le)
  have hAdj0 : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      batchedEpr topo (T.apply (compileLower (n := n₁) qWire yWire
        (literalProgram (Circuit.adjoint (hotBank.map Gate.H))) st' rc').program) = 0 := fun rc' =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (hAdj rc').2.2.2.le)
  rw [hMapH0, hAdj0, Nat.zero_add, Nat.zero_add]
  have hPrep : batchedEpr topo (T.apply (compileLower qWire yWire
      (literalProgram (n := n₁) (s := cur) prep) cur id).program) ≤ 9500 := by
    refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    have h1 := compiledEpr_compileLower_same_qy_le topo qWire yWire (hub_owner_qy h) _ hprep_res cur id
    have hno : compiledEprNoCCX topo (literalProgram (n := n₁) (s := cur) prep) ≤ 2 * prep.length := by
      have hgen : ∀ (c : Circuit), compiledEprNoCCX topo (literalProgram (n := n₁) (s := cur) c) ≤ 2 * c.length := by
        intro c; induction c with
        | nil => simp [literalProgram, gateProgram, compiledEprNoCCX]
        | cons g gs ih =>
          have hg : gateEprNoCCX topo g ≤ 1 := by
            cases g with
            | CX a b => exact gateEprCost_cx_le topo a b
            | _ => simp [gateEprNoCCX, gateEprCost]
          simp only [literalProgram, gateProgram, List.map, compiledEprNoCCX, List.length_cons] at ih ⊢; omega
      exact hgen prep
    omega
  have hLook : ∀ st' rc', batchedEpr topo (T.apply (compileLower qWire yWire
      (MeasuredClear.recordLookupProgram ports fixScratch_1355
        (MeasuredClear.recordUnaryOps tree rootWire paths) cur le_rfl) st' rc').program) ≤ 7 * tree.leaves :=
    fun st' rc' =>
      (batchedEpr_compileLower_recordLookup_le topo q0 qWire yWire h.qWire_owner h.yWire_owner
        T ports fixScratch_1355 tree rootWire paths hl
        (by dsimp only [fixScratch_1355, spare1, Wire]; omega)
        (by dsimp only [fixScratch_1355, spare1]; exact h.ctrl 854 (by decide) (by decide))
        (by dsimp only [rootWire, Wire]; omega)
        (by dsimp only [rootWire]; exact h.ctrl 836 (by decide) (by decide))
        (by decide)
        hpaths_lt hpaths hpaths_scr hidx hports_lt hdisj cur le_rfl st' rc').trans
        (Nat.mul_le_mul_right tree.leaves h.numQpus_sub_one_le)
  have hErase : ∀ st' rc', batchedEpr topo (T.apply (compileLower qWire yWire
      (castFinish hfin_eq (eraseProg.append (literalProgram [.X hot0]))) st' rc').program) ≤ 11500 := by
    intro st' rc'
    refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    obtain ⟨hfc, hpc⟩ := compileLower_castFinish qWire yWire hfin_eq _ st' rc'
    rw [hpc, compiledEpr_castFinish]
    obtain ⟨hfa, hpa⟩ := compileLower_append qWire yWire eraseProg (literalProgram [.X hot0]) st' rc'
    rw [hpa, compiledEpr_castFinish, compiledEpr_append]
    have hX0 : ∀ {s' st''} (rc'' : Fin s' → Fin st''),
        compiledEpr topo (compileLower (n := n₁) qWire yWire (literalProgram [.X hot0]) st'' rc'').program = 0 :=
      fun rc'' => compiledEpr_compileLower_litX topo qWire yWire hot0 _ rc''
    rw [hX0, Nat.add_zero]
    have h1 := compiledEpr_compileLower_same_qy_le topo qWire yWire (hub_owner_qy h) eraseProg herase_res st' rc'
    have hno : compiledEprNoCCX topo eraseProg ≤ eraseProg.gateSlots := by
      have hgen : ∀ {s' e' : Nat} (p : Straight n₁ s' e'), AndGadget.residue p = 0 →
          compiledEprNoCCX topo p ≤ p.gateSlots := by
        intro s' e' p
        induction p with
        | done => intro _; exact le_rfl
        | gate tg next ih =>
          intro hr
          cases tg with
          | literal g =>
            simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hr
            have hg : gateEprNoCCX topo g ≤ 1 := by
              cases g with
              | CX a b => exact gateEprCost_cx_le topo a b
              | _ => simp [gateEprNoCCX, gateEprCost]
            have hrec := ih hr.2
            simp only [compiledEprNoCCX, Straight.gateSlots]; omega
          | whenBit r v g =>
            simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hr
            have hg : gateEprCost topo g ≤ 1 := by
              cases g with
              | CCX _ _ _ => simp [tCost] at hr
              | CX a b => exact gateEprCost_cx_le topo a b
              | _ => simp [gateEprCost]
            have hrec := ih hr.2
            simp only [compiledEprNoCCX, Straight.gateSlots]; omega
        | recordGate i v g next ih =>
          intro hr
          simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hr
          have hg : gateEprCost topo g ≤ 1 := by
            cases g with
            | CCX _ _ _ => simp [tCost] at hr
            | CX a b => exact gateEprCost_cx_le topo a b
            | _ => simp [gateEprCost]
          have hrec := ih hr.2
          simp only [compiledEprNoCCX, Straight.gateSlots]; omega
        | measure _ next ih =>
          intro hr
          simp only [AndGadget.residue] at hr
          exact ih hr
      exact hgen eraseProg herase_res
    omega
  exact (Nat.add_le_add hPrep (Nat.add_le_add (hLook _ _) (hErase _ _))).trans (by omega)

private theorem compiledFixup16_barriers (data : List (MeasuredClear.ClearPort (2 ^ 16)))
    (cur : Nat) (rs : List (Fin cur)) :
    StartsStrongBarrier (compiledFixup16 data cur rs).prog ∧
    EndsStrongBarrier (compiledFixup16 data cur rs).prog := by
  unfold compiledFixup16
  dsimp only [CatProg.append, CatProg.lit, literalProgram]
  refine ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ trivial trivial)
            (isNonEmpty_append_left _ _ trivial),
          endsStrongBarrier_append _ _ trivial trivial⟩

private theorem compiledFixup17_barriers (data : List (MeasuredClear.ClearPort (2 ^ 17)))
    (cur : Nat) (rs : List (Fin cur)) :
    StartsStrongBarrier (compiledFixup17 data cur rs).prog ∧
    EndsStrongBarrier (compiledFixup17 data cur rs).prog := by
  unfold compiledFixup17
  dsimp only [CatProg.append, CatProg.lit, literalProgram]
  refine ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ trivial trivial)
            (isNonEmpty_append_left _ _ trivial),
          endsStrongBarrier_append _ _ trivial trivial⟩

private theorem batchedEpr_compiledFixup16_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (T : StraightTransform (2 ^ 16) n₂)
    (data : List (MeasuredClear.ClearPort (2 ^ 16))) (cur : Nat) (rs : List (Fin cur)) :
    batchedEpr topo (T.apply (compiledFixup16 data cur rs).prog) ≤ 25000 := by
  unfold compiledFixup16
  dsimp only [CatProg.append, CatProg.lit, literalProgram, gateProgram, List.map]
  rw [T.batchedEpr_append_of_startsStrong topo _ (.gate (.literal (.X rootWire)) .done) (by trivial),
      T.batchedEpr_append_of_endsStrong topo (.gate (.literal (.X rootWire)) .done) _ (by trivial)]
  have hx0 : ∀ s', batchedEpr topo (T.apply (Straight.gate (n := 2 ^ 16) (start := s')
      (.literal (.X rootWire)) .done)) = 0 := fun _ =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (by rfl))
  rw [hx0, hx0, Nat.zero_add, Nat.add_zero]
  unfold rawFixup16 MeasuredClear.fixupProgram8
  have hlay : tree8_16.Layout rootWire fixPaths8_1355 := by
    unfold tree8_16; exact tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
  have hlv : tree8_16.leaves = 256 := by
    unfold tree8_16; simpa [high8_16] using MeasuredClear.addressTree_leaves high8_16 0 1
  refine (batchedEpr_fixupCore_le topo q0 h hdata T
    (MeasuredClear.hotPrepare8 low8_1355 hot8_1355) (hot8_1355 0) (MeasuredClear.hotBank8 hot8_1355)
    (by intro h'; have := congrArg List.length h'; rw [MeasuredClear.hotBank8, List.length_ofFn] at this; exact absurd this (by decide))
    (MeasuredClear.phasePorts8 hot8_1355 (data.zip rs)) tree8_16 fixPaths8_1355 hlay
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths8_1355, List.mem_range'_1] at hw; omega)
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths8_1355, List.mem_range'_1] at hw; exact h.ctrl w (by omega) (by omega))
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths8_1355, List.mem_range'_1] at hw; dsimp only [fixScratch_1355, spare1]; omega)
    (fun w hw => by
      unfold tree8_16 at hw
      have h1 := (tableAddressTree_mem_index high8_16 0 1 w).mp hw
      dsimp only [Wire] at *
      simp only [high8_16, List.mem_range'_1] at h1
      exact h.ctrl w (by omega) (by omega))
    (fun p hp => by
      simp only [MeasuredClear.phasePorts8, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨_, _, i, rfl⟩ := hp; have := i.isLt; dsimp only [hot8_1355, Wire]; omega)
    (fun p hp => by
      simp only [MeasuredClear.phasePorts8, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨_, _, i, rfl⟩ := hp; have := i.isLt
      refine ⟨by dsimp only [hot8_1355, rootWire, Wire]; omega,
              by dsimp only [hot8_1355, fixScratch_1355, spare1, Wire]; omega,
              fun hm => by simp only [fixPaths8_1355, List.mem_range'_1, hot8_1355] at hm; omega⟩)
    _
    (MeasuredClear.eraseNetwork (2 ^ 16) (MeasuredClear.hotNetwork8 low8_1355 hot8_1355) _)
    (AndGadget.residue_literal_HPFree _ (MeasuredClear.hotPrepare_hp8 low8_1355 hot8_1355))
    (MeasuredClear.eraseNetwork_residue _ _ _)
    (by have := MeasuredClear.hotPrepare_length8 low8_1355 hot8_1355; omega)
    (by
      have hres := AndGadget.residue_literal_HPFree (n := 2 ^ 16) (s := cur) _ (MeasuredClear.hotPrepare_hp8 low8_1355 hot8_1355)
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := MeasuredClear.hotPrepare_tCount8 low8_1355 hot8_1355
      simp only [ChallengeMigration.literalProgram_tCount] at he
      omega)
    (by
      rw [MeasuredClear.eraseNetwork_slots, MeasuredClear.hotNetwork_length8]; omega)
    (by
      have hres := MeasuredClear.eraseNetwork_residue (2 ^ 16) (MeasuredClear.hotNetwork8 low8_1355 hot8_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := MeasuredClear.eraseNetwork_tCount (2 ^ 16) (MeasuredClear.hotNetwork8 low8_1355 hot8_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))
        (fun _ => false) (fun _ => false)
      omega)).trans (by rw [hlv]; omega)

private theorem batchedEpr_compiledFixup17_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (T : StraightTransform (2 ^ 17) n₂)
    (data : List (MeasuredClear.ClearPort (2 ^ 17))) (cur : Nat) (rs : List (Fin cur)) :
    batchedEpr topo (T.apply (compiledFixup17 data cur rs).prog) ≤ 25000 := by
  unfold compiledFixup17
  dsimp only [CatProg.append, CatProg.lit, literalProgram, gateProgram, List.map]
  rw [T.batchedEpr_append_of_startsStrong topo _ (.gate (.literal (.X rootWire)) .done) (by trivial),
      T.batchedEpr_append_of_endsStrong topo (.gate (.literal (.X rootWire)) .done) _ (by trivial)]
  have hx0 : ∀ s', batchedEpr topo (T.apply (Straight.gate (n := 2 ^ 17) (start := s')
      (.literal (.X rootWire)) .done)) = 0 := fun _ =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (by rfl))
  rw [hx0, hx0, Nat.zero_add, Nat.add_zero]
  unfold rawFixup17 MeasuredClear.fixupProgram9
  have hlay : tree9_17.Layout rootWire fixPaths9_1355 := by
    unfold tree9_17; exact tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
  have hlv : tree9_17.leaves = 256 := by
    unfold tree9_17; simpa [high9_17] using MeasuredClear.addressTree_leaves high9_17 0 1
  refine (batchedEpr_fixupCore_le topo q0 h hdata T
    (MeasuredClear.hotPrepare9 low9_1355 hot9_1355) (hot9_1355 0) (MeasuredClear.hotBank9 hot9_1355)
    (by intro h'; have := congrArg List.length h'; rw [MeasuredClear.hotBank9, List.length_ofFn] at this; exact absurd this (by decide))
    (MeasuredClear.phasePorts9 hot9_1355 (data.zip rs)) tree9_17 fixPaths9_1355 hlay
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths9_1355, List.mem_range'_1] at hw; omega)
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths9_1355, List.mem_range'_1] at hw; exact h.ctrl w (by omega) (by omega))
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths9_1355, List.mem_range'_1] at hw; dsimp only [fixScratch_1355, spare1]; omega)
    (fun w hw => by
      unfold tree9_17 at hw
      have h1 := (tableAddressTree_mem_index high9_17 0 1 w).mp hw
      dsimp only [Wire] at *
      simp only [high9_17, List.mem_range'_1] at h1
      exact h.ctrl w (by omega) (by omega))
    (fun p hp => by
      simp only [MeasuredClear.phasePorts9, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨_, _, i, rfl⟩ := hp; have := i.isLt; dsimp only [hot9_1355, Wire]; split_ifs <;> omega)
    (fun p hp => by
      simp only [MeasuredClear.phasePorts9, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨_, _, i, rfl⟩ := hp; have := i.isLt
      refine ⟨by dsimp only [hot9_1355, rootWire, Wire]; split_ifs <;> omega,
              by dsimp only [hot9_1355, fixScratch_1355, spare1, Wire]; split_ifs <;> omega,
              fun hm => by simp only [fixPaths9_1355, List.mem_range'_1, hot9_1355] at hm; split_ifs at hm <;> omega⟩)
    _
    (MeasuredClear.eraseNetwork (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355) _)
    (AndGadget.residue_literal_HPFree _ (MeasuredClear.hotPrepare_hp9 low9_1355 hot9_1355))
    (MeasuredClear.eraseNetwork_residue _ _ _)
    (by have := MeasuredClear.hotPrepare_length9 low9_1355 hot9_1355; omega)
    (by
      have hres := AndGadget.residue_literal_HPFree (n := 2 ^ 17) (s := cur) _ (MeasuredClear.hotPrepare_hp9 low9_1355 hot9_1355)
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := MeasuredClear.hotPrepare_tCount9 low9_1355 hot9_1355
      simp only [ChallengeMigration.literalProgram_tCount] at he
      omega)
    (by
      rw [MeasuredClear.eraseNetwork_slots, MeasuredClear.hotNetwork_length9]; omega)
    (by
      have hres := MeasuredClear.eraseNetwork_residue (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := MeasuredClear.eraseNetwork_tCount (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))
        (fun _ => false) (fun _ => false)
      omega)).trans (by rw [hlv]; omega)

private theorem batchedEpr_fixupBackend_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (k : Nat) (hk : k = 16 ∨ k = 17) (T : StraightTransform (2 ^ k) n₂)
    (cur : Nat) (rs : List (Fin cur)) :
    batchedEpr topo (T.apply ((fixupBackend k hk).prog cur rs).prog) ≤ 25000 := by
  unfold fixupBackend
  rcases hk with rfl | rfl
  · simp only [↓reduceDIte]; exact batchedEpr_compiledFixup16_le topo q0 h hdata T _ cur rs
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceDIte]; exact batchedEpr_compiledFixup17_le topo q0 h hdata T _ cur rs

private theorem fixupBackend_barriers (k : Nat) (hk : k = 16 ∨ k = 17)
    (cur : Nat) (rs : List (Fin cur)) :
    StartsStrongBarrier ((fixupBackend k hk).prog cur rs).prog ∧
    EndsStrongBarrier ((fixupBackend k hk).prog cur rs).prog := by
  unfold fixupBackend
  rcases hk with rfl | rfl
  · simp only [↓reduceDIte]; exact compiledFixup16_barriers _ cur rs
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceDIte]; exact compiledFixup17_barriers _ cur rs

/-! ## Section 5. Full Window & 27-Window Batched Entanglement Bounds -/

/-- Per-window batched EPR bound parameterized by the Plus-Minus replay fixed-tick EPR bound `R`:
    - `k = 16`: `≤ 13,531,600 + 906 * R`
    - `k = 17`: `≤ 14,396,600 + 906 * R`. -/
private theorem batchedEpr_signedBodyCore1355_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (k : Nat) (hk : k = 16 ∨ k = 17) (T : StraightTransform (2 ^ k) n₂) (start : Nat) :
    batchedEpr topo (T.apply (signedBodyCore1355 k hk start)) ≤
      (if k = 16 then 13531600 else 14396600) + 906 * R := by
  unfold signedBodyCore1355 signedBodyDet1355
  rw [T.apply_castFinish, batchedEpr_castFinish]
  have hsb_eb := (endsStrongBarrier_sampleUniformBits (n := 2 ^ k) ybCl0 1024 (by decide) start).1
  rw [T.batchedEpr_append_of_endsStrong topo _ _ hsb_eb]
  have hsamp0 : batchedEpr topo (T.apply (sampleUniformBits (n := 2 ^ k) ybCl0 1024 start)) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans
      (compiledEpr_sampleUniformBits topo ybCl0 1024 start).le)
  rw [hsamp0, Nat.zero_add]
  unfold bodyDet1355
  dsimp only
  have hcs_app_r : ∀ {a b c d : Nat} (h' : c = d) (u : Straight (2 ^ k) a b) (v : Straight (2 ^ k) b c),
      u.append (castStraight h' v) = castStraight h' (u.append v) := by rintro _ _ _ _ rfl _ _; rfl
  have hp15_eb : ∀ s', EndsStrongBarrier
      (((Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).append
        (compileProgFixed (lowQCondNegY (signW k)) s')).append (.gate (.literal (.X (signW k))) .done)) := fun _ =>
    endsStrongBarrier_append _ (.gate (.literal (.X (signW k))) .done) trivial trivial
  have hp15_ne_all : ∀ s', IsNonEmpty
      (((Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).append
        (compileProgFixed (lowQCondNegY (signW k)) s')).append (.gate (.literal (.X (signW k))) .done)) := fun _ =>
    isNonEmpty_append_right _ (.gate (.literal (.X (signW k))) .done) trivial
  rw [T.batchedEpr_append_of_endsStrong topo _ _
        (endsStrongBarrier_append _ _
          (endsStrongBarrier_castStraight _ _ (endsStrongBarrier_append _ _ (hp15_eb _) (hp15_ne_all _)))
          (isNonEmpty_castStraight _ _ (isNonEmpty_append_right _ _ (hp15_ne_all _)))),
      hcs_app_r, T.apply_castStraight, batchedEpr_castStraight]
  set p1 := compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) (start + 1024)
  set p2 := loadRSubClear256 hk .x lowQXRSub (start + 1024 + compileProgLen (lowQCondNegY (signW k)))
  set p3 := loadRSubClear256 hk .y lowQYRSub _
  set p4 := yBlindDivPre (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len _ _
  set p5 := compileProgFixed (n := 2 ^ k) pmDivPhys _
  set p6 := yBlindExactRSub (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len _
  set p7 := compileProgFixed (n := 2 ^ k) lowQSquare _
  set p8 := loadRSubClear256 hk .tripleX lowQXRSub _
  set p9 := yBlindExactRSub (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len _
  set p10 := compileProgFixed (n := 2 ^ k) pmMulPhys _
  set p11 := yBlindMulPost (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len _ _
  set p12 := loadRSubClear256 hk .x lowQXRSub _
  set p13 := loadRSubClear256 hk .y lowQYRSub _
  set p14 := castStraight ((fixupBackend k hk).finish_eq _ _) ((fixupBackend k hk).prog _ _).prog
  set p15 := ((Straight.gate (n := 2 ^ k) (.literal (.X (signW k))) .done).append
      (compileProgFixed (lowQCondNegY (signW k)) _)).append (.gate (.literal (.X (signW k))) .done)
  set pEnc := literalProgram (n := 2 ^ k) (s := start + 1024) (signEncode k)
  repeat rw [← straight_append_assoc pEnc]
  have hp2b : StartsStrongBarrier p2 ∧ EndsStrongBarrier p2 ∧ IsNonEmpty p2 :=
    loadRSubClear256_barriers hk .x lowQXRSub _
  have hp3b : StartsStrongBarrier p3 ∧ EndsStrongBarrier p3 ∧ IsNonEmpty p3 :=
    loadRSubClear256_barriers hk .y lowQYRSub _
  have hp8b : StartsStrongBarrier p8 ∧ EndsStrongBarrier p8 ∧ IsNonEmpty p8 :=
    loadRSubClear256_barriers hk .tripleX lowQXRSub _
  have hp12b : StartsStrongBarrier p12 ∧ EndsStrongBarrier p12 ∧ IsNonEmpty p12 :=
    loadRSubClear256_barriers hk .x lowQXRSub _
  have hp13b : StartsStrongBarrier p13 ∧ EndsStrongBarrier p13 ∧ IsNonEmpty p13 :=
    loadRSubClear256_barriers hk .y lowQYRSub _
  have hp14b : StartsStrongBarrier p14 ∧ EndsStrongBarrier p14 :=
    ⟨startsStrongBarrier_castStraight _ _ (fixupBackend_barriers k hk _ _).1,
     endsStrongBarrier_castStraight _ _ (fixupBackend_barriers k hk _ _).2⟩
  have hp15_sb : StartsStrongBarrier p15 :=
    startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ trivial trivial)
      (isNonEmpty_append_left _ _ trivial)
  rw [T.batchedEpr_append_of_startsStrong topo _ p15 hp15_sb,
      T.batchedEpr_append_of_startsStrong topo _ p14 hp14b.1,
      T.batchedEpr_append_of_startsStrong topo _ p13 hp13b.1,
      T.batchedEpr_append_of_startsStrong topo _ p12 hp12b.1]
  rw [straight_append_assoc _ p9 p10, straight_append_assoc _ (p9.append p10) p11,
      T.batchedEpr_append_of_endsStrong topo _ _ (endsStrongBarrier_append _ p8 hp8b.2.1 hp8b.2.2)]
  rw [T.batchedEpr_append_of_startsStrong topo _ p8 hp8b.1]
  rw [straight_append_assoc _ p4 p5, straight_append_assoc _ (p4.append p5) p6,
      straight_append_assoc _ ((p4.append p5).append p6) p7,
      T.batchedEpr_append_of_endsStrong topo _ _ (endsStrongBarrier_append _ p3 hp3b.2.1 hp3b.2.2)]
  rw [T.batchedEpr_append_of_startsStrong topo _ p3 hp3b.1,
      T.batchedEpr_append_of_startsStrong topo (pEnc.append p1) p2 hp2b.1]
  have hbank : ∀ w ∈ bankW k, topo.owner w = q0 := fun w hw => by
    rw [bankW, List.mem_range'_1] at hw
    rcases hk with rfl | rfl <;> exact h.ctrl w (by omega) (by omega)
  have hEnc0 : compiledEpr topo pEnc = 0 := by
    rw [compiledEpr_literalProgram]
    exact circuitEpr_eq_zero_of_wires_qpu topo q0 (bankW k) hbank (signEncode k) (signEncode_wires k)
  have hDec0 : batchedEpr topo (T.apply (literalProgram (n := 2 ^ k)
      (s := start + 1024 + bodyDetLen k hk) (signDecode k))) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans
      (by rw [compiledEpr_literalProgram]; exact (circuitEpr_eq_zero_of_wires_qpu topo q0 (bankW k) hbank (signDecode k) (signDecode_wires k)).le))
  have hNeg_le : ∀ s', compiledEpr topo (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s') ≤ 5400 :=
    fun s' => compiledEpr_lowQCondNegY_le topo q0 h (signW k) s'
  have hp1_b : batchedEpr topo (T.apply (pEnc.append p1)) ≤ 5400 := by
    refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    rw [compiledEpr_append, hEnc0, Nat.zero_add]; exact hNeg_le _
  have hp15_b : batchedEpr topo (T.apply p15) ≤ 5400 := by
    refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    dsimp only [p15]
    rw [compiledEpr_append, compiledEpr_append]
    have hx0 : ∀ s', compiledEpr topo (Straight.gate (n := 2 ^ k) (start := s')
        (.literal (.X (signW k))) .done) = 0 := fun _ => rfl
    rw [hx0, hx0, Nat.zero_add, Nat.add_zero]; exact hNeg_le _
  have hp2_b : batchedEpr topo (T.apply p2) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le topo q0 h hdata hk T .x lowQXRSub (.inl rfl) _
  have hp3_b : batchedEpr topo (T.apply p3) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le topo q0 h hdata hk T .y lowQYRSub (.inr rfl) _
  have hp8_b : batchedEpr topo (T.apply p8) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le topo q0 h hdata hk T .tripleX lowQXRSub (.inl rfl) _
  have hp12_b : batchedEpr topo (T.apply p12) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le topo q0 h hdata hk T .x lowQXRSub (.inl rfl) _
  have hp13_b : batchedEpr topo (T.apply p13) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le topo q0 h hdata hk T .y lowQYRSub (.inr rfl) _
  have hp14_b : batchedEpr topo (T.apply p14) ≤ 25000 := by
    dsimp only [p14]; rw [T.apply_castStraight, batchedEpr_castStraight]
    exact batchedEpr_fixupBackend_le topo q0 h hdata k hk T _ _
  have hp4567_b : batchedEpr topo (T.apply (((p4.append p5).append p6).append p7)) ≤ 7222900 + 453 * R := by
    have hp4_eb : EndsStrongBarrier p4 := yBlindDivPre_endsStrongBarrier _ _
    have hp6_b : StartsStrongBarrier p6 ∧ EndsStrongBarrier p6 ∧ IsNonEmpty p6 :=
      yBlindExactRSub_barriers _
    rw [T.batchedEpr_append_of_endsStrong topo _ p7 (endsStrongBarrier_append _ p6 hp6_b.2.1 hp6_b.2.2),
        T.batchedEpr_append_of_startsStrong topo _ p6 hp6_b.1,
        T.batchedEpr_append_of_endsStrong topo p4 p5 hp4_eb]
    have h4 : batchedEpr topo (T.apply p4) ≤ 420000 := batchedEpr_yBlindDivPre_le topo q0 h hdata T _ _
    have h5 : batchedEpr topo (T.apply p5) ≤ 4840000 + 453 * R :=
      (T.batchedEpr_le_compiledEpr topo p5).trans (compiledEpr_pmDivPhys_le topo q0 h R hR _)
    have h6 : batchedEpr topo (T.apply p6) ≤ 12900 :=
      (T.batchedEpr_le_compiledEpr topo p6).trans (compiledEpr_yBlindExactRSub_le topo q0 h _)
    have h7 : batchedEpr topo (T.apply p7) ≤ 1950000 :=
      (T.batchedEpr_le_compiledEpr topo p7).trans (compiledEpr_lowQSquare_le topo q0 h _)
    omega
  have hp91011_b : batchedEpr topo (T.apply ((p9.append p10).append p11)) ≤ 5272900 + 453 * R := by
    have hp9_b : StartsStrongBarrier p9 ∧ EndsStrongBarrier p9 ∧ IsNonEmpty p9 :=
      yBlindExactRSub_barriers _
    have hp11_sb : StartsStrongBarrier p11 := yBlindMulPost_startsStrongBarrier _ _
    rw [T.batchedEpr_append_of_startsStrong topo _ p11 hp11_sb,
        T.batchedEpr_append_of_endsStrong topo p9 p10 hp9_b.2.1]
    have h9 : batchedEpr topo (T.apply p9) ≤ 12900 :=
      (T.batchedEpr_le_compiledEpr topo p9).trans (compiledEpr_yBlindExactRSub_le topo q0 h _)
    have h10 : batchedEpr topo (T.apply p10) ≤ 4840000 + 453 * R :=
      (T.batchedEpr_le_compiledEpr topo p10).trans (compiledEpr_pmMulPhys_le topo q0 h R hR _)
    have h11 : batchedEpr topo (T.apply p11) ≤ 420000 := batchedEpr_yBlindMulPost_le topo q0 h hdata T _ _
    omega
  rcases hk with rfl | rfl
  · simp only [↓reduceIte] at hp2_b hp3_b hp8_b hp12_b hp13_b ⊢; omega
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceIte] at hp2_b hp3_b hp8_b hp12_b hp13_b ⊢; omega

private theorem batchedEpr_bodyCatWin27_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (T : StraightTransform 1966080 n₂) (d : Digit27) (start : Nat) :
    batchedEpr topo (T.apply ((bodyCatWin27 d).program start)) ≤
      (if d.k = 16 then 13531600 else 14396600) + 906 * R := by
  unfold bodyCatWin27
  dsimp only
  rw [T.apply_castFinish, batchedEpr_castFinish]
  exact batchedEpr_signedBodyCore1355_le topo q0 h hdata R hR d.k d.hk
    (T.comp (StraightTransform.reindex _)) start

private theorem batchedEpr_leftHeadCatWin27_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (T : StraightTransform 1966080 n₂) (s : Nat) :
    batchedEpr topo (T.apply (leftHeadCatWin27.program s)) ≤ 13532100 + 906 * R := by
  unfold leftHeadCatWin27 bodyCatWin27; dsimp only
  have hst : StartsStrongBarrier (signedBodyCore1355 leftHeadDigit27.k leftHeadDigit27.hk s) := by
    unfold signedBodyCore1355
    apply startsStrongBarrier_castFinish
    exact startsStrongBarrier_append _ _ (startsStrongBarrier_sampleUniformBits ybCl0 1024 s)
      (endsStrongBarrier_sampleUniformBits ybCl0 1024 (by decide) s).2
  rw [T.batchedEpr_append_of_startsStrong topo _ _
        (startsStrongBarrier_castFinish _ _ (startsStrongBarrier_reindex _ _ hst)),
      T.apply_castFinish, batchedEpr_castFinish]
  have hsine : batchedEpr topo (T.apply (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)))) ≤ 500 := by
    refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    have h1 := compiledEpr_conditionalCatalyst_le topo 1
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h2 := compiledEpr_le_two_mul_gateSlots topo
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h3 := ConditionalCatalyst.phaseTwos_le_slots
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h4 : (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)).gateSlots = 100 := by
      rw [ChallengeMigration.literalProgram_slots, SineCircuit.sineFromPlus_length top10Bank top10Bank_length]
    omega
  have hb := batchedEpr_signedBodyCore1355_le topo q0 h hdata R hR leftHeadDigit27.k leftHeadDigit27.hk
    (T.comp (StraightTransform.reindex (row27 leftHeadDigit27))) s
  have hdk : leftHeadDigit27.k = 16 := rfl
  rw [if_pos hdk] at hb
  exact (Nat.add_le_add hsine hb).trans (by omega)

private theorem batchedEpr_rightHeadCatWin27_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (T : StraightTransform 1966080 n₂) (s : Nat) :
    batchedEpr topo (T.apply (rightHeadCatWin27.program s)) ≤ 13532100 + 906 * R := by
  unfold rightHeadCatWin27 bodyCatWin27; dsimp only
  have hst : StartsStrongBarrier (signedBodyCore1355 rightHeadDigit27.k rightHeadDigit27.hk s) := by
    unfold signedBodyCore1355
    apply startsStrongBarrier_castFinish
    exact startsStrongBarrier_append _ _ (startsStrongBarrier_sampleUniformBits ybCl0 1024 s)
      (endsStrongBarrier_sampleUniformBits ybCl0 1024 (by decide) s).2
  rw [T.batchedEpr_append_of_startsStrong topo _ _
        (startsStrongBarrier_castFinish _ _ (startsStrongBarrier_reindex _ _ hst)),
      T.apply_castFinish, batchedEpr_castFinish]
  have hsine : batchedEpr topo (T.apply (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)))) ≤ 500 := by
    refine (T.batchedEpr_le_compiledEpr topo _).trans ?_
    have h1 := compiledEpr_conditionalCatalyst_le topo 1
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h2 := compiledEpr_le_two_mul_gateSlots topo
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h3 := ConditionalCatalyst.phaseTwos_le_slots
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h4 : (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)).gateSlots = 100 := by
      rw [ChallengeMigration.literalProgram_slots, SineCircuit.sineFromPlus_length top10Bank top10Bank_length]
    omega
  have hb := batchedEpr_signedBodyCore1355_le topo q0 h hdata R hR rightHeadDigit27.k rightHeadDigit27.hk
    (T.comp (StraightTransform.reindex (row27 rightHeadDigit27))) s
  have hdk : rightHeadDigit27.k = 16 := rfl
  rw [if_pos hdk] at hb
  exact (Nat.add_le_add hsine hb).trans (by omega)

private def leftBounds27 (R : Nat) : List Nat :=
  (13532100 + 906 * R) :: (List.replicate 13 (13531600 + 906 * R) ++ [14396600 + 906 * R])

private def rightBounds27 (R : Nat) : List Nat :=
  (13532100 + 906 * R) :: (List.replicate 9 (13531600 + 906 * R) ++ List.replicate 2 (14396600 + 906 * R))

private theorem leftWins27Cat_epr_rel {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (T : StraightTransform 1966080 n₂) :
    List.Forall₂ (fun w b => ∀ s, batchedEpr topo (T.apply (w.program s)) ≤ b)
      leftWins27Cat (leftBounds27 R) := by
  refine .cons (batchedEpr_leftHeadCatWin27_le topo q0 h hdata R hR T) ?_
  have hmap : List.replicate 13 (13531600 + 906 * R) ++ [14396600 + 906 * R] =
      leftTailDigits27.map (fun d => (if d.k = 16 then 13531600 else 14396600) + 906 * R) := by
    simp [leftTailDigits27, List.ofFn_succ, List.replicate, Digit27.k]
  change List.Forall₂ _ (leftTailDigits27.map bodyCatWin27)
    (List.replicate 13 (13531600 + 906 * R) ++ [14396600 + 906 * R])
  rw [hmap]
  induction leftTailDigits27 with
  | nil => exact .nil
  | cons d ds ih => exact .cons (batchedEpr_bodyCatWin27_le topo q0 h hdata R hR T d) ih

private theorem rightWins27Cat_epr_rel {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (T : StraightTransform 1966080 n₂) :
    List.Forall₂ (fun w b => ∀ s, batchedEpr topo (T.apply (w.program s)) ≤ b)
      rightWins27Cat (rightBounds27 R) := by
  refine .cons (batchedEpr_rightHeadCatWin27_le topo q0 h hdata R hR T) ?_
  have hmap : List.replicate 9 (13531600 + 906 * R) ++ List.replicate 2 (14396600 + 906 * R) =
      rightTailDigits27.map (fun d => (if d.k = 16 then 13531600 else 14396600) + 906 * R) := by
    simp [rightTailDigits27, List.ofFn_succ, List.replicate, Digit27.k]
  change List.Forall₂ _ (rightTailDigits27.map bodyCatWin27)
    (List.replicate 9 (13531600 + 906 * R) ++ List.replicate 2 (14396600 + 906 * R))
  rw [hmap]
  induction rightTailDigits27 with
  | nil => exact .nil
  | cons d ds ih => exact .cons (batchedEpr_bodyCatWin27_le topo q0 h hdata R hR T d) ih

private theorem leftWins27Cat_wires_ne : ∀ w ∈ leftWins27Cat, w.wires ≠ [] := by
  intro w hw
  have hmeta := leftWins27Cat_meta
  have hmem : (w.count, w.wires.length) ∈ leftMeta27Cat := by
    rw [← hmeta]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  intro he
  rw [he, List.length_nil] at hmem
  simp [leftMeta27Cat, List.mem_append, List.mem_replicate] at hmem

private theorem rightWins27Cat_wires_ne : ∀ w ∈ rightWins27Cat, w.wires ≠ [] := by
  intro w hw
  have hmeta := rightWins27Cat_meta
  have hmem : (w.count, w.wires.length) ∈ rightMeta27Cat := by
    rw [← hmeta]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  intro he
  rw [he, List.length_nil] at hmem
  simp [rightMeta27Cat, List.mem_append, List.mem_replicate] at hmem

private theorem batchedEpr_leftWins27Cat_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (T : StraightTransform 1966080 n₂)
    (start : Nat) (prior : List (Fin start)) :
    batchedEpr topo (T.apply (CatAxis.axisCat 1 leftWins27Cat start prior)) ≤
      203840012 + 13590 * R := by
  have h1 := batchedEpr_axisCat_le topo T 1 leftWins27Cat (leftBounds27 R)
    (leftWins27Cat_epr_rel topo q0 h hdata R hR T) leftWins27Cat_wires_ne start prior
  have hsum : (leftBounds27 R).sum = 203839500 + 13590 * R := by
    simp only [leftBounds27, List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_nil]
    omega
  have hw : (leftWins27Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h' := congrArg (fun l => (l.map Prod.snd).sum) leftWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h'
    rw [h', leftMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
    omega
  rw [hsum, hw] at h1
  omega

private theorem batchedEpr_rightWins27Cat_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (T : StraightTransform 1966080 n₂)
    (start : Nat) (prior : List (Fin start)) :
    batchedEpr topo (T.apply (CatAxis.axisCat 1 rightWins27Cat start prior)) ≤
      164110112 + 10872 * R := by
  have h1 := batchedEpr_axisCat_le topo T 1 rightWins27Cat (rightBounds27 R)
    (rightWins27Cat_epr_rel topo q0 h hdata R hR T) rightWins27Cat_wires_ne start prior
  have hsum : (rightBounds27 R).sum = 164109700 + 10872 * R := by
    simp only [rightBounds27, List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  have hw : (rightWins27Cat.map (fun w => w.wires.length)).sum = 206 := by
    have h' := congrArg (fun l => (l.map Prod.snd).sum) rightWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h'
    rw [h', rightMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  rw [hsum, hw] at h1
  omega

private theorem startsStrongBarrier_axisCat {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (hne : ∀ w ∈ ws, w.wires ≠ []) (start : Nat) (prior : List (Fin start)) :
    StartsStrongBarrier (CatAxis.axisCat y ws start prior) := by
  cases ws with
  | nil => unfold CatAxis.axisCat; trivial
  | cons w ws =>
    unfold CatAxis.axisCat
    apply startsStrongBarrier_castFinish
    have hw_ne : w.wires.reverse ≠ [] := by simp [hne w List.mem_cons_self]
    cases h : w.wires.reverse with
    | nil => exact absurd h hw_ne
    | cons u us =>
      simp only [prepareOuterBank, List.foldr_cons, Straight.append]
      trivial

private theorem batchedEpr_fullProgram27Cat_le {n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (T : StraightTransform 1966080 n₂) :
    batchedEpr topo (T.apply fullProgram27Cat) ≤ 369000000 + 24462 * R := by
  unfold fullProgram27Cat program27Cat
  have hprep_eq : ∀ {s e : Nat} (p : Straight 1966080 s e),
      AndGadget.literals (Catalyst.prepare 1) p = (literalProgram (Catalyst.prepare 1)).append p := by
    intro s e p
    have h' : ∀ (gs : Circuit), AndGadget.literals gs p = (literalProgram gs).append p := by
      intro gs; induction gs with
      | nil => rfl
      | cons g gs ih =>
        simp only [AndGadget.literals, literalProgram, gateProgram, List.map, List.foldr, Straight.append]
        exact congrArg (Straight.gate _) ih
    exact h' _
  have hres_eb : ∀ (s : Nat), EndsStrongBarrier (resetProgram 1966080 s resetWires1355) ∧
      IsNonEmpty (resetProgram 1966080 s resetWires1355) := by
    intro s
    have hne_rw : resetWires1355 ≠ [] := by decide
    have hgen : ∀ (ws : List Wire), ws ≠ [] → ∀ s',
        EndsStrongBarrier (resetProgram 1966080 s' ws) ∧ IsNonEmpty (resetProgram 1966080 s' ws) := by
      intro ws
      induction ws with
      | nil => intro h'; exact absurd rfl h'
      | cons w ws ih =>
        intro _ s'
        unfold resetProgram
        cases ws with
        | nil =>
          refine ⟨endsStrongBarrier_castFinish _ _ ?_, isNonEmpty_castFinish _ _ trivial⟩
          simp [resetProgram, EndsStrongBarrier]
        | cons w' ws' =>
          have hrec := ih (by simp) (s' + 1)
          exact ⟨endsStrongBarrier_castFinish _ _ (endsStrongBarrier_measure_of w _ hrec.1 hrec.2),
            isNonEmpty_castFinish _ _ trivial⟩
    exact hgen resetWires1355 hne_rw s
  have hr0_res := startsStrongBarrier_r0Prepare (n := 1966080) 0
  rw [T.batchedEpr_append_of_endsStrong topo _ _ (by
        rw [hprep_eq]
        exact endsStrongBarrier_append _ _
          (endsStrongBarrier_castFinish _ _ (endsStrongBarrier_append _ _ (hres_eb _).1 (hres_eb _).2))
          (isNonEmpty_castFinish _ _ (isNonEmpty_append_right _ _ (hres_eb _).2))),
      hprep_eq,
      T.batchedEpr_append_of_startsStrong topo _ _ (startsStrongBarrier_castFinish _ _
        (startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _
          hr0_res.1 hr0_res.2)
          (isNonEmpty_append_left _ _ hr0_res.2))
          (isNonEmpty_append_left _ _ (isNonEmpty_append_left _ _ hr0_res.2)))),
      T.apply_castFinish, batchedEpr_castFinish,
      T.batchedEpr_append_of_startsStrong topo _ _ (startsStrongBarrier_resetProgram _ _ _),
      T.batchedEpr_append_of_startsStrong topo _ _ (startsStrongBarrier_axisCat 1 rightWins27Cat rightWins27Cat_wires_ne _ List.nil),
      T.batchedEpr_append_of_startsStrong topo _ _ (startsStrongBarrier_axisCat 1 leftWins27Cat leftWins27Cat_wires_ne _ List.nil)]
  have hprep0 : batchedEpr topo (T.apply (literalProgram (n := 1966080) (s := 0) (Catalyst.prepare 1))) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans
      (by rw [compiledEpr_literalProgram]; rfl))
  have hr0 : batchedEpr topo (T.apply (r0Prepare (n := 1966080) 2 3 pointX pointY pointX_len pointY_len 0)) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (compiledEpr_r0Prepare topo q0 h 0).le)
  have hres0 : batchedEpr topo (T.apply (resetProgram 1966080
      (0 + r0TotalLen + Single.axisCount leftWins27Cat + Single.axisCount rightWins27Cat) resetWires1355)) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (compiledEpr_resetProgram _ _ topo _).le)
  have hread0 : batchedEpr topo (T.apply readout27Cat) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans
      (compiledEpr_readout27Cat topo q0 (h.lo 0 (by decide)) (h.lo 1 (by decide))).le)
  have hL := batchedEpr_leftWins27Cat_le topo q0 h hdata R hR T (0 + r0TotalLen) List.nil
  have hR' := batchedEpr_rightWins27Cat_le topo q0 h hdata R hR T
    (0 + r0TotalLen + Single.axisCount leftWins27Cat) List.nil
  omega

/-! ## Section 6. Exported Master Theorems (`batchedEpr_entry27_of_hub` & `schedule27_certificate_of_hub`) -/

/-- Master partition-generic batched entanglement bound for `Schedule27Actual.entry.program`:
    for any `≤ 8`-QPU topology `topo` with `topo.dataLimit = 1355`, hub QPU `q0` satisfying
    `HubQpuAssumptions topo q0`, and fixed-tick Plus-Minus replay EPR bound `R`, the shared-control
    cat-state batched compiler uses at most `369,000,000 + 24,462 * R` inter-QPU EPR pairs. -/
theorem batchedEpr_entry27_of_hub (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (R : Nat) (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R) :
    batchedEpr topo Schedule27Actual.entry.program ≤ 369000000 + 24462 * R := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  exact batchedEpr_fullProgram27Cat_le topo q0 h hdata R hR
    ((StraightTransform.reindex _).comp
      ((StraightTransform.specializeT _ _).comp
        ((StraightTransform.reindex _).comp
          ((StraightTransform.trimT _ 21).comp
            (StraightTransform.reindex _)))))

/-- One-call generic distributed certificate constructor for ANY hub-QPU partition `topo` of
    `Schedule27` (`dataLimit = 1355`, `≤ 8` QPUs, `2` communication ports/QPU). -/
theorem schedule27_certificate_of_hub (topo : DistTopology) (q0 : Fin topo.numQpus)
    (limits : DistributedLimits)
    (h : HubQpuAssumptions topo q0) (hdata : topo.dataLimit = 1355)
    (maxQpuBound R entBound allGatesBound measBound cbitBound : Nat)
    (hpeak : peakQubits topo.layout ≤ maxQpuBound)
    (hR : pmReplayFixedTickEpr (topo.owner ∘ pmToPhys) q0 ≤ R)
    (hent : 369000000 + 24462 * R ≤ entBound)
    (hall : 1000000000000 + 6 * entBound ≤ allGatesBound)
    (hmeas : 7900000000 + 2 * entBound ≤ measBound)
    (hcbit : 2 * entBound + 300000000 ≤ cbitBound)
    (hgateLim : allGatesBound ≤ limits.gateSlots)
    (hmeasLim : measBound ≤ limits.measurements)
    (htabLim : officialLimits.coefficientRows ≤ limits.coefficientRows)
    (hcandLim : officialLimits.candidateChecks ≤ limits.candidateChecks)
    (hentLim : entBound ≤ limits.entanglement)
    (hqpuLim : topo.numQpus ≤ limits.maxQpus)
    (hmaxqLim : maxQpuBound ≤ limits.maxQubitsPerQpu)
    (hcommLim : 2 ≤ limits.maxCommQubitsPerQpu) :
    DistributedCertificate limits
      (remapBatchedLayout topo Schedule27Actual.entry Schedule27Actual.layout)
      (compileBatchedEntry topo Schedule27Actual.entry)
      ⟨159375397, 160000000, allGatesBound, entBound, cbitBound,
       topo.numQpus, 1355 + 2 * topo.numQpus, maxQpuBound, 2, measBound⟩ := by
  have hcert := compileBatchedEntry_certificate topo limits
    Schedule27Actual.entry Schedule27Actual.layout Schedule27Actual.bounds
    Schedule27Actual.certificate
    (hdata ▸ entry27_straightUnder)
    21 9800
    entry27_straightPhaseLe
    entry27_straightPhase4Slots_le
    maxQpuBound entBound allGatesBound measBound 160000000 cbitBound
    hpeak
    ((batchedEpr_entry27_of_hub topo q0 h hdata R hR).trans hent)
    (by have := entry27_gateSlots_le; omega)
    (by have := entry27_finalCursor_le; omega)
    (by decide)
    (by have := straightCrossCbits_entry27_le topo q0 h; omega)
    hgateLim hmeasLim htabLim hcandLim hentLim hqpuLim hmaxqLim hcommLim
  rwa [hdata] at hcert

end
end ShorECDLP.Entrant.Schedule27BatchedEpr
