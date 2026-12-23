import ShorECDLP.Submission.Entrant.Schedule27
import ShorECDLP.Submission.Entrant.DistributedCompiler

/-!
# Topology-Independent Wire, Resource, and Phase-Synthesis Bounds for `Schedule27`

Standalone, topology-independent properties of the Yukon #1 secp256k1 ShorECDLP submission
(`Schedule27Actual.entry`), extracted so any distributed topology or compiler can consume them
without depending on a specific partition, batched compiler, or entanglement proof:

- `straightUnder_of_within` & `within_specialize`: generic wire-bound helpers for `Straight`
- `entry27_straightUnder`: all active/template/measurement wires lie in `0..1354`
- `entry27_gateSlots_le`: total gate slots `≤ 1,000,000,000,000`
- `entry27_finalCursor_le`: total classical measurement cursor `≤ 7,900,000,000`
- `entry27_straightPhaseLe`: every phase gate `P d k t` has `k ≤ 21` (`StraightPhaseLe 21`)
- `entry27_straightPhase4Slots_le`: at most `9,800` non-Clifford/non-T (`k ≥ 4`) phase slots
  (`StraightPhase4Slots ≤ 9,800`)
-/

namespace ShorECDLP.Entrant.PhaseSynthesis

open Quantum Challenge Distributed Secp256k1
open DistributedCompiler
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
  ss2Lo ss3Hi xMeasureReg cWord
  SS2R.swapNet SS3R.swapNet SS2R.selPorts SS3R.selPorts Bridge.translate WEX.literalT
  MeasuredClear.hotPrepare8 MeasuredClear.hotPrepare9
  MeasuredClear.eraseNetwork signEncode signDecode
  rawFixup16 compiledFixup16 rawFixup17 compiledFixup17 tree8_16 tree9_17 fixupBackend
  yBlindDivPre yBlindMulPost yBlindOneChunk yBlindChunksLoop yBlindExactRSub yBlindAddConst
  exactRSubMeas exactRSubProg winAddMeas chunkStepLen chunksTotalLen yBlindDivPreLen yBlindMulPostLen split6_4
  clQromLoad clQromClear winAddProg clChunkTableP clMul2PowModP clNegModP clDotTableP
  pmDivPhys pmMulPhys lowQSquare lowQXRSub lowQYRSub lowQCondNegY
  exactRSub windowedModAdd
  rawEntry27Cat fullProgram27Cat program27Cat readout27Cat entryTrim18 specializeEntry27
  leftHeadCatWin27 rightHeadCatWin27 bodyCatWin27
  Schedule27Actual.entry Schedule27Actual.layout

/-! ## Section 1. Wire-Range & Structural Resource Bounds for `Schedule27` -/

theorem straightUnder_of_within {limit n s e : Nat} {p : Straight n s e}
    (h : Within (List.range limit) p) : StraightUnder limit p := by
  induction p with
  | done => unfold StraightUnder; trivial
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [StraightUnder, templateSlotGate]
      exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
    | whenBit r v g =>
      simp only [StraightUnder, templateSlotGate]
      exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
  | recordGate i v g next ih =>
    simp only [StraightUnder]
    exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
  | measure w next ih =>
    simp only [StraightUnder]
    exact ⟨List.mem_range.mp h.1, ih h.2⟩

theorem within_specialize {n m s e : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (ws : List Wire) (p : Straight n s e) (h : Within ws p) :
    Within ws (specialize classify zero p) := by
  induction p with
  | done => simp [specialize, Within]
  | gate tg next ih =>
    cases tg with
    | literal g => exact ⟨h.1, ih h.2⟩
    | whenBit r v g =>
      simp only [specialize, specializeGate]
      cases classify r with
      | inl b =>
        by_cases hbv : b = v
        · simp only [hbv, ↓reduceIte, Within]; exact ⟨h.1, ih h.2⟩
        · simp only [hbv, ↓reduceIte, Within]; exact ⟨h.1, ih h.2⟩
      | inr r' => exact ⟨h.1, ih h.2⟩
  | recordGate i v g next ih => exact ⟨h.1, ih h.2⟩
  | measure w next ih => exact ⟨h.1, ih h.2⟩

theorem entry27_straightUnder :
    StraightUnder 1355 Schedule27Actual.entry.program := by
  apply straightUnder_of_within
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram
  dsimp only
  apply Width16Actual.within_reindex
  apply within_specialize
  apply Width16Actual.within_reindex
  unfold entryTrim18
  dsimp only
  exact Trim18.trim18_within rawEntry27Cat.program (List.range 1355) source27Cat_within

theorem entry27_gateSlots_le :
    Schedule27Actual.entry.program.gateSlots ≤ 1000000000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram
  dsimp only
  rw [reindexStraight_gateSlots, specialize_slots, reindexStraight_gateSlots]
  unfold entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  refine (Trim18.trim18_slots _).trans ?_
  rw [reindexStraight_gateSlots]
  exact full27Cat_slots

theorem entry27_finalCursor_le :
    Schedule27Actual.entry.finalCursor ≤ 7900000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry entryTrim18
  dsimp only
  exact source27Cat_cursor_le

/-! ## Section 2. Realistic Phase-Synthesis Bounds (`StraightPhaseLe 21` & `StraightPhase4Slots ≤ 9,800`) -/

private theorem straightPhaseLe_trim {n s e : Nat} (K : Nat) (p : Straight n s e) :
    StraightPhaseLe K (trim K p) := by
  induction p with
  | done => trivial
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [trim]
      split_ifs with h
      · exact ih
      · refine ⟨fun d k t hg => ?_, ih⟩
        subst hg; simp [largePhase] at h; omega
    | whenBit r v g =>
      simp only [trim]
      split_ifs with h
      · exact ih
      · refine ⟨fun d k t hg => ?_, ih⟩
        subst hg; simp [largePhase] at h; omega
  | recordGate i v g next ih =>
    simp only [trim]
    split_ifs with h
    · exact ih
    · refine ⟨fun d k t hg => ?_, ih⟩
      subst hg; simp [largePhase] at h; omega
  | measure w next ih => exact ih

private theorem straightPhaseLe_reindex {K n m s e : Nat} (f : Fin n → Fin m)
    (p : Straight n s e) (h : StraightPhaseLe K p) :
    StraightPhaseLe K (reindexStraight f p) := by
  induction p with
  | done => trivial
  | gate tg next ih =>
    have hslot : templateSlotGate (reindexGate f tg) = templateSlotGate tg := by cases tg <;> rfl
    exact ⟨fun d k t hg => h.1 d k t (hslot ▸ hg), ih h.2⟩
  | recordGate _ _ _ next ih => exact ⟨h.1, ih h.2⟩
  | measure _ next ih => exact ih h

private theorem straightPhaseLe_specialize {K n m s e : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) (h : StraightPhaseLe K p) :
    StraightPhaseLe K (specialize classify zero p) := by
  induction p with
  | done => trivial
  | gate tg next ih =>
    have hslot : templateSlotGate (specializeGate classify zero tg) = templateSlotGate tg := by
      cases tg with
      | literal _ => rfl
      | whenBit r v g =>
        simp only [specializeGate]
        cases classify r with
        | inl b => by_cases hbv : b = v <;> simp [hbv, templateSlotGate]
        | inr _ => rfl
    exact ⟨fun d k t hg => h.1 d k t (hslot ▸ hg), ih h.2⟩
  | recordGate _ _ _ next ih => exact ⟨h.1, ih h.2⟩
  | measure _ next ih => exact ih h

theorem entry27_straightPhaseLe :
    StraightPhaseLe 21 Schedule27Actual.entry.program := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  exact straightPhaseLe_reindex _ _
    (straightPhaseLe_specialize _ _ _
      (straightPhaseLe_reindex _ _
        (straightPhaseLe_trim 21 _)))

private theorem straightPhase4Slots_eq_removed3 {n s e : Nat} (p : Straight n s e) :
    StraightPhase4Slots p = removed 3 p := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [StraightPhase4Slots, templateSlotGate, removed, ih]
      cases g with
      | P d k t => simp only [largePhase]; by_cases h : 4 ≤ k <;> simp [h, show (3 < k) ↔ (4 ≤ k) by omega]
      | _ => rfl
    | whenBit r v g =>
      simp only [StraightPhase4Slots, templateSlotGate, removed, ih]
      cases g with
      | P d k t => simp only [largePhase]; by_cases h : 4 ≤ k <;> simp [h, show (3 < k) ↔ (4 ≤ k) by omega]
      | _ => rfl
  | recordGate i v g next ih =>
    simp only [StraightPhase4Slots, removed, ih]
    cases g with
    | P d k t => simp only [largePhase]; by_cases h : 4 ≤ k <;> simp [h, show (3 < k) ↔ (4 ≤ k) by omega]
    | _ => rfl
  | measure w next ih => exact ih

private theorem removed_castStraight {n s e₁ e₂ : Nat} (c : Nat) (h : e₁ = e₂)
    (p : Straight n s e₁) : removed c (castStraight h p) = removed c p := by
  subst h; rfl

private theorem removed_reindex {n m s e : Nat} (c : Nat) (f : Fin n → Fin m)
    (p : Straight n s e) : removed c (reindexStraight f p) = removed c p := by
  induction p with
  | done => rfl
  | gate tg next ih => cases tg <;> simp [reindexStraight, reindexGate, removed, ih]
  | recordGate _ _ _ next ih => simp [reindexStraight, removed, ih]
  | measure _ next ih => exact ih

private theorem removed_specialize {n m s e : Nat} (c : Nat)
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) : removed c (specialize classify zero p) = removed c p := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g => simp [specialize, specializeGate, removed, ih]
    | whenBit r v g =>
      simp only [specialize, specializeGate]
      cases classify r with
      | inl b => by_cases hbv : b = v <;> simp [hbv, removed, ih]
      | inr r' => simp [removed, ih]
  | recordGate _ _ _ next ih => simp [specialize, removed, ih]
  | measure _ next ih => exact ih

private theorem removed_trim_le {n s e : Nat} (c cutoff : Nat) (p : Straight n s e) :
    removed c (trim cutoff p) ≤ removed c p := by
  induction p with
  | done => exact le_rfl
  | gate tg next ih =>
    cases tg with
    | literal g => simp only [trim]; split_ifs <;> simp [removed] <;> omega
    | whenBit r v g => simp only [trim]; split_ifs <;> simp [removed] <;> omega
  | recordGate i v g next ih =>
    simp only [trim]; split_ifs <;> simp [removed] <;> omega
  | measure _ next ih => exact ih

private theorem removed_le_gateSlots {n s e : Nat} (c : Nat) (p : Straight n s e) :
    removed c p ≤ p.gateSlots := by
  induction p with
  | done => exact le_rfl
  | gate tg next ih =>
    cases tg with
    | literal g => simp only [removed, Straight.gateSlots]; cases largePhase c g <;> simp <;> omega
    | whenBit r v g => simp only [removed, Straight.gateSlots]; cases largePhase c g <;> simp <;> omega
  | recordGate i v g next ih =>
    simp only [removed, Straight.gateSlots]; cases largePhase c g <;> simp <;> omega
  | measure _ next ih => exact ih

private theorem removed_zero_of_residue {n s e : Nat} (c : Nat) (p : Straight n s e)
    (hz : AndGadget.residue p = 0) : removed c p = 0 := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hz
      have hlp : largePhase c g = false := by cases g <;> simp [primitivePhaseCost, largePhase] at hz ⊢
      simp [removed, hlp, ih hz.2]
    | whenBit r v g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hz
      have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at hz ⊢
      simp [removed, hlp, ih hz.2]
  | recordGate i v g next ih =>
    simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hz
    have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at hz ⊢
    simp [removed, hlp, ih hz.2]
  | measure _ next ih =>
    simp only [AndGadget.residue] at hz
    exact ih hz

private theorem removed_zero_of_tCount_zero {n s e : Nat} (c : Nat) (p : Straight n s e)
    (ht : ∀ read h, (p.instantiate read h).tCount = 0) : removed c p = 0 := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      have h0 := ht (fun _ => false) (fun _ => false)
      simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
        ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.add_eq_zero_iff] at h0
      have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at h0 ⊢
      have hnext : ∀ read h, (next.instantiate read h).tCount = 0 := fun read h => by
        have h1 := ht read h
        simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
          Nat.add_eq_zero_iff] at h1
        exact h1.2
      simp [removed, hlp, ih hnext]
    | whenBit r v g =>
      have h0 := ht (fun _ => v) (fun _ => false)
      simp only [Straight.instantiate, TemplateGate.instantiate, ↓reduceIte, AdaptiveCircuit.tCount,
        ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.add_eq_zero_iff] at h0
      have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at h0 ⊢
      have hnext : ∀ read h, (next.instantiate read h).tCount = 0 := fun read h => by
        have h1 := ht read h
        simp only [Straight.instantiate, AdaptiveCircuit.tCount, Nat.add_eq_zero_iff] at h1
        exact h1.2
      simp [removed, hlp, ih hnext]
  | recordGate i v g next ih =>
    have h0 := ht (fun _ => false) (fun _ => v)
    simp only [Straight.instantiate, ↓reduceIte, AdaptiveCircuit.tCount,
      ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.add_eq_zero_iff] at h0
    have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at h0 ⊢
    have hnext : ∀ read h, (next.instantiate read h).tCount = 0 := fun read h => by
      have h1 := ht read h
      simp only [Straight.instantiate, AdaptiveCircuit.tCount, Nat.add_eq_zero_iff] at h1
      exact h1.2
    simp [removed, hlp, ih hnext]
  | measure w next ih =>
    apply ih
    intro read h'
    have hm := ht read (fun i => h' i.castSucc)
    simp only [Straight.instantiate, AdaptiveCircuit.tCount] at hm
    have h0 : (next.instantiate read (Fin.lastCases false (fun i => h' i.castSucc))).tCount = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.le_max_left _ _).trans hm.le)
    have h1 : (next.instantiate read (Fin.lastCases true (fun i => h' i.castSucc))).tCount = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.le_max_right _ _).trans hm.le)
    have heq : h' = Fin.lastCases (h' (Fin.last _)) (fun i => h' i.castSucc) := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i; simp
    rw [heq]
    cases h' (Fin.last _)
    · exact h0
    · exact h1

private theorem compileLower_removed3 {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (start : Nat) (recs : Fin s → Fin start) :
    removed 3 (compileLower q y p start recs).program = removed 3 p := by
  rw [compileLower, LocalFour.removed_compile 3 (by decide), LocalFour.removed_lower 3 (by decide)]

private theorem compileProg_removed3 {n s : Nat} (q y : Wire) (P : ECDSAAdd.Program) :
    removed 3 (CatProg.compileProg (n := n) (start := s) q y P).prog = 0 := by
  rw [CatProg.compileProg, compileLower_removed3]
  exact removed_zero_of_residue 3 _ (WEXCredit.literal_residue _ _)

private theorem compileProgFixed_removed3 {n : Nat} (P : ECDSAAdd.Program) (s : Nat) :
    removed 3 (compileProgFixed (n := n) P s) = 0 := by
  unfold compileProgFixed
  rw [removed_castStraight, compileProg_removed3]

private theorem ss2Compiled_removed3 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    removed 3 (ss2Compiled hk field s) = 0 := by
  unfold ss2Compiled
  rw [removed_castStraight, compileLower_removed3]
  exact removed_zero_of_residue 3 _ ((ss2Lo k field).loadProg_residue 0)

private theorem ss3Compiled_removed3 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    removed 3 (ss3Compiled hk field s) = 0 := by
  unfold ss3Compiled
  rw [removed_castStraight, compileLower_removed3]
  exact removed_zero_of_residue 3 _ ((ss3Hi k field).loadProg_residue 0)

private theorem loadRSubClear256_removed3 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (rsubProg : ECDSAAdd.Program) (s : Nat) :
    removed 3 (loadRSubClear256 hk field rsubProg s) = 0 := by
  unfold loadRSubClear256
  simp only [removed_castStraight, YBlindingQrom.straight_append_removed,
    ss2Compiled_removed3, ss3Compiled_removed3, YBlindingQrom.xMeasureReg_removed,
    compileProgFixed_removed3]
  rfl

private theorem yBlindExactRSub_removed3 {n s : Nat} (kVec : ClVec 256 s) :
    removed 3 (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) = 0 := by
  unfold yBlindExactRSub exactRSubProg
  simp only [YBlindingQrom.straight_append_removed, YBlindingQrom.clLoadWord_removed,
    removed_castStraight, compileProg_removed3]

private theorem yBlindAddConst_removed3 {n s : Nat} (v : ClVec ybTmp.length s) :
    removed 3 (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
      v) = 0 := by
  unfold yBlindAddConst winAddProg
  simp only [YBlindingQrom.straight_append_removed, YBlindingQrom.clLoadWord_removed,
    removed_castStraight, compileProg_removed3]

private theorem unaryIterSome_removed3 {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, removed 3 (leaf cur hle c idx) = 0) :
    ∀ (c : Wire) (addrs ancs : List Wire) (base s : Nat) (hle : s0 ≤ s),
      removed 3 (unaryIterSome q y leaf c addrs ancs base s hle) = 0 := by
  intro c addrs
  induction addrs generalizing c with
  | nil => intro _ _ _ _; rw [unaryIterSome, removed_castStraight]; exact hleaf _ _ _ _
  | cons a rest ih =>
    intro ancs base s hle
    cases ancs with
    | nil => exact YBlinding.sampleUniformBits_removed 3 c _ s
    | cons t ancs =>
      unfold unaryIterSome
      rw [removed_castStraight, YBlindingQrom.straight_append_removed,
        YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed]
      have h1 : removed 3 (.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)) = 0 := by
        simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add]
        unfold andFwd
        split_ifs
        · rfl
        · rw [removed_castStraight, compileProg_removed3]
      have h2 := ih t ancs base (s + 1) (by omega)
      have h3 : removed 3 (.gate (.literal (.X a)) (.gate (.literal (.CX c t))
          (unaryIterSome q y leaf t rest ancs (base + 2 ^ rest.length)
            (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)))) = 0 := by
        simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add]
        exact ih t ancs (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
      have h4 : removed 3 (andUncomp (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t) = 0 := by
        unfold andUncomp CatProg.noT
        rw [removed_castStraight]
        exact removed_zero_of_residue 3 _ (WEXCredit.literal_residue _ _)
      omega

private theorem unaryIterRoot_removed3 {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, removed 3 (leaf cur hle c idx) = 0)
    (a : Wire) (rest ancs : List Wire) (s : Nat) (hle : s0 ≤ s) :
    removed 3 (unaryIterRoot q y leaf a rest ancs s hle) = 0 := by
  unfold unaryIterRoot
  rw [removed_castStraight, YBlindingQrom.straight_append_removed]
  simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add]
  rw [unaryIterSome_removed3 q y leaf hleaf a rest ancs 0 s hle,
    unaryIterSome_removed3 q y leaf hleaf a rest ancs (2 ^ rest.length) _ (by omega)]

private theorem clQromLoad_removed3 {n s : Nat} (a : Wire) (rest ancs target : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec target.length s) :
    removed 3 (clQromLoad (n := n) qWire yWire a rest ancs target tbl) = 0 := by
  unfold clQromLoad
  exact unaryIterRoot_removed3 qWire yWire _ (fun _ _ _ _ => by
    split_ifs
    · exact YBlindingQrom.clCXWord_removed 3 _ _ _
    · rfl) _ _ _ _ _

private theorem clQromClear_removed3 {n s : Nat} (a : Wire) (rest ancs target : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec target.length s) :
    removed 3 (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest ancs target tbl) = 0 := by
  unfold clQromClear
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.xMeasureReg_removed]
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) (s + target.length)
    (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec target.length s 0 1 (s + target.length) (fun i => by omega))).exists_eval
  have hdot : removed 3 (clDotTableP (n := n) ybCl0 ybCl1 (2 ^ (rest.length + 1))
      (s + target.length) (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec target.length s 0 1 (s + target.length) (fun i => by omega))) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd.t0
  have hu := unaryIterRoot_removed3 (n := n) qWire yWire
    (fun cur hle ctrl idx =>
      if hidx : idx < 2 ^ (rest.length + 1) then
        clZGate (Fin.castLE hle (clDotTableSlot target.length (2 ^ (rest.length + 1))
          (s + target.length) idx hidx)) ctrl
      else .done)
    (fun _ _ _ _ => by dsimp only; split_ifs <;> rfl)
    a rest ancs (s + target.length + 2 ^ (rest.length + 1) * (2 * target.length + 1)) le_rfl
  omega

private theorem yBlindOneChunk_removed3 {n s : Nat} (a : Wire) (rest : List Wire)
    (base : ClVec 256 s) :
    removed 3 (yBlindOneChunk (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW a rest
      ybTmp pointY ybCarry ybCout ybCin ybZpad base) = 0 := by
  unfold yBlindOneChunk
  rw [removed_castStraight, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed]
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) s base).exists_eval
  have hp1 : removed 3 (clChunkTableP (n := n) ybCl0 ybCl1 (2 ^ (rest.length + 1)) s base) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd1.t0
  have hp2 := clQromLoad_removed3 (n := n) a rest (ybCarry.take rest.length) ybTmp
    (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)
  have hp3 : removed 3 (winAddProg (n := n)
      (s := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1))
      qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad) = 0 := by
    unfold winAddProg; rw [removed_castStraight, compileProg_removed3]
  let s3 := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1) +
    winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  have hp4 := clQromClear_removed3 (n := n) (s := s3) a rest (ybCarry.take rest.length) ybTmp
    (fun v hv => castVec (show s + 256 + 3589 * 2 ^ (rest.length + 1) ≤ s3 by omega)
      (fun i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))
  let s4 := s3 + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) + 4 * (2 ^ rest.length - 1)
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (rest.length + 1) s4 (castVec (show s ≤ s4 by omega) base)).exists_eval
  have hp5 : removed 3 (clMul2PowModP (n := n) ybCl0 ybCl1 (rest.length + 1) s4
      (castVec (show s ≤ s4 by omega) base)) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd5.t0
  dsimp only [s3, s4] at hp4 hp5 ⊢
  omega

private theorem yBlindChunksLoop_removed3 {n : Nat} (chunks : List (Wire × List Wire)) :
    ∀ (s : Nat) (base : ClVec 256 s),
      removed 3 (yBlindChunksLoop (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW
        ybTmp pointY ybCarry ybCout ybCin ybZpad chunks s base) = 0 := by
  induction chunks with
  | nil => intro _ _; simp [yBlindChunksLoop, removed_castStraight, removed]
  | cons ch cs ih =>
    intro s base
    rcases ch with ⟨a, rest⟩
    simp only [yBlindChunksLoop, removed_castStraight, YBlindingQrom.straight_append_removed]
    rw [yBlindOneChunk_removed3, ih]

private theorem yBlindDivPre_removed3 {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    removed 3 (yBlindDivPre (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) = 0 := by
  unfold yBlindDivPre
  rw [removed_castStraight, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    yBlindExactRSub_removed3, yBlindChunksLoop_removed3, yBlindAddConst_removed3]
  let s1 := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s2 := s1 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1 s2
    (castVec (by omega) k0Vec)).exists_eval
  have h3 : removed 3 (clNegModP (n := n) ybCl0 ybCl1 s2 (castVec (by omega) k0Vec)) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd3.t0
  dsimp only [s1, s2] at h3 ⊢
  omega

private theorem yBlindMulPost_removed3 {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    removed 3 (yBlindMulPost (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) = 0 := by
  unfold yBlindMulPost
  rw [removed_castStraight, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    yBlindAddConst_removed3, yBlindChunksLoop_removed3, yBlindExactRSub_removed3]
  let s1 := s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1 s1
    (castVec (by omega) kVec)).exists_eval
  have h2 : removed 3 (clNegModP (n := n) ybCl0 ybCl1 s1 (castVec (by omega) kVec)) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd2.t0
  dsimp only [s1] at h2 ⊢
  omega

private theorem fixupBackend_removed3 (k : Nat) (hk : k = 16 ∨ k = 17)
    (cur : Nat) (rs : List (Fin cur)) :
    removed 3 ((fixupBackend k hk).prog cur rs).prog = 0 := by
  rcases hk with rfl | rfl
  · unfold fixupBackend fixupSpec16 compiledFixup16 rawFixup16
    dsimp only [CatProg.append]
    rw [LocalFour.removed_append, LocalFour.removed_append,
      CatProg.lit_removed, CatProg.lit_removed]
    have hcl : removed 3 (compileLower qWire yWire
        (MeasuredClear.fixupProgram8 (allClearPorts 16) rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355)
        cur id).program = 0 :=
      (compileLower_removed3 _ _ _ _ _).trans
        (removed_zero_of_residue 3 _ (MeasuredClear.fixupProgram_residue8 _ _ _ _ _ _ _ _))
    dsimp only [CatProg.lit]
    rw [hcl]; simp [largePhase]
  · unfold fixupBackend fixupSpec17 compiledFixup17 rawFixup17
    dsimp only [CatProg.append]
    rw [LocalFour.removed_append, LocalFour.removed_append,
      CatProg.lit_removed, CatProg.lit_removed]
    have hcl : removed 3 (compileLower qWire yWire
        (MeasuredClear.fixupProgram9 (allClearPorts 17) rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355)
        cur id).program = 0 :=
      (compileLower_removed3 _ _ _ _ _).trans
        (removed_zero_of_residue 3 _ (MeasuredClear.fixupProgram_residue9 _ _ _ _ _ _ _ _))
    dsimp only [CatProg.lit]
    rw [hcl]; simp [largePhase]

private theorem signedBodyCore1355_removed3 (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    removed 3 (signedBodyCore1355 k hk start) = 0 := by
  unfold signedBodyCore1355 signedBodyDet1355 bodyDet1355
  rw [LocalFour.removed_castFinish, YBlindingQrom.straight_append_removed,
    YBlinding.sampleUniformBits_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed]
  have hE : removed 3 (literalProgram (n := 2 ^ k) (s := start + 1024) (signEncode k)) = 0 :=
    removed_zero_of_tCount_zero 3 _ (fun read h => by rw [ChallengeMigration.literalProgram_tCount, signEncode_tCount])
  have hD : removed 3 (literalProgram (n := 2 ^ k) (s := start + 1024 + bodyDetLen k hk) (signDecode k)) = 0 :=
    removed_zero_of_tCount_zero 3 _ (fun read h => by rw [ChallengeMigration.literalProgram_tCount, signDecode_tCount])
  rw [hE, hD, removed_castStraight]
  simp only [YBlindingQrom.straight_append_removed, removed_castStraight,
    compileProgFixed_removed3, loadRSubClear256_removed3, yBlindDivPre_removed3,
    yBlindExactRSub_removed3, yBlindMulPost_removed3, fixupBackend_removed3]
  rfl

private theorem removed3_trim21_feedbackProgram {n s e : Nat} (dir : PhaseDir) (w : Wire)
    (indices : List (Fin s)) (k : Nat) (next : Straight n s e) :
    removed 3 (trim 21 (feedbackProgram dir w indices k next)) ≤
      (22 - max k 4) + removed 3 (trim 21 next) := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram]
  | cons i is ih =>
    simp only [feedbackProgram, trim]
    have hrec := ih (k + 1)
    by_cases h21 : 21 < k
    · have hlp : largePhase 21 (.P dir k w) = true := by simp [largePhase, h21]
      rw [hlp]; simp only [↓reduceIte]; omega
    · have hlp : largePhase 21 (.P dir k w) = false := by simp [largePhase, h21]
      rw [hlp]; simp only [Bool.false_eq_true, ↓reduceIte, removed, largePhase]
      by_cases h4 : 3 < k
      · simp [h4]; omega
      · simp [h4]; omega

private theorem removed3_trim21_fourierProgram (n : Nat) (dir : PhaseDir)
    (ws : List Wire) (start : Nat) (prior : List (Fin start)) :
    removed 3 (trim 21 (fourierProgram n dir ws start prior)) ≤ 18 * ws.length := by
  induction ws generalizing start with
  | nil => simp [fourierProgram, trim, removed]
  | cons w ws ih =>
    simp only [fourierProgram, CatAxis.trim18_castFinish, LocalFour.removed_castFinish, List.length_cons]
    have h1 := removed3_trim21_feedbackProgram dir w prior 2
      (.measure w (fourierProgram n dir ws (start + 1) (Fin.last start :: prior.map Fin.castSucc)))
    have h2 := ih (start + 1) (Fin.last start :: prior.map Fin.castSucc)
    simp only [trim, removed] at h1
    omega

private theorem removed3_prepareOuterBank {n s e : Nat} (ws : List Wire) (p : Straight n s e) :
    removed 3 (prepareOuterBank ws p) = removed 3 p := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change removed 3 (.gate (.literal (.H w)) (prepareOuterBank ws p)) = removed 3 p
    simp [removed, largePhase, ih]

private theorem removed3_trim21_axisCat {n : Nat} (ws : List (Single.Window n))
    (B : Single.Window n → Nat)
    (hB : ∀ w ∈ ws, ∀ s, removed 3 (trim 21 (w.program s)) ≤ B w)
    (start : Nat) (prior : List (Fin start)) :
    removed 3 (trim 21 (CatAxis.axisCat 1 ws start prior)) ≤
      (ws.map B).sum + 18 * (ws.map (fun w => w.wires.length)).sum := by
  induction ws generalizing start with
  | nil => simp [CatAxis.axisCat, trim, removed]
  | cons w ws ih =>
    simp only [CatAxis.axisCat, CatAxis.trim18_castFinish, LocalFour.removed_castFinish,
      CatAxis.trim18_append, LocalFour.removed_append, CatAxis.trim18_prepareOuterBank,
      removed3_prepareOuterBank, CatAxis.trim18_compile, LocalFour.removed_compile 3 (by decide),
      List.map_cons, List.sum_cons]
    have hw := hB w List.mem_cons_self start
    have hf := removed3_trim21_fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)
    have hrest := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      (start + w.count + w.wires.length) (Single.nextPrior w.count w.wires.length prior)
    omega

private theorem bodyCatWin27_removed3 (d : Digit27) (start : Nat) :
    removed 3 (trim 21 ((bodyCatWin27 d).program start)) ≤ 0 := by
  refine (removed_trim_le 3 21 _).trans ?_
  unfold bodyCatWin27; dsimp only
  rw [LocalFour.removed_castFinish, removed_reindex, signedBodyCore1355_removed3]

private theorem sinePrefix_removed3 (start : Nat) :
    removed 3 (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := start) (SineCircuit.sineFromPlus top10Bank))) ≤ 100 := by
  rw [LocalFour.removed_compile 3 (by decide)]
  refine (removed_le_gateSlots 3 _).trans ?_
  rw [ChallengeMigration.literalProgram_slots, SineCircuit.sineFromPlus_length top10Bank top10Bank_length]

theorem entry27_straightPhase4Slots_le :
    StraightPhase4Slots Schedule27Actual.entry.program ≤ 9800 := by
  rw [straightPhase4Slots_eq_removed3]
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  rw [removed_reindex, removed_specialize, removed_reindex, Schedule27.trim18_reindex, removed_reindex]
  unfold fullProgram27Cat program27Cat
  have hprep_nf : ∀ g ∈ Catalyst.prepare 1, largePhase 21 g = false := by decide
  rw [CatAxis.trim18_append, CatAxis.trim18_literals_false _ _ hprep_nf,
    LocalFour.removed_append, LocalFour.removed_literals,
    CatAxis.trim18_castFinish, LocalFour.removed_castFinish,
    CatAxis.trim18_append, CatAxis.trim18_append, CatAxis.trim18_append,
    LocalFour.removed_append, LocalFour.removed_append, LocalFour.removed_append]
  have hprep0 : ((Catalyst.prepare 1).map (fun g => (largePhase 3 g).toNat)).sum = 0 := by decide
  have hr0 : removed 3 (trim 21 (r0Prepare (n := 1966080) 2 3 pointX pointY pointX_len pointY_len 0)) ≤ 0 :=
    (removed_trim_le 3 21 _).trans
      (le_of_eq (removed_zero_of_tCount_zero 3 _
        (r0Prepare_tCount 2 3 (by decide) pointX pointY pointX_len pointY_len 0)))
  have hres : removed 3 (trim 21 (resetProgram 1966080
      (0 + r0TotalLen + Single.axisCount leftWins27Cat + Single.axisCount rightWins27Cat) resetWires1355)) ≤ 0 := by
    refine (removed_trim_le 3 21 _).trans (le_of_eq (removed_zero_of_residue 3 _ ?_))
    have hz : ∀ (n start : Nat) (ws : List Wire), AndGadget.residue (resetProgram n start ws) = 0 := by
      intro n start ws; induction ws generalizing start with
      | nil => simp [resetProgram, AndGadget.residue]
      | cons w ws ih => simpa [resetProgram, AndGadget.residue_cast, AndGadget.residue] using ih (start + 1)
    exact hz _ _ _
  have hro : removed 3 (trim 21 readout27Cat) ≤ 0 := by
    refine (removed_trim_le 3 21 _).trans (le_of_eq (removed_zero_of_residue 3 _ ?_))
    simp only [readout27Cat, readoutL27, readoutR27, AndGadget.residue_cast, AndGadget.residue_append,
      Readout5.residue_suffix5, Readout6.residue_suffix6]
  have hsum0 : ∀ {α : Type} (l : List α), (l.map (fun _ => (0 : Nat))).sum = 0 := fun l => by
    induction l <;> simp [*]
  have hL : removed 3 (trim 21 (CatAxis.axisCat 1 leftWins27Cat (0 + r0TotalLen) List.nil)) ≤
      100 + 18 * (leftWins27Cat.map (fun w => w.wires.length)).sum := by
    unfold leftWins27Cat
    simp only [CatAxis.axisCat, CatAxis.trim18_castFinish, LocalFour.removed_castFinish,
      CatAxis.trim18_append, LocalFour.removed_append, CatAxis.trim18_prepareOuterBank,
      removed3_prepareOuterBank, CatAxis.trim18_compile, LocalFour.removed_compile 3 (by decide),
      List.map_cons, List.sum_cons]
    have hhead : removed 3 (trim 21 (leftHeadCatWin27.program (0 + r0TotalLen))) ≤ 100 := by
      unfold leftHeadCatWin27 bodyCatWin27; dsimp only
      refine (removed_trim_le 3 21 _).trans ?_
      rw [LocalFour.removed_append, LocalFour.removed_castFinish, removed_reindex,
        signedBodyCore1355_removed3]
      have h1 := sinePrefix_removed3 (0 + r0TotalLen)
      omega
    have hf := removed3_trim21_fourierProgram 1966080 .inverse leftHeadCatWin27.wires
      (0 + r0TotalLen + leftHeadCatWin27.count) (bankPrior leftHeadCatWin27.count List.nil)
    have htail := removed3_trim21_axisCat (leftTailDigits27.map bodyCatWin27) (fun _ => 0)
      (fun w hw s => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact bodyCatWin27_removed3 d s)
      (0 + r0TotalLen + leftHeadCatWin27.count + leftHeadCatWin27.wires.length)
      (Single.nextPrior leftHeadCatWin27.count leftHeadCatWin27.wires.length List.nil)
    rw [hsum0] at htail
    omega
  have hR : removed 3 (trim 21 (CatAxis.axisCat 1 rightWins27Cat
      (0 + r0TotalLen + Single.axisCount leftWins27Cat) List.nil)) ≤
      100 + 18 * (rightWins27Cat.map (fun w => w.wires.length)).sum := by
    unfold rightWins27Cat
    simp only [CatAxis.axisCat, CatAxis.trim18_castFinish, LocalFour.removed_castFinish,
      CatAxis.trim18_append, LocalFour.removed_append, CatAxis.trim18_prepareOuterBank,
      removed3_prepareOuterBank, CatAxis.trim18_compile, LocalFour.removed_compile 3 (by decide),
      List.map_cons, List.sum_cons]
    have hhead : removed 3 (trim 21 (rightHeadCatWin27.program
        (0 + r0TotalLen + Single.axisCount leftWins27Cat))) ≤ 100 := by
      unfold rightHeadCatWin27 bodyCatWin27; dsimp only
      refine (removed_trim_le 3 21 _).trans ?_
      rw [LocalFour.removed_append, LocalFour.removed_castFinish, removed_reindex,
        signedBodyCore1355_removed3]
      have h1 := sinePrefix_removed3 (0 + r0TotalLen + Single.axisCount leftWins27Cat)
      omega
    have hf := removed3_trim21_fourierProgram 1966080 .inverse rightHeadCatWin27.wires
      (0 + r0TotalLen + Single.axisCount leftWins27Cat + rightHeadCatWin27.count)
      (bankPrior rightHeadCatWin27.count List.nil)
    have htail := removed3_trim21_axisCat (rightTailDigits27.map bodyCatWin27) (fun _ => 0)
      (fun w hw s => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact bodyCatWin27_removed3 d s)
      (0 + r0TotalLen + Single.axisCount leftWins27Cat + rightHeadCatWin27.count + rightHeadCatWin27.wires.length)
      (Single.nextPrior rightHeadCatWin27.count rightHeadCatWin27.wires.length List.nil)
    rw [hsum0] at htail
    omega
  have hLw : (leftWins27Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) leftWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, leftMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
    omega
  have hRw : (rightWins27Cat.map (fun w => w.wires.length)).sum = 206 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) rightWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, rightMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  rw [hLw] at hL; rw [hRw] at hR
  omega

end

end ShorECDLP.Entrant.PhaseSynthesis
