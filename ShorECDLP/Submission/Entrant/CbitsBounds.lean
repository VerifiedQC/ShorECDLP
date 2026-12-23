import ShorECDLP.Submission.Entrant.Schedule27
import ShorECDLP.Submission.Entrant.DistributedCompiler

/-!
# Tight Intrinsic Cross-QPU Classical-Bit Bounds for `Schedule27Actual`

Proves the tight cross-QPU classical-bit bound

```lean
straightCrossCbits topo Fin.elim0 Schedule27Actual.entry.program ≤ 300000000
```

for **any** distributed topology `topo : DistTopology` with `topo.numQpus ≤ 8` and a hub QPU
`q0 : Fin topo.numQpus` owning the control and classical-engine wires
(`0..130`, `836..872`, `ybCl0 = 1044`, `ybCl1 = 1045`).

Using the hub-QPU decomposition `straightCrossCbits_le_nonQpu` from `DistributedCompiler`:
- `nonQpuMeas topo q0 Schedule27Actual.entry.program ≤ 25,000,000`
- `nonQpuTargetCbits topo q0 Schedule27Actual.entry.program ≤ 275,000,000`
- Combined: `straightCrossCbits topo Fin.elim0 Schedule27Actual.entry.program ≤ 300,000,000`.
-/

namespace ShorECDLP.Entrant.CbitsBounds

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

/-! ## Section 1. Hub-QPU Topology Hypotheses -/

/-- Minimal hub-QPU ownership assumptions on a distributed topology `topo` with `≤ 8` QPUs.
Any partition placing the control/classical-engine wires (`0..130`, `836..872`, `ybCl0`, `ybCl1`)
on a single hub QPU `q0` satisfies these hypotheses. -/
structure HubQpuAssumptions (topo : DistTopology) (q0 : Fin topo.numQpus) : Prop where
  numQpus_le : topo.numQpus ≤ 8
  lo : ∀ w : Nat, w < 131 → topo.owner w = q0
  ctrl : ∀ w : Nat, 836 ≤ w → w < 873 → topo.owner w = q0
  ybCl0 : topo.owner BodyWindow.ybCl0 = q0
  ybCl1 : topo.owner BodyWindow.ybCl1 = q0

namespace HubQpuAssumptions

variable {topo : DistTopology} {q0 : Fin topo.numQpus}

theorem qWire_owner (h : HubQpuAssumptions topo q0) : topo.owner qWire = q0 :=
  h.lo qWire (by decide)

theorem yWire_owner (h : HubQpuAssumptions topo q0) : topo.owner yWire = q0 :=
  h.lo yWire (by decide)

theorem rootWire_owner (h : HubQpuAssumptions topo q0) : topo.owner rootWire = q0 :=
  h.ctrl rootWire (by decide) (by decide)

theorem guardWire_owner (h : HubQpuAssumptions topo q0) : topo.owner guardWire = q0 :=
  h.ctrl guardWire (by decide) (by decide)

theorem numQpus_sub_one_le (h : HubQpuAssumptions topo q0) : topo.numQpus - 1 ≤ 7 := by
  have := h.numQpus_le; omega

end HubQpuAssumptions

/-! ## Section 2. Generic Invariance, Zero, and Compiler-Lifting Lemmas -/

private theorem straight_append_done {n s e : Nat} (p : Straight n s e) :
    p.append .done = p := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact congrArg (Straight.gate _) ih
  | recordGate _ _ _ _ ih => exact congrArg (Straight.recordGate _ _ _) ih
  | measure _ _ ih => exact congrArg (Straight.measure _) ih

private theorem nonQpuMeas_castStraight {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuMeas topo q0 (castStraight h p) = nonQpuMeas topo q0 p := by
  subst h; rfl

private theorem nonQpuMeas_cmCastFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuMeas topo q0 (ChallengeMigration.castFinish h p) = nonQpuMeas topo q0 p := by
  subst h; rfl

private theorem nonQpuMeas_naiveCastFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuMeas topo q0 (NaiveChallenge.castFinish h p) = nonQpuMeas topo q0 p := by
  subst h; rfl

private theorem nonQpuTargetMsgs_castStraight {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuTargetMsgs topo q0 (castStraight h p) = nonQpuTargetMsgs topo q0 p := by
  subst h; rfl

private theorem nonQpuTargetMsgs_cmCastFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuTargetMsgs topo q0 (ChallengeMigration.castFinish h p) = nonQpuTargetMsgs topo q0 p := by
  subst h; rfl

private theorem nonQpuTargetMsgs_naiveCastFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuTargetMsgs topo q0 (NaiveChallenge.castFinish h p) = nonQpuTargetMsgs topo q0 p := by
  subst h; rfl

private theorem nonQpuTargetCbits_castStraight {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuTargetCbits topo q0 (castStraight h p) = nonQpuTargetCbits topo q0 p := by
  subst h; rfl

private theorem nonQpuTargetCbits_cmCastFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuTargetCbits topo q0 (ChallengeMigration.castFinish h p) = nonQpuTargetCbits topo q0 p := by
  subst h; rfl

private theorem nonQpuTargetCbits_naiveCastFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuTargetCbits topo q0 (NaiveChallenge.castFinish h p) = nonQpuTargetCbits topo q0 p := by
  subst h; rfl

theorem nonQpuMeas_reindex {n m s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (f : Fin n → Fin m) (p : Straight n s e) :
    nonQpuMeas topo q0 (reindexStraight f p) = nonQpuMeas topo q0 p := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih
  | recordGate _ _ _ _ ih => exact ih
  | measure w _ ih => simp only [reindexStraight, nonQpuMeas, ih]

theorem nonQpuTargetMsgs_reindex {n m s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (f : Fin n → Fin m) (p : Straight n s e) :
    nonQpuTargetMsgs topo q0 (reindexStraight f p) = nonQpuTargetMsgs topo q0 p := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih
  | measure _ _ ih => exact ih
  | recordGate i _ g _ ih => simp only [reindexStraight, nonQpuTargetMsgs, ih]

theorem nonQpuTargetCbits_reindex {n m s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (f : Fin n → Fin m) (p : Straight n s e) :
    nonQpuTargetCbits topo q0 (reindexStraight f p) = nonQpuTargetCbits topo q0 p := by
  simp only [nonQpuTargetCbits, nonQpuTargetMsgs_reindex]

theorem nonQpuMeas_specialize {n m s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) :
    nonQpuMeas topo q0 (specialize classify zero p) = nonQpuMeas topo q0 p := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih
  | recordGate _ _ _ _ ih => exact ih
  | measure w _ ih => simp only [specialize, nonQpuMeas, ih]

theorem nonQpuTargetMsgs_specialize {n m s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) :
    nonQpuTargetMsgs topo q0 (specialize classify zero p) = nonQpuTargetMsgs topo q0 p := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih
  | measure _ _ ih => exact ih
  | recordGate i _ g _ ih => simp only [specialize, nonQpuTargetMsgs, ih]

theorem nonQpuTargetCbits_specialize {n m s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) :
    nonQpuTargetCbits topo q0 (specialize classify zero p) = nonQpuTargetCbits topo q0 p := by
  simp only [nonQpuTargetCbits, nonQpuTargetMsgs_specialize]

theorem nonQpuMeas_trim {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (cutoff : Nat) (p : Straight n s e) :
    nonQpuMeas topo q0 (trim cutoff p) = nonQpuMeas topo q0 p := by
  induction p with
  | done => rfl
  | gate tg _ ih =>
    cases tg <;> simp only [trim] <;> split_ifs <;> exact ih
  | recordGate _ _ _ _ ih =>
    simp only [trim]; split_ifs <;> exact ih
  | measure w _ ih => simp only [trim, nonQpuMeas, ih]

theorem nonQpuTargetMsgs_trim_sub {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (cutoff : Nat) (p : Straight n s e) :
    ∀ x ∈ nonQpuTargetMsgs topo q0 (trim cutoff p), x ∈ nonQpuTargetMsgs topo q0 p := by
  induction p with
  | done => intro x hx; exact hx
  | gate tg _ ih =>
    cases tg <;> simp only [trim] <;> split_ifs <;> exact ih
  | measure _ _ ih => exact ih
  | recordGate i v g _ ih =>
    intro x hx
    simp only [trim] at hx
    simp only [nonQpuTargetMsgs]
    by_cases hcut : largePhase cutoff g = true
    · rw [if_pos hcut] at hx
      have hx' := ih x hx
      split_ifs
      · exact List.mem_cons_of_mem _ hx'
      · exact hx'
    · rw [if_neg hcut] at hx
      simp only [nonQpuTargetMsgs] at hx
      split_ifs at hx ⊢
      · rcases List.mem_cons.mp hx with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih x hrest)
      · exact ih x hx

theorem nonQpuTargetCbits_trim_le {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (cutoff : Nat) (p : Straight n s e) :
    nonQpuTargetCbits topo q0 (trim cutoff p) ≤ nonQpuTargetCbits topo q0 p := by
  classical
  unfold nonQpuTargetCbits
  rw [← List.card_toFinset, ← List.card_toFinset]
  exact Finset.card_le_card (fun x hx =>
    List.mem_toFinset.mpr (nonQpuTargetMsgs_trim_sub topo q0 cutoff p x (List.mem_toFinset.mp hx)))

theorem nonQpuMeas_eq_zero_of_within_qpu {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q0)
    (p : Straight n s e) (hp : Within ws p) :
    nonQpuMeas topo q0 p = 0 := by
  apply nonQpuMeas_eq_zero_of_owner
  induction p with
  | done => simp only [MeasOnQpu]
  | gate tg _ ih => cases tg <;> simp only [MeasOnQpu] <;> exact ih hp.2
  | recordGate _ _ _ _ ih => simp only [MeasOnQpu]; exact ih hp.2
  | measure w _ ih => simp only [MeasOnQpu]; exact ⟨hq w hp.1, ih hp.2⟩

theorem nonQpuTargetCbits_eq_zero_of_within_qpu {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q0)
    (p : Straight n s e) (hp : Within ws p) :
    nonQpuTargetCbits topo q0 p = 0 := by
  apply nonQpuTargetCbits_eq_zero_of_owner
  induction p with
  | done => simp only [RecordTargetOnQpu]
  | gate tg _ ih => cases tg <;> simp only [RecordTargetOnQpu] <;> exact ih hp.2
  | measure _ _ ih => simp only [RecordTargetOnQpu]; exact ih hp.2
  | recordGate _ _ g _ ih =>
    simp only [RecordTargetOnQpu]
    exact ⟨hq _ (hp.1 (DistributedCompiler.gateTarget_mem_gateWires g)), ih hp.2⟩

theorem nonQpuMeas_eq_zero_of_straightWires_qpu {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q0)
    (p : Straight n s e) (hp : ChallengeMigration.straightWires p ⊆ ws) :
    nonQpuMeas topo q0 p = 0 :=
  nonQpuMeas_eq_zero_of_within_qpu topo q0 ws hq p (LocalFour.within_of_straightWires _ _ hp)

theorem nonQpuTargetCbits_eq_zero_of_straightWires_qpu {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q0)
    (p : Straight n s e) (hp : ChallengeMigration.straightWires p ⊆ ws) :
    nonQpuTargetCbits topo q0 p = 0 :=
  nonQpuTargetCbits_eq_zero_of_within_qpu topo q0 ws hq p (LocalFour.within_of_straightWires _ _ hp)

/-! ### Elementary Program Combinators -/

private theorem nonQpuMeas_gateProgram {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (gs : List (TemplateGate n)) :
    nonQpuMeas topo q0 (gateProgram (cursor := s) gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuTargetMsgs_gateProgram {n s : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (gs : List (TemplateGate n)) :
    nonQpuTargetMsgs topo q0 (gateProgram (cursor := s) gs) = [] := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuTargetCbits_gateProgram {n s : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (gs : List (TemplateGate n)) :
    nonQpuTargetCbits topo q0 (gateProgram (cursor := s) gs) = 0 := by
  simp [nonQpuTargetCbits, nonQpuTargetMsgs_gateProgram]

private theorem nonQpuMeas_literalProgram {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (gs : Circuit) :
    nonQpuMeas topo q0 (literalProgram (n := n) (s := s) gs) = 0 :=
  nonQpuMeas_gateProgram topo q0 _

private theorem nonQpuTargetCbits_literalProgram {n s : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (gs : Circuit) :
    nonQpuTargetCbits topo q0 (literalProgram (n := n) (s := s) gs) = 0 :=
  nonQpuTargetCbits_gateProgram topo q0 _

private theorem nonQpuMeas_literals {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (gs : Circuit) (p : Straight n s e) :
    nonQpuMeas topo q0 (AndGadget.literals gs p) = nonQpuMeas topo q0 p := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuTargetMsgs_literals {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (gs : Circuit) (p : Straight n s e) :
    nonQpuTargetMsgs topo q0 (AndGadget.literals gs p) = nonQpuTargetMsgs topo q0 p := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuTargetCbits_literals {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (gs : Circuit) (p : Straight n s e) :
    nonQpuTargetCbits topo q0 (AndGadget.literals gs p) = nonQpuTargetCbits topo q0 p := by
  simp [nonQpuTargetCbits, nonQpuTargetMsgs_literals]

private theorem nonQpuMeas_whenLiterals {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (r : ConstantBit n) (v : Bool) (gs : Circuit) (p : Straight n s e) :
    nonQpuMeas topo q0 (ConditionalCatalyst.whenLiterals r v gs p) = nonQpuMeas topo q0 p := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuTargetMsgs_whenLiterals {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (r : ConstantBit n) (v : Bool) (gs : Circuit) (p : Straight n s e) :
    nonQpuTargetMsgs topo q0 (ConditionalCatalyst.whenLiterals r v gs p) =
      nonQpuTargetMsgs topo q0 p := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuMeas_recordLiterals {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (i : Fin s) (v : Bool) (gs : Circuit) (p : Straight n s e) :
    nonQpuMeas topo q0 (ConditionalCatalyst.recordLiterals i v gs p) = nonQpuMeas topo q0 p := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuMeas_xMeasureReg_le {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (ws : List Wire) (s : Nat) :
    nonQpuMeas topo q0 (xMeasureReg (n := n) ws s) ≤ ws.length := by
  have h := nonQpuMeas_le_cursor topo q0 (xMeasureReg (n := n) ws s)
  omega

private theorem nonQpuTargetCbits_xMeasureReg {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (s : Nat) :
    nonQpuTargetCbits topo q0 (xMeasureReg (n := n) ws s) = 0 := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [xMeasureReg, nonQpuTargetCbits_castStraight]
    change nonQpuTargetCbits topo q0 (xMeasureReg (n := n) ws (s + 1)) = 0
    exact ih (s + 1)

private theorem nonQpuMeas_sampleUniformBits_eq_zero {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (w : Wire) (hw : topo.owner w = q0) (m start : Nat) :
    nonQpuMeas topo q0 (sampleUniformBits (n := n) w m start) = 0 := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [sampleUniformBits, nonQpuMeas_castStraight, nonQpuMeas, hw, ↓reduceIte,
      Nat.zero_add, nonQpuMeas_cmCastFinish]
    exact ih (start + 1)

private theorem nonQpuTargetCbits_sampleUniformBits {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (w : Wire) (m start : Nat) :
    nonQpuTargetCbits topo q0 (sampleUniformBits (n := n) w m start) = 0 := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [sampleUniformBits, nonQpuTargetCbits_castStraight, nonQpuTargetCbits,
      nonQpuTargetMsgs, nonQpuTargetMsgs_cmCastFinish]
    exact ih (start + 1)

private theorem nonQpuMeas_resetProgram_eq_zero (n : Nat) (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (hws : ∀ w ∈ ws, topo.owner w = q0) (start : Nat) :
    nonQpuMeas topo q0 (resetProgram n start ws) = 0 := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp only [resetProgram, nonQpuMeas_cmCastFinish, nonQpuMeas,
      hws w List.mem_cons_self, ↓reduceIte, Nat.zero_add]
    exact ih (fun u hu => hws u (List.mem_cons_of_mem _ hu)) (start + 1)

private theorem nonQpuMeas_append_le_add {n a b c : Nat} {topo : DistTopology}
    {q0 : Fin topo.numQpus} {p : Straight n a b} {q : Straight n b c} {bp bq : Nat}
    (hp : nonQpuMeas topo q0 p ≤ bp) (hq : nonQpuMeas topo q0 q ≤ bq) :
    nonQpuMeas topo q0 (p.append q) ≤ bp + bq := by
  rw [nonQpuMeas_append]; exact Nat.add_le_add hp hq

private theorem nonQpuTargetCbits_append_le_add {n a b c : Nat} {topo : DistTopology}
    {q0 : Fin topo.numQpus} {p : Straight n a b} {q : Straight n b c} {bp bq : Nat}
    (hp : nonQpuTargetCbits topo q0 p ≤ bp) (hq : nonQpuTargetCbits topo q0 q ≤ bq) :
    nonQpuTargetCbits topo q0 (p.append q) ≤ bp + bq :=
  (nonQpuTargetCbits_append_le topo q0 p q).trans (Nat.add_le_add hp hq)

private theorem nonQpuTargetCbits_resetProgram (n : Nat) (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (start : Nat) :
    nonQpuTargetCbits topo q0 (resetProgram n start ws) = 0 := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp only [resetProgram, nonQpuTargetCbits_cmCastFinish]
    change nonQpuTargetCbits topo q0 (resetProgram n (start + 1) ws) = 0
    exact ih (start + 1)

private theorem nonQpuMeas_clLoadWord {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (ws : List Wire) (v : ClVec ws.length s) :
    nonQpuMeas topo q0 (clLoadWord (n := n) ws v) = 0 := by
  have h := nonQpuMeas_le_cursor topo q0 (clLoadWord (n := n) ws v)
  omega

private theorem nonQpuTargetCbits_clLoadWord_le {n s : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (v : ClVec ws.length s) :
    nonQpuTargetCbits topo q0 (clLoadWord (n := n) ws v) ≤ ws.length := by
  refine (nonQpuTargetCbits_le_gateSlots topo q0 _).trans ?_
  rw [clLoadWord_slots]

private theorem nonQpuMeas_prepareOuterBank {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (p : Straight n s e) :
    nonQpuMeas topo q0 (prepareOuterBank ws p) = nonQpuMeas topo q0 p := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuTargetMsgs_prepareOuterBank {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (p : Straight n s e) :
    nonQpuTargetMsgs topo q0 (prepareOuterBank ws p) = nonQpuTargetMsgs topo q0 p := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem nonQpuTargetCbits_prepareOuterBank {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ws : List Wire) (p : Straight n s e) :
    nonQpuTargetCbits topo q0 (prepareOuterBank ws p) = nonQpuTargetCbits topo q0 p := by
  simp [nonQpuTargetCbits, nonQpuTargetMsgs_prepareOuterBank]

private theorem nonQpuMeas_feedbackProgram {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (dir : PhaseDir) (w : Wire) (is : List (Fin s)) (k : Nat)
    (p : Straight n s e) :
    nonQpuMeas topo q0 (feedbackProgram dir w is k p) = nonQpuMeas topo q0 p := by
  induction is generalizing k with
  | nil => rfl
  | cons _ _ ih => exact ih (k + 1)

private theorem nonQpuTargetMsgs_feedbackProgram_of_owner {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (dir : PhaseDir) (w : Wire) (hw : topo.owner w = q0)
    (is : List (Fin s)) (k : Nat) (p : Straight n s e) :
    nonQpuTargetMsgs topo q0 (feedbackProgram dir w is k p) = nonQpuTargetMsgs topo q0 p := by
  induction is generalizing k with
  | nil => rfl
  | cons i is ih =>
    simp only [feedbackProgram, nonQpuTargetMsgs, DistributedCompiler.gateTarget,
      hw, ne_eq, not_true_eq_false, ↓reduceIte]
    exact ih (k + 1)

private theorem nonQpuMeas_fourierProgram_eq_zero (n : Nat) (topo : DistTopology)
    (q0 : Fin topo.numQpus) (dir : PhaseDir) (ws : List Wire)
    (hws : ∀ w ∈ ws, topo.owner w = q0) (start : Nat) (prior : List (Fin start)) :
    nonQpuMeas topo q0 (fourierProgram n dir ws start prior) = 0 := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp only [fourierProgram, nonQpuMeas_cmCastFinish, nonQpuMeas_feedbackProgram, nonQpuMeas,
      hws w List.mem_cons_self, ↓reduceIte, Nat.zero_add]
    exact ih (fun u hu => hws u (List.mem_cons_of_mem _ hu)) (start + 1) _

private theorem nonQpuTargetMsgs_fourierProgram_eq_nil (n : Nat) (topo : DistTopology)
    (q0 : Fin topo.numQpus) (dir : PhaseDir) (ws : List Wire)
    (hws : ∀ w ∈ ws, topo.owner w = q0) (start : Nat) (prior : List (Fin start)) :
    nonQpuTargetMsgs topo q0 (fourierProgram n dir ws start prior) = [] := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp only [fourierProgram, nonQpuTargetMsgs_cmCastFinish,
      nonQpuTargetMsgs_feedbackProgram_of_owner topo q0 dir w (hws w List.mem_cons_self),
      nonQpuTargetMsgs]
    exact ih (fun u hu => hws u (List.mem_cons_of_mem _ hu)) (start + 1) _

private theorem nonQpuTargetCbits_fourierProgram_eq_zero (n : Nat) (topo : DistTopology)
    (q0 : Fin topo.numQpus) (dir : PhaseDir) (ws : List Wire)
    (hws : ∀ w ∈ ws, topo.owner w = q0) (start : Nat) (prior : List (Fin start)) :
    nonQpuTargetCbits topo q0 (fourierProgram n dir ws start prior) = 0 := by
  simp [nonQpuTargetCbits, nonQpuTargetMsgs_fourierProgram_eq_nil n topo q0 dir ws hws start prior]

/-! ### Lifting through `ConditionalCatalyst.compile y` (`topo.owner y = q0`) -/

theorem nonQpuMeas_conditionalCatalyst {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (y : Wire) (p : Straight n s e) :
    nonQpuMeas topo q0 (ConditionalCatalyst.compile y p) = nonQpuMeas topo q0 p := by
  induction p with
  | done => rfl
  | gate tg _ ih =>
    cases tg with
    | literal g => simp only [ConditionalCatalyst.compile, nonQpuMeas_literals, nonQpuMeas, ih]
    | whenBit r v g => simp only [ConditionalCatalyst.compile, nonQpuMeas_whenLiterals, nonQpuMeas, ih]
  | recordGate i v g _ ih =>
    simp only [ConditionalCatalyst.compile, nonQpuMeas_recordLiterals, nonQpuMeas, ih]
  | measure w _ ih => simp only [ConditionalCatalyst.compile, nonQpuMeas, ih]

private theorem gateTarget_mem_replacement (y : Wire) (g : Gate) :
    ∀ g' ∈ ConditionalCatalyst.replacement y g, DistributedCompiler.gateTarget g' = y ∨ g' = g := by
  cases g with
  | P dir k t =>
    by_cases hk : k = 2
    · subst hk
      cases dir <;>
        simp [ConditionalCatalyst.replacement, ConditionalCatalyst.inverseKick,
          Catalyst.kick, controlledZ, Circuit.adjoint, Gate.adjoint, DistributedCompiler.gateTarget]
    · unfold ConditionalCatalyst.replacement
      split <;> simp_all
  | _ => simp [ConditionalCatalyst.replacement]

theorem nonQpuTargetMsgs_conditionalCatalyst_sub {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (y : Wire) (hy : topo.owner y = q0) (p : Straight n s e) :
    ∀ x ∈ nonQpuTargetMsgs topo q0 (ConditionalCatalyst.compile y p),
      x ∈ nonQpuTargetMsgs topo q0 p := by
  induction p with
  | done => intro x hx; exact hx
  | gate tg _ ih =>
    cases tg with
    | literal g =>
      intro x hx
      rw [ConditionalCatalyst.compile, nonQpuTargetMsgs_literals] at hx
      exact ih x hx
    | whenBit r v g =>
      intro x hx
      rw [ConditionalCatalyst.compile, nonQpuTargetMsgs_whenLiterals] at hx
      exact ih x hx
  | measure _ _ ih => exact ih
  | recordGate i v g next ih =>
    intro x hx
    simp only [ConditionalCatalyst.compile] at hx
    have hrec : ∀ (gs : Circuit),
        (∀ g' ∈ gs, DistributedCompiler.gateTarget g' = y ∨ g' = g) →
        ∀ z ∈ nonQpuTargetMsgs topo q0 (ConditionalCatalyst.recordLiterals i v gs (ConditionalCatalyst.compile y next)),
          z ∈ nonQpuTargetMsgs topo q0 (.recordGate i v g next) := by
      intro gs hgs
      induction gs with
      | nil =>
        intro z hz
        simp only [ConditionalCatalyst.recordLiterals] at hz
        simp only [nonQpuTargetMsgs]
        split_ifs
        · exact List.mem_cons_of_mem _ (ih z hz)
        · exact ih z hz
      | cons g' gs' ihg =>
        intro z hz
        simp only [ConditionalCatalyst.recordLiterals, nonQpuTargetMsgs] at hz
        rcases hgs g' List.mem_cons_self with hty | rfl
        · simp only [hty, hy, ne_eq, not_true_eq_false, ↓reduceIte] at hz
          exact ihg (fun u hu => hgs u (List.mem_cons_of_mem _ hu)) z hz
        · by_cases hne : topo.owner (DistributedCompiler.gateTarget g') ≠ q0
          · rw [if_pos hne, List.mem_cons] at hz
            rcases hz with rfl | hrest
            · simp only [nonQpuTargetMsgs, if_pos hne]; exact List.mem_cons_self
            · exact ihg (fun u hu => hgs u (List.mem_cons_of_mem _ hu)) z hrest
          · rw [if_neg hne] at hz
            exact ihg (fun u hu => hgs u (List.mem_cons_of_mem _ hu)) z hz
    exact hrec (ConditionalCatalyst.replacement y g) (gateTarget_mem_replacement y g) x hx

theorem nonQpuTargetCbits_conditionalCatalyst_le {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (y : Wire) (hy : topo.owner y = q0) (p : Straight n s e) :
    nonQpuTargetCbits topo q0 (ConditionalCatalyst.compile y p) ≤ nonQpuTargetCbits topo q0 p := by
  classical
  unfold nonQpuTargetCbits
  rw [← List.card_toFinset, ← List.card_toFinset]
  exact Finset.card_le_card (fun x hx =>
    List.mem_toFinset.mpr
      (nonQpuTargetMsgs_conditionalCatalyst_sub topo q0 y hy p x (List.mem_toFinset.mp hx)))

/-! ### Lifting through `AndGadget.lower q` and `compileLower q y` (`topo.owner q = q0`) -/

/-- Number of unconditional literal `CCX a b t` gates in `p` whose second control wire `b`
is NOT owned by hub QPU `q0`. Only these `CCX` gates produce non-`q0` target messages
under `AndGadget.lower`. -/
def nonQpuAdded (topo : DistTopology) (q0 : Fin topo.numQpus) {n s e : Nat} :
    Straight n s e → Nat
  | .done => 0
  | .gate (.literal (.CCX _ b _)) next =>
      (if topo.owner b = q0 then 0 else 1) + nonQpuAdded topo q0 next
  | .gate _ next => nonQpuAdded topo q0 next
  | .recordGate _ _ _ next => nonQpuAdded topo q0 next
  | .measure _ next => nonQpuAdded topo q0 next

theorem nonQpuAdded_le_added {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n s e) :
    nonQpuAdded topo q0 p ≤ AndGadget.added p := by
  induction p with
  | done => exact le_rfl
  | gate tg _ ih =>
    cases tg with
    | literal g =>
      cases g with
      | CCX _ b _ => simp only [nonQpuAdded, AndGadget.added]; split_ifs <;> omega
      | _ => exact ih
    | whenBit _ _ _ => exact ih
  | recordGate _ _ _ _ ih => exact ih
  | measure _ _ ih => exact ih

theorem nonQpuAdded_append {n a b c : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n a b) (r : Straight n b c) :
    nonQpuAdded topo q0 (p.append r) = nonQpuAdded topo q0 p + nonQpuAdded topo q0 r := by
  induction p with
  | done => simp [Straight.append, nonQpuAdded]
  | gate tg _ ih =>
    cases tg with
    | literal g =>
      cases g with
      | CCX _ _ _ => simp only [Straight.append, nonQpuAdded, ih r, Nat.add_assoc]
      | _ => exact ih r
    | whenBit _ _ _ => exact ih r
  | recordGate _ _ _ _ ih => exact ih r
  | measure _ _ ih => exact ih r

private theorem nonQpuAdded_cmCastFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuAdded topo q0 (ChallengeMigration.castFinish h p) = nonQpuAdded topo q0 p := by
  subst h; rfl

private theorem nonQpuAdded_naiveCastFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : e₁ = e₂) (p : Straight n s e₁) :
    nonQpuAdded topo q0 (NaiveChallenge.castFinish h p) = nonQpuAdded topo q0 p := by
  subst h; rfl

theorem nonQpuMeas_lower {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q : Wire) (hq : topo.owner q = q0) (p : Straight n s e) :
    ∀ (start : Nat) (recs : Fin s → Fin start),
      nonQpuMeas topo q0 (AndGadget.lower q p start recs).program = nonQpuMeas topo q0 p := by
  induction p with
  | done => intro _ _; rfl
  | gate tg next ih =>
    intro start recs
    cases tg with
    | literal g =>
      cases g with
      | CCX a b t =>
        simp only [AndGadget.lower, AndGadget.toffoliPrefix, nonQpuMeas_literals, nonQpuMeas,
          hq, ↓reduceIte, Nat.zero_add]
        exact ih (start + 1) (fun i => (recs i).castSucc)
      | _ => exact ih start recs
    | whenBit _ _ _ => exact ih start recs
  | recordGate _ _ _ _ ih => intro start recs; exact ih start recs
  | measure w _ ih =>
    intro start recs
    simp only [AndGadget.lower, nonQpuMeas]
    rw [ih (start + 1) (Fin.lastCases (Fin.last start) (fun i => (recs i).castSucc))]

private theorem lower_records_castLE {n s e : Nat} (q : Wire) (p : Straight n s e) :
    ∀ (start : Nat) (recs : Fin s → Fin start) (i : Fin s),
      ((AndGadget.lower q p start recs).records (Fin.castLE p.cursor_mono i)).val = (recs i).val := by
  induction p with
  | done => intro _ _ _; rfl
  | gate tg next ih =>
    intro start recs i
    cases tg with
    | literal g =>
      cases g with
      | CCX _ _ _ =>
        have h := ih (start + 1) (fun j => (recs j).castSucc) i
        simpa [AndGadget.lower] using h
      | _ => exact ih start recs i
    | whenBit _ _ _ => exact ih start recs i
  | recordGate _ _ _ _ ih => intro start recs i; exact ih start recs i
  | measure w next ih =>
    intro start recs i
    have h := ih (start + 1) (Fin.lastCases (Fin.last start) (fun j => (recs j).castSucc)) i.castSucc
    simpa [AndGadget.lower, Fin.lastCases_castSucc] using h

private theorem nonQpuTargetMsgs_lower_decomp {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (q : Wire) (p : Straight n s e) :
    ∀ (start : Nat) (recs : Fin s → Fin start),
      let r := AndGadget.lower q p start recs
      ∃ S : Finset (Nat × Nat), S.card ≤ nonQpuAdded topo q0 p ∧
        ∀ x ∈ nonQpuTargetMsgs topo q0 r.program,
          x ∈ S ∨ ∃ y ∈ nonQpuTargetMsgs topo q0 p, x = mapMsg r.records y := by
  classical
  induction p with
  | done =>
    intro start recs
    exact ⟨∅, by simp [nonQpuAdded], fun x hx => by simp [AndGadget.lower, nonQpuTargetMsgs] at hx⟩
  | gate tg next ih =>
    intro start recs
    cases tg with
    | literal g =>
      cases g with
      | CCX a b t =>
        obtain ⟨S', hS', hmem⟩ := ih (start + 1) (fun i => (recs i).castSucc)
        by_cases hb : topo.owner b = q0
        · refine ⟨S', by simp [nonQpuAdded, hb, hS'], fun x hx => ?_⟩
          simp only [AndGadget.lower, AndGadget.toffoliPrefix, nonQpuTargetMsgs_literals,
            nonQpuTargetMsgs, DistributedCompiler.gateTarget, hb, ne_eq, not_true_eq_false,
            ↓reduceIte] at hx
          exact hmem x hx
        · refine ⟨insert (start, (topo.owner b).val) S', ?_, fun x hx => ?_⟩
          · have hc := Finset.card_insert_le (start, (topo.owner b).val) S'
            simp only [nonQpuAdded, hb, ↓reduceIte]; omega
          · simp only [AndGadget.lower, AndGadget.toffoliPrefix, nonQpuTargetMsgs_literals,
              nonQpuTargetMsgs, DistributedCompiler.gateTarget, if_pos hb, Fin.val_last,
              List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | hrest
            · exact Or.inl (Finset.mem_insert_self _ _)
            · exact Or.inl (Finset.mem_insert_self _ _)
            · exact Or.inl (Finset.mem_insert_self _ _)
            · rcases hmem x hrest with hs | hy
              · exact Or.inl (Finset.mem_insert_of_mem hs)
              · exact Or.inr hy
      | _ => exact ih start recs
    | whenBit _ _ _ => exact ih start recs
  | measure w next ih =>
    intro start recs
    exact ih (start + 1) (Fin.lastCases (Fin.last start) (fun i => (recs i).castSucc))
  | recordGate i v g next ih =>
    intro start recs
    obtain ⟨S', hS', hmem⟩ := ih start recs
    refine ⟨S', hS', fun x hx => ?_⟩
    simp only [AndGadget.lower, nonQpuTargetMsgs] at hx
    by_cases hne : topo.owner (DistributedCompiler.gateTarget g) ≠ q0
    · rw [if_pos hne, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · right
        refine ⟨(i.val, (topo.owner (DistributedCompiler.gateTarget g)).val), ?_, ?_⟩
        · simp only [nonQpuTargetMsgs, if_pos hne]; exact List.mem_cons_self
        · have hlt : i.val < _ := Nat.lt_of_lt_of_le i.isLt next.cursor_mono
          have hval := lower_records_castLE q next start recs i
          simp only [mapMsg, dif_pos hlt, AndGadget.lower]
          exact Prod.ext hval.symm rfl
      · rcases hmem x hrest with hs | ⟨y, hy, rfl⟩
        · exact Or.inl hs
        · refine Or.inr ⟨y, ?_, rfl⟩
          simp only [nonQpuTargetMsgs, if_pos hne]
          exact List.mem_cons_of_mem _ hy
    · rw [if_neg hne] at hx
      rcases hmem x hx with hs | ⟨y, hy, rfl⟩
      · exact Or.inl hs
      · refine Or.inr ⟨y, ?_, rfl⟩
        simp only [nonQpuTargetMsgs, if_neg hne]
        exact hy

theorem nonQpuTargetCbits_lower_le {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q : Wire) (p : Straight n s e) (start : Nat) (recs : Fin s → Fin start) :
    nonQpuTargetCbits topo q0 (AndGadget.lower q p start recs).program ≤
      nonQpuAdded topo q0 p + nonQpuTargetCbits topo q0 p := by
  classical
  obtain ⟨S, hS, hmem⟩ := nonQpuTargetMsgs_lower_decomp topo q0 q p start recs
  set r := AndGadget.lower q p start recs
  have hsub : (nonQpuTargetMsgs topo q0 r.program).toFinset ⊆
      S ∪ (nonQpuTargetMsgs topo q0 p).toFinset.image (mapMsg r.records) := by
    intro x hx
    rcases hmem x (List.mem_toFinset.mp hx) with hs | ⟨y, hy, rfl⟩
    · exact Finset.mem_union_left _ hs
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr hy, rfl⟩)
  unfold nonQpuTargetCbits
  rw [← List.card_toFinset, ← List.card_toFinset]
  calc (nonQpuTargetMsgs topo q0 r.program).toFinset.card
      ≤ (S ∪ (nonQpuTargetMsgs topo q0 p).toFinset.image (mapMsg r.records)).card :=
        Finset.card_le_card hsub
    _ ≤ S.card + ((nonQpuTargetMsgs topo q0 p).toFinset.image (mapMsg r.records)).card :=
        Finset.card_union_le _ _
    _ ≤ nonQpuAdded topo q0 p + (nonQpuTargetMsgs topo q0 p).toFinset.card :=
        Nat.add_le_add hS Finset.card_image_le

theorem nonQpuMeas_compileLower {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y : Wire) (hq : topo.owner q = q0) (p : Straight n s e) (start : Nat)
    (recs : Fin s → Fin start) :
    nonQpuMeas topo q0 (compileLower q y p start recs).program = nonQpuMeas topo q0 p := by
  unfold compileLower
  dsimp only
  rw [nonQpuMeas_conditionalCatalyst, nonQpuMeas_lower topo q0 q hq p start recs]

theorem nonQpuTargetCbits_compileLower_le {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (q y : Wire) (hy : topo.owner y = q0) (p : Straight n s e)
    (start : Nat) (recs : Fin s → Fin start) :
    nonQpuTargetCbits topo q0 (compileLower q y p start recs).program ≤
      nonQpuAdded topo q0 p + nonQpuTargetCbits topo q0 p := by
  unfold compileLower
  dsimp only
  exact (nonQpuTargetCbits_conditionalCatalyst_le topo q0 y hy _).trans
    (nonQpuTargetCbits_lower_le topo q0 q p start recs)

/-! ### `Bridge.translate (WEX.literalT P)` & `CatProg.compileProg` Bounds -/

private theorem measurementCount_normalizeProgram (P : ECDSAAdd.Program) :
    ECDSAAdd.measurementCount (ECDSAAdd.Baselines.normalizeProgram P) =
      ECDSAAdd.measurementCount P := by
  induction P with
  | nil => rfl
  | cons instr rest ih =>
    simp only [ECDSAAdd.Baselines.normalizeProgram] at ih ⊢
    cases instr with
    | X _ => simp [ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.measurementCount, ih]
    | CX _ _ => simp [ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.measurementCount, ih]
    | CCX a b t =>
      by_cases hab : a = b <;>
        simp [ECDSAAdd.Baselines.normalizeInstr, hab, ECDSAAdd.measurementCount, ih]
    | measureX w c0 c1 =>
      simp [ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.measurementCount, ih]

private theorem added_naiveCastFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂) (p : Straight n s e₁) :
    AndGadget.added (NaiveChallenge.castFinish h p) = AndGadget.added p := by
  subst h; rfl

private theorem added_cmCastFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂) (p : Straight n s e₁) :
    AndGadget.added (ChallengeMigration.castFinish h p) = AndGadget.added p := by
  subst h; rfl

private theorem added_recordGates {n s e : Nat} (r : Fin s) (v : Bool) (gs : Circuit)
    (p : Straight n s e) :
    AndGadget.added (Bridge.recordGates r v gs p) = AndGadget.added p := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem added_translate_literalT {n : Nat} (P : ECDSAAdd.Program) :
    ∀ (k : Nat), AndGadget.added (Bridge.translate (WEX.literalT (n := n) P) k) =
      ECDSAAdd.toffoliCount P := by
  induction P with
  | nil => intro k; rfl
  | cons instr rest ih =>
    intro k
    cases instr with
    | X a =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        AndGadget.added, added_naiveCastFinish, ECDSAAdd.toffoliCount]
      exact ih k
    | CX a b =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        AndGadget.added, added_naiveCastFinish, ECDSAAdd.toffoliCount]
      exact ih k
    | CCX a b c =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        AndGadget.added, added_naiveCastFinish, ECDSAAdd.toffoliCount]
      exact congrArg (1 + ·) (ih k)
    | measureX w c0 c1 =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        AndGadget.added, added_recordGates, added_naiveCastFinish, ECDSAAdd.toffoliCount]
      exact ih (k + 1)

private theorem nonQpuTargetMsgs_recordGates_mem {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (r : Fin s) (v : Bool) (gs : Circuit) (p : Straight n s e)
    {k dq : Nat} (hm : (k, dq) ∈ nonQpuTargetMsgs topo q0 (Bridge.recordGates r v gs p)) :
    k = r.val ∨ (k, dq) ∈ nonQpuTargetMsgs topo q0 p := by
  induction gs with
  | nil => exact Or.inr hm
  | cons g gs ih =>
    simp only [Bridge.recordGates, nonQpuTargetMsgs] at hm
    by_cases hne : topo.owner (DistributedCompiler.gateTarget g) ≠ q0
    · rw [if_pos hne, List.mem_cons] at hm
      rcases hm with heq | hrest
      · exact Or.inl (Prod.mk.inj heq).1
      · exact ih hrest
    · rw [if_neg hne] at hm
      exact ih hm

private theorem nonQpuTargetMsgs_translate_literalT_mem {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (P : ECDSAAdd.Program) :
    ∀ (k idx dq : Nat),
      (idx, dq) ∈ nonQpuTargetMsgs topo q0 (Bridge.translate (WEX.literalT (n := n) P) k) →
      k ≤ idx ∧ idx < k + ECDSAAdd.measurementCount P := by
  induction P with
  | nil =>
    intro k idx dq hm
    simp [WEX.literalT, Bridge.translate, nonQpuTargetMsgs_naiveCastFinish, nonQpuTargetMsgs] at hm
  | cons instr rest ih =>
    intro k idx dq hm
    cases instr with
    | X a =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        nonQpuTargetMsgs, nonQpuTargetMsgs_naiveCastFinish] at hm
      simpa [ECDSAAdd.measurementCount] using ih k idx dq hm
    | CX a b =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        nonQpuTargetMsgs, nonQpuTargetMsgs_naiveCastFinish] at hm
      simpa [ECDSAAdd.measurementCount] using ih k idx dq hm
    | CCX a b c =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        nonQpuTargetMsgs, nonQpuTargetMsgs_naiveCastFinish] at hm
      simpa [ECDSAAdd.measurementCount] using ih k idx dq hm
    | measureX w c0 c1 =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        nonQpuTargetMsgs] at hm
      rcases nonQpuTargetMsgs_recordGates_mem topo q0 (Fin.last k) false _ _ hm with rfl | h1
      · simp only [Fin.val_last, ECDSAAdd.measurementCount]; omega
      · rcases nonQpuTargetMsgs_recordGates_mem topo q0 (Fin.last k) true _ _ h1 with rfl | h2
        · simp only [Fin.val_last, ECDSAAdd.measurementCount]; omega
        · rw [nonQpuTargetMsgs_naiveCastFinish] at h2
          have h3 := ih (k + 1) idx dq h2
          simp only [ECDSAAdd.measurementCount]; omega

private theorem nonQpuMeas_translate_literalT_le {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (P : ECDSAAdd.Program) (k : Nat) :
    nonQpuMeas topo q0 (Bridge.translate (WEX.literalT (n := n) P) k) ≤
      ECDSAAdd.measurementCount P := by
  have h1 := nonQpuMeas_le_cursor topo q0 (Bridge.translate (WEX.literalT (n := n) P) k)
  have h2 : Bridge.tmplMeas (WEX.literalT (n := n) P) = ECDSAAdd.measurementCount P :=
    WEX.literal_meas P
  omega

private theorem nonQpuTargetCbits_translate_literalT_le {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (P : ECDSAAdd.Program) (k : Nat) :
    nonQpuTargetCbits topo q0 (Bridge.translate (WEX.literalT (n := n) P) k) ≤
      ECDSAAdd.measurementCount P * (topo.numQpus - 1) := by
  have h := nonQpuTargetCbits_le_of_recordSubset topo q0
    (Bridge.translate (WEX.literalT (n := n) P) k)
    (Finset.Ico k (k + ECDSAAdd.measurementCount P))
    (fun idx dq hm => Finset.mem_Ico.mpr
      (nonQpuTargetMsgs_translate_literalT_mem topo q0 P k idx dq hm))
  simpa [Nat.card_Ico] using h

theorem nonQpuMeas_compileProg_le {n start : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y : Wire) (hq : topo.owner q = q0) (P : ECDSAAdd.Program) :
    nonQpuMeas topo q0 (CatProg.compileProg (n := n) (start := start) q y P).prog ≤
      ECDSAAdd.measurementCount P := by
  unfold CatProg.compileProg
  dsimp only
  rw [nonQpuMeas_compileLower topo q0 q y hq]
  have h1 := nonQpuMeas_translate_literalT_le (n := n) topo q0 (ECDSAAdd.Baselines.normalizeProgram P) 0
  have h2 := measurementCount_normalizeProgram P
  omega

theorem nonQpuTargetCbits_compileProg_le {n start : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (q y : Wire) (hy : topo.owner y = q0) (P : ECDSAAdd.Program) :
    nonQpuTargetCbits topo q0 (CatProg.compileProg (n := n) (start := start) q y P).prog ≤
      ECDSAAdd.toffoliCount P + 7 * ECDSAAdd.measurementCount P := by
  unfold CatProg.compileProg
  dsimp only
  refine (nonQpuTargetCbits_compileLower_le topo q0 q y hy _ _ _).trans ?_
  let Pn := ECDSAAdd.Baselines.normalizeProgram P
  have ha : nonQpuAdded topo q0 (Bridge.translate (WEX.literalT (n := n) Pn) 0) ≤
      ECDSAAdd.toffoliCount Pn :=
    (nonQpuAdded_le_added topo q0 (Bridge.translate (WEX.literalT (n := n) Pn) 0)).trans
      (le_of_eq (added_translate_literalT (n := n) Pn 0))
  have ht := toffoliCount_normalizeProgram_le P
  have hc := nonQpuTargetCbits_translate_literalT_le (n := n) topo q0 Pn 0
  have hm := measurementCount_normalizeProgram P
  have hq7 := h.numQpus_sub_one_le
  have hmul : ECDSAAdd.measurementCount Pn * (topo.numQpus - 1) ≤
      7 * ECDSAAdd.measurementCount P := by
    change ECDSAAdd.measurementCount (ECDSAAdd.Baselines.normalizeProgram P) * (topo.numQpus - 1) ≤ _
    rw [hm, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hq7
  dsimp only [Pn] at ha hc hmul
  omega

private theorem nonQpuMeas_compileProgFixed_le {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0) (P : ECDSAAdd.Program) (s : Nat) :
    nonQpuMeas topo q0 (compileProgFixed (n := n) P s) ≤ ECDSAAdd.measurementCount P := by
  unfold compileProgFixed
  rw [nonQpuMeas_castStraight]
  exact nonQpuMeas_compileProg_le topo q0 qWire yWire h.qWire_owner P

private theorem nonQpuTargetCbits_compileProgFixed_le {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0) (P : ECDSAAdd.Program) (s : Nat) :
    nonQpuTargetCbits topo q0 (compileProgFixed (n := n) P s) ≤
      ECDSAAdd.toffoliCount P + 7 * ECDSAAdd.measurementCount P := by
  unfold compileProgFixed
  rw [nonQpuTargetCbits_castStraight]
  exact nonQpuTargetCbits_compileProg_le topo q0 h qWire yWire h.yWire_owner P

/-! ### Unary Lookup & Measured-Clear Record-Lookup Helpers -/

private theorem nonQpuAdded_gateProgram_whenBit {n s : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (gs : List (TemplateGate n))
    (hgs : ∀ tg ∈ gs, ∀ a b c, tg ≠ .literal (.CCX a b c)) :
    nonQpuAdded topo q0 (gateProgram (cursor := s) gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons tg gs ih =>
    have hrest := ih (fun u hu => hgs u (List.mem_cons_of_mem _ hu))
    cases tg with
    | whenBit _ _ _ => exact hrest
    | literal g =>
      cases g with
      | CCX a b c => exact absurd rfl (hgs _ List.mem_cons_self a b c)
      | _ => exact hrest

private theorem nonQpuZero_lookupProgram_append {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (xs ys : List (LookupOp n)) (start : Nat)
    (hx : nonQpuMeas topo q0 (lookupProgram n xs start) = 0 ∧
          nonQpuTargetCbits topo q0 (lookupProgram n xs start) = 0 ∧
          nonQpuAdded topo q0 (lookupProgram n xs start) = 0)
    (hy : nonQpuMeas topo q0 (lookupProgram n ys (start + lookupMeasurements xs)) = 0 ∧
          nonQpuTargetCbits topo q0 (lookupProgram n ys (start + lookupMeasurements xs)) = 0 ∧
          nonQpuAdded topo q0 (lookupProgram n ys (start + lookupMeasurements xs)) = 0) :
    nonQpuMeas topo q0 (lookupProgram n (xs ++ ys) start) = 0 ∧
    nonQpuTargetCbits topo q0 (lookupProgram n (xs ++ ys) start) = 0 ∧
    nonQpuAdded topo q0 (lookupProgram n (xs ++ ys) start) = 0 := by
  induction xs generalizing start with
  | nil => simpa [lookupProgram, lookupMeasurements] using hy
  | cons op ops ih =>
    cases op with
    | gates gs =>
      simp only [List.cons_append, lookupProgram, lookupMeasurements, nonQpuMeas_append,
        nonQpuAdded_append, nonQpuMeas_gateProgram, Nat.zero_add] at hx ⊢
      have hgt0 : nonQpuTargetMsgs topo q0 (gateProgram (cursor := start) gs) = [] :=
        nonQpuTargetMsgs_gateProgram topo q0 gs
      have htx : nonQpuTargetCbits topo q0 (lookupProgram n ops start) = 0 := by
        simpa [nonQpuTargetCbits, nonQpuTargetMsgs_append, hgt0] using hx.2.1
      have hrec := ih start ⟨hx.1, htx, by omega⟩ hy
      refine ⟨hrec.1, ?_, by omega⟩
      simpa [nonQpuTargetCbits, nonQpuTargetMsgs_append, hgt0] using hrec.2.1
    | erase a b t =>
      simp only [List.cons_append, lookupProgram, nonQpuMeas_cmCastFinish, nonQpuMeas_append,
        nonQpuTargetCbits_cmCastFinish, nonQpuAdded_cmCastFinish, nonQpuAdded_append] at hx ⊢
      have hcast : start + 1 + lookupMeasurements ops =
          start + lookupMeasurements (LookupOp.erase a b t :: ops) := by
        simp [lookupMeasurements]; omega
      have ha_t0 : nonQpuTargetCbits topo q0 (andEraseProgram n start a b t) = 0 ∧
          nonQpuTargetCbits topo q0 (lookupProgram n ops (start + 1)) = 0 := by
        have hnil : nonQpuTargetMsgs topo q0 ((andEraseProgram n start a b t).append
            (lookupProgram n ops (start + 1))) = [] := by
          have hl : (nonQpuTargetMsgs topo q0 ((andEraseProgram n start a b t).append
              (lookupProgram n ops (start + 1)))).dedup.length = 0 := hx.2.1
          rw [List.length_eq_zero_iff, List.dedup_eq_nil] at hl
          exact hl
        rw [nonQpuTargetMsgs_append, List.append_eq_nil_iff] at hnil
        simp [nonQpuTargetCbits, hnil.1, hnil.2]
      have hrec := ih (start + 1) ⟨by omega, ha_t0.2, by omega⟩ (by rwa [hcast])
      refine ⟨by omega, ?_, by omega⟩
      exact Nat.eq_zero_of_le_zero
        ((nonQpuTargetCbits_append_le topo q0 _ _).trans (by rw [ha_t0.1, hrec.2.1]))

private theorem nonQpuZero_lookupProgram_unary {n : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus)
    (leaf : Nat → Wire → List (TemplateGate n))
    (hleaf : ∀ l w tg, tg ∈ leaf l w → ∀ a b c, tg ≠ .literal (.CCX a b c))
    (tree : UnaryActionTree) :
    ∀ (root : Wire) (paths : List Wire) (start : Nat),
      topo.owner root = q0 →
      (∀ w ∈ paths, topo.owner w = q0) →
      (∀ w ∈ tree.indexWires, topo.owner w = q0) →
      nonQpuMeas topo q0 (lookupProgram n (unaryLookupOps leaf tree root paths) start) = 0 ∧
      nonQpuTargetCbits topo q0 (lookupProgram n (unaryLookupOps leaf tree root paths) start) = 0 ∧
      nonQpuAdded topo q0 (lookupProgram n (unaryLookupOps leaf tree root paths) start) = 0 := by
  induction tree with
  | leaf label =>
    intro root paths start _ _ _
    simp only [unaryLookupOps, lookupProgram, straight_append_done]
    exact ⟨nonQpuMeas_gateProgram topo q0 _, nonQpuTargetCbits_gateProgram topo q0 _,
      nonQpuAdded_gateProgram_whenBit topo q0 _ (hleaf label root)⟩
  | node bit zero one ihz iho =>
    intro root paths start hroot hpaths hidx
    cases paths with
    | nil =>
      simp [unaryLookupOps, lookupProgram, nonQpuMeas, nonQpuTargetCbits, nonQpuTargetMsgs,
        nonQpuAdded]
    | cons path rest =>
      have hbit : topo.owner bit = q0 := hidx bit (by simp [UnaryActionTree.indexWires])
      have hpath : topo.owner path = q0 := hpaths path List.mem_cons_self
      have hrest : ∀ w ∈ rest, topo.owner w = q0 := fun w hw => hpaths w (List.mem_cons_of_mem _ hw)
      have hiz : ∀ w ∈ zero.indexWires, topo.owner w = q0 := fun w hw =>
        hidx w (by simp [UnaryActionTree.indexWires, hw])
      have hio : ∀ w ∈ one.indexWires, topo.owner w = q0 := fun w hw =>
        hidx w (by simp [UnaryActionTree.indexWires, hw])
      have hcz : ∀ s',
          nonQpuMeas topo q0 (lookupProgram n ([ordinaryOp (computeZeroAnd root bit path)]) s') = 0 ∧
          nonQpuTargetCbits topo q0 (lookupProgram n ([ordinaryOp (computeZeroAnd root bit path)]) s') = 0 ∧
          nonQpuAdded topo q0 (lookupProgram n ([ordinaryOp (computeZeroAnd root bit path)]) s') = 0 := by
        intro s'
        simp [lookupProgram, ordinaryOp, computeZeroAnd, gateProgram, straight_append_done,
          nonQpuMeas, nonQpuTargetCbits, nonQpuTargetMsgs, nonQpuAdded, hbit]
      have hcx : ∀ s',
          nonQpuMeas topo q0 (lookupProgram n ([ordinaryOp [.CX root path]]) s') = 0 ∧
          nonQpuTargetCbits topo q0 (lookupProgram n ([ordinaryOp [.CX root path]]) s') = 0 ∧
          nonQpuAdded topo q0 (lookupProgram n ([ordinaryOp [.CX root path]]) s') = 0 := by
        intro s'
        simp [lookupProgram, ordinaryOp, gateProgram, straight_append_done,
          nonQpuMeas, nonQpuTargetCbits, nonQpuTargetMsgs, nonQpuAdded]
      have htail : ∀ s',
          nonQpuMeas topo q0 (lookupProgram n
            ([ordinaryOp [.CX root path], ordinaryOp [.X bit], .erase root bit path, ordinaryOp [.X bit]]) s') = 0 ∧
          nonQpuTargetCbits topo q0 (lookupProgram n
            ([ordinaryOp [.CX root path], ordinaryOp [.X bit], .erase root bit path, ordinaryOp [.X bit]]) s') = 0 ∧
          nonQpuAdded topo q0 (lookupProgram n
            ([ordinaryOp [.CX root path], ordinaryOp [.X bit], .erase root bit path, ordinaryOp [.X bit]]) s') = 0 := by
        intro s'
        simp [lookupProgram, ordinaryOp, gateProgram, andEraseProgram, ChallengeMigration.recordGates,
          controlledZ, straight_append_done, Straight.append, nonQpuMeas_cmCastFinish,
          nonQpuTargetCbits_cmCastFinish, nonQpuTargetMsgs_cmCastFinish, nonQpuAdded_cmCastFinish,
          nonQpuMeas, nonQpuTargetCbits, nonQpuTargetMsgs, nonQpuAdded,
          DistributedCompiler.gateTarget, hpath, hbit]
      simp only [unaryLookupOps]
      apply nonQpuZero_lookupProgram_append topo q0 _ _ start
      · apply nonQpuZero_lookupProgram_append topo q0 _ _ start
        · apply nonQpuZero_lookupProgram_append topo q0 _ _ start
          · apply nonQpuZero_lookupProgram_append topo q0 _ _ start
            · exact hcz start
            · exact ihz path rest _ hpath hrest hiz
          · exact hcx _
        · exact iho path rest _ hpath hrest hio
      · exact htail _

private theorem nonQpuTargetMsgs_recordLeaf_mem {n base : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ports : List (MeasuredClear.RecordPort n base))
    (scratch row control start : Nat) (hb : base ≤ start) :
    ∀ k dq, (k, dq) ∈ nonQpuTargetMsgs topo q0
      (MeasuredClear.recordLeaf ports scratch row control start hb) →
      ∃ p ∈ ports, k = p.record.val := by
  induction ports with
  | nil =>
    intro k dq hm
    simp [MeasuredClear.recordLeaf, nonQpuTargetMsgs] at hm
  | cons p ps ih =>
    intro k dq hm
    simp only [MeasuredClear.recordLeaf, nonQpuTargetMsgs_append, List.mem_append] at hm
    rcases hm with h1 | h2
    · simp only [MeasuredClear.mixedCX, nonQpuTargetMsgs, DistributedCompiler.gateTarget] at h1
      by_cases hne : topo.owner p.target ≠ q0
      · simp only [if_pos hne, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with heq | heq <;>
          exact ⟨p, List.mem_cons_self, (Prod.mk.inj heq).1⟩
      · simp only [if_neg hne, List.not_mem_nil] at h1
    · obtain ⟨q, hq, hk⟩ := ih k dq h2
      exact ⟨q, List.mem_cons_of_mem _ hq, hk⟩

private theorem nonQpuTargetMsgs_andErase_mem {n start : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (a b t : Wire) {k dq : Nat}
    (hm : (k, dq) ∈ nonQpuTargetMsgs topo q0 (andEraseProgram n start a b t)) :
    k = start := by
  simp only [andEraseProgram, ChallengeMigration.recordGates, controlledZ, nonQpuTargetMsgs,
    DistributedCompiler.gateTarget, Fin.val_last] at hm
  by_cases hb : topo.owner b ≠ q0
  · simp only [if_pos hb, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with heq | heq | heq <;> exact (Prod.mk.inj heq).1
  · simp only [if_neg hb, List.not_mem_nil] at hm

private theorem nonQpuTargetMsgs_recordLookup_mem {n base : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (ops : List MeasuredClear.RecordLookupOp) :
    ∀ (start : Nat) (hb : base ≤ start) (k dq : Nat),
      (k, dq) ∈ nonQpuTargetMsgs topo q0 (MeasuredClear.recordLookupProgram ports scratch ops start hb) →
      (∃ p ∈ ports, k = p.record.val) ∨
        (start ≤ k ∧ k < start + MeasuredClear.recordMeasurements ops) := by
  induction ops with
  | nil =>
    intro _ _ _ _ hm
    simp [MeasuredClear.recordLookupProgram, nonQpuTargetMsgs] at hm
  | cons op ops ih =>
    intro start hb k dq hm
    cases op with
    | gates gs =>
      simp only [MeasuredClear.recordLookupProgram, nonQpuTargetMsgs_append,
        literalProgram, nonQpuTargetMsgs_gateProgram, List.nil_append] at hm
      simpa [MeasuredClear.recordMeasurements] using ih start hb k dq hm
    | leaf row control =>
      simp only [MeasuredClear.recordLookupProgram, nonQpuTargetMsgs_append, List.mem_append] at hm
      rcases hm with h1 | h2
      · exact Or.inl (nonQpuTargetMsgs_recordLeaf_mem topo q0 ports scratch row control start hb k dq h1)
      · simpa [MeasuredClear.recordMeasurements] using ih start hb k dq h2
    | erase a b t =>
      simp only [MeasuredClear.recordLookupProgram, nonQpuTargetMsgs_cmCastFinish,
        nonQpuTargetMsgs_append, List.mem_append] at hm
      rcases hm with h1 | h2
      · right
        have hk := nonQpuTargetMsgs_andErase_mem topo q0 a b t h1
        simp only [MeasuredClear.recordMeasurements]; omega
      · rcases ih (start + 1) (hb.trans (Nat.le_succ start)) k dq h2 with h3 | h4
        · exact Or.inl h3
        · right; simp only [MeasuredClear.recordMeasurements]; omega

private theorem nonQpuTargetCbits_recordLookup_le {n base : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (ops : List MeasuredClear.RecordLookupOp) (start : Nat) (hb : base ≤ start)
    (refs : List (Fin base)) (hrefs : ∀ p ∈ ports, p.record ∈ refs) :
    nonQpuTargetCbits topo q0 (MeasuredClear.recordLookupProgram ports scratch ops start hb) ≤
      (refs.length + MeasuredClear.recordMeasurements ops) * (topo.numQpus - 1) := by
  classical
  let R1 : Finset Nat := (refs.map Fin.val).toFinset
  let R2 : Finset Nat := Finset.Ico start (start + MeasuredClear.recordMeasurements ops)
  have h1 := nonQpuTargetCbits_le_of_recordSubset topo q0
    (MeasuredClear.recordLookupProgram ports scratch ops start hb) (R1 ∪ R2)
    (fun k dq hm => by
      rcases nonQpuTargetMsgs_recordLookup_mem topo q0 ports scratch ops start hb k dq hm with
        ⟨p, hp, rfl⟩ | hrange
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p.record, hrefs p hp, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr hrange))
  have hcard : (R1 ∪ R2).card ≤ refs.length + MeasuredClear.recordMeasurements ops := by
    have hu := Finset.card_union_le R1 R2
    have hR1 : R1.card ≤ refs.length := by
      simpa [R1] using (List.toFinset_card_le (refs.map Fin.val)).trans (by simp)
    have hR2 : R2.card = MeasuredClear.recordMeasurements ops := by
      simp [R2, Nat.card_Ico]
    omega
  exact h1.trans (Nat.mul_le_mul_right _ hcard)

private theorem added_recordLeaf {n base : Nat} (ports : List (MeasuredClear.RecordPort n base))
    (scratch row control start : Nat) (hb : base ≤ start) :
    AndGadget.added (MeasuredClear.recordLeaf ports scratch row control start hb) = 0 := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
    simp only [MeasuredClear.recordLeaf, AndGadget.added_append, ih, Nat.add_zero]
    rfl

private theorem added_andErase {n start : Nat} (a b t : Wire) :
    AndGadget.added (andEraseProgram n start a b t) = 0 := rfl

private theorem added_literalProgram_indep {n s₁ s₂ : Nat} (gs : Circuit) :
    AndGadget.added (literalProgram (n := n) (s := s₁) gs) =
      AndGadget.added (literalProgram (n := n) (s := s₂) gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp only [literalProgram, gateProgram, List.map_cons, AndGadget.added] at ih ⊢ <;> omega

private theorem added_recordLookup_indep {n base : Nat}
    (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (ops : List MeasuredClear.RecordLookupOp) :
    ∀ (s₁ s₂ : Nat) (h1 : base ≤ s₁) (h2 : base ≤ s₂),
      AndGadget.added (MeasuredClear.recordLookupProgram ports scratch ops s₁ h1) =
        AndGadget.added (MeasuredClear.recordLookupProgram ports scratch ops s₂ h2) := by
  induction ops with
  | nil => intro _ _ _ _; rfl
  | cons op ops ih =>
    intro s₁ s₂ h1 h2
    cases op with
    | gates gs =>
      simp only [MeasuredClear.recordLookupProgram, AndGadget.added_append]
      rw [added_literalProgram_indep (s₁ := s₁) (s₂ := s₂) gs, ih s₁ s₂ h1 h2]
    | leaf row control =>
      simp only [MeasuredClear.recordLookupProgram, AndGadget.added_append, added_recordLeaf,
        Nat.zero_add]
      exact ih s₁ s₂ h1 h2
    | erase a b t =>
      simp only [MeasuredClear.recordLookupProgram, added_cmCastFinish, AndGadget.added_append,
        added_andErase, Nat.zero_add]
      exact ih (s₁ + 1) (s₂ + 1) (h1.trans (Nat.le_succ _)) (h2.trans (Nat.le_succ _))

private theorem added_recordLookup_append {n base : Nat}
    (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (xs ys : List MeasuredClear.RecordLookupOp) (start : Nat) (hb : base ≤ start) :
    AndGadget.added (MeasuredClear.recordLookupProgram ports scratch (xs ++ ys) start hb) =
      AndGadget.added (MeasuredClear.recordLookupProgram ports scratch xs start hb) +
      AndGadget.added (MeasuredClear.recordLookupProgram ports scratch ys
        (start + MeasuredClear.recordMeasurements xs) (by omega)) := by
  induction xs generalizing start with
  | nil => simp [MeasuredClear.recordLookupProgram, MeasuredClear.recordMeasurements, AndGadget.added]
  | cons op ops ih =>
    cases op with
    | gates gs =>
      simp only [List.cons_append, MeasuredClear.recordLookupProgram,
        MeasuredClear.recordMeasurements, AndGadget.added_append, ih start hb, Nat.add_assoc]
    | leaf row control =>
      simp only [List.cons_append, MeasuredClear.recordLookupProgram,
        MeasuredClear.recordMeasurements, AndGadget.added_append, ih start hb, Nat.add_assoc]
    | erase a b t =>
      simp only [List.cons_append, MeasuredClear.recordLookupProgram, added_cmCastFinish,
        AndGadget.added_append, added_andErase, Nat.zero_add]
      rw [ih (start + 1) (hb.trans (Nat.le_succ start))]
      congr 1
      exact added_recordLookup_indep ports scratch ys _ _ _ _

private theorem added_literalProgram_of_noCCX {n s : Nat} (gs : Circuit)
    (hgs : ∀ g ∈ gs, ∀ a b c, g ≠ .CCX a b c) :
    AndGadget.added (literalProgram (n := n) (s := s) gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hrest := ih (fun u hu => hgs u (List.mem_cons_of_mem _ hu))
    cases g with
    | CCX a b c => exact absurd rfl (hgs _ List.mem_cons_self a b c)
    | _ => exact hrest

private theorem added_recordLookup_unary_le {n base : Nat}
    (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (tree : UnaryActionTree) :
    ∀ (root : Wire) (paths : List Wire) (start : Nat) (hb : base ≤ start),
      AndGadget.added (MeasuredClear.recordLookupProgram ports scratch
        (MeasuredClear.recordUnaryOps tree root paths) start hb) ≤ tree.internalNodes := by
  induction tree with
  | leaf row =>
    intro root paths start hb
    simp [MeasuredClear.recordUnaryOps, MeasuredClear.recordLookupProgram,
      AndGadget.added_append, added_recordLeaf, AndGadget.added, UnaryActionTree.internalNodes]
  | node bit zero one ihz iho =>
    intro root paths start hb
    cases paths with
    | nil => simp [MeasuredClear.recordUnaryOps, MeasuredClear.recordLookupProgram, AndGadget.added]
    | cons path rest =>
      simp only [MeasuredClear.recordUnaryOps, added_recordLookup_append, UnaryActionTree.internalNodes]
      have hcz : ∀ s' (hs' : base ≤ s'),
          AndGadget.added (MeasuredClear.recordLookupProgram ports scratch
            ([.gates (computeZeroAnd root bit path)]) s' hs') = 1 := fun _ _ => rfl
      have hcx : ∀ s' (hs' : base ≤ s'),
          AndGadget.added (MeasuredClear.recordLookupProgram ports scratch
            ([.gates [.CX root path]]) s' hs') = 0 := fun _ _ => rfl
      have htail : ∀ s' (hs' : base ≤ s'),
          AndGadget.added (MeasuredClear.recordLookupProgram ports scratch
            ([.gates [.CX root path], .gates [.X bit], .erase root bit path, .gates [.X bit]]) s' hs') = 0 := by
        intro s' hs'
        simp [MeasuredClear.recordLookupProgram, AndGadget.added_append, added_cmCastFinish,
          literalProgram, gateProgram, added_andErase, AndGadget.added]
      have h1 := ihz path rest
        (start + MeasuredClear.recordMeasurements ([.gates (computeZeroAnd root bit path)])) (by omega)
      have h2 := iho path rest
        (start + MeasuredClear.recordMeasurements
          ([.gates (computeZeroAnd root bit path)] ++ MeasuredClear.recordUnaryOps zero path rest ++
            [.gates [.CX root path]])) (by omega)
      rw [hcz, hcx, htail]
      omega

/-! ## Section 3. Component Bounds for `Schedule27Actual.entry.program` -/

attribute [local irreducible]
  Single.axis Single.fixedEntry CatAxis.axisCat
  Readout5.suffix5 Readout6.suffix6 resetProgram
  ConditionalCatalyst.compile AndGadget.lower AndGadget.added AndGadget.residue compileLower
  r0Prepare r0Compute r0TotalLen r0ComputeLen
  signedBodyCore1355 signedBodyDet1355 bodyDet1355 bodyCoreLen bodyDetLen sampleUniformBits
  loadRSubClear256 loadRSubLen loadRSubRefs ss2Compiled ss3Compiled ss2Fin ss3Fin rows1355 compileProgFixed compileProgLen
  SS2R.swapNet SS3R.swapNet SS2R.selPorts SS3R.selPorts Bridge.translate WEX.literalT
  MeasuredClear.hotPrepare8 MeasuredClear.hotPrepare9
  MeasuredClear.eraseNetwork signEncode signDecode
  rawFixup16 compiledFixup16 rawFixup17 compiledFixup17 tree8_16 tree9_17 fixupBackend
  yBlindDivPre yBlindMulPost yBlindOneChunk yBlindChunksLoop yBlindExactRSub yBlindAddConst
  yBlindDivPreLen yBlindMulPostLen chunksTotalLen chunkStepLen exactRSubMeas winAddMeas
  clQromLoad clQromClear winAddProg clChunkTableP clMul2PowModP clNegModP clDotTableP
  pmDivPhys pmMulPhys lowQSquare lowQXRSub lowQYRSub lowQCondNegY
  rawEntry27Cat fullProgram27Cat program27Cat readout27Cat entryTrim18 specializeEntry27
  leftHeadCatWin27 rightHeadCatWin27 bodyCatWin27
  Schedule27Actual.entry Schedule27Actual.layout

private theorem nonQpu_r0Prepare {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (start : Nat) :
    nonQpuMeas topo q0 (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) = 0 ∧
    nonQpuTargetCbits topo q0 (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) ≤ 512 := by
  unfold r0Prepare
  rw [nonQpuMeas_castStraight, nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_append,
      nonQpuTargetCbits_castStraight]
  have h23 : ∀ w ∈ ([2, 3] : List Wire), topo.owner w = q0 := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact h.lo _ (by decide)
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) 2 3 (by decide) (start + 256)
    (slotVec 256 start 0 1 (start + 256) (fun i => by omega))).exists_eval
  have hm_s := nonQpuMeas_sampleUniformBits_eq_zero (n := n) topo q0 2 (h.lo 2 (by decide)) 256 start
  have hm_c := nonQpuMeas_eq_zero_of_straightWires_qpu topo q0 ([2, 3]) h23 _ hsd.wires
  have hm_x := nonQpuMeas_clLoadWord (n := n) topo q0 pointX
    (fun i => r0OutX (start + 256) ⟨i.val, pointX_len ▸ i.isLt⟩)
  have hm_y := nonQpuMeas_clLoadWord (n := n) topo q0 pointY
    (fun i => r0OutY (start + 256) ⟨i.val, pointY_len ▸ i.isLt⟩)
  have ht_s := nonQpuTargetCbits_sampleUniformBits (n := n) topo q0 2 256 start
  have ht_c := nonQpuTargetCbits_eq_zero_of_straightWires_qpu topo q0 ([2, 3]) h23 _ hsd.wires
  have ht_x := (nonQpuTargetCbits_clLoadWord_le (n := n) topo q0 pointX
    (fun i => r0OutX (start + 256) ⟨i.val, pointX_len ▸ i.isLt⟩)).trans (le_of_eq pointX_len)
  have ht_y := (nonQpuTargetCbits_clLoadWord_le (n := n) topo q0 pointY
    (fun i => r0OutY (start + 256) ⟨i.val, pointY_len ▸ i.isLt⟩)).trans (le_of_eq pointY_len)
  refine ⟨by omega, ?_⟩
  have ha1 := nonQpuTargetCbits_append_le topo q0
    ((sampleUniformBits (n := n) 2 256 start).append
      (r0Compute 2 3 (start + 256) (slotVec 256 start 0 1 (start + 256) (fun i => by omega))))
    ((clLoadWord pointX (fun i => r0OutX (start + 256) ⟨i.val, pointX_len ▸ i.isLt⟩)).append
      (clLoadWord pointY (fun i => r0OutY (start + 256) ⟨i.val, pointY_len ▸ i.isLt⟩)))
  have ha2 := nonQpuTargetCbits_append_le topo q0
    (sampleUniformBits (n := n) 2 256 start)
    (r0Compute 2 3 (start + 256) (slotVec 256 start 0 1 (start + 256) (fun i => by omega)))
  have ha3 := nonQpuTargetCbits_append_le topo q0
    (clLoadWord (n := n) pointX (fun i => r0OutX (start + 256) ⟨i.val, pointX_len ▸ i.isLt⟩))
    (clLoadWord pointY (fun i => r0OutY (start + 256) ⟨i.val, pointY_len ▸ i.isLt⟩))
  omega

private theorem nonQpu_readout27Cat (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) :
    nonQpuMeas topo q0 readout27Cat = 0 ∧ nonQpuTargetCbits topo q0 readout27Cat = 0 := by
  have hw : Within ([0, 1]) readout27Cat := by
    apply within_of_instantiate readout27Cat ([0, 1])
    intro read hr
    unfold readout27Cat readoutL27 readoutR27
    rw [castFinish_instantiate]
    apply outer_append_support _ _ read hr ([0, 1])
    · rw [castFinish_instantiate]; exact Readout5.suffix5_support _ _ _ _ read hr
    · intro h1; rw [castFinish_instantiate]; exact Readout6.suffix6_support _ _ _ _ read h1
  have h01 : ∀ w ∈ ([0, 1] : List Wire), topo.owner w = q0 := fun w hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact h.lo _ (by decide)
  exact ⟨nonQpuMeas_eq_zero_of_within_qpu topo q0 ([0, 1]) h01 _ hw,
         nonQpuTargetCbits_eq_zero_of_within_qpu topo q0 ([0, 1]) h01 _ hw⟩

private theorem nonQpu_ss2Compiled {k : Nat} (hk : k = 16 ∨ k = 17)
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (field : PointField) (s : Nat) :
    nonQpuMeas topo q0 (ss2Compiled hk field s) = 0 ∧
    nonQpuTargetCbits topo q0 (ss2Compiled hk field s) ≤ 588 := by
  unfold ss2Compiled
  rw [nonQpuMeas_castStraight, nonQpuTargetCbits_castStraight]
  rw [nonQpuMeas_compileLower topo q0 qWire yWire h.qWire_owner]
  have hg := ss2Lo_geo hk field
  have hcomp_eq : WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root
      (ss2Lo k field).selCode 0 =
      NaiveChallenge.castFinish (by simp [SS2R.selCode, WEX.codeRecords, WEX.lookupRoot])
        (lookupProgram (2 ^ k) (WEX.portOps (ss2Lo k field).selPorts (ss2Lo k field).selBits
          (ss2Lo k field).selPaths (ss2Lo k field).guard) 0) := by
    simp [SS2R.selCode, WEX.compile, WEX.lookupRoot, straight_append_done]
  have hselBits : ∀ w ∈ (ss2Lo k field).selBits, topo.owner w = q0 := fun w hw => by
    have h1 : w ∈ (ss2Lo k field).bits := by
      rw [hg.bitsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
    rcases hk with rfl | rfl <;>
      (simp only [ss2Lo, bitsW, List.mem_range'_1] at h1; exact h.ctrl w (by omega) (by omega))
  have hselPaths : ∀ w ∈ (ss2Lo k field).selPaths, topo.owner w = q0 := fun w hw => by
    have h1 := hg.pathsSub w hw
    simp only [ss2Lo, pathBank15, List.mem_range'_1] at h1
    exact h.ctrl w (by omega) (by omega)
  have hidx : ∀ w ∈ (tableAddressTree (ss2Lo k field).selBits 0 1).indexWires, topo.owner w = q0 := fun w hw =>
    hselBits w ((tableAddressTree_mem_index (ss2Lo k field).selBits 0 1 w).mp hw)
  have hleaf : ∀ l w tg, tg ∈ WEX.portLeaf (ss2Lo k field).selPorts l w →
      ∀ a b c, tg ≠ .literal (.CCX a b c) := fun l w tg htg a b c => by
    simp only [WEX.portLeaf, List.mem_map] at htg
    obtain ⟨_, _, rfl⟩ := htg
    intro hc; cases hc
  have hzero := nonQpuZero_lookupProgram_unary (n := 2 ^ k) topo q0
    (WEX.portLeaf (ss2Lo k field).selPorts) hleaf
    (tableAddressTree (ss2Lo k field).selBits 0 1) (ss2Lo k field).guard (ss2Lo k field).selPaths 0
    (by simp [ss2Lo]; exact h.guardWire_owner) hselPaths hidx
  have hleft_m : nonQpuMeas topo q0 (WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths
      (ss2Lo k field).root (ss2Lo k field).selCode 0) = 0 := by
    rw [hcomp_eq, nonQpuMeas_naiveCastFinish]; exact hzero.1
  have hleft_t : nonQpuTargetCbits topo q0 (WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths
      (ss2Lo k field).root (ss2Lo k field).selCode 0) = 0 := by
    rw [hcomp_eq, nonQpuTargetCbits_naiveCastFinish]; exact hzero.2.1
  have hleft_a : nonQpuAdded topo q0 (WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths
      (ss2Lo k field).root (ss2Lo k field).selCode 0) = 0 := by
    rw [hcomp_eq, nonQpuAdded_naiveCastFinish]; exact hzero.2.2
  have hswap_meas : ECDSAAdd.measurementCount (ss2Lo k field).swapNet = 0 := by
    unfold SS2R.swapNet; simp [ECDSAAdd.measurementCount_append, WideBank8.Fast16.swapLayer_meas]
  have hswap_toff : ECDSAAdd.toffoliCount (ss2Lo k field).swapNet = 588 := by
    have ht := SS2R.swapNet_toff _ hg
    have hl : (ss2Lo k field).ports.length = 196 := by simp [ss2Lo, fieldPorts_length, cWordLo_len]
    omega
  set k0 := 0 + WEX.codeRecords (ss2Lo k field).selBits (ss2Lo k field).selPaths
    (ss2Lo k field).root (ss2Lo k field).selCode
  have hright_m : nonQpuMeas topo q0 (WEX.literalFixed (n := 2 ^ k) (ss2Lo k field).swapNet 0
      ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0) = 0 := by
    have hm := nonQpuMeas_le_cursor topo q0 (WEX.literalFixed (n := 2 ^ k) (ss2Lo k field).swapNet 0
      ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0)
    omega
  have hright_t : nonQpuTargetCbits topo q0 (WEX.literalFixed (n := 2 ^ k) (ss2Lo k field).swapNet 0
      ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0) = 0 := by
    unfold WEX.literalFixed
    rw [nonQpuTargetCbits_naiveCastFinish]
    have ht := nonQpuTargetCbits_translate_literalT_le (n := 2 ^ k) topo q0 (ss2Lo k field).swapNet k0
    rw [hswap_meas, Nat.zero_mul] at ht
    omega
  have hright_a : nonQpuAdded topo q0 (WEX.literalFixed (n := 2 ^ k) (ss2Lo k field).swapNet 0
      ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0) ≤ 588 := by
    unfold WEX.literalFixed
    rw [nonQpuAdded_naiveCastFinish]
    exact (nonQpuAdded_le_added topo q0 _).trans
      (by rw [added_translate_literalT, hswap_toff])
  refine ⟨?_, ?_⟩
  · unfold SS2R.loadProg
    rw [nonQpuMeas_cmCastFinish, nonQpuMeas_append, hleft_m]
    exact (Nat.zero_add _).trans hright_m
  · refine (nonQpuTargetCbits_compileLower_le topo q0 qWire yWire h.yWire_owner _ _ _).trans ?_
    unfold SS2R.loadProg
    rw [nonQpuAdded_cmCastFinish, nonQpuAdded_append, nonQpuTargetCbits_cmCastFinish, hleft_a, Nat.zero_add]
    have ha := nonQpuTargetCbits_append_le topo q0
      (WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root (ss2Lo k field).selCode 0)
      (WEX.literalFixed (n := 2 ^ k) (ss2Lo k field).swapNet 0
        ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0)
    rw [hleft_t, hright_t] at ha
    dsimp only [k0] at hright_a ha
    omega

private theorem nonQpu_ss3Compiled {k : Nat} (hk : k = 16 ∨ k = 17)
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (field : PointField) (s : Nat) :
    nonQpuMeas topo q0 (ss3Compiled hk field s) = 0 ∧
    nonQpuTargetCbits topo q0 (ss3Compiled hk field s) ≤ 420 := by
  unfold ss3Compiled
  rw [nonQpuMeas_castStraight, nonQpuTargetCbits_castStraight]
  rw [nonQpuMeas_compileLower topo q0 qWire yWire h.qWire_owner]
  have hg := ss3Hi_geo hk field
  have hcomp_eq : WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root
      (ss3Hi k field).selCode 0 =
      NaiveChallenge.castFinish (by simp [SS3R.selCode, WEX.codeRecords, WEX.lookupRoot])
        (lookupProgram (2 ^ k) (WEX.portOps (ss3Hi k field).selPorts (ss3Hi k field).selBits
          (ss3Hi k field).selPaths (ss3Hi k field).guard) 0) := by
    simp [SS3R.selCode, WEX.compile, WEX.lookupRoot, straight_append_done]
  have hselBits : ∀ w ∈ (ss3Hi k field).selBits, topo.owner w = q0 := fun w hw => by
    have h1 : w ∈ (ss3Hi k field).bits := by
      rw [hg.bitsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
    rcases hk with rfl | rfl <;>
      (simp only [ss3Hi, bitsW, List.mem_range'_1] at h1; exact h.ctrl w (by omega) (by omega))
  have hselPaths : ∀ w ∈ (ss3Hi k field).selPaths, topo.owner w = q0 := fun w hw => by
    have h1 := hg.pathsSub w hw
    simp only [ss3Hi, pathBank15, List.mem_range'_1] at h1
    exact h.ctrl w (by omega) (by omega)
  have hidx : ∀ w ∈ (tableAddressTree (ss3Hi k field).selBits 0 1).indexWires, topo.owner w = q0 := fun w hw =>
    hselBits w ((tableAddressTree_mem_index (ss3Hi k field).selBits 0 1 w).mp hw)
  have hleaf : ∀ l w tg, tg ∈ WEX.portLeaf (ss3Hi k field).selPorts l w →
      ∀ a b c, tg ≠ .literal (.CCX a b c) := fun l w tg htg a b c => by
    simp only [WEX.portLeaf, List.mem_map] at htg
    obtain ⟨_, _, rfl⟩ := htg
    intro hc; cases hc
  have hzero := nonQpuZero_lookupProgram_unary (n := 2 ^ k) topo q0
    (WEX.portLeaf (ss3Hi k field).selPorts) hleaf
    (tableAddressTree (ss3Hi k field).selBits 0 1) (ss3Hi k field).guard (ss3Hi k field).selPaths 0
    (by simp [ss3Hi]; exact h.guardWire_owner) hselPaths hidx
  have hleft_m : nonQpuMeas topo q0 (WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths
      (ss3Hi k field).root (ss3Hi k field).selCode 0) = 0 := by
    rw [hcomp_eq, nonQpuMeas_naiveCastFinish]; exact hzero.1
  have hleft_t : nonQpuTargetCbits topo q0 (WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths
      (ss3Hi k field).root (ss3Hi k field).selCode 0) = 0 := by
    rw [hcomp_eq, nonQpuTargetCbits_naiveCastFinish]; exact hzero.2.1
  have hleft_a : nonQpuAdded topo q0 (WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths
      (ss3Hi k field).root (ss3Hi k field).selCode 0) = 0 := by
    rw [hcomp_eq, nonQpuAdded_naiveCastFinish]; exact hzero.2.2
  have hswap_meas : ECDSAAdd.measurementCount (ss3Hi k field).swapNet = 0 := by
    unfold SS3R.swapNet; simp [ECDSAAdd.measurementCount_append, WideBank8.Fast16.swapLayer_meas]
  have hswap_toff : ECDSAAdd.toffoliCount (ss3Hi k field).swapNet = 420 := by
    have ht := SS3R.swapNet_toff _ hg
    have hl : (ss3Hi k field).ports.length = 60 := by simp [ss3Hi, fieldPorts_length, cWordHi_len]
    omega
  set k0 := 0 + WEX.codeRecords (ss3Hi k field).selBits (ss3Hi k field).selPaths
    (ss3Hi k field).root (ss3Hi k field).selCode
  have hright_m : nonQpuMeas topo q0 (WEX.literalFixed (n := 2 ^ k) (ss3Hi k field).swapNet 0
      ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0) = 0 := by
    have hm := nonQpuMeas_le_cursor topo q0 (WEX.literalFixed (n := 2 ^ k) (ss3Hi k field).swapNet 0
      ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0)
    omega
  have hright_t : nonQpuTargetCbits topo q0 (WEX.literalFixed (n := 2 ^ k) (ss3Hi k field).swapNet 0
      ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0) = 0 := by
    unfold WEX.literalFixed
    rw [nonQpuTargetCbits_naiveCastFinish]
    have ht := nonQpuTargetCbits_translate_literalT_le (n := 2 ^ k) topo q0 (ss3Hi k field).swapNet k0
    rw [hswap_meas, Nat.zero_mul] at ht
    omega
  have hright_a : nonQpuAdded topo q0 (WEX.literalFixed (n := 2 ^ k) (ss3Hi k field).swapNet 0
      ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0) ≤ 420 := by
    unfold WEX.literalFixed
    rw [nonQpuAdded_naiveCastFinish]
    exact (nonQpuAdded_le_added topo q0 _).trans
      (by rw [added_translate_literalT, hswap_toff])
  refine ⟨?_, ?_⟩
  · unfold SS3R.loadProg
    rw [nonQpuMeas_cmCastFinish, nonQpuMeas_append, hleft_m]
    exact (Nat.zero_add _).trans hright_m
  · refine (nonQpuTargetCbits_compileLower_le topo q0 qWire yWire h.yWire_owner _ _ _).trans ?_
    unfold SS3R.loadProg
    rw [nonQpuAdded_cmCastFinish, nonQpuAdded_append, nonQpuTargetCbits_cmCastFinish, hleft_a, Nat.zero_add]
    have ha := nonQpuTargetCbits_append_le topo q0
      (WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root (ss3Hi k field).selCode 0)
      (WEX.literalFixed (n := 2 ^ k) (ss3Hi k field).swapNet 0
        ((WEX.literal_meas (n := 2 ^ k) _).trans hswap_meas) k0)
    rw [hleft_t, hright_t] at ha
    dsimp only [k0] at hright_a ha
    omega

private theorem nonQpu_loadRSubClear256 {k : Nat} (hk : k = 16 ∨ k = 17)
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (field : PointField) (rsubProg : ECDSAAdd.Program)
    (hr : rsubProg = lowQXRSub ∨ rsubProg = lowQYRSub) (s : Nat) :
    nonQpuMeas topo q0 (loadRSubClear256 hk field rsubProg s) ≤ 2031 ∧
    nonQpuTargetCbits topo q0 (loadRSubClear256 hk field rsubProg s) ≤ 7500 := by
  unfold loadRSubClear256
  have hrc : ECDSAAdd.toffoliCount rsubProg = 766 ∧ ECDSAAdd.measurementCount rsubProg = 767 := by
    rcases hr with rfl | rfl
    · exact lowQXRSub_counts
    · exact lowQYRSub_counts
  have hss2 := nonQpu_ss2Compiled hk topo q0 h field s
  have hss3 := nonQpu_ss3Compiled hk topo q0 h field (s + ss2Fin k + 588)
  have hcp_m := nonQpuMeas_compileProgFixed_le (n := 2 ^ k) topo q0 h rsubProg
    (s + ss2Fin k + 588 + ss3Fin k + 420)
  have hcp_t := nonQpuTargetCbits_compileProgFixed_le (n := 2 ^ k) topo q0 h rsubProg
    (s + ss2Fin k + 588 + ss3Fin k + 420)
  have hxm1_m : nonQpuMeas topo q0 (xMeasureReg (n := 2 ^ k) (ss2Lo k field).garb (s + ss2Fin k)) ≤ 588 := by
    refine (nonQpuMeas_xMeasureReg_le topo q0 _ _).trans ?_
    simp [SS2R.garb, ss2Lo, cleanData806_len]
  have hxm2_m : nonQpuMeas topo q0 (xMeasureReg (n := 2 ^ k) (ss3Hi k field).garb
      (s + ss2Fin k + 588 + ss3Fin k)) ≤ 420 := by
    refine (nonQpuMeas_xMeasureReg_le topo q0 _ _).trans ?_
    simp [SS3R.garb, ss3Hi, cleanData806_len]
  have hxm3_m : nonQpuMeas topo q0 (xMeasureReg (n := 2 ^ k) cWord
      (s + ss2Fin k + 588 + ss3Fin k + 420 + compileProgLen rsubProg)) ≤ 256 := by
    refine (nonQpuMeas_xMeasureReg_le topo q0 _ _).trans (le_of_eq cWord_len)
  have htog_m : ∀ s', nonQpuMeas topo q0 (Straight.gate (n := 2 ^ k) (start := s')
      (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)) = 0 := fun _ => rfl
  have htog_t : ∀ s', nonQpuTargetCbits topo q0 (Straight.gate (n := 2 ^ k) (start := s')
      (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)) = 0 := fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_castStraight]
    repeat rw [nonQpuMeas_append]
    rw [nonQpuMeas_castStraight, nonQpuMeas_castStraight, nonQpuMeas_castStraight,
        htog_m, htog_m, hss2.1, hss3.1]
    omega
  · rw [nonQpuTargetCbits_castStraight]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
    rw [nonQpuTargetCbits_castStraight, nonQpuTargetCbits_castStraight, nonQpuTargetCbits_castStraight,
        nonQpuTargetCbits_xMeasureReg, nonQpuTargetCbits_xMeasureReg, nonQpuTargetCbits_xMeasureReg,
        htog_t, htog_t]
    omega

/-! ### Y-Blinding Component Bounds -/

private theorem nonQpu_yBlindExactRSub {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (kVec : ClVec 256 s) :
    nonQpuMeas topo q0 (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ≤ 767 ∧
    nonQpuTargetCbits topo q0 (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ≤ 6700 := by
  unfold yBlindExactRSub
  have hc := exactRSub_counts (rsubLayout ybTmp pointY ybCarry ybCout ybCin ybZpad) 256 cNat
    ⟨ybTmp_len, pointY_len, ybCarry_len⟩ (by decide)
  have hp_m : nonQpuMeas topo q0 (exactRSubProg (n := n) (s := s) qWire yWire ybTmp pointY ybCarry
      ybCout ybCin ybZpad) ≤ 767 := by
    unfold exactRSubProg
    rw [nonQpuMeas_castStraight]
    exact (nonQpuMeas_compileProg_le topo q0 qWire yWire h.qWire_owner _).trans (by omega)
  have hp_t : nonQpuTargetCbits topo q0 (exactRSubProg (n := n) (s := s) qWire yWire ybTmp pointY ybCarry
      ybCout ybCin ybZpad) ≤ 6135 := by
    unfold exactRSubProg
    rw [nonQpuTargetCbits_castStraight]
    exact (nonQpuTargetCbits_compileProg_le topo q0 h qWire yWire h.yWire_owner _).trans (by omega)
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_clLoadWord, nonQpuMeas_clLoadWord]
    omega
  · refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl).trans ?_
    have hl1 := (nonQpuTargetCbits_clLoadWord_le (n := n) topo q0 ybTmp (vec256ToTmp ybTmp_len kVec)).trans
      (le_of_eq ybTmp_len)
    have hl2 := (nonQpuTargetCbits_clLoadWord_le (n := n) topo q0 ybTmp
      (castVec (e := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad) (by omega)
        (vec256ToTmp ybTmp_len kVec))).trans (le_of_eq ybTmp_len)
    omega

private theorem nonQpu_winAddProg {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) :
    nonQpuMeas topo q0 (winAddProg (n := n) (s := s) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad) ≤ 355 ∧
    nonQpuTargetCbits topo q0 (winAddProg (n := n) (s := s) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad) ≤ 2840 := by
  unfold winAddProg
  have hc := windowedModAdd_counts (fk := ybFK) (fw := ybFW) ybTmp pointY ybCarry ybCout ybCin ybZpad
    (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len
  have hfk : ybFK = 34 := rfl
  have hfw : ybFW = 66 := rfl
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_castStraight]
    exact (nonQpuMeas_compileProg_le topo q0 qWire yWire h.qWire_owner _).trans (by omega)
  · rw [nonQpuTargetCbits_castStraight]
    exact (nonQpuTargetCbits_compileProg_le topo q0 h qWire yWire h.yWire_owner _).trans (by omega)

private theorem nonQpu_yBlindAddConst {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (kVec : ClVec ybTmp.length s) :
    nonQpuMeas topo q0 (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ≤ 355 ∧
    nonQpuTargetCbits topo q0 (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ≤ 3400 := by
  unfold yBlindAddConst
  have hw := nonQpu_winAddProg (n := n) (s := s) topo q0 h
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_clLoadWord, nonQpuMeas_clLoadWord]
    omega
  · refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl).trans ?_
    have hl1 := (nonQpuTargetCbits_clLoadWord_le (n := n) topo q0 ybTmp kVec).trans (le_of_eq ybTmp_len)
    have hl2 := (nonQpuTargetCbits_clLoadWord_le (n := n) topo q0 ybTmp
      (castVec (e := s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad) (by omega) kVec)).trans
      (le_of_eq ybTmp_len)
    omega

private theorem nonQpu_clQromClear {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (a : Wire) (rest : List Wire) (hr : rest.length ≤ 5)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec ybTmp.length s) :
    nonQpuMeas topo q0 (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest
      (ybCarry.take rest.length) ybTmp tbl) ≤ 380 ∧
    nonQpuTargetCbits topo q0 (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest
      (ybCarry.take rest.length) ybTmp tbl) ≤ 6600 := by
  unfold clQromClear
  have hcl : ∀ w ∈ ([ybCl0, ybCl1] : List Wire), topo.owner w = q0 := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h.ybCl0
    · exact h.ybCl1
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) (s + ybTmp.length)
    (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec ybTmp.length s 0 1 (s + ybTmp.length) (fun i => by omega))).exists_eval
  have hdot_m := nonQpuMeas_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd.wires
  have hdot_t := nonQpuTargetCbits_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd.wires
  have hlen : (ybCarry.take rest.length).length = rest.length := by
    rw [List.length_take, ybCarry_len]; omega
  have hpow : 2 ^ rest.length ≤ 32 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (by decide)
  have hpow1 : 2 ^ (rest.length + 1) ≤ 64 := by
    rw [Nat.pow_succ]; omega
  have hxm_m : nonQpuMeas topo q0 (xMeasureReg (n := n) ybTmp s) ≤ 256 :=
    (nonQpuMeas_xMeasureReg_le topo q0 ybTmp s).trans (le_of_eq ybTmp_len)
  have hu_m : nonQpuMeas topo q0 (unaryIterRoot (n := n) qWire yWire
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ (rest.length + 1))
            (s + ybTmp.length) idx hidx)) ctrl
        else .done)
      a rest (ybCarry.take rest.length)
      (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1)) le_rfl) ≤ 124 := by
    have hcur := nonQpuMeas_le_cursor topo q0 (unaryIterRoot (n := n) qWire yWire
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ (rest.length + 1))
            (s + ybTmp.length) idx hidx)) ctrl
        else .done)
      a rest (ybCarry.take rest.length)
      (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1)) le_rfl)
    omega
  have hu_t : nonQpuTargetCbits topo q0 (unaryIterRoot (n := n) qWire yWire
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ (rest.length + 1))
            (s + ybTmp.length) idx hidx)) ctrl
        else .done)
      a rest (ybCarry.take rest.length)
      (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1)) le_rfl) ≤ 6600 := by
    refine (nonQpuTargetCbits_le_gateSlots topo q0 _).trans ?_
    have hs := unaryIterRoot_slots (n := n) qWire yWire
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ (rest.length + 1))
            (s + ybTmp.length) idx hidx)) ctrl
        else .done)
      3 (fun cur hle ctrl idx => by
        dsimp only; split_ifs
        · simp [clZGate, Straight.gateSlots]
        · simp [Straight.gateSlots])
      a rest (ybCarry.take rest.length) hlen
      (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1)) le_rfl
    omega
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_append, nonQpuMeas_append, hdot_m]; omega
  · refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl).trans ?_
    rw [nonQpuTargetCbits_xMeasureReg, hdot_t]
    omega

private theorem nonQpu_yBlindOneChunk {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (a : Wire) (rest : List Wire) (hr : rest.length ≤ 5)
    (base : ClVec 256 s) :
    nonQpuMeas topo q0 (yBlindOneChunk (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW a rest
      ybTmp pointY ybCarry ybCout ybCin ybZpad base) ≤ 859 ∧
    nonQpuTargetCbits topo q0 (yBlindOneChunk (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW a rest
      ybTmp pointY ybCarry ybCout ybCin ybZpad base) ≤ 32500 := by
  unfold yBlindOneChunk
  have hcl : ∀ w ∈ ([ybCl0, ybCl1] : List Wire), topo.owner w = q0 := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h.ybCl0
    · exact h.ybCl1
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) s base).exists_eval
  have hp1_m := nonQpuMeas_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd1.wires
  have hp1_t := nonQpuTargetCbits_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd1.wires
  have hlen : (ybCarry.take rest.length).length = rest.length := by
    rw [List.length_take, ybCarry_len]; omega
  have hpow : 2 ^ rest.length ≤ 32 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (by decide)
  have hpow1 : 2 ^ (rest.length + 1) ≤ 64 := by rw [Nat.pow_succ]; omega
  have hp2_m : nonQpuMeas topo q0 (clQromLoad (n := n) qWire yWire a rest (ybCarry.take rest.length) ybTmp
      (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv
        ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)) ≤ 124 := by
    have hcur := nonQpuMeas_le_cursor topo q0 (clQromLoad (n := n) qWire yWire a rest
      (ybCarry.take rest.length) ybTmp
      (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv
        ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))
    omega
  have hp2_t : nonQpuTargetCbits topo q0 (clQromLoad (n := n) qWire yWire a rest (ybCarry.take rest.length) ybTmp
      (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv
        ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)) ≤ 23000 := by
    refine (nonQpuTargetCbits_le_gateSlots topo q0 _).trans ?_
    have hsl := clQromLoad_slots (n := n) qWire yWire a rest (ybCarry.take rest.length) ybTmp hlen
      (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv
        ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)
    have hmul : 2 ^ (rest.length + 1) * ybTmp.length ≤ 64 * 256 := by
      rw [ybTmp_len]; exact Nat.mul_le_mul_right 256 hpow1
    omega
  have hp3 := nonQpu_winAddProg (n := n)
    (s := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1)) topo q0 h
  let s3 := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1) +
    winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  have hp4 := nonQpu_clQromClear (n := n) (s := s3) topo q0 h a rest hr
    (fun v hv => castVec (show s + 256 + 3589 * 2 ^ (rest.length + 1) ≤ s3 by omega)
      (fun i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv
        ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))
  let s4 := s3 + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) + 4 * (2 ^ rest.length - 1)
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (rest.length + 1) s4 (castVec (show s ≤ s4 by omega) base)).exists_eval
  have hp5_m := nonQpuMeas_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd5.wires
  have hp5_t := nonQpuTargetCbits_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd5.wires
  dsimp only [s3, s4] at hp4 hp5_m hp5_t ⊢
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_castStraight, nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_append,
        nonQpuMeas_append, hp1_m, hp5_m]
    omega
  · rw [nonQpuTargetCbits_castStraight]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl) le_rfl).trans ?_
    rw [hp1_t, hp5_t]
    omega

private theorem nonQpu_yBlindChunksLoop {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (chunks : List (Wire × List Wire))
    (hch : ∀ ch ∈ chunks, ch.2.length ≤ 5) :
    ∀ (s : Nat) (base : ClVec 256 s),
      nonQpuMeas topo q0 (yBlindChunksLoop (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW
        ybTmp pointY ybCarry ybCout ybCin ybZpad chunks s base) ≤ 859 * chunks.length ∧
      nonQpuTargetCbits topo q0 (yBlindChunksLoop (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW
        ybTmp pointY ybCarry ybCout ybCin ybZpad chunks s base) ≤ 32500 * chunks.length := by
  induction chunks with
  | nil =>
    intro _ _
    simp [yBlindChunksLoop, nonQpuMeas_castStraight, nonQpuTargetCbits_castStraight,
      nonQpuTargetMsgs_castStraight, nonQpuMeas, nonQpuTargetCbits, nonQpuTargetMsgs]
  | cons ch cs ih =>
    intro s base
    rcases ch with ⟨a, rest⟩
    have h1 := nonQpu_yBlindOneChunk (n := n) topo q0 h a rest (hch (a, rest) List.mem_cons_self) base
    have h2 := ih (fun c hc => hch c (List.mem_cons_of_mem _ hc))
      (s + chunkStepLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length)
      (yBlindOneChunkBaseOut ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length s base)
    simp only [yBlindChunksLoop, nonQpuMeas_castStraight, nonQpuMeas_append,
      nonQpuTargetCbits_castStraight, List.length_cons]
    refine ⟨by omega, (nonQpuTargetCbits_append_le topo q0 _ _).trans (by omega)⟩

private theorem nonQpu_yBlindDivPre {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (kVec k0Vec : ClVec 256 s) :
    nonQpuMeas topo q0 (yBlindDivPre (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) ≤ 40000 ∧
    nonQpuTargetCbits topo q0 (yBlindDivPre (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) ≤ 1450000 := by
  unfold yBlindDivPre
  have h1 := nonQpu_yBlindExactRSub (n := n) topo q0 h k0Vec
  have hmem : ∀ ch ∈ split6_4 pointX, ch.2.length ≤ 5 := fun ch hch => by
    have := (split6_4_chunk_props pointX ch hch).1; omega
  have hlen : (split6_4 pointX).length ≤ 44 := by decide
  let s1 := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  have h2 := nonQpu_yBlindChunksLoop (n := n) topo q0 h (split6_4 pointX) hmem s1
    (castVec (by omega) kVec)
  let s2 := s1 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have hcl : ∀ w ∈ ([ybCl0, ybCl1] : List Wire), topo.owner w = q0 := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h.ybCl0
    · exact h.ybCl1
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1 s2
    (castVec (by omega) k0Vec)).exists_eval
  have h3_m := nonQpuMeas_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd3.wires
  have h3_t := nonQpuTargetCbits_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd3.wires
  have h4 := nonQpu_yBlindAddConst (n := n) topo q0 h (vec256ToTmp ybTmp_len (clNegModPOut s2))
  dsimp only [s1, s2] at h2 h3_m h3_t h4
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_castStraight, nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_append, h3_m]
    have h2m : 859 * (split6_4 pointX).length ≤ 859 * 44 := Nat.mul_le_mul_left _ hlen
    omega
  · rw [nonQpuTargetCbits_castStraight]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl).trans ?_
    rw [h3_t]
    have h2t : 32500 * (split6_4 pointX).length ≤ 32500 * 44 := Nat.mul_le_mul_left _ hlen
    omega

private theorem nonQpu_yBlindMulPost {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (kVec k0Vec : ClVec 256 s) :
    nonQpuMeas topo q0 (yBlindMulPost (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) ≤ 40000 ∧
    nonQpuTargetCbits topo q0 (yBlindMulPost (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) ≤ 1450000 := by
  unfold yBlindMulPost
  have h1 := nonQpu_yBlindAddConst (n := n) topo q0 h (vec256ToTmp ybTmp_len k0Vec)
  let s1 := s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  have hcl : ∀ w ∈ ([ybCl0, ybCl1] : List Wire), topo.owner w = q0 := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h.ybCl0
    · exact h.ybCl1
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1 s1
    (castVec (by omega) kVec)).exists_eval
  have h2_m := nonQpuMeas_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd2.wires
  have h2_t := nonQpuTargetCbits_eq_zero_of_straightWires_qpu topo q0 ([ybCl0, ybCl1]) hcl _ hsd2.wires
  have hmem : ∀ ch ∈ split6_4 pointX, ch.2.length ≤ 5 := fun ch hch => by
    have := (split6_4_chunk_props pointX ch hch).1; omega
  have hlen : (split6_4 pointX).length ≤ 44 := by decide
  let s2 := s1 + 3330
  have h3 := nonQpu_yBlindChunksLoop (n := n) topo q0 h (split6_4 pointX) hmem s2
    (clNegModPOut s1)
  let s3 := s2 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have h4 := nonQpu_yBlindExactRSub (n := n) topo q0 h (castVec (show s ≤ s3 by omega) k0Vec)
  dsimp only [s1, s2, s3] at h2_m h2_t h3 h4
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_castStraight, nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_append, h2_m]
    have h3m : 859 * (split6_4 pointX).length ≤ 859 * 44 := Nat.mul_le_mul_left _ hlen
    omega
  · rw [nonQpuTargetCbits_castStraight]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl) le_rfl).trans ?_
    rw [h2_t]
    have h3t : 32500 * (split6_4 pointX).length ≤ 32500 * 44 := Nat.mul_le_mul_left _ hlen
    omega

/-! ### Fixup Backend (`compiledFixup16`, `compiledFixup17`, `fixupBackend`) Bounds -/

private theorem nonQpu_compiledFixup16 (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (data : List (MeasuredClear.ClearPort (2 ^ 16)))
    (cur : Nat) (rs : List (Fin cur)) (hrs : rs.length ≤ 6320) :
    nonQpuMeas topo q0 (compiledFixup16 data cur rs).prog ≤ 766 ∧
    nonQpuTargetCbits topo q0 (compiledFixup16 data cur rs).prog ≤ 60000 := by
  unfold compiledFixup16
  dsimp only [CatProg.append, CatProg.lit]
  have hlay : tree8_16.Layout rootWire fixPaths8_1355 := by
    unfold tree8_16; exact tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
  have hnodes : tree8_16.internalNodes = 255 := by
    unfold tree8_16
    have hn := tableAddressTree_nodes high8_16 0 1
    have hl : high8_16.length = 8 := by decide
    rw [hl] at hn; omega
  have hrm : MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355) = 255 := by
    rw [(MeasuredClear.recordUnary_counts tree8_16 rootWire fixPaths8_1355 hlay 0).1, hnodes]
  have hraw_m : nonQpuMeas topo q0 (rawFixup16 data cur rs) ≤ 510 := by
    unfold rawFixup16 MeasuredClear.fixupProgram8
    have hcur := nonQpuMeas_le_cursor topo q0 (MeasuredClear.fixupProgram8 data rs low8_1355 hot8_1355
      tree8_16 rootWire fixScratch_1355 fixPaths8_1355)
    unfold MeasuredClear.fixupProgram8 at hcur
    omega
  have hprep_add : AndGadget.added (literalProgram (n := 2 ^ 16) (s := cur)
      (MeasuredClear.hotPrepare8 low8_1355 hot8_1355)) ≤ 550 := by
    have hres := AndGadget.residue_literal_HPFree (n := 2 ^ 16) (s := cur) _
      (MeasuredClear.hotPrepare_hp8 low8_1355 hot8_1355)
    have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.hotPrepare_tCount8 low8_1355 hot8_1355
    simp only [ChallengeMigration.literalProgram_tCount] at he
    omega
  have herase_add : AndGadget.added (MeasuredClear.eraseNetwork (2 ^ 16)
      (MeasuredClear.hotNetwork8 low8_1355 hot8_1355)
      (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))) ≤ 550 := by
    have hres := MeasuredClear.eraseNetwork_residue (2 ^ 16) (MeasuredClear.hotNetwork8 low8_1355 hot8_1355)
      (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))
    have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.eraseNetwork_tCount (2 ^ 16) (MeasuredClear.hotNetwork8 low8_1355 hot8_1355)
      (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))
      (fun _ => false) (fun _ => false)
    omega
  have hlook_add : AndGadget.added (MeasuredClear.recordLookupProgram
      (MeasuredClear.phasePorts8 hot8_1355 (data.zip rs)) fixScratch_1355
      (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355) cur le_rfl) ≤ 255 := by
    exact (added_recordLookup_unary_le _ _ tree8_16 rootWire fixPaths8_1355 cur le_rfl).trans
      (le_of_eq hnodes)
  have hraw_add : nonQpuAdded topo q0 (rawFixup16 data cur rs) ≤ 1355 := by
    refine (nonQpuAdded_le_added topo q0 _).trans ?_
    unfold rawFixup16 MeasuredClear.fixupProgram8
    simp only [AndGadget.added_append, added_cmCastFinish]
    have ha1 := added_literalProgram_of_noCCX (n := 2 ^ 16) (s := cur)
      ((MeasuredClear.hotBank8 hot8_1355).map Gate.H) (fun g hg a b c => by
      simp only [List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; intro hc; cases hc)
    have ha2 := added_literalProgram_of_noCCX (n := 2 ^ 16)
      (s := cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))
      (Circuit.adjoint ((MeasuredClear.hotBank8 hot8_1355).map Gate.H)) (fun g hg a b c => by
      simp only [Circuit.adjoint, List.mem_map, List.mem_reverse] at hg
      obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hg; intro hc; cases hc)
    have ha3 := added_literalProgram_of_noCCX (n := 2 ^ 16)
      (s := cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355) +
        (MeasuredClear.hotNetwork8 low8_1355 hot8_1355).length)
      ([.X (hot8_1355 0)]) (fun g hg a b c => by
      simp only [List.mem_singleton] at hg; subst hg; intro hc; cases hc)
    omega
  have hlook_t : nonQpuTargetCbits topo q0 (MeasuredClear.recordLookupProgram
      (MeasuredClear.phasePorts8 hot8_1355 (data.zip rs)) fixScratch_1355
      (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355) cur le_rfl) ≤ 46025 := by
    have hrefs : ∀ p ∈ MeasuredClear.phasePorts8 hot8_1355 (data.zip rs), p.record ∈ rs := by
      intro p hp
      simp only [MeasuredClear.phasePorts8, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨item, hitem, i, rfl⟩ := hp
      exact (List.of_mem_zip hitem).2
    have h1 := nonQpuTargetCbits_recordLookup_le topo q0
      (MeasuredClear.phasePorts8 hot8_1355 (data.zip rs)) fixScratch_1355
      (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355) cur le_rfl rs hrefs
    have hq7 := h.numQpus_sub_one_le
    have hmul : (rs.length + MeasuredClear.recordMeasurements
        (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355)) * (topo.numQpus - 1) ≤
        (6320 + 255) * 7 := by
      rw [hrm]; exact Nat.mul_le_mul (by omega) hq7
    omega
  have herase_t : nonQpuTargetCbits topo q0 (MeasuredClear.eraseNetwork (2 ^ 16)
      (MeasuredClear.hotNetwork8 low8_1355 hot8_1355)
      (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))) ≤ 6000 := by
    refine (nonQpuTargetCbits_le_gateSlots topo q0 _).trans ?_
    rw [MeasuredClear.eraseNetwork_slots, MeasuredClear.hotNetwork_length8]; omega
  have hraw_t : nonQpuTargetCbits topo q0 (rawFixup16 data cur rs) ≤ 52025 := by
    unfold rawFixup16 MeasuredClear.fixupProgram8
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.zero_add]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.zero_add]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add le_rfl (nonQpuTargetCbits_append_le topo q0 _ _)).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.zero_add, nonQpuTargetCbits_cmCastFinish]
    refine (Nat.add_le_add le_rfl (nonQpuTargetCbits_append_le topo q0 _ _)).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.add_zero]
    omega
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_literalProgram, nonQpuMeas_literalProgram,
        nonQpuMeas_compileLower topo q0 qWire yWire h.qWire_owner]
    omega
  · refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.add_zero]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.zero_add]
    exact (nonQpuTargetCbits_compileLower_le topo q0 qWire yWire h.yWire_owner _ _ _).trans (by omega)

private theorem nonQpu_compiledFixup17 (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (data : List (MeasuredClear.ClearPort (2 ^ 17)))
    (cur : Nat) (rs : List (Fin cur)) (hrs : rs.length ≤ 6320) :
    nonQpuMeas topo q0 (compiledFixup17 data cur rs).prog ≤ 766 ∧
    nonQpuTargetCbits topo q0 (compiledFixup17 data cur rs).prog ≤ 60000 := by
  unfold compiledFixup17
  dsimp only [CatProg.append, CatProg.lit]
  have hlay : tree9_17.Layout rootWire fixPaths9_1355 := by
    unfold tree9_17; exact tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
  have hnodes : tree9_17.internalNodes = 255 := by
    unfold tree9_17
    have hn := tableAddressTree_nodes high9_17 0 1
    have hl : high9_17.length = 8 := by decide
    rw [hl] at hn; omega
  have hrm : MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355) = 255 := by
    rw [(MeasuredClear.recordUnary_counts tree9_17 rootWire fixPaths9_1355 hlay 0).1, hnodes]
  have hraw_m : nonQpuMeas topo q0 (rawFixup17 data cur rs) ≤ 766 := by
    unfold rawFixup17 MeasuredClear.fixupProgram9
    have hcur := nonQpuMeas_le_cursor topo q0 (MeasuredClear.fixupProgram9 data rs low9_1355 hot9_1355
      tree9_17 rootWire fixScratch_1355 fixPaths9_1355)
    unfold MeasuredClear.fixupProgram9 at hcur
    omega
  have hprep_add : AndGadget.added (literalProgram (n := 2 ^ 17) (s := cur)
      (MeasuredClear.hotPrepare9 low9_1355 hot9_1355)) ≤ 550 := by
    have hres := AndGadget.residue_literal_HPFree (n := 2 ^ 17) (s := cur) _
      (MeasuredClear.hotPrepare_hp9 low9_1355 hot9_1355)
    have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.hotPrepare_tCount9 low9_1355 hot9_1355
    simp only [ChallengeMigration.literalProgram_tCount] at he
    omega
  have herase_add : AndGadget.added (MeasuredClear.eraseNetwork (2 ^ 17)
      (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
      (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))) ≤ 550 := by
    have hres := MeasuredClear.eraseNetwork_residue (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
      (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))
    have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.eraseNetwork_tCount (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
      (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))
      (fun _ => false) (fun _ => false)
    omega
  have hlook_add : AndGadget.added (MeasuredClear.recordLookupProgram
      (MeasuredClear.phasePorts9 hot9_1355 (data.zip rs)) fixScratch_1355
      (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355) cur le_rfl) ≤ 255 := by
    exact (added_recordLookup_unary_le _ _ tree9_17 rootWire fixPaths9_1355 cur le_rfl).trans
      (le_of_eq hnodes)
  have hraw_add : nonQpuAdded topo q0 (rawFixup17 data cur rs) ≤ 1355 := by
    refine (nonQpuAdded_le_added topo q0 _).trans ?_
    unfold rawFixup17 MeasuredClear.fixupProgram9
    simp only [AndGadget.added_append, added_cmCastFinish]
    have ha1 := added_literalProgram_of_noCCX (n := 2 ^ 17) (s := cur)
      ((MeasuredClear.hotBank9 hot9_1355).map Gate.H) (fun g hg a b c => by
      simp only [List.mem_map] at hg; obtain ⟨_, _, rfl⟩ := hg; intro hc; cases hc)
    have ha2 := added_literalProgram_of_noCCX (n := 2 ^ 17)
      (s := cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))
      (Circuit.adjoint ((MeasuredClear.hotBank9 hot9_1355).map Gate.H)) (fun g hg a b c => by
      simp only [Circuit.adjoint, List.mem_map, List.mem_reverse] at hg
      obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hg; intro hc; cases hc)
    have ha3 := added_literalProgram_of_noCCX (n := 2 ^ 17)
      (s := cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355) +
        (MeasuredClear.hotNetwork9 low9_1355 hot9_1355).length)
      ([.X (hot9_1355 0)]) (fun g hg a b c => by
      simp only [List.mem_singleton] at hg; subst hg; intro hc; cases hc)
    omega
  have hlook_t : nonQpuTargetCbits topo q0 (MeasuredClear.recordLookupProgram
      (MeasuredClear.phasePorts9 hot9_1355 (data.zip rs)) fixScratch_1355
      (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355) cur le_rfl) ≤ 46025 := by
    have hrefs : ∀ p ∈ MeasuredClear.phasePorts9 hot9_1355 (data.zip rs), p.record ∈ rs := by
      intro p hp
      simp only [MeasuredClear.phasePorts9, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨item, hitem, i, rfl⟩ := hp
      exact (List.of_mem_zip hitem).2
    have h1 := nonQpuTargetCbits_recordLookup_le topo q0
      (MeasuredClear.phasePorts9 hot9_1355 (data.zip rs)) fixScratch_1355
      (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355) cur le_rfl rs hrefs
    have hq7 := h.numQpus_sub_one_le
    have hmul : (rs.length + MeasuredClear.recordMeasurements
        (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355)) * (topo.numQpus - 1) ≤
        (6320 + 255) * 7 := by
      rw [hrm]; exact Nat.mul_le_mul (by omega) hq7
    omega
  have herase_t : nonQpuTargetCbits topo q0 (MeasuredClear.eraseNetwork (2 ^ 17)
      (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
      (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))) ≤ 6000 := by
    refine (nonQpuTargetCbits_le_gateSlots topo q0 _).trans ?_
    rw [MeasuredClear.eraseNetwork_slots, MeasuredClear.hotNetwork_length9]; omega
  have hraw_t : nonQpuTargetCbits topo q0 (rawFixup17 data cur rs) ≤ 52025 := by
    unfold rawFixup17 MeasuredClear.fixupProgram9
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.zero_add]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.zero_add]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add le_rfl (nonQpuTargetCbits_append_le topo q0 _ _)).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.zero_add, nonQpuTargetCbits_cmCastFinish]
    refine (Nat.add_le_add le_rfl (nonQpuTargetCbits_append_le topo q0 _ _)).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.add_zero]
    omega
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_literalProgram, nonQpuMeas_literalProgram,
        nonQpuMeas_compileLower topo q0 qWire yWire h.qWire_owner]
    omega
  · refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.add_zero]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literalProgram, Nat.zero_add]
    exact (nonQpuTargetCbits_compileLower_le topo q0 qWire yWire h.yWire_owner _ _ _).trans (by omega)

private theorem nonQpu_fixupBackend (k : Nat) (hk : k = 16 ∨ k = 17)
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (cur : Nat) (rs : List (Fin cur)) (hrs : rs.length ≤ 6320) :
    nonQpuMeas topo q0 ((fixupBackend k hk).prog cur rs).prog ≤ 766 ∧
    nonQpuTargetCbits topo q0 ((fixupBackend k hk).prog cur rs).prog ≤ 60000 := by
  unfold fixupBackend
  rcases hk with rfl | rfl
  · simp only [↓reduceDIte]; exact nonQpu_compiledFixup16 topo q0 h _ cur rs hrs
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceDIte]
    exact nonQpu_compiledFixup17 topo q0 h _ cur rs hrs

/-! ### Full Window (`signedBodyCore1355`) & 27-Window Program (`fullProgram27Cat`) Bounds -/

private theorem nonQpu_bodyDet1355 (k : Nat) (hk : k = 16 ∨ k = 17)
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (s0 : Nat) (k1 k01 k2 k02 : ClVec 256 s0) :
    nonQpuMeas topo q0 (bodyDet1355 k hk s0 k1 k01 k2 k02) ≤ 910000 ∧
    nonQpuTargetCbits topo q0 (bodyDet1355 k hk s0 k1 k01 k2 k02) ≤ 10000000 := by
  unfold bodyDet1355
  dsimp only
  have hneg := lowQCondNegY_counts (signW k)
  have hpm := pmDivMulPhys_counts
  have hsq := lowQSquare_counts
  have hp1_m : nonQpuMeas topo q0 (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s0) ≤ 255 :=
    (nonQpuMeas_compileProgFixed_le topo q0 h _ _).trans (le_of_eq hneg.2)
  have hp1_t : nonQpuTargetCbits topo q0 (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s0) ≤ 2040 :=
    (nonQpuTargetCbits_compileProgFixed_le topo q0 h _ _).trans (by omega)
  have hp2 := nonQpu_loadRSubClear256 hk topo q0 h .x lowQXRSub (.inl rfl)
    (s0 + compileProgLen (lowQCondNegY (signW k)))
  have hp3 := nonQpu_loadRSubClear256 hk topo q0 h .y lowQYRSub (.inr rfl)
    (s0 + compileProgLen (lowQCondNegY (signW k)) + loadRSubLen k lowQXRSub)
  have hp4 := nonQpu_yBlindDivPre (n := 2 ^ k) topo q0 h
    (castVec (e := s0 + compileProgLen (lowQCondNegY (signW k)) + loadRSubLen k lowQXRSub + loadRSubLen k lowQYRSub) (by omega) k1)
    (castVec (e := s0 + compileProgLen (lowQCondNegY (signW k)) + loadRSubLen k lowQXRSub + loadRSubLen k lowQYRSub) (by omega) k01)
  have hp5_m : ∀ s', nonQpuMeas topo q0 (compileProgFixed (n := 2 ^ k) pmDivPhys s') ≤ 335934 := fun s' =>
    (nonQpuMeas_compileProgFixed_le topo q0 h pmDivPhys s').trans (le_of_eq hpm.2.1)
  have hp5_t : ∀ s', nonQpuTargetCbits topo q0 (compileProgFixed (n := 2 ^ k) pmDivPhys s') ≤ 2942930 := fun s' =>
    (nonQpuTargetCbits_compileProgFixed_le topo q0 h pmDivPhys s').trans (by omega)
  have hp6 : ∀ s' (v : ClVec 256 s'),
      nonQpuMeas topo q0 (yBlindExactRSub (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len v) ≤ 767 ∧
      nonQpuTargetCbits topo q0 (yBlindExactRSub (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len v) ≤ 6700 :=
    fun _ v => nonQpu_yBlindExactRSub (n := 2 ^ k) topo q0 h v
  have hp7_m : ∀ s', nonQpuMeas topo q0 (compileProgFixed (n := 2 ^ k) lowQSquare s') ≤ 100916 := fun s' =>
    (nonQpuMeas_compileProgFixed_le topo q0 h lowQSquare s').trans (le_of_eq hsq.2)
  have hp7_t : ∀ s', nonQpuTargetCbits topo q0 (compileProgFixed (n := 2 ^ k) lowQSquare s') ≤ 807846 := fun s' =>
    (nonQpuTargetCbits_compileProgFixed_le topo q0 h lowQSquare s').trans (by omega)
  have hp8 : ∀ s', nonQpuMeas topo q0 (loadRSubClear256 hk .tripleX lowQXRSub s') ≤ 2031 ∧
      nonQpuTargetCbits topo q0 (loadRSubClear256 hk .tripleX lowQXRSub s') ≤ 7500 :=
    fun s' => nonQpu_loadRSubClear256 hk topo q0 h .tripleX lowQXRSub (.inl rfl) s'
  have hp10_m : ∀ s', nonQpuMeas topo q0 (compileProgFixed (n := 2 ^ k) pmMulPhys s') ≤ 335934 := fun s' =>
    (nonQpuMeas_compileProgFixed_le topo q0 h pmMulPhys s').trans (le_of_eq hpm.2.2.2)
  have hp10_t : ∀ s', nonQpuTargetCbits topo q0 (compileProgFixed (n := 2 ^ k) pmMulPhys s') ≤ 2942930 := fun s' =>
    (nonQpuTargetCbits_compileProgFixed_le topo q0 h pmMulPhys s').trans (by omega)
  have hp11 : ∀ s' (v1 v2 : ClVec 256 s'),
      nonQpuMeas topo q0 (yBlindMulPost (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len v1 v2) ≤ 40000 ∧
      nonQpuTargetCbits topo q0 (yBlindMulPost (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len v1 v2) ≤ 1450000 :=
    fun _ v1 v2 => nonQpu_yBlindMulPost (n := 2 ^ k) topo q0 h v1 v2
  have hp12 : ∀ s', nonQpuMeas topo q0 (loadRSubClear256 hk .x lowQXRSub s') ≤ 2031 ∧
      nonQpuTargetCbits topo q0 (loadRSubClear256 hk .x lowQXRSub s') ≤ 7500 :=
    fun s' => nonQpu_loadRSubClear256 hk topo q0 h .x lowQXRSub (.inl rfl) s'
  have hp13 : ∀ s', nonQpuMeas topo q0 (loadRSubClear256 hk .y lowQYRSub s') ≤ 2031 ∧
      nonQpuTargetCbits topo q0 (loadRSubClear256 hk .y lowQYRSub s') ≤ 7500 :=
    fun s' => nonQpu_loadRSubClear256 hk topo q0 h .y lowQYRSub (.inr rfl) s'
  have hp14 : ∀ s' (rs : List (Fin s')), rs.length ≤ 6320 →
      nonQpuMeas topo q0 (castStraight ((fixupBackend k hk).finish_eq s' rs) ((fixupBackend k hk).prog s' rs).prog) ≤ 766 ∧
      nonQpuTargetCbits topo q0 (castStraight ((fixupBackend k hk).finish_eq s' rs) ((fixupBackend k hk).prog s' rs).prog) ≤ 60000 := by
    intro s' rs hrs
    rw [nonQpuMeas_castStraight, nonQpuTargetCbits_castStraight]
    exact nonQpu_fixupBackend k hk topo q0 h s' rs hrs
  have hp15 : ∀ s',
      nonQpuMeas topo q0 (((Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).append
        (compileProgFixed (lowQCondNegY (signW k)) s')).append (.gate (.literal (.X (signW k))) .done)) ≤ 255 ∧
      nonQpuTargetCbits topo q0 (((Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).append
        (compileProgFixed (lowQCondNegY (signW k)) s')).append (.gate (.literal (.X (signW k))) .done)) ≤ 2040 := by
    intro s'
    refine ⟨?_, ?_⟩
    · rw [nonQpuMeas_append, nonQpuMeas_append]
      change 0 + nonQpuMeas topo q0 (compileProgFixed (lowQCondNegY (signW k)) s') + 0 ≤ 255
      have h1 := nonQpuMeas_compileProgFixed_le (n := 2 ^ k) topo q0 h (lowQCondNegY (signW k)) s'
      omega
    · have hx0 : ∀ s'', nonQpuTargetCbits topo q0 (Straight.gate (n := 2 ^ k) (start := s'')
          (.literal (.X (signW k))) .done) = 0 := fun _ => rfl
      have h1 : nonQpuTargetCbits topo q0 (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s') ≤ 2040 :=
        (nonQpuTargetCbits_compileProgFixed_le (n := 2 ^ k) topo q0 h (lowQCondNegY (signW k)) s').trans (by omega)
      exact (nonQpuTargetCbits_append_le_add
        (nonQpuTargetCbits_append_le_add (le_of_eq (hx0 s')) h1) (le_of_eq (hx0 _))).trans (by omega)
  have hrefs : ∀ {s13 a1 a2 a3 a4 a5} (h1 : a1 + loadRSubLen k lowQXRSub ≤ s13)
      (h2 : a2 + loadRSubLen k lowQYRSub ≤ s13) (h3 : a3 + loadRSubLen k lowQXRSub ≤ s13)
      (h4 : a4 + loadRSubLen k lowQXRSub ≤ s13) (h5 : a5 + loadRSubLen k lowQYRSub ≤ s13),
      (loadRSubRefs k lowQXRSub a1 s13 h1 ++
       loadRSubRefs k lowQYRSub a2 s13 h2 ++
       loadRSubRefs k lowQXRSub a3 s13 h3 ++
       loadRSubRefs k lowQXRSub a4 s13 h4 ++
       loadRSubRefs k lowQYRSub a5 s13 h5).length ≤ 6320 := by
    intros; simp only [List.length_append, loadRSubRefs_len]; decide
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_castStraight]
    refine (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add
      (nonQpuMeas_append_le_add hp1_m hp2.1) hp3.1) hp4.1) (hp5_m _)) (hp6 _ _).1) (hp7_m _))
      (hp8 _).1) (hp6 _ _).1) (hp10_m _)) (hp11 _ _ _).1) (hp12 _).1) (hp13 _).1)
      (hp14 _ _ (hrefs _ _ _ _ _)).1) (hp15 _).1).trans (by decide)
  · rw [nonQpuTargetCbits_castStraight]
    refine (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add
      (nonQpuTargetCbits_append_le_add hp1_t hp2.2) hp3.2) hp4.2) (hp5_t _)) (hp6 _ _).2) (hp7_t _))
      (hp8 _).2) (hp6 _ _).2) (hp10_t _)) (hp11 _ _ _).2) (hp12 _).2) (hp13 _).2)
      (hp14 _ _ (hrefs _ _ _ _ _)).2) (hp15 _).2).trans (by decide)

private theorem nonQpu_signedBodyCore1355 (k : Nat) (hk : k = 16 ∨ k = 17)
    (topo : DistTopology) (q0 : Fin topo.numQpus) (h : HubQpuAssumptions topo q0)
    (start : Nat) :
    nonQpuMeas topo q0 (signedBodyCore1355 k hk start) ≤ 910000 ∧
    nonQpuTargetCbits topo q0 (signedBodyCore1355 k hk start) ≤ 10000000 := by
  unfold signedBodyCore1355 signedBodyDet1355
  dsimp only
  have hsamp_m := nonQpuMeas_sampleUniformBits_eq_zero (n := 2 ^ k) topo q0 ybCl0 h.ybCl0 1024 start
  have hsamp_t := nonQpuTargetCbits_sampleUniformBits (n := 2 ^ k) topo q0 ybCl0 1024 start
  have hdet := nonQpu_bodyDet1355 k hk topo q0 h (start + 1024)
    (slotVec 256 start 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 256) 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 512) 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 768) 0 1 (start + 1024) (fun i => by omega))
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_cmCastFinish, nonQpuMeas_append, hsamp_m, Nat.zero_add,
        nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_literalProgram, nonQpuMeas_literalProgram]
    omega
  · rw [nonQpuTargetCbits_cmCastFinish]
    exact (nonQpuTargetCbits_append_le_add (le_of_eq hsamp_t)
      (nonQpuTargetCbits_append_le_add
        (nonQpuTargetCbits_append_le_add (le_of_eq (nonQpuTargetCbits_literalProgram topo q0 _)) hdet.2)
        (le_of_eq (nonQpuTargetCbits_literalProgram topo q0 _)))).trans (by omega)

private theorem nonQpu_bodyCatWin27 (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (d : Digit27) (start : Nat) :
    nonQpuMeas topo q0 ((bodyCatWin27 d).program start) ≤ 910000 ∧
    nonQpuTargetCbits topo q0 ((bodyCatWin27 d).program start) ≤ 10000000 := by
  unfold bodyCatWin27
  dsimp only
  rw [nonQpuMeas_cmCastFinish, nonQpuMeas_reindex,
      nonQpuTargetCbits_cmCastFinish, nonQpuTargetCbits_reindex]
  exact nonQpu_signedBodyCore1355 d.k d.hk topo q0 h start

private theorem nonQpu_leftHeadCatWin27 (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (start : Nat) :
    nonQpuMeas topo q0 (leftHeadCatWin27.program start) ≤ 910000 ∧
    nonQpuTargetCbits topo q0 (leftHeadCatWin27.program start) ≤ 10000000 := by
  unfold leftHeadCatWin27 bodyCatWin27
  dsimp only
  have hb := nonQpu_signedBodyCore1355 leftHeadDigit27.k leftHeadDigit27.hk topo q0 h start
  have hs_m : nonQpuMeas topo q0 (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := start) (SineCircuit.sineFromPlus top10Bank))) = 0 := by
    rw [nonQpuMeas_conditionalCatalyst, nonQpuMeas_literalProgram]
  have hs_t : nonQpuTargetCbits topo q0 (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := start) (SineCircuit.sineFromPlus top10Bank))) = 0 := by
    have h1 := nonQpuTargetCbits_conditionalCatalyst_le topo q0 1 (h.lo 1 (by decide))
      (literalProgram (n := 1966080) (s := start) (SineCircuit.sineFromPlus top10Bank))
    rw [nonQpuTargetCbits_literalProgram] at h1
    omega
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_append, hs_m, Nat.zero_add, nonQpuMeas_cmCastFinish, nonQpuMeas_reindex]
    exact hb.1
  · refine (nonQpuTargetCbits_append_le_add (le_of_eq hs_t) (bq := 10000000) ?_).trans (by omega)
    rw [nonQpuTargetCbits_cmCastFinish, nonQpuTargetCbits_reindex]
    exact hb.2

private theorem nonQpu_rightHeadCatWin27 (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (start : Nat) :
    nonQpuMeas topo q0 (rightHeadCatWin27.program start) ≤ 910000 ∧
    nonQpuTargetCbits topo q0 (rightHeadCatWin27.program start) ≤ 10000000 := by
  unfold rightHeadCatWin27 bodyCatWin27
  dsimp only
  have hb := nonQpu_signedBodyCore1355 rightHeadDigit27.k rightHeadDigit27.hk topo q0 h start
  have hs_m : nonQpuMeas topo q0 (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := start) (SineCircuit.sineFromPlus top10Bank))) = 0 := by
    rw [nonQpuMeas_conditionalCatalyst, nonQpuMeas_literalProgram]
  have hs_t : nonQpuTargetCbits topo q0 (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := start) (SineCircuit.sineFromPlus top10Bank))) = 0 := by
    have h1 := nonQpuTargetCbits_conditionalCatalyst_le topo q0 1 (h.lo 1 (by decide))
      (literalProgram (n := 1966080) (s := start) (SineCircuit.sineFromPlus top10Bank))
    rw [nonQpuTargetCbits_literalProgram] at h1
    omega
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_append, hs_m, Nat.zero_add, nonQpuMeas_cmCastFinish, nonQpuMeas_reindex]
    exact hb.1
  · refine (nonQpuTargetCbits_append_le_add (le_of_eq hs_t) (bq := 10000000) ?_).trans (by omega)
    rw [nonQpuTargetCbits_cmCastFinish, nonQpuTargetCbits_reindex]
    exact hb.2

private theorem nonQpu_axisCat {n : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (y : Wire) (hy : topo.owner y = q0) (ws : List (Single.Window n))
    (bm bt : Nat)
    (hw : ∀ w ∈ ws, (∀ u ∈ w.wires, topo.owner u = q0) ∧
      (∀ s, nonQpuMeas topo q0 (w.program s) ≤ bm ∧ nonQpuTargetCbits topo q0 (w.program s) ≤ bt)) :
    ∀ (start : Nat) (prior : List (Fin start)),
      nonQpuMeas topo q0 (CatAxis.axisCat y ws start prior) ≤ ws.length * bm ∧
      nonQpuTargetCbits topo q0 (CatAxis.axisCat y ws start prior) ≤ ws.length * bt := by
  induction ws with
  | nil =>
    intro _ _
    unfold CatAxis.axisCat
    simp [nonQpuMeas, nonQpuTargetCbits, nonQpuTargetMsgs]
  | cons w ws ih =>
    intro start prior
    unfold CatAxis.axisCat
    have hcur := hw w List.mem_cons_self
    have hrest := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      (start + w.count + w.wires.length) (Single.nextPrior w.count w.wires.length prior)
    have hfou_m : nonQpuMeas topo q0 (ConditionalCatalyst.compile y
        (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))) = 0 := by
      rw [nonQpuMeas_conditionalCatalyst]
      exact nonQpuMeas_fourierProgram_eq_zero n topo q0 .inverse w.wires hcur.1 _ _
    have hfou_t : nonQpuTargetCbits topo q0 (ConditionalCatalyst.compile y
        (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))) = 0 := by
      have h1 := nonQpuTargetCbits_conditionalCatalyst_le topo q0 y hy
        (fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior))
      rw [nonQpuTargetCbits_fourierProgram_eq_zero n topo q0 .inverse w.wires hcur.1 _ _] at h1
      omega
    have hprog := hcur.2 start
    refine ⟨?_, ?_⟩
    · rw [nonQpuMeas_cmCastFinish, nonQpuMeas_append, nonQpuMeas_append,
          nonQpuMeas_prepareOuterBank, nonQpuMeas_cmCastFinish, hfou_m]
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · rw [nonQpuTargetCbits_cmCastFinish]
      refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
      rw [nonQpuTargetCbits_prepareOuterBank]
      refine (Nat.add_le_add le_rfl (nonQpuTargetCbits_append_le topo q0 _ _)).trans ?_
      rw [nonQpuTargetCbits_cmCastFinish, hfou_t]
      simp only [List.length_cons, Nat.succ_mul]
      omega

private theorem bankW_owner (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (k : Nat) (hk : k = 16 ∨ k = 17) :
    ∀ u ∈ (bankW k).reverse, topo.owner u = q0 := by
  intro u hu
  rw [List.mem_reverse, bankW, List.mem_range'_1] at hu
  rcases hk with rfl | rfl <;> exact h.ctrl u (by omega) (by omega)

private theorem nonQpu_leftWins27Cat (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (start : Nat) (prior : List (Fin start)) :
    nonQpuMeas topo q0 (CatAxis.axisCat 1 leftWins27Cat start prior) ≤ 15 * 910000 ∧
    nonQpuTargetCbits topo q0 (CatAxis.axisCat 1 leftWins27Cat start prior) ≤ 15 * 10000000 := by
  have hlen : leftWins27Cat.length = 15 := by
    simp [leftWins27Cat, leftTailDigits27]
  have h1 := nonQpu_axisCat topo q0 1 (h.lo 1 (by decide)) leftWins27Cat 910000 10000000
    (fun w hw => by
      simp only [leftWins27Cat, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨d, _, rfl⟩
      · refine ⟨?_, nonQpu_leftHeadCatWin27 topo q0 h⟩
        unfold leftHeadCatWin27; exact bankW_owner topo q0 h 16 (.inl rfl)
      · refine ⟨?_, nonQpu_bodyCatWin27 topo q0 h d⟩
        unfold bodyCatWin27; exact bankW_owner topo q0 h d.k d.hk)
    start prior
  rwa [hlen] at h1

private theorem nonQpu_rightWins27Cat (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) (start : Nat) (prior : List (Fin start)) :
    nonQpuMeas topo q0 (CatAxis.axisCat 1 rightWins27Cat start prior) ≤ 12 * 910000 ∧
    nonQpuTargetCbits topo q0 (CatAxis.axisCat 1 rightWins27Cat start prior) ≤ 12 * 10000000 := by
  have hlen : rightWins27Cat.length = 12 := by
    simp [rightWins27Cat, rightTailDigits27]
  have h1 := nonQpu_axisCat topo q0 1 (h.lo 1 (by decide)) rightWins27Cat 910000 10000000
    (fun w hw => by
      simp only [rightWins27Cat, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨d, _, rfl⟩
      · refine ⟨?_, nonQpu_rightHeadCatWin27 topo q0 h⟩
        unfold rightHeadCatWin27; exact bankW_owner topo q0 h 16 (.inl rfl)
      · refine ⟨?_, nonQpu_bodyCatWin27 topo q0 h d⟩
        unfold bodyCatWin27; exact bankW_owner topo q0 h d.k d.hk)
    start prior
  rwa [hlen] at h1

theorem nonQpu_fullProgram27Cat (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) :
    nonQpuMeas topo q0 fullProgram27Cat ≤ 25000000 ∧
    nonQpuTargetCbits topo q0 fullProgram27Cat ≤ 275000000 := by
  unfold fullProgram27Cat program27Cat
  have hr0 := nonQpu_r0Prepare (n := 1966080) topo q0 h 0
  have hL := nonQpu_leftWins27Cat topo q0 h (0 + r0TotalLen) List.nil
  have hR := nonQpu_rightWins27Cat topo q0 h (0 + r0TotalLen + Single.axisCount leftWins27Cat) List.nil
  have hres_w : ∀ w ∈ resetWires1355, topo.owner w = q0 := fun w hw => by
    simp only [resetWires1355, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact h.lo _ (by decide)
  have hres_m := nonQpuMeas_resetProgram_eq_zero 1966080 topo q0 resetWires1355 hres_w
    (0 + r0TotalLen + Single.axisCount leftWins27Cat + Single.axisCount rightWins27Cat)
  have hres_t := nonQpuTargetCbits_resetProgram 1966080 topo q0 resetWires1355
    (0 + r0TotalLen + Single.axisCount leftWins27Cat + Single.axisCount rightWins27Cat)
  have hread := nonQpu_readout27Cat topo q0 h
  refine ⟨?_, ?_⟩
  · rw [nonQpuMeas_append, nonQpuMeas_literals, nonQpuMeas_cmCastFinish,
        nonQpuMeas_append, nonQpuMeas_append, nonQpuMeas_append,
        hr0.1, hres_m, hread.1]
    omega
  · refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [nonQpuTargetCbits_literals, nonQpuTargetCbits_cmCastFinish, hread.2, Nat.add_zero]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    rw [hres_t, Nat.add_zero]
    refine (nonQpuTargetCbits_append_le topo q0 _ _).trans ?_
    refine (Nat.add_le_add (nonQpuTargetCbits_append_le topo q0 _ _) le_rfl).trans ?_
    omega

/-! ## Section 4. Final Exported Bounds on `Schedule27Actual.entry.program` -/

theorem nonQpuMeas_entry27_le (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) :
    nonQpuMeas topo q0 Schedule27Actual.entry.program ≤ 25000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  rw [nonQpuMeas_reindex, nonQpuMeas_specialize, nonQpuMeas_reindex,
      nonQpuMeas_trim, nonQpuMeas_reindex]
  exact (nonQpu_fullProgram27Cat topo q0 h).1

theorem nonQpuTargetCbits_entry27_le (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) :
    nonQpuTargetCbits topo q0 Schedule27Actual.entry.program ≤ 275000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  rw [nonQpuTargetCbits_reindex, nonQpuTargetCbits_specialize, nonQpuTargetCbits_reindex]
  refine (nonQpuTargetCbits_trim_le topo q0 21 _).trans ?_
  rw [nonQpuTargetCbits_reindex]
  exact (nonQpu_fullProgram27Cat topo q0 h).2

/-- Main tight intrinsic cross-QPU classical-bit bound for `Schedule27Actual.entry.program`:
at most **`300,000,000`** distinct cross-QPU classical messages under any `≤ 8`-QPU topology
with hub QPU `q0` satisfying `HubQpuAssumptions`. -/
theorem straightCrossCbits_entry27_le (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : HubQpuAssumptions topo q0) :
    straightCrossCbits topo Fin.elim0 Schedule27Actual.entry.program ≤ 300000000 := by
  have hdecomp := straightCrossCbits_le_nonQpu topo q0 Schedule27Actual.entry.program
  have hm := nonQpuMeas_entry27_le topo q0 h
  have ht := nonQpuTargetCbits_entry27_le topo q0 h
  omega

end
end ShorECDLP.Entrant.CbitsBounds
