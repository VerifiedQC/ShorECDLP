import ShorECDLP.Submission.«2607_13816».Challenge.B1Resources
import ShorECDLP.Submission.«2607_13816».Challenge.B1Window
import ShorECDLP.Submission.«2607_13816».Challenge.RoundReset
import ShorECDLP.Submission.«2607_13816».Challenge.Support

/-!
# B1's zero-branch lemma

R0 composes rounds only from branches that return the zero state to a multiple of itself
(`actualRoundSource_zero_branch`, used by `actualCompiledRepeat_retry_mass`,
`Challenge/RoundReset.lean`). This file proves the same for B1's round
(`research/notes/B1.3.md` §5, review-B1.0 N3), in three steps:

1. the reset wires `resetWires` are clean after the reset (`b1RoundTail_clean`);
2. the zero-divisor flag 837, which the reset omits, is clean on every branch. B1's windows keep
   `BatchedPointReady` on every valid input (B1.3), `BatchedPointReady` contains `s 837 = false`, and
   the tail never touches 837 (`b1RoundTail_zeroFlag`). R0's `streamBlockContinuation_supported` is
   generalized from `BatchedWindowValid` to any bank-stable predicate for this
   (`streamBlockContinuation_supportedOf`);
3. every other wire lies outside the round's support `837 :: resetWires`
   (`b1OuterPlan_round_support`, B1.4), so it keeps its initial value.

Unlike R0, no hypothesis `Q ≠ 0` is needed: B1's windows are coherent on `BatchedPointReady` for
every key (`b1OddSource_coherent`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
attribute [local irreducible] streamAddress fourierOutcomes fourierBranch Quantum.run b1FirstSource
  b1OddSource b1OuterPlan b1Window actualFirstWindow

private theorem b1z_smul_support {V : BasisState → Prop} (c : ℂ) {ψ : State}
    (h : SupportedOn V ψ) : SupportedOn V (c • ψ) := by
  intro s hs
  apply h s
  intro he
  exact hs (by simp [he])

/-- R0's `streamBlockContinuation_supported` with any bank-stable predicate `U` after the call,
in place of `BatchedWindowValid`. -/
theorem streamBlockContinuation_supportedOf {V U W : BasisState → Prop} (hU : BankStable U)
    (call : AdaptiveCircuit) (prior : List Bool) (next : List Bool → Instrument)
    (hcall : ∀ b ∈ call.run, ∀ ψ, SupportedOn V ψ → SupportedOn U (b.kraus ψ))
    (hnext : ∀ bits b, b ∈ next bits → ∀ ψ, SupportedOn U ψ → SupportedOn W (b.kraus ψ))
    (ψ : State) (hψ : SupportedOn V (Quantum.run (streamAddress.map Gate.H) ψ))
    (b : InstrumentBranch) (hb : b ∈ streamBlockContinuation call prior next) :
    SupportedOn W (b.kraus ψ) := by
  rw [streamBlockContinuation_eq] at hb
  have hu : (AdaptiveCircuit.unitary (streamAddress.map Gate.H) .done).run =
      [⟨List.nil, Quantum.run (streamAddress.map Gate.H)⟩] := AdaptiveCircuit.run_unitary_done _
  rw [hu] at hb
  simp only [Instrument.seq, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
  obtain ⟨bc, hbc, rfl⟩ := List.mem_map.mp hb
  obtain ⟨c, hc, hmap⟩ := List.mem_flatMap.mp hbc
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmap
  rw [fourierContinuationInstrument] at hf
  obtain ⟨bits, hbits, hfm⟩ := List.mem_flatMap.mp hf
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hfm
  change SupportedOn W (d.kraus (fourierBranch .inverse streamAddress.reverse prior bits
    (c.kraus (Quantum.run (streamAddress.map Gate.H) ψ))))
  exact hnext bits d hd _ (bankStable_fourierBranch hU .inverse streamAddress.reverse
    (fun w hw => List.mem_reverse.mp hw) prior bits _ (hcall c hc _ hψ))

/-- Along one axis of B1's addition windows, `BatchedPointReady` is kept on every branch. -/
theorem b1SourceAxis_supported (Q : Point) (ws : List OddWindow) (prior : List Bool)
    (next : List Bool → Instrument) (W : BasisState → Prop)
    (hnext : ∀ bits b, b ∈ next bits → ∀ ψ, SupportedOn BatchedPointReady ψ →
      SupportedOn W (b.kraus ψ))
    (ψ : State) (hψ : SupportedOn BatchedPointReady ψ)
    (b : InstrumentBranch) (hb : b ∈ selectedSourceAxis (b1OddSource Q) ws prior next) :
    SupportedOn W (b.kraus ψ) := by
  induction ws generalizing prior ψ b with
  | nil => exact hnext prior b hb ψ hψ
  | cons w ws ih =>
    apply streamBlockContinuation_supportedOf (V := BatchedPointReady) (U := BatchedPointReady)
      (W := W) batchedPointReady_bankStable (b1OddSource Q w) prior _ ?_ ?_ ψ
      (bankStable_prepare batchedPointReady_bankStable _ (fun _ h => h) ψ hψ) b hb
    · intro c hc φ hφ
      obtain ⟨a, ha⟩ := (b1OddSource_coherent Q w).branch_coefficient c hc
      rw [ha.on_supported hφ]
      exact b1z_smul_support a (lmapDomain_supported (b1WindowState_ready Q w) φ hφ)
    · intro bits c hc φ hφ
      exact ih _ φ hφ c hc

/-- B1's first window and both axes, from a `FirstWindowInput` state. -/
theorem b1SourceTwoAxes_supported (Q : Point) (left right : List OddWindow)
    (next : List Bool → List Bool → Instrument) (W : BasisState → Prop)
    (hnext : ∀ lhs rhs b, b ∈ next lhs rhs → ∀ ψ,
      SupportedOn BatchedPointReady ψ → SupportedOn W (b.kraus ψ))
    (ψ : State) (hψ : SupportedOn FirstWindowInput ψ) (b : InstrumentBranch)
    (hb : b ∈ selectedSourceTwoAxes b1FirstSource (b1OddSource Q) left right next) :
    SupportedOn W (b.kraus ψ) := by
  apply streamBlockContinuation_supportedOf (V := FirstWindowInput) (U := BatchedPointReady)
    (W := W) batchedPointReady_bankStable b1FirstSource List.nil _ ?_ ?_ ψ
    (firstWindowInput_prepare _ (fun _ h => h) ψ hψ) b hb
  · intro c hc φ hφ
    obtain ⟨a, ha⟩ := b1FirstSource_coherent_input.branch_coefficient c hc
    rw [ha.on_supported hφ]
    exact b1z_smul_support a (lmapDomain_supported b1FirstWindowState_ready φ hφ)
  · intro bits c hc φ hφ
    apply b1SourceAxis_supported Q left bits.reverse _ W ?_ φ hφ c hc
    intro lhs d hd χ hχ
    exact b1SourceAxis_supported Q right List.nil _ W (hnext lhs) χ hχ d hd

/-! ## The round tail: the control toggle and the reset of `resetWires` -/

/-- Step 1: the reset wires are clean after the tail. -/
theorem b1RoundTail_clean (b : InstrumentBranch)
    (hb : b ∈ (AdaptiveCircuit.unitary [.X 836]
      (measureResetWithCorrection resetWires (fun _ => []))).run) (ψ : State) :
    SupportedOn (Clean resetWires) (b.kraus ψ) := by
  rw [AdaptiveCircuit.run] at hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact resetRegister_clean _ resetWires_nodup c hc _

/-- Step 2's tail half: the tail keeps the flag 837 that `BatchedPointReady` clears. -/
theorem b1RoundTail_zeroFlag (b : InstrumentBranch)
    (hb : b ∈ (AdaptiveCircuit.unitary [.X 836]
      (measureResetWithCorrection resetWires (fun _ => []))).run)
    (ψ : State) (hψ : SupportedOn BatchedPointReady ψ) :
    SupportedOn (fun s => s 837 = false) (b.kraus ψ) := by
  refine AdaptiveCircuit.branch_frame _ 837 false ?_ b hb ψ ?_
  · simp only [AdaptiveCircuit.wires, List.mem_append, not_or]
    constructor
    · simp [circuitWires, gateWires]
    · intro h
      exact resetWires_avoids_837 (resetRegister_support _ h)
  · intro s hs
    exact (hψ s hs).1.1.2.1

/-! ## The round source -/

/-- Every branch of B1's round source, run on the zero state, lands where the tail's invariant
`W` holds, provided the tail maps `BatchedPointReady` states into `W`. -/
theorem b1RoundSource_supported (Q : Point) (W : BasisState → Prop)
    (htail : ∀ b ∈ (AdaptiveCircuit.unitary [.X 836]
      (measureResetWithCorrection resetWires (fun _ => []))).run,
        ∀ ψ, SupportedOn BatchedPointReady ψ → SupportedOn W (b.kraus ψ))
    (b : InstrumentBranch) (hb : b ∈ (b1RoundSource Q).run) :
    SupportedOn W (b.kraus (ket zeroBasisState)) := by
  rw [b1RoundSource, sourceOuterRound_streamAxis, b1LeftSources_indices,
    b1RightSources_indices] at hb
  rw [AdaptiveCircuit.run, ← selectedSourceTwoAxes_constant] at hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  have hx : Quantum.run [.X 836] (ket zeroBasisState) = ket (zeroBasisState[836 ↦ true]) := by
    simp [Quantum.run, applyGate_ket, onKet, zeroBasisState]
  change SupportedOn W (c.kraus (Quantum.run [.X 836] (ket zeroBasisState)))
  rw [hx]
  exact b1SourceTwoAxes_supported Q leftOddIndices rightOddIndices _ W
    (fun _ _ => htail) _ (supportedOn_ket _ _ firstWindowInput_start) c hc

/-- Step 2: the zero-divisor flag 837 is clean on every branch of B1's round. -/
theorem b1RoundSource_zeroFlag (Q : Point) (b : InstrumentBranch)
    (hb : b ∈ (b1RoundSource Q).run) :
    SupportedOn (fun s => s 837 = false) (b.kraus (ket zeroBasisState)) :=
  b1RoundSource_supported Q _ b1RoundTail_zeroFlag b hb

theorem b1RoundSource_clean (Q : Point) (b : InstrumentBranch)
    (hb : b ∈ (b1RoundSource Q).run) :
    SupportedOn (Clean resetWires) (b.kraus (ket zeroBasisState)) :=
  b1RoundSource_supported Q _ (fun c hc ψ _ => b1RoundTail_clean c hc ψ) b hb

/-! ## The zero branch -/

/-- Steps 1–3 together: every branch of the compiled B1 round maps the zero state into its own
span. -/
theorem b1CompiledRound_zero_support (Q : Point) (hQ : order • Q = 0) (start : Nat)
    (history : Fin start → Bool) (b : InstrumentBranch)
    (hb : b ∈ ((b1OuterPlan.round start).instantiate (readConstant b1CoefficientAt Q)
      history).run) :
    SupportedOn (fun s => s = zeroBasisState) (b.kraus (ket zeroBasisState)) := by
  have hb' := hb
  rw [b1OuterPlan_round_run Q hQ start history] at hb'
  intro s hs
  funext w
  by_cases hw : w ∈ resetWires
  · exact b1RoundSource_clean Q b hb' s hs w hw
  · by_cases he : w = 837
    · subst w
      exact b1RoundSource_zeroFlag Q b hb' s hs
    · exact AdaptiveCircuit.branch_frame _ w false
        (fun h => (List.mem_cons.mp (b1OuterPlan_round_support _ start history h)).elim he hw)
        b hb (ket zeroBasisState) (supportedOn_ket _ _ rfl) s hs

theorem b1CompiledRound_zero_branch (Q : Point) (hQ : order • Q = 0) (start : Nat)
    (history : Fin start → Bool) (b : InstrumentBranch)
    (hb : b ∈ ((b1OuterPlan.round start).instantiate (readConstant b1CoefficientAt Q)
      history).run) :
    b.kraus (ket zeroBasisState) =
      (b.kraus (ket zeroBasisState)) zeroBasisState • ket zeroBasisState :=
  supportedZero_scalar _ (b1CompiledRound_zero_support Q hQ start history b hb)

/-- **B1's zero-branch lemma**: the analogue of R0's `actualRoundSource_zero_branch`, without
`Q ≠ 0`. -/
theorem b1RoundSource_zero_branch (Q : Point) (hQ : order • Q = 0) (b : InstrumentBranch)
    (hb : b ∈ (b1RoundSource Q).run) :
    b.kraus (ket zeroBasisState) =
      (b.kraus (ket zeroBasisState)) zeroBasisState • ket zeroBasisState := by
  apply b1CompiledRound_zero_branch Q hQ 0 Fin.elim0 b
  rwa [b1OuterPlan_round_run Q hQ]

/-- The round's branch masses sum to one (from `b1OuterPlan_round_wellFormed`). -/
theorem b1RoundSource_total (Q : Point) (hQ : order • Q = 0) :
    (b1RoundSource Q).run.bornMass (ket zeroBasisState) = 1 := by
  rw [← b1OuterPlan_round_run Q hQ 0 Fin.elim0]
  exact AdaptiveCircuit.run_bornMass_eq_one _
    (Straight.instantiate_wellFormed _ _ _ (b1OuterPlan_round_wellFormed 0)) _ (normSq_ket _)

/-- Non-vacuity of the branch hypotheses: B1's round has at least one branch, for instance with
the generator as key (`b1RoundSource_run_ne_nil G generator_nsmul_eq_zero`). -/
theorem b1RoundSource_run_ne_nil (Q : Point) (hQ : order • Q = 0) : (b1RoundSource Q).run ≠ [] := by
  intro h
  have ht := b1RoundSource_total Q hQ
  rw [h] at ht
  simp [Instrument.bornMass] at ht

end ShorECDLP.Paper2607_13816.ChallengeMigration
