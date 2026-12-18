import ShorECDLP.Challenge.DistributedTiming

namespace ShorECDLP.Distributed
open Quantum

/-- Exact, deterministic action on a nonempty input domain fixed by the
evaluator. The equality checks the entire output and the empty history. -/
structure Implements (p : Program) (valid : BasisState → Prop)
    (f : BasisState → BasisState) : Prop where
  nonempty : ∃ s, valid s
  basis : ∀ s, valid s → p.circuit.run.map (fun b => (b.history, b.kraus (ket s))) =
    [(([] : List Bool), ket (f s))]

/-- Equality of kets fixes relative phases on superpositions of valid inputs. -/
theorem Implements.onState {p : Program} {valid : BasisState → Prop} {f : BasisState → BasisState}
    (h : Implements p valid f) (ψ : State) (hv : ∀ s ∈ ψ.support, valid s) :
    p.circuit.run.map (fun b => (b.history, b.kraus ψ)) =
      [(([] : List Bool), Finsupp.linearCombination ℂ (fun s => ket (f s)) ψ)] := by
  obtain ⟨s₀, h₀⟩ := h.nonempty
  have basis := h.basis
  cases hr : p.circuit.run with
  | nil => simp [hr] at basis; exact (basis s₀ h₀).elim
  | cons b bs =>
    simp only [hr, List.map_cons, List.cons.injEq, Prod.mk.injEq, List.map_eq_nil_iff] at basis
    obtain ⟨⟨hhist, _⟩, rfl⟩ := basis s₀ h₀
    have heq : b.kraus ψ = Finsupp.linearCombination ℂ (fun s => ket (f s)) ψ := by
      conv_lhs => rw [← Finsupp.sum_single ψ, map_finsuppSum]
      rw [Finsupp.linearCombination_apply]
      apply Finsupp.sum_congr
      intro s hs
      have hz : Finsupp.single s (ψ s) = ψ s • ket s := by simp [ket, Finsupp.smul_single]
      rw [hz, map_smul, (basis s (hv s hs)).1.2]
    simp only [List.map_cons, List.map_nil, hhist, heq]

/-- Inputs are supplied directly, with no preshared initialization. The
evaluator fixes the domain, target operation, timing and budget. -/
structure RankedOperation (valid : BasisState → Prop) (f : BasisState → BasisState)
    (hw : Timing) (cap : Budget) (p : Program) (us : Nat) : Prop where
  noPairs : p.pairs = []
  correct : Implements p valid f
  score : p.score? hw cap = some us

/-- The ordinary output at zero follows whenever zero is a valid input. -/
theorem RankedOperation.atZero {valid : BasisState → Prop} {f : BasisState → BasisState}
    {hw : Timing} {cap : Budget} {p : Program} {us : Nat}
    (h : RankedOperation valid f hw cap p us) (h₀ : valid zeroBasisState) :
    Ranked (fun out => out = [(([] : List Bool), ket (f zeroBasisState))]) hw cap p us :=
  (ranked_iff _ _ _ _ _).mpr ⟨h.score, h.correct.basis zeroBasisState h₀⟩

end ShorECDLP.Distributed
