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

/-- Smallest duration of a unitary gate. Broadcast and measurement may be free. -/
def Timing.minGateUs (hw : Timing) : Nat :=
  min hw.cliffordUs (min hw.tUs hw.ccxUs)

private theorem minGate_le (hw : Timing) (g : Gate) :
    hw.minGateUs ≤ hw.gateUs g := by
  unfold Timing.minGateUs Timing.gateUs
  split <;> omega

/-- No continuation can move a node's clock backwards. -/
private theorem clock_le_elapsed {ws : List Wire} {nodes : List (List Wire)}
    (h : ws ∈ nodes) (hw : Timing) (a : AdaptiveCircuit) (s : Clocks) :
    s ws ≤ elapsed hw nodes a s := by
  induction a generalizing s with
  | done =>
    change s ws ≤ finish nodes s
    induction nodes with
    | nil => cases h
    | cons v vs ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (ih h).trans (Nat.le_max_right _ _)
  | unitary gs _ ih =>
    exact (Nat.le_add_right (s ws) _).trans (ih (hw.advance s gs))
  | xMeasureReset w _ _ ih _ =>
    have hmono : s ws ≤ hw.measure nodes s w ws := by
      simp only [Timing.measure]
      split
      · exact Nat.le_add_right _ _
      · exact Nat.le_max_left _ _
    exact (hmono.trans (ih _)).trans (Nat.le_max_left _ _)

private theorem change_costs_gate {nodes : List (List Wire)} {a : AdaptiveCircuit}
    (placed : Placed nodes a) (hw : Timing) (s : Clocks) {r : InstrumentBranch}
    (hr : r ∈ a.run) (hz : r.history = []) {ψ : State} (hne : r.kraus ψ ≠ ψ) :
    hw.minGateUs ≤ elapsed hw nodes a s := by
  induction a generalizing s r with
  | done =>
    obtain rfl := List.mem_singleton.mp hr
    exact (hne rfl).elim
  | unitary gs next ih =>
    cases gs with
    | nil =>
      rw [AdaptiveCircuit.run] at hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact ih placed.2 (hw.advance s ([])) hb hz hne
    | cons g gs =>
      obtain ⟨ws, hwmem, hwires⟩ := (placed.1 g (by simp)).2.2
      apply (minGate_le hw g).trans
      apply le_trans _ (clock_le_elapsed hwmem hw next (hw.advance s (g :: gs)))
      simp only [Timing.advance, List.map_cons, if_pos hwires, List.sum_cons]
      omega
  | xMeasureReset w l t _ _ =>
    obtain ⟨k, hk, _⟩ := historyUs_le hw nodes (.xMeasureReset w l t) s r hr
    rw [hz, historyUs] at hk
    contradiction

/-- A valid input that changes forces at least one gate on an allocated node. -/
theorem RankedOperation.minGate_le {valid : BasisState → Prop} {f : BasisState → BasisState}
    {hw : Timing} {cap : Budget} {p : Program} {us : Nat}
    (h : RankedOperation valid f hw cap p us) (changes : ∃ s, valid s ∧ f s ≠ s) :
    hw.minGateUs ≤ us := by
  obtain ⟨x, hx, hne⟩ := changes
  have hscore := h.score
  unfold Program.score? at hscore
  split at hscore
  next hfit =>
    obtain rfl := Option.some.inj hscore
    have hmem : (([] : List Bool), ket (f x)) ∈
        p.circuit.run.map (fun b => (b.history, b.kraus (ket x))) := by
      rw [h.correct.basis x hx]; simp
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
    rw [Program.circuit, h.noPairs, AdaptiveCircuit.run] at hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    have hp : (b.history, b.kraus (ket x)) = (([] : List Bool), ket (f x)) := heq
    have placed : Placed p.nodes p.body := hfit.1.2.2.2.2.2
    apply change_costs_gate placed hw (fun _ => 0) hb (Prod.mk.inj hp).1 (ψ := ket x)
    rw [(Prod.mk.inj hp).2]
    intro heq
    have hamp := congrArg (fun ψ : State => ψ x) heq
    simp [ket_ne hne] at hamp
  next => contradiction

/-- Group addition changes the destination on any valid nonzero addend. -/
theorem RankedOperation.addition_minGate_le {valid : BasisState → Prop} {f : BasisState → BasisState}
    {hw : Timing} {cap : Budget} {p : Program} {us : Nat}
    (h : RankedOperation valid f hw cap p us)
    {G : Type*} [AddGroup G] (dst src : BasisState → G)
    (hsrc : ∃ s, valid s ∧ src s ≠ 0)
    (hread : ∀ s, valid s → dst (f s) = dst s + src s) : hw.minGateUs ≤ us := by
  obtain ⟨s, hs, hn⟩ := hsrc
  refine h.minGate_le ⟨s, hs, fun heq => hn ?_⟩
  apply add_left_cancel (a := dst s)
  rw [← hread s hs, heq, add_zero]

/-- A nonzero translation changes the readout of every valid input. -/
theorem RankedOperation.translation_pos {valid : BasisState → Prop} {f : BasisState → BasisState}
    {hw : Timing} {cap : Budget} {p : Program} {us : Nat}
    (h : RankedOperation valid f hw cap p us) (hpos : 0 < hw.minGateUs)
    {G : Type*} [AddGroup G] (decode : BasisState → G) {c : G} (hc : c ≠ 0)
    (hread : ∀ s, valid s → decode (f s) = decode s + c) : 0 < us := by
  obtain ⟨s, hs⟩ := h.correct.nonempty
  exact hpos.trans_le (h.addition_minGate_le decode (fun _ => c) ⟨s, hs, hc⟩ hread)

end ShorECDLP.Distributed
