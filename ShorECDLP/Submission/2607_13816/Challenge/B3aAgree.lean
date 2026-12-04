import ShorECDLP.Framework.Quantum.AdaptiveDisjoint
import ShorECDLP.Framework.Quantum.AdaptiveFrame
import ShorECDLP.Framework.Quantum.CleanRelabel
import ShorECDLP.Framework.Quantum.CoherentRefinement

/-!
# B3a, part 2: branchwise agreement of instruments and the known-value ancilla

B3a replaces each zero-allowed wrapper `W` of an O3b round by `X c; W[c ↔ f]; X c` with `c = 836` (`ctrl`, a
known 1) and `f = 837` (the zero flag, clean in and out). The two programs are **not** equal as instruments:
with `c` in superposition they differ. They agree on the reachable states. This file gives the generic tools.

- `BranchAgree P I J`: the instruments have the same branches in the same order, with equal histories and
  equal Kraus images of every state satisfying `P`. Zero-weight branches are included: the relation is
  between the lists, not between their Born masses.
- `BranchesPreserve P P' I`: every branch of `I` maps `P`-states to `P'`-states.
- `BranchAgree.seq`: agreement composes along `Instrument.seq` when the first (reference) instrument preserves
  the predicate the second pair agrees on.
- `BranchAgree.bornMass_filter`: agreeing instruments give equal Born mass to every history event at every
  `P`-state. This is how a success bound transfers.
- `hostCircuit c f a = X c; a[c ↔ f]; X c` and `hostCircuit_agree`: if `c ∉ a.wires`, the input has `c = 1`
  and `f = 0`, and the reference branch returns `f` to 0, the hosted branch equals the reference branch.
  The proof is the reviews' argument (`research/notes/review-B3.md` finding 3, `review-B3-rev2.md`):
  after `X c` both labels are 0, so the swap is trivial on the input; `a` avoids `c`, so its branch commutes
  with `X c` (`branch_commute`) and keeps `c = 1` (`branch_frame`); the output has both labels 0 before the
  last `X c`, so the swap is trivial on the output too.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum

noncomputable section

/-! ## Agreement of instruments -/

/-- Two instruments agree branch by branch on the states satisfying `P`. -/
def BranchAgree (P : State → Prop) (I J : Instrument) : Prop :=
  List.Forall₂ (fun a b => a.history = b.history ∧ ∀ ψ, P ψ → a.kraus ψ = b.kraus ψ) I J

/-- Every branch of `I` maps the states satisfying `P` to states satisfying `P'`. -/
def BranchesPreserve (P P' : State → Prop) (I : Instrument) : Prop :=
  ∀ b ∈ I, ∀ ψ, P ψ → P' (b.kraus ψ)

theorem branchAgree_refl (P : State → Prop) (I : Instrument) : BranchAgree P I I :=
  List.forall₂_same.mpr (fun _ _ => ⟨rfl, fun _ _ => rfl⟩)

theorem BranchAgree.mono {P P' : State → Prop} {I J : Instrument} (h : BranchAgree P I J)
    (hP : ∀ ψ, P' ψ → P ψ) : BranchAgree P' I J :=
  h.imp (fun _ _ hab => ⟨hab.1, fun ψ hψ => hab.2 ψ (hP ψ hψ)⟩)

theorem BranchesPreserve.mono {P P' Q Q' : State → Prop} {I : Instrument} (h : BranchesPreserve P Q I)
    (hP : ∀ ψ, P' ψ → P ψ) (hQ : ∀ ψ, Q ψ → Q' ψ) : BranchesPreserve P' Q' I :=
  fun b hb ψ hψ => hQ _ (h b hb ψ (hP ψ hψ))

/-- Agreement composes along `Instrument.seq`: the reference instrument `J` must take the `P`-states to
states on which the continuations agree. -/
theorem BranchAgree.seq {P P' : State → Prop} {I J K L : Instrument}
    (hIJ : BranchAgree P I J) (hJ : BranchesPreserve P P' J) (hKL : BranchAgree P' K L) :
    BranchAgree P (I.seq K) (J.seq L) := by
  unfold Instrument.seq
  revert hJ
  induction hIJ with
  | nil => intro _; exact List.Forall₂.nil
  | @cons a b as bs hab _ ih =>
    intro hJ
    simp only [List.flatMap_cons]
    apply List.rel_append
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hKL.imp (fun k l hkl => ⟨?_, ?_⟩)
      · simp only [InstrumentBranch.seq, hab.1, hkl.1]
      · intro ψ hψ
        change k.kraus (a.kraus ψ) = l.kraus (b.kraus ψ)
        rw [hab.2 ψ hψ]
        exact hkl.2 _ (hJ b List.mem_cons_self ψ hψ)
    · exact ih (fun x hx ψ hψ => hJ x (List.mem_cons_of_mem _ hx) ψ hψ)

theorem BranchesPreserve.seq {P P' P'' : State → Prop} {I J : Instrument}
    (hI : BranchesPreserve P P' I) (hJ : BranchesPreserve P' P'' J) : BranchesPreserve P P'' (I.seq J) := by
  intro b hb ψ hψ
  obtain ⟨a, ha, hb'⟩ := List.mem_flatMap.mp hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb'
  exact hJ k hk _ (hI a ha ψ hψ)

/-- Agreeing instruments give the same Born mass to every history event at every `P`-state. -/
theorem BranchAgree.bornMass_filter {P : State → Prop} {I J : Instrument} (h : BranchAgree P I J)
    (E : List Bool → Bool) (ψ : State) (hψ : P ψ) :
    Instrument.bornMass (I.filter (fun b => E b.history)) ψ =
      Instrument.bornMass (J.filter (fun b => E b.history)) ψ := by
  induction h with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    rw [List.filter_cons, List.filter_cons, hab.1]
    split
    · simp only [Instrument.bornMass, List.map_cons, List.sum_cons] at ih ⊢
      rw [hab.2 ψ hψ, ih]
    · exact ih

/-! ## Support helpers -/

theorem b3a_support_add {V : BasisState → Prop} {ψ φ : State}
    (hψ : SupportedOn V ψ) (hφ : SupportedOn V φ) : SupportedOn V (ψ+φ) := by
  intro s hs
  by_cases h : ψ s = 0
  · exact hφ s (by simpa [h] using hs)
  · exact hψ s h

theorem b3a_support_smul {V : BasisState → Prop} {ψ : State} (c : ℂ)
    (hψ : SupportedOn V ψ) : SupportedOn V (c • ψ) := by
  intro s hs
  apply hψ s
  intro h
  exact hs (by simp [h])

theorem b3a_support_linear (V W : BasisState → Prop) (L : State →ₗ[ℂ] State)
    (hL : ∀ s, V s → SupportedOn W (L (ket s))) (ψ : State)
    (hψ : SupportedOn V ψ) : SupportedOn W (L ψ) := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hvs : V s := hψ s (by simp [hz, hc])
    have hvψ : SupportedOn V ψ := by
      intro u hu
      apply hψ u
      by_cases he : u = s
      · subst u; exact (hu hz).elim
      · simpa [he] using hu
    have he : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [map_add, he, map_smul]
    exact b3a_support_add (b3a_support_smul c (hL s hvs)) (ih hvψ)

theorem supportedOn_mono {V W : BasisState → Prop} (h : ∀ s, V s → W s) {ψ : State}
    (hψ : SupportedOn V ψ) : SupportedOn W ψ := fun s hs => h s (hψ s hs)

theorem supportedOn_and {V W : BasisState → Prop} {ψ : State} (hV : SupportedOn V ψ)
    (hW : SupportedOn W ψ) : SupportedOn (fun s => V s ∧ W s) ψ := fun s hs => ⟨hV s hs, hW s hs⟩

/-- A coherent implementation whose ideal keeps the support makes every branch keep it. -/
theorem branchesPreserve_of_coherent {a : AdaptiveCircuit} {L : State →ₗ[ℂ] State}
    {V V' : BasisState → Prop} (h : CoherentlyImplementsOn a L V)
    (hL : ∀ ψ, SupportedOn V ψ → SupportedOn V' (L ψ)) :
    BranchesPreserve (SupportedOn V) (SupportedOn V') a.run := by
  intro b hb ψ hψ
  obtain ⟨c, hc⟩ := h.branch_coefficient b hb
  rw [hc.on_supported hψ]
  exact b3a_support_smul c (hL ψ hψ)

/-! ## `X` commutes with primitives that avoid its wire -/

private theorem b3a_linear_commute (A B : State →ₗ[ℂ] State)
    (h : ∀ s, A (B (ket s)) = B (A (ket s))) (ψ : State) : A (B ψ) = B (A ψ) := by
  induction ψ using Finsupp.induction with
  | zero => simp only [map_zero]
  | @single_add s c ψ hs hc ih =>
    have he : Finsupp.single s c = c • ket s := by simp [ket]
    simp only [map_add, he, map_smul, ih, h]

private theorem b3a_upd_swap (s : BasisState) (a b : Wire) (ha : a ≠ b) (x y : Bool) :
    s[a ↦ x][b ↦ y] = s[b ↦ y][a ↦ x] := by
  funext w
  by_cases hwa : w = a <;> by_cases hwb : w = b <;> simp_all [upd]

theorem applyGate_X_commute (g : Gate) (w : Wire) (hw : w ∉ gateWires g) (ψ : State) :
    applyGate g (applyGate (.X w) ψ) = applyGate (.X w) (applyGate g ψ) := by
  apply b3a_linear_commute
  intro s
  cases g with
  | X t =>
    have h : w ≠ t := by simpa [gateWires] using hw
    simp only [applyGate_X_ket, upd_other _ _ _ h, upd_other _ _ _ (Ne.symm h), b3a_upd_swap s w t h]
  | CX c t =>
    have h : w ≠ c ∧ w ≠ t := by simpa [gateWires] using hw
    simp only [applyGate_X_ket, applyGate_CX_ket, upd_other _ _ _ h.2, upd_other _ _ _ (Ne.symm h.1),
      upd_other _ _ _ (Ne.symm h.2), b3a_upd_swap s w t h.2]
  | CCX a c t =>
    have h : w ≠ a ∧ w ≠ c ∧ w ≠ t := by simpa [gateWires] using hw
    simp only [applyGate_X_ket, applyGate_CCX_ket, upd_other _ _ _ h.2.2,
      upd_other _ _ _ (Ne.symm h.1), upd_other _ _ _ (Ne.symm h.2.1),
      upd_other _ _ _ (Ne.symm h.2.2), b3a_upd_swap s w t h.2.2]
  | P dir k t =>
    have h : t ≠ w := by simpa [gateWires, ne_comm] using hw
    simp only [applyGate_X_ket, applyGate_P_ket, map_smul, upd_other _ _ _ h]
  | H t =>
    have h : t ≠ w := by simpa [gateWires, ne_comm] using hw
    exact (applyGate_H_commute (.X w) t (by simpa [gateWires] using h) (ket s)).symm

theorem xReset_X_commute (t w : Wire) (b : Bool) (h : w ≠ t) (ψ : State) :
    xResetKraus t b (applyGate (.X w) ψ) = applyGate (.X w) (xResetKraus t b ψ) := by
  apply b3a_linear_commute
  intro s
  simp only [applyGate_X_ket, xResetKraus_ket, map_smul, upd_other _ _ _ (Ne.symm h),
    upd_other _ _ _ h, b3a_upd_swap s w t h]

theorem applyGate_X_X (w : Wire) (ψ : State) : applyGate (.X w) (applyGate (.X w) ψ) = ψ := by
  induction ψ using Finsupp.induction with
  | zero => simp only [map_zero]
  | @single_add s c φ hs hc ih =>
    have he : Finsupp.single s c = c • ket s := by simp [ket]
    have hs' : (s[w ↦ !s w])[w ↦ !((s[w ↦ !s w]) w)] = s := by
      funext v
      by_cases hv : v = w
      · subst v; simp
      · simp [upd, hv]
    rw [map_add, map_add, ih, he, map_smul, map_smul, applyGate_X_ket, applyGate_X_ket, hs']

/-- `X w` flips `w` and keeps every other bit. -/
theorem applyGate_X_supported (w : Wire) (V W : BasisState → Prop)
    (hVW : ∀ s, V s → W (s[w ↦ !s w])) (ψ : State) (hψ : SupportedOn V ψ) :
    SupportedOn W (applyGate (.X w) ψ) := by
  apply b3a_support_linear V W _ ?_ ψ hψ
  intro s hs
  rw [applyGate_X_ket]
  exact supportedOn_ket _ _ (hVW s hs)

/-! ## The known-value ancilla -/

/-- `X c; a[c ↔ f]; X c`, in the shape `surroundCompiled [X c] [X c] (relabelCompiled (swap c f) ·)` runs as. -/
def hostCircuit (c f : Wire) (a : AdaptiveCircuit) : AdaptiveCircuit :=
  .unitary [.X c] ((a.relabel (Equiv.swap c f)).seq (.unitary [.X c] .done))

/-- One branch of the hosted program. -/
def hostBranch (c f : Wire) (b : InstrumentBranch) : InstrumentBranch :=
  (⟨[], Quantum.run [.X c]⟩ : InstrumentBranch).seq
    ((b.relabel (Equiv.swap c f)).seq ⟨[], Quantum.run [.X c]⟩)

private theorem b3a_unitary_run_seq (cs : Circuit) (X : AdaptiveCircuit) :
    (AdaptiveCircuit.unitary cs X).run = (AdaptiveCircuit.unitary cs .done).run.seq X.run := by
  rw [← AdaptiveCircuit.run_seq]
  rfl

private theorem host_seq_list (x y : InstrumentBranch) (r : InstrumentBranch → InstrumentBranch)
    (l : List InstrumentBranch) :
    Instrument.seq ([x] : Instrument) (Instrument.seq (l.map r) ([y] : Instrument)) = l.map (fun b => x.seq ((r b).seq y)) := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [Instrument.seq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, List.singleton_append] at ih ⊢
    rw [ih]

theorem hostCircuit_run (c f : Wire) (a : AdaptiveCircuit) :
    (hostCircuit c f a).run = a.run.map (hostBranch c f) := by
  unfold hostCircuit
  rw [b3a_unitary_run_seq, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_relabel,
    AdaptiveCircuit.run_unitary_done]
  exact host_seq_list _ _ _ a.run

theorem hostBranch_history (c f : Wire) (b : InstrumentBranch) : (hostBranch c f b).history = b.history := by
  simp [hostBranch, InstrumentBranch.seq, InstrumentBranch.relabel]

theorem hostBranch_kraus (c f : Wire) (b : InstrumentBranch) (ψ : State) :
    (hostBranch c f b).kraus ψ = applyGate (.X c) (relabelState (Equiv.swap c f)
      (b.kraus (relabelState (Equiv.swap c f).symm (applyGate (.X c) ψ)))) := by
  simp only [hostBranch, InstrumentBranch.seq, InstrumentBranch.relabel, LinearMap.comp_apply,
    Quantum.run_singleton]

private theorem swap_moves (c f : Wire) :
    ∀ w, (Equiv.swap c f) w ≠ w → w ∈ [c, f] ∧ (Equiv.swap c f) w ∈ [c, f] := by
  intro w hw
  by_cases hc : w = c
  · subst w; simp [Equiv.swap_apply_left]
  · by_cases hf : w = f
    · subst w; simp [Equiv.swap_apply_right]
    · exact (hw (Equiv.swap_apply_of_ne_of_ne hc hf)).elim

private theorem clean_two {c f : Wire} {s : BasisState} (hc : s c = false) (hf : s f = false) :
    Clean [c, f] s := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hc
  · exact hf

/-- **The known-value ancilla, one branch.** If `a` avoids `c`, the input has `c = 1` and `f = 0`, and the
reference branch returns `f` to 0, then the hosted branch equals the reference branch. -/
theorem hostBranch_kraus_eq (c f : Wire) (hcf : c ≠ f) (a : AdaptiveCircuit) (hc : c ∉ a.wires)
    (b : InstrumentBranch) (hb : b ∈ a.run) (ψ : State)
    (hin : SupportedOn (fun s => s c = true ∧ s f = false) ψ)
    (hout : SupportedOn (fun s => s f = false) (b.kraus ψ)) :
    (hostBranch c f b).kraus ψ = b.kraus ψ := by
  have hfc : f ≠ c := Ne.symm hcf
  have hXψ : SupportedOn (Clean ([c, f] : List Wire)) (applyGate (.X c) ψ) := by
    refine applyGate_X_supported c _ (Clean ([c, f] : List Wire)) ?_ ψ hin
    intro s hs
    apply clean_two
    · simp [hs.1]
    · rw [upd_other _ _ _ hfc]; exact hs.2
  have hcomm : b.kraus (applyGate (.X c) ψ) = applyGate (.X c) (b.kraus ψ) := by
    apply a.branch_commute (applyGate (.X c))
    · intro g hg φ
      exact applyGate_X_commute g c (fun h => hc (hg c h)) φ
    · intro t ht v φ
      exact xReset_X_commute t c v (by intro h; subst t; exact hc ht) φ
    · exact hb
  have hkc : SupportedOn (fun s => s c = true) (b.kraus ψ) :=
    a.branch_frame c true hc b hb ψ (supportedOn_mono (fun _ h => h.1) hin)
  have hXk : SupportedOn (Clean ([c, f] : List Wire)) (applyGate (.X c) (b.kraus ψ)) := by
    refine applyGate_X_supported c _ (Clean ([c, f] : List Wire)) ?_ _ (supportedOn_and hkc hout)
    intro s hs
    apply clean_two
    · simp [hs.1]
    · rw [upd_other _ _ _ hfc]; exact hs.2
  have hsymm : ∀ w, (Equiv.swap c f).symm.symm w ≠ w →
      w ∈ [c, f] ∧ (Equiv.swap c f).symm.symm w ∈ [c, f] := by
    simpa only [Equiv.symm_symm] using swap_moves c f
  have hsymm' : ∀ w, (Equiv.swap c f).symm w ≠ w → w ∈ [c, f] ∧ (Equiv.swap c f).symm w ∈ [c, f] := by
    simpa only [Equiv.symm_swap] using swap_moves c f
  rw [hostBranch_kraus, relabelState_clean (Equiv.swap c f).symm ([c, f] : List Wire) hsymm _ hXψ, hcomm,
    relabelState_clean (Equiv.swap c f) ([c, f] : List Wire) hsymm' _ hXk, applyGate_X_X]

/-- **The known-value ancilla.** On states with `c = 1` and `f = 0` (on every basis state of `V`), if `a`
avoids `c` and every reference branch returns `f` to 0, the hosted program agrees with `a` branch by branch. -/
theorem hostCircuit_agree (c f : Wire) (hcf : c ≠ f) (a : AdaptiveCircuit) (hc : c ∉ a.wires)
    (V : BasisState → Prop) (hV : ∀ s, V s → s c = true ∧ s f = false)
    (hout : BranchesPreserve (SupportedOn V) (SupportedOn (fun s => s f = false)) a.run) :
    BranchAgree (SupportedOn V) (hostCircuit c f a).run a.run := by
  rw [hostCircuit_run, BranchAgree, List.forall₂_map_left_iff]
  apply List.forall₂_same.mpr
  intro b hb
  refine ⟨hostBranch_history c f b, ?_⟩
  intro ψ hψ
  exact hostBranch_kraus_eq c f hcf a hc b hb ψ (supportedOn_mono hV hψ) (hout b hb ψ hψ)

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
