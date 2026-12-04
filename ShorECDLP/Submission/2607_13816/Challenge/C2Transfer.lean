import ShorECDLP.Submission.«2607_13816».Challenge.C2Transform
import ShorECDLP.Submission.«2607_13816».Challenge.O3bCertificate

/-!
# C2d: the success transfer of the Toffoli-free transform

Design: `research/notes/C2-design.md` §3.3, reviewed in `research/notes/review-C2.md`; domain D-025. The transform and
its record-index map are C2c's (`Challenge/C2Transform.lean`).

* **The translated layout.** `c2Layout E layout` keeps the decoder kind, its parameters and the trials in their
  order. It moves every position `i` to `c2RecordIndex E.program i`, the same map that moves the record guards.
* **The transfer** (`c2Entry_success_transfer`). For a well-formed entry `E` and a scratch wire `w` that `E.program`
  never mentions, the transformed entry `c2Entry w E`, read through `c2Layout E layout`, has the same accepted Born
  mass as `E` read through `layout`, for every public key `Q`.
* **The route.** `c2Transform_bornMass` is the instrument-level branch correspondence, proved once by induction over
  `Straight` in the shape of `c2Transform_tCount`. It carries a new cursor `c`, the threaded map `f`, histories with
  `h' (f i) = h i`, an input supported on scratch-clean basis states, and a pair of history events: an old event `E`
  and a new event `E'` that agree whenever the new history, read at `j + c2CCXBefore p j`, gives the old one at `j`.
  * Record guards read `h' (f i) = h i`, so both programs take the same branch.
  * An old measurement prefixes the same bit to both histories.
  * A Jones block has two outcomes. Each continues from `CCX a b t` scaled by `1/√2` (`c2Jones_branch`), and the
    erase leaves the scratch clean (`c2Transform_ccx_bornMass`). The two halves sum back to the old mass.
  From the program's own cursor `0` the read map `j ↦ j + c2CCXBefore p j` is `c2RecordIndex p`
  (`c2RecordIndex_zero`). The decoder reads histories only through `history[i]?` (`readWord`), so the translated
  layout decodes the same candidates (`c2Layout_verifiedCandidate`).
* **R34.** `o3bJLayout := c2Layout o3bEntry o3bLayout`, and `o3bJEntry_success` gives `o3bJEntry` R34's success
  bound 99/100 for every eligible key, from `o3bEntry_success`.
* **The premises.** `E.program.WellFormed` and `w ∉ straightWires E.program` are D-025's domain. The review's
  aliased-`CCX` witness shows that the transfer fails without well-formedness (accepted mass 1 against 1/2), and
  its stale-index test shows that the guards and the decoder must move by the same map.
* **A concrete check** on C2c's feed-forward example (the review's test). The old first record is `true` with
  certainty (`c2ExampleFeed_first`). After the transform the decoder's read of the translated position 1 has mass 1
  (`c2ExampleFeed_translated`), while a read of the untranslated position 0 has mass 1/2
  (`c2ExampleFeed_untranslated`).

The `Certificate` assembly and the protected `toffoli` and `nonClifford` diagnostics of `o3bJEntry` are C2e.
All statements are proved generically by induction and then instantiated (research/BRIEF.md §10).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## Instrument bookkeeping

`AdaptiveCircuit.run` prefixes its branches with a private function. The first lemma takes any branch map with the
right history and Kraus equations, and the next ones instantiate it by unification (`refine … ?_ ?_`, then `rfl`). -/

/-- Filtering branches tagged by a prefix map: the event sees the prefix and the prefix's Kraus map acts first. -/
theorem c2_bornMass_filter_map (I : Instrument) (g : InstrumentBranch → InstrumentBranch)
    (pre : List Bool) (K : State →ₗ[ℂ] State)
    (hh : ∀ b, (g b).history = pre ++ b.history) (hk : ∀ b, (g b).kraus = b.kraus.comp K)
    (E : List Bool → Bool) (ψ : State) :
    Instrument.bornMass ((I.map g).filter (fun b => E b.history)) ψ =
      Instrument.bornMass (I.filter (fun b => E (pre ++ b.history))) (K ψ) := by
  induction I with
  | nil => rfl
  | cons b I ih =>
    simp only [List.map_cons, List.filter_cons, hh]
    split
    · simp only [Instrument.bornMass, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, hk]
      rfl
    · exact ih

theorem c2_bornMass_append (I J : Instrument) (ψ : State) :
    Instrument.bornMass (I ++ J) ψ = Instrument.bornMass I ψ + Instrument.bornMass J ψ := by
  simp [Instrument.bornMass]

/-- A unitary block acts first and records nothing. -/
theorem c2_bornMass_unitary (circuit : Circuit) (next : AdaptiveCircuit) (E : List Bool → Bool)
    (ψ : State) :
    Instrument.bornMass ((AdaptiveCircuit.unitary circuit next).run.filter (fun b => E b.history)) ψ =
      Instrument.bornMass (next.run.filter (fun b => E b.history)) (Quantum.run circuit ψ) := by
  rw [AdaptiveCircuit.run]
  refine c2_bornMass_filter_map next.run _ ([] : List Bool) (Quantum.run circuit) ?_ ?_ E ψ
  · intro b; rfl
  · intro b; rfl

/-- An X-measurement splits the mass into its two outcomes, each prefixed to the history. -/
theorem c2_bornMass_measure (q : Wire) (A₀ A₁ : AdaptiveCircuit) (E : List Bool → Bool) (ψ : State) :
    Instrument.bornMass ((AdaptiveCircuit.xMeasureReset q A₀ A₁).run.filter (fun b => E b.history)) ψ =
      Instrument.bornMass (A₀.run.filter (fun b => E (false :: b.history))) (xResetKraus q false ψ) +
        Instrument.bornMass (A₁.run.filter (fun b => E (true :: b.history))) (xResetKraus q true ψ) := by
  rw [AdaptiveCircuit.run, List.filter_append, c2_bornMass_append]
  congr 1
  · refine c2_bornMass_filter_map A₀.run _ ([false] : List Bool) (xResetKraus q false) ?_ ?_ E ψ
    · intro b; rfl
    · intro b; rfl
  · refine c2_bornMass_filter_map A₁.run _ ([true] : List Bool) (xResetKraus q true) ?_ ?_ E ψ
    · intro b; rfl
    · intro b; rfl

theorem c2_bornMass_done (E : List Bool → Bool) (ψ : State) :
    Instrument.bornMass ((AdaptiveCircuit.done).run.filter (fun b => E b.history)) ψ =
      if E [] then normSq ψ else 0 := by
  simp only [AdaptiveCircuit.run, List.filter_cons, List.filter_nil]
  split <;> simp [Instrument.bornMass]

theorem c2_normSq_smul (c : ℂ) (ψ : State) : normSq (c • ψ) = Complex.normSq c * normSq ψ := by
  unfold normSq
  rw [inner_smul_smul, ← Complex.normSq_eq_conj_mul_self]
  simp

theorem c2_bornMass_smul (I : Instrument) (c : ℂ) (ψ : State) :
    Instrument.bornMass I (c • ψ) = Complex.normSq c * Instrument.bornMass I ψ := by
  simp only [Instrument.bornMass, map_smul, c2_normSq_smul]
  induction I with
  | nil => simp
  | cons b bs ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih]; ring

theorem c2_normSq_invSqrtTwo : Complex.normSq ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-! ## A clean scratch wire

The states the transfer carries are supported on basis states with a clean scratch `w`. Gates and measurements that
do not touch `w` keep that support. -/

theorem c2_supportedOn_add {V : BasisState → Prop} {ψ φ : State} (hψ : SupportedOn V ψ)
    (hφ : SupportedOn V φ) : SupportedOn V (ψ + φ) := by
  intro s hs
  by_cases h : ψ s = 0
  · apply hφ s
    simpa [h] using hs
  · exact hψ s h

theorem c2_supportedOn_smul {V : BasisState → Prop} (c : ℂ) {ψ : State} (hψ : SupportedOn V ψ) :
    SupportedOn V (c • ψ) := by
  intro s hs
  apply hψ s
  intro h0
  exact hs (by simp [h0])

/-- A linear map that keeps every valid basis ket supported keeps every supported state supported. -/
theorem c2_supportedOn_linear {V : BasisState → Prop} (K : State →ₗ[ℂ] State)
    (hK : ∀ s, V s → SupportedOn V (K (ket s))) {ψ : State} (hψ : SupportedOn V ψ) :
    SupportedOn V (K ψ) := by
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hψs : ψ s = 0 := by simpa using hs
    have hsV : V s := hψ s (by simp [hψs, hc])
    have hψV : SupportedOn V ψ := by
      intro u hu
      apply hψ u
      by_cases hus : u = s
      · subst u
        exact (hu hψs).elim
      · simp [hus, hu]
    have hsingle : Finsupp.single s c = c • ket s := by
      ext u
      simp [ket]
    rw [map_add, hsingle, map_smul]
    exact c2_supportedOn_add (c2_supportedOn_smul c (hK s hsV)) (ih hψV)

theorem c2_applyGate_clean (g : Gate) (w : Wire) (hg : w ∉ gateWires g) (σ : BasisState)
    (hσ : σ w = false) : SupportedOn (fun τ => τ w = false) (applyGate g (ket σ)) := by
  cases g with
  | X t =>
    have hwt : w ≠ t := fun h => hg (by simp [gateWires, h])
    rw [applyGate_X_ket]
    exact supportedOn_ket _ _ (by show _ = false; rw [upd_other _ _ _ hwt, hσ])
  | H t =>
    have hwt : w ≠ t := fun h => hg (by simp [gateWires, h])
    rw [applyGate_H_ket]
    exact c2_supportedOn_add
      (c2_supportedOn_smul _ (supportedOn_ket _ _ (by show _ = false; rw [upd_other _ _ _ hwt, hσ])))
      (c2_supportedOn_smul _ (supportedOn_ket _ _ (by show _ = false; rw [upd_other _ _ _ hwt, hσ])))
  | CX c t =>
    have hwt : w ≠ t := fun h => hg (by simp [gateWires, h])
    rw [applyGate_CX_ket]
    exact supportedOn_ket _ _ (by show _ = false; rw [upd_other _ _ _ hwt, hσ])
  | CCX a b t =>
    have hwt : w ≠ t := fun h => hg (by simp [gateWires, h])
    rw [applyGate_CCX_ket]
    exact supportedOn_ket _ _ (by show _ = false; rw [upd_other _ _ _ hwt, hσ])
  | P d k t =>
    rw [applyGate_P_ket]
    exact c2_supportedOn_smul _ (supportedOn_ket _ _ hσ)

/-- A circuit that never mentions `w` keeps `w` clean. -/
theorem c2_run_clean (c : Circuit) (w : Wire) (hc : w ∉ circuitWires c) {ψ : State}
    (hψ : SupportedOn (fun τ => τ w = false) ψ) :
    SupportedOn (fun τ => τ w = false) (Quantum.run c ψ) := by
  induction c generalizing ψ with
  | nil => exact hψ
  | cons g c ih =>
    rw [Quantum.run_cons]
    have hg : w ∉ gateWires g := fun h => hc (by simp [circuitWires, h])
    have hc' : w ∉ circuitWires c := fun h => hc (by
      simp only [circuitWires, List.flatMap_cons, List.mem_append] at h ⊢
      exact Or.inr h)
    exact ih hc' (c2_supportedOn_linear (applyGate g) (fun σ hσ => c2_applyGate_clean g w hg σ hσ) hψ)

/-- An X-measurement of another wire keeps `w` clean, on either outcome. -/
theorem c2_xResetKraus_clean (q w : Wire) (hqw : q ≠ w) (m : Bool) {ψ : State}
    (hψ : SupportedOn (fun τ => τ w = false) ψ) :
    SupportedOn (fun τ => τ w = false) (xResetKraus q m ψ) :=
  c2_supportedOn_linear _ (fun σ hσ => by
    rw [xResetKraus_ket]
    exact c2_supportedOn_smul _ (supportedOn_ket _ _ (by
      show _ = false
      rw [upd_other _ _ _ (Ne.symm hqw)]
      exact hσ))) hψ

/-! ## One Jones branch -/

/-- **One corrected Jones branch on a clean basis ket.** The AND gadget, the copy, the X-measurement of the scratch
with outcome `m` and the controlled-Z correction on `m = true` act as `CCX a b t` scaled by `1/√2`. The measurement
sign `(-1)^(m ∧ a ∧ b)` cancels against the correction, and the scratch ends clean. -/
theorem c2Jones_branch_ket (a b t w : Wire) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (haw : a ≠ w) (hbw : b ≠ w) (htw : t ≠ w) (m : Bool) (σ : BasisState) (hσ : σ w = false) :
    Quantum.run (if m then controlledZ a b else [])
        (xResetKraus w m (Quantum.run (c2AndGadget a b w ++ [.CX w t]) (ket σ))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Quantum.run [.CCX a b t] (ket σ) := by
  have hwt : w ≠ t := fun h => htw h.symm
  rw [c2Jones_unitary_ket a b t w haw hbw htw σ hσ, xResetKraus_ket, map_smul]
  have hw1 : ((σ[w ↦ (σ a && σ b)])[t ↦ Bool.xor (σ t) (σ a && σ b)]) w = (σ a && σ b) := by
    rw [upd_other _ _ _ hwt, upd_same]
  have hτ : ((σ[w ↦ (σ a && σ b)])[t ↦ Bool.xor (σ t) (σ a && σ b)])[w ↦ false] =
      σ[t ↦ Bool.xor (σ t) (σ a && σ b)] := by
    rw [c2_upd_comm _ w t _ _ hwt, c2_upd_upd]
    exact c2_upd_eq_self _ w false (by rw [upd_other _ _ _ hwt]; exact hσ)
  rw [hw1, hτ, Quantum.run_singleton, applyGate_CCX_ket]
  cases m with
  | false => simp [xResetCoeff]
  | true =>
    rw [if_pos rfl, run_controlledZ_ket a b _ hab, upd_other _ _ _ hat, upd_other _ _ _ hbt]
    cases σ a <;> cases σ b <;> simp [xResetCoeff]

/-- **One corrected Jones branch** on every state supported on a clean scratch. -/
theorem c2Jones_branch (a b t w : Wire) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (haw : a ≠ w) (hbw : b ≠ w) (htw : t ≠ w) (m : Bool) {ψ : State}
    (hψ : SupportedOn (fun σ => σ w = false) ψ) :
    Quantum.run (if m then controlledZ a b else [])
        (xResetKraus w m (Quantum.run (c2AndGadget a b w ++ [.CX w t]) ψ)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Quantum.run [.CCX a b t] ψ := by
  have hb : BranchCoherentOn (Quantum.run [.CCX a b t]) (fun σ => σ w = false)
      ⟨[], (Quantum.run (if m then controlledZ a b else [])).comp
        ((xResetKraus w m).comp (Quantum.run (c2AndGadget a b w ++ [.CX w t])))⟩
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
    fun σ hσ => c2Jones_branch_ket a b t w hab hat hbt haw hbw htw m σ hσ
  exact hb.on_supported hψ

/-! ## One Jones block in front of its continuation -/

/-- **One Jones block.** On a clean scratch, each outcome `m` of the scratch measurement continues from
`CCX a b t` applied to the input, with Born weight `1/2`. The new history starts with `m`. -/
theorem c2Transform_ccx_bornMass {n s e : Nat} (w a b t : Wire) (next : Straight n s e)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (haw : a ≠ w) (hbw : b ≠ w) (htw : t ≠ w)
    (read : ConstantBit n → Bool) (c : Nat) (f : Fin s → Fin c) (h' : Fin c → Bool)
    (E' : List Bool → Bool) (ψ : State) (hψ : SupportedOn (fun σ => σ w = false) ψ) :
    Instrument.bornMass (((c2Transform w (.gate (.literal (.CCX a b t)) next) c f).instantiate read h').run.filter
        (fun b => E' b.history)) ψ =
      1 / 2 * Instrument.bornMass (((c2Transform w next (c+1) (c2ShiftMap f)).instantiate read
          (Fin.lastCases false h')).run.filter (fun b => E' (false :: b.history))) (Quantum.run [.CCX a b t] ψ) +
      1 / 2 * Instrument.bornMass (((c2Transform w next (c+1) (c2ShiftMap f)).instantiate read
          (Fin.lastCases true h')).run.filter (fun b => E' (true :: b.history))) (Quantum.run [.CCX a b t] ψ) := by
  rw [c2Transform_instantiate_ccx, c2JonesStraight_append, literalGates_run, c2_bornMass_unitary]
  show Instrument.bornMass ((AdaptiveCircuit.xMeasureReset w _ _).run.filter _) _ = _
  rw [c2_bornMass_measure, recordGates_run, recordGates_run,
    c2_bornMass_unitary _ _ (fun l => E' (false :: l)), c2_bornMass_unitary _ _ (fun l => E' (true :: l)),
    Fin.lastCases_last, Fin.lastCases_last,
    c2Jones_branch a b t w hab hat hbt haw hbw htw false hψ,
    c2Jones_branch a b t w hab hat hbt haw hbw htw true hψ, c2_bornMass_smul, c2_bornMass_smul,
    c2_normSq_invSqrtTwo]

/-! ## The branch correspondence -/

/-- **The transfer, threaded** (the instrument-level branch correspondence). Start the transform at the new cursor
`c` with the map `f` and compatible histories (`h' (f i) = h i`), on an input supported on a clean scratch. Take an
old event `E` and a new event `E'` that agree whenever the new history, read at `j + c2CCXBefore p j`, gives the
old history at `j`. Then the new program's mass on `E'` is the old program's mass on `E`. Each Jones block splits
into two halves of the same old branch, and every other node acts identically on both sides. -/
theorem c2Transform_bornMass {n s e : Nat} (w : Wire) (p : Straight n s e) (hp : p.WellFormed)
    (hw : w ∉ straightWires p) (read : ConstantBit n → Bool) (c : Nat) (f : Fin s → Fin c)
    (h : Fin s → Bool) (h' : Fin c → Bool) (hh : ∀ i, h' (f i) = h i)
    (E E' : List Bool → Bool)
    (hE : ∀ l l' : List Bool, (∀ j, l'[j + c2CCXBefore p j]? = l[j]?) → E' l' = E l)
    (ψ : State) (hψ : SupportedOn (fun σ => σ w = false) ψ) :
    Instrument.bornMass (((c2Transform w p c f).instantiate read h').run.filter (fun b => E' b.history)) ψ =
      Instrument.bornMass ((p.instantiate read h).run.filter (fun b => E b.history)) ψ := by
  induction p generalizing c E E' ψ with
  | done =>
    have hE0 : E' [] = E [] := hE ([] : List Bool) ([] : List Bool) (fun j => by simp)
    show Instrument.bornMass ((AdaptiveCircuit.done).run.filter (fun b => E' b.history)) ψ =
      Instrument.bornMass ((AdaptiveCircuit.done).run.filter (fun b => E b.history)) ψ
    rw [c2_bornMass_done, c2_bornMass_done, hE0]
  | gate g next ih =>
    have hw' : w ∉ straightWires next := fun hm => hw (List.mem_append_right _ hm)
    have hwg : w ∉ templateGateWires g := fun hm => hw (List.mem_append_left _ hm)
    have hwc : w ∉ circuitWires (g.instantiate read) := fun hm =>
      hwg (templateGate_instantiate_support g read hm)
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_instantiate_gate w hg]
      show Instrument.bornMass ((AdaptiveCircuit.unitary _ _).run.filter _) ψ =
        Instrument.bornMass ((AdaptiveCircuit.unitary _ _).run.filter _) ψ
      rw [c2_bornMass_unitary, c2_bornMass_unitary]
      refine ih hp.2 hw' c f h h' hh E E' (fun l l' hl => hE l l' (fun j => ?_)) _
        (c2_run_clean _ w hwc hψ)
      simp only [c2CCXBefore, hg, Nat.zero_add]
      exact hl j
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      have hab : a ≠ b := hp.1.1
      have hat : a ≠ t := hp.1.2.1
      have hbt : b ≠ t := hp.1.2.2
      have haw : a ≠ w := fun he => hw (by simp [straightWires, templateGateWires, gateWires, he])
      have hbw : b ≠ w := fun he => hw (by simp [straightWires, templateGateWires, gateWires, he])
      have htw : t ≠ w := fun he => hw (by simp [straightWires, templateGateWires, gateWires, he])
      have hccx : w ∉ circuitWires [.CCX a b t] := by
        simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
          List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨Ne.symm haw, Ne.symm hbw, Ne.symm htw⟩
      have hψ' := c2_run_clean [.CCX a b t] w hccx hψ
      rw [c2Transform_ccx_bornMass w a b t next hab hat hbt haw hbw htw read c f h' E' ψ hψ]
      show _ = Instrument.bornMass ((AdaptiveCircuit.unitary [.CCX a b t] _).run.filter _) ψ
      rw [c2_bornMass_unitary]
      have hEm : ∀ m : Bool, ∀ l l' : List Bool, (∀ j, l'[j + c2CCXBefore next j]? = l[j]?) →
          E' (m :: l') = E l := by
        intro m l l' hl
        refine hE l (m :: l') (fun j => ?_)
        have hj : j + c2CCXBefore (Straight.gate (.literal (.CCX a b t)) next) j =
            (j + c2CCXBefore next j) + 1 := by
          simp only [c2CCXBefore, templateLiteralCCX, c2ToffoliWeight]
          omega
        rw [hj, List.getElem?_cons_succ]
        exact hl j
      rw [ih hp.2 hw' (c+1) (c2ShiftMap f) h (Fin.lastCases false h') (c2ShiftMap_compat hh false) E
          (fun l => E' (false :: l)) (hEm false) _ hψ',
        ih hp.2 hw' (c+1) (c2ShiftMap f) h (Fin.lastCases true h') (c2ShiftMap_compat hh true) E
          (fun l => E' (true :: l)) (hEm true) _ hψ']
      ring
  | recordGate i v g next ih =>
    have hw' : w ∉ straightWires next := fun hm => hw (List.mem_append_right _ hm)
    have hwg : w ∉ gateWires g := fun hm => hw (List.mem_append_left _ hm)
    have hwc : w ∉ circuitWires (if h i = v then [g] else []) := by
      split
      · simpa [circuitWires] using hwg
      · simp [circuitWires]
    rw [c2Transform_instantiate_recordGate, hh]
    show Instrument.bornMass ((AdaptiveCircuit.unitary _ _).run.filter _) ψ =
      Instrument.bornMass ((AdaptiveCircuit.unitary _ _).run.filter _) ψ
    rw [c2_bornMass_unitary, c2_bornMass_unitary]
    exact ih hp.2 hw' c f h h' hh E E' (fun l l' hl => hE l l' hl) _ (c2_run_clean _ w hwc hψ)
  | @measure st fin q next ih =>
    have hw' : w ∉ straightWires next := fun hm => hw (List.mem_cons_of_mem _ hm)
    have hqw : q ≠ w := fun he => hw (he ▸ List.mem_cons_self)
    rw [c2Transform_instantiate_measure]
    show Instrument.bornMass ((AdaptiveCircuit.xMeasureReset q _ _).run.filter _) ψ =
      Instrument.bornMass ((AdaptiveCircuit.xMeasureReset q _ _).run.filter _) ψ
    rw [c2_bornMass_measure, c2_bornMass_measure]
    have hEb : ∀ x : Bool, ∀ l l' : List Bool, (∀ j, l'[j + c2CCXBefore next j]? = l[j]?) →
        E' (x :: l') = E (x :: l) := by
      intro x l l' hl
      refine hE (x :: l) (x :: l') (fun j => ?_)
      cases j with
      | zero => rfl
      | succ j =>
        have hj : j + 1 + c2CCXBefore (Straight.measure q next) (j + 1) = (j + c2CCXBefore next j) + 1 := by
          simp only [c2CCXBefore]
          omega
        rw [hj, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact hl j
    rw [ih hp hw' (c+1) (c2MeasureMap f) (Fin.lastCases false h) (Fin.lastCases false h')
        (c2MeasureMap_compat hh false) (fun l => E (false :: l)) (fun l => E' (false :: l)) (hEb false) _
        (c2_xResetKraus_clean q w hqw false hψ),
      ih hp hw' (c+1) (c2MeasureMap f) (Fin.lastCases true h) (Fin.lastCases true h')
        (c2MeasureMap_compat hh true) (fun l => E (true :: l)) (fun l => E' (true :: l)) (hEb true) _
        (c2_xResetKraus_clean q w hqw true hψ)]

/-- The transfer from the program's own cursor. -/
theorem c2Program_bornMass {n s e : Nat} (w : Wire) (p : Straight n s e) (hp : p.WellFormed)
    (hw : w ∉ straightWires p) (read : ConstantBit n → Bool) (h : Fin s → Bool) (E E' : List Bool → Bool)
    (hE : ∀ l l' : List Bool, (∀ j, l'[j + c2CCXBefore p j]? = l[j]?) → E' l' = E l)
    (ψ : State) (hψ : SupportedOn (fun σ => σ w = false) ψ) :
    Instrument.bornMass (((c2Program w p).instantiate read h).run.filter (fun b => E' b.history)) ψ =
      Instrument.bornMass ((p.instantiate read h).run.filter (fun b => E b.history)) ψ :=
  c2Transform_bornMass w p hp hw read s (fun i => i) h h (fun _ => rfl) E E' hE ψ hψ

/-- From cursor `0`, the history read map of the transfer is C2c's record-index map. -/
theorem c2RecordIndex_zero {n e : Nat} (p : Straight n 0 e) (j : Nat) :
    c2RecordIndex p j = j + c2CCXBefore p j := by
  simp [c2RecordIndex]

/-! ## The translated decoder layout -/

/-- One decoder trial with every position moved by `σ`. -/
def c2MapTrial {params : DecoderParams} (σ : Nat → Nat) (t : TrialPositions params) : TrialPositions params :=
  ⟨t.left.map σ, t.right.map σ⟩

/-- **The translated layout.** The decoder kind, its parameters and the trials in their order stay. Each position
`i` moves to `c2RecordIndex E.program i`, the map that also moves the record guards. A missing old read stays
missing (`c2RecordIndex_of_ge`), and a present one stays present (`c2RecordIndex_lt`). -/
def c2Layout (E : StraightEntry) (layout : DecodeLayout) : DecodeLayout where
  kind := layout.kind
  params := layout.params
  trials := layout.trials.map (c2MapTrial (c2RecordIndex E.program))
  trials_le := by rw [List.length_map]; exact layout.trials_le

/-- The translated layout has the same candidate budget. -/
theorem c2Layout_candidateBudget (E : StraightEntry) (layout : DecodeLayout) :
    (c2Layout E layout).trials.length * decoderCandidateLimit (c2Layout E layout).kind (c2Layout E layout).params =
      layout.trials.length * decoderCandidateLimit layout.kind layout.params := by
  simp only [c2Layout, List.length_map]

/-- The decoder reads a history only at its positions: moved positions on a history that agrees there read the
same word, missing reads included. -/
theorem c2_readWord_map (σ : Nat → Nat) (l l' : List Bool) (hl : ∀ i, l'[σ i]? = l[i]?) :
    ∀ ps : List Nat, readWord l' (ps.map σ) = readWord l ps
  | [] => rfl
  | i :: ps => by
    simp only [List.map_cons, readWord, hl i, c2_readWord_map σ l l' hl ps]

theorem c2_decodeTrial_map (kind : DecoderKind) (params : DecoderParams) (σ : Nat → Nat) (l l' : List Bool)
    (hl : ∀ i, l'[σ i]? = l[i]?) (t : TrialPositions params) :
    decodeTrial kind params l' (c2MapTrial σ t) = decodeTrial kind params l t := by
  have hL : (c2MapTrial σ t).left.toList = t.left.toList.map σ := Vector.toList_map
  have hR : (c2MapTrial σ t).right.toList = t.right.toList.map σ := Vector.toList_map
  cases kind with
  | wrappedShift => simp only [decodeTrial, trialCandidates, hL, hR, c2_readWord_map σ l l' hl]
  | nearestPair => simp only [decodeTrial, hL, hR, c2_readWord_map σ l l' hl]

theorem c2Layout_candidates (E : StraightEntry) (layout : DecodeLayout) (l l' : List Bool)
    (hl : ∀ i, l'[c2RecordIndex E.program i]? = l[i]?) :
    candidates (c2Layout E layout) l' = candidates layout l := by
  unfold candidates
  show (layout.trials.map (c2MapTrial (c2RecordIndex E.program))).flatMap
      (decodeTrial layout.kind layout.params l') = _
  rw [List.flatMap_map]
  exact List.flatMap_congr (fun t _ => c2_decodeTrial_map _ _ _ l l' hl t)

/-- **The protected decoder through the translated layout.** If the new history at `c2RecordIndex E.program i`
agrees with the old history at `i` for every `i`, both layouts verify the same candidate. -/
theorem c2Layout_verifiedCandidate (E : StraightEntry) (layout : DecodeLayout) (Q : Point) (l l' : List Bool)
    (hl : ∀ i, l'[c2RecordIndex E.program i]? = l[i]?) :
    verifiedCandidate (c2Layout E layout) Q l' = verifiedCandidate layout Q l := by
  unfold verifiedCandidate
  rw [c2Layout_candidates E layout l l' hl]

/-! ## The transfer for entries -/

/-- **The success transfer** (C2d; design §3.3 on D-025's domain). For a well-formed entry `E` whose program never
mentions the scratch wire `w`, the transformed entry read through the translated layout accepts with the same Born
mass as `E` read through `layout`, for every public key `Q`. -/
theorem c2Entry_success_transfer (w : Wire) (E : StraightEntry) (layout : DecodeLayout)
    (hwf : E.program.WellFormed) (hw : w ∉ straightWires E.program) (Q : Point) :
    Instrument.bornMass (((c2Entry w E).instantiate Q).run.filter
        (fun b => (verifiedCandidate (c2Layout E layout) Q b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((E.instantiate Q).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [c2Entry_instantiate]
  exact c2Transform_bornMass w E.program hwf hw _ 0 (fun i => i) Fin.elim0 Fin.elim0 (fun i => i.elim0)
    (fun l => (verifiedCandidate layout Q l).isSome)
    (fun l' => (verifiedCandidate (c2Layout E layout) Q l').isSome)
    (fun l l' hl => by
      show (verifiedCandidate (c2Layout E layout) Q l').isSome = (verifiedCandidate layout Q l).isSome
      rw [c2Layout_verifiedCandidate E layout Q l l' (fun i => by rw [c2RecordIndex_zero]; exact hl i)])
    (ket zeroBasisState) (supportedOn_ket _ _ rfl)

/-- The protected success field transfers: if `E` accepts with mass at least 99/100 for every eligible key, so
does `c2Entry w E` through the translated layout. -/
theorem c2Entry_success (w : Wire) (E : StraightEntry) (layout : DecodeLayout)
    (hwf : E.program.WellFormed) (hw : w ∉ straightWires E.program)
    (hsucc : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      (99 : ℝ) / 100 ≤ Instrument.bornMass ((E.instantiate Q).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState))
    (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99 : ℝ) / 100 ≤ Instrument.bornMass (((c2Entry w E).instantiate Q).run.filter
      (fun b => (verifiedCandidate (c2Layout E layout) Q b.history).isSome)) (ket zeroBasisState) := by
  rw [c2Entry_success_transfer w E layout hwf hw Q]
  exact hsucc Q d hn hd

/-! ## R34 at the scratch wire 839 -/

attribute [local irreducible] o3bEntry

/-- R34's decoder layout translated to `o3bJEntry`'s records. -/
def o3bJLayout : DecodeLayout := c2Layout o3bEntry o3bLayout

theorem o3bJLayout_candidateBudget :
    o3bJLayout.trials.length * decoderCandidateLimit o3bJLayout.kind o3bJLayout.params =
      o3bLayout.trials.length * decoderCandidateLimit o3bLayout.kind o3bLayout.params := by
  rw [o3bJLayout]
  exact c2Layout_candidateBudget o3bEntry o3bLayout

/-- **C2's success** at R34: for every public key `Q = d • G`, `Q ≠ 0`, the protected decoder accepts
`o3bJEntry` through `o3bJLayout` with probability at least 99/100. -/
theorem o3bJEntry_success (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((o3bJEntry.instantiate Q).run.filter
      (fun b => (verifiedCandidate o3bJLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [o3bJEntry, o3bJLayout,
    c2Entry_success_transfer 839 o3bEntry o3bLayout o3bEntry_wellFormed o3bEntry_fresh839 Q]
  exact o3bEntry_success Q d hn hd

/-- Non-vacuity: the generator `Q = G` (`d = 1`) meets the hypotheses. -/
theorem o3bJEntry_success_generator :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((o3bJEntry.instantiate G).run.filter
      (fun b => (verifiedCandidate o3bJLayout G b.history).isSome)) (ket zeroBasisState) :=
  o3bJEntry_success G 1 G_ne_zero (one_nsmul G).symm

/-! ## A concrete check: the translated read matters

C2c's feed-forward example (the review's test) has scratch wire 3. Its first old record is `true` with certainty.
After the transform that record sits at position 1, behind the Jones record at position 0. -/

theorem c2ExampleFeed_wellFormed : c2ExampleFeed.WellFormed := by
  simp [c2ExampleFeed, Straight.WellFormed, TemplateGate.WellFormed, Gate.WellFormed]

theorem c2ExampleFeed_fresh : 3 ∉ straightWires c2ExampleFeed := by
  simp [c2ExampleFeed, straightWires, templateGateWires, gateWires]

/-- The example as an entry with an empty table. -/
def c2ExampleFeedEntry : StraightEntry := ⟨[], 2, c2ExampleFeed⟩

/-- The entry-level transfer applies to the example, for every layout and key. -/
theorem c2ExampleFeedEntry_transfer (layout : DecodeLayout) (Q : Point) :
    Instrument.bornMass (((c2Entry 3 c2ExampleFeedEntry).instantiate Q).run.filter
        (fun b => (verifiedCandidate (c2Layout c2ExampleFeedEntry layout) Q b.history).isSome))
        (ket zeroBasisState) =
      Instrument.bornMass ((c2ExampleFeedEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState) :=
  c2Entry_success_transfer 3 c2ExampleFeedEntry layout c2ExampleFeed_wellFormed c2ExampleFeed_fresh Q

/-- One-bit decoder parameters. -/
def c2ExampleParams : DecoderParams := ⟨1, 1, le_refl 1, by norm_num, le_refl 1, by norm_num⟩

/-- A one-trial layout reading the example's two old records. -/
def c2ExampleLayout : DecodeLayout := ⟨.nearestPair, c2ExampleParams, [⟨#v[0], #v[1]⟩], by simp⟩

/-- The translated layout reads positions 1 and 2 where the old one read 0 and 1, the review's map
`[0, 1] ↦ [1, 2]`. -/
theorem c2ExampleLayout_translated :
    c2ExampleLayout.trials.map (fun t => (t.left.toList, t.right.toList)) = [([0], [1])] ∧
      (c2Layout c2ExampleFeedEntry c2ExampleLayout).trials.map (fun t => (t.left.toList, t.right.toList)) =
        [([1], [2])] := by
  have h0 : c2RecordIndex c2ExampleFeedEntry.program 0 = 1 := c2ExampleFeed_recordIndex.1
  have h1 : c2RecordIndex c2ExampleFeedEntry.program 1 = 2 := c2ExampleFeed_recordIndex.2.1
  refine ⟨rfl, ?_⟩
  simp [c2Layout, c2ExampleLayout, c2MapTrial, h0, h1]

/-- The decoder's read of one position: is the one-bit word at position `i` equal to 1? -/
def c2ReadOne (i : Nat) (l : List Bool) : Bool := readWord l ([i] : List Nat) == some 1

theorem c2ReadOne_cons_zero (x : Bool) (l : List Bool) : c2ReadOne 0 (x :: l) = x := by
  cases x <;> rfl

theorem c2_filter_const_false (I : Instrument) : I.filter (fun _ => false) = [] :=
  List.filter_eq_nil_iff.mpr (fun _ _ => by simp)

theorem c2_filter_const_true (I : Instrument) : I.filter (fun _ => true) = I :=
  List.filter_eq_self.mpr (fun _ _ => rfl)

/-- The example's first measurement: the X-measurement of `|−⟩` on wire 0 gives `true` and leaves `|0…0⟩`. -/
theorem c2ExampleFeed_firstState :
    xResetKraus 0 true (Quantum.run [.H 0] (Quantum.run [.X 0] (Quantum.run [.CCX 0 1 2] (ket zeroBasisState)))) =
      ket zeroBasisState := by
  have h1 : Quantum.run [.CCX 0 1 2] (ket zeroBasisState) = ket zeroBasisState := by
    rw [Quantum.run_singleton, applyGate_CCX_ket]
    exact congrArg ket (c2_upd_eq_self _ 2 _ rfl)
  have h2 : Quantum.run [.X 0] (ket zeroBasisState) = ket (zeroBasisState[0 ↦ true]) := by
    rw [Quantum.run_singleton, applyGate_X_ket]
    rfl
  have hz0 : zeroBasisState[0 ↦ false] = zeroBasisState := c2_upd_eq_self _ 0 false rfl
  rw [h1, h2, Quantum.run_singleton, applyGate_H_ket, map_add, map_smul, map_smul, xResetKraus_ket,
    xResetKraus_ket]
  simp only [c2_upd_upd, upd_same, hz0, smul_smul, ← add_smul]
  have hc : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * xResetCoeff true false +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if True then -1 else 1) * xResetCoeff true true) = 1 := by
    simp only [xResetCoeff, Bool.and_false, Bool.and_true, Bool.false_eq_true, if_false, if_true]
    linear_combination (2 : ℂ) * c2_invSqrtTwo_sq
  rw [hc, one_smul]

theorem c2ExampleFeed_tail_wellFormed (read : ConstantBit 0 → Bool) (h : Fin 1 → Bool) :
    ((Straight.recordGate (n := 0) (0 : Fin 1) true (Gate.X 1)
      (.gate (.literal (.H 1)) (.measure 1 .done)) : Straight 0 1 2).instantiate read h).WellFormed :=
  Straight.instantiate_wellFormed _ read h (by simp [Straight.WellFormed, TemplateGate.WellFormed, Gate.WellFormed])

/-- **The old read.** The example's first record is `true` with Born mass 1. -/
theorem c2ExampleFeed_first (read : ConstantBit 0 → Bool) (h : Fin 0 → Bool) :
    Instrument.bornMass ((c2ExampleFeed.instantiate read h).run.filter
      (fun b => c2ReadOne 0 b.history)) (ket zeroBasisState) = 1 := by
  show Instrument.bornMass ((AdaptiveCircuit.unitary [.CCX 0 1 2] (.unitary [.X 0]
    (.unitary [.H 0] (.xMeasureReset 0 _ _)))).run.filter _) _ = 1
  rw [c2_bornMass_unitary, c2_bornMass_unitary, c2_bornMass_unitary, c2_bornMass_measure]
  simp only [c2ReadOne_cons_zero, c2_filter_const_false, c2_filter_const_true]
  rw [AdaptiveCircuit.run_preservesBornMass _ (c2ExampleFeed_tail_wellFormed read _), c2ExampleFeed_firstState,
    normSq_ket]
  simp [Instrument.bornMass]

/-- **The translated read.** After the transform, the record at the translated position
`c2RecordIndex c2ExampleFeed 0 = 1` is `true` with Born mass 1 (the transfer). -/
theorem c2ExampleFeed_translated (read : ConstantBit 0 → Bool) (h : Fin 0 → Bool) :
    Instrument.bornMass (((c2Program 3 c2ExampleFeed).instantiate read h).run.filter
      (fun b => c2ReadOne 1 b.history)) (ket zeroBasisState) = 1 := by
  rw [← c2ExampleFeed_first read h]
  refine c2Program_bornMass 3 c2ExampleFeed c2ExampleFeed_wellFormed c2ExampleFeed_fresh read h
    (c2ReadOne 0) (c2ReadOne 1) (fun l l' hl => ?_) _ (supportedOn_ket _ _ rfl)
  have hl' : ∀ i, l'[c2RecordIndex c2ExampleFeed i]? = l[i]? := fun i => by
    rw [c2RecordIndex_zero]; exact hl i
  have h1 : ([1] : List Nat) = ([0] : List Nat).map (c2RecordIndex c2ExampleFeed) := by
    rw [List.map_cons, List.map_nil, c2ExampleFeed_recordIndex.1]
  show (readWord l' ([1] : List Nat) == some 1) = (readWord l ([0] : List Nat) == some 1)
  rw [h1, c2_readWord_map _ l l' hl']

/-- **The untranslated read.** Position 0 of the new history holds the Jones record, which is `true` with Born
mass only 1/2. A decoder left at the old position loses half the mass (the review's stale-index test). -/
theorem c2ExampleFeed_untranslated (read : ConstantBit 0 → Bool) (h : Fin 0 → Bool) :
    Instrument.bornMass (((c2Program 3 c2ExampleFeed).instantiate read h).run.filter
      (fun b => c2ReadOne 0 b.history)) (ket zeroBasisState) = 1 / 2 := by
  have hwf := c2ExampleFeed_wellFormed
  have hfr := c2ExampleFeed_fresh
  unfold c2ExampleFeed at hwf hfr ⊢
  rw [c2Program, c2Transform_ccx_bornMass 3 0 1 2 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) read 0 _ h _ _ (supportedOn_ket _ _ rfl)]
  simp only [c2ReadOne_cons_zero, c2_filter_const_false, c2_filter_const_true]
  have hfr' : 3 ∉ straightWires (Straight.gate (n := 0) (.literal (.X 0)) (.gate (.literal (.H 0))
      (.measure 0 (.recordGate 0 true (.X 1) (.gate (.literal (.H 1)) (.measure 1 .done)))))) :=
    fun hm => hfr (List.mem_append_right _ hm)
  rw [AdaptiveCircuit.run_preservesBornMass _ (Straight.instantiate_wellFormed _ read _
    (c2Transform_wellFormed 3 _ hwf.2 hfr' 1 _)), normSq_run_ket _ (by simp [CircuitWellFormed, Gate.WellFormed])]
  simp [Instrument.bornMass]

end ShorECDLP.Paper2607_13816.ChallengeMigration
