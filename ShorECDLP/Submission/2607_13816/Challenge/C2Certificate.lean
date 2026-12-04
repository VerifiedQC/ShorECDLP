import ShorECDLP.Submission.«2607_13816».Challenge.C2Transfer
import ShorECDLP.Challenge.ExtendedContract

/-!
# C2e: the protected certificate of C2's entry and its diagnostics

Design: `research/notes/C2-design.md` §4 and §8, D-024, D-025. The transform and its resources are C2c's
(`Challenge/C2Transform.lean`), the success transfer is C2d's (`Challenge/C2Transfer.lean`).

* **The certificate** (`o3bJEntry_certificate_unconditional`): the protected
  `Certificate officialLimits o3bJLayout o3bJEntry o3bJBounds` with `o3bJBounds = ⟨856, 10569018759, 2991749427⟩`
  (qubits, T-model, measurements). The declared score is 10,569,018,759 (`o3bJEntry_declaredScore`), against R34's
  14,796,419,403 (`o3bJBounds_vs_o3bBounds`). The qubit bound rises by one (the scratch wire 839) and the measurement
  bound by 2,113,774,200: one record per replaced Toffoli. The measurement count of every instantiation is
  877,975,227 + L, where L = `literalCCX o3bEntry.program` (`o3bJEntry_measurements_eq`), and L is only bounded.
* **The diagnostics** (D-024). The protected counters `toffoliCount` and `nonCliffordCount` are worst-path sums of
  one gate weight, like `tCount` (`c2PathWeight`). One induction in the shape of `c2Transform_tCount` covers all three
  (`c2Transform_pathWeight`). A Jones block has no `CCX`, four `P` with `k = 3` and one `S` (`k = 2`, not charged).
  So on compatible histories the transform satisfies new Toffolis + L = old Toffolis
  (`c2Transform_toffoliCount`) and new non-Clifford = old non-Clifford + 3L (`c2Transform_nonCliffordCount`).
* **No guarded Toffoli in R34.** The transform replaces unconditional literal `CCX` only (review-R37 N1).
  `C2NoGuardedCCX p` says that no constant- or record-controlled gate of `p` is a `CCX`. It holds for R34's whole
  round (`o3bRound_noGuardedCCX`): the first block (a unary-iteration lookup with constant-controlled `CX` leaves),
  both axes (the 29 addition windows by R36's `o3bAddWindow_zeroOtherT`, and the right axis's literal offset
  phases), the Fourier banks (record-controlled `P`) and the reset. Without guarded Toffolis the protected Toffoli
  count is the literal count on every path (`c2_toffoliCount_eq_literalCCX`), so the transform has none
  (`c2Program_toffoliCount_eq_zero`).
* **Links to the T count.** Every literal `CCX` runs on every path. Hence `literalCCX p` is at most both protected
  counts (`c2_literalCCX_le_toffoli`, `c2_literalCCX_le_nonClifford`), and
  `nonClifford + 6 * literalCCX ≤ tModel` holds (`c2_nonClifford_add_literalCCX_le_tModel`). With R34's T bound and
  R36's interval 2,113,700,322 ≤ L ≤ 2,113,774,200 they give, for every `Q`:
  - R34: Toffoli = L, in [2,113,700,322, 2,113,774,200] (`o3bEntry_toffoli_eq`, `o3bEntry_toffoli`), and
    non-Clifford in [2,113,700,322, 2,114,217,471] (`o3bEntry_nonClifford`);
  - C2: Toffoli = 0 (`o3bJEntry_toffoli`), and non-Clifford in [8,454,801,288, 8,455,318,437]
    (`o3bJEntry_nonClifford`).
  Both pairs of upper bounds are packaged as the protected `ExtendedCertificate`
  (`o3bEntry_extended_certificate`, `o3bJEntry_extended_certificate`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## Worst-path gate weights -/

/-- The worst-path sum of a gate weight over an adaptive circuit. The protected `tCount`, `toffoliCount` and
`nonCliffordCount` are instances (`c2PathWeight_tCost`, `c2PathWeight_toffoli`, `c2PathWeight_nonClifford`). -/
def c2PathWeight (wt : Gate → Nat) : AdaptiveCircuit → Nat
  | .done => 0
  | .unitary gs next => (gs.map wt).sum + c2PathWeight wt next
  | .xMeasureReset _ onFalse onTrue => max (c2PathWeight wt onFalse) (c2PathWeight wt onTrue)

/-- The protected non-Clifford weight of one gate: 1 for `CCX` and for `P` with `k ≥ 3`, otherwise 0. -/
def c2NonCliffordWeight : Gate → Nat
  | .X _ => 0
  | .H _ => 0
  | .CX _ _ => 0
  | .CCX _ _ _ => 1
  | .P _ k _ => if 3 ≤ k then 1 else 0

theorem c2PathWeight_tCost (a : AdaptiveCircuit) : c2PathWeight tCost a = a.tCount := by
  induction a with
  | done => rfl
  | unitary gs next ih => simp only [c2PathWeight, ih, AdaptiveCircuit.tCount, ShorECDLP.tCount]
  | xMeasureReset q a b iha ihb => simp only [c2PathWeight, iha, ihb, AdaptiveCircuit.tCount]

theorem c2PathWeight_toffoli (a : AdaptiveCircuit) : c2PathWeight c2ToffoliWeight a = toffoliCount a := by
  induction a with
  | done => rfl
  | unitary gs next ih =>
    simp only [c2PathWeight, ih, toffoliCount, Nat.add_right_cancel_iff]
    congr 1
    apply List.map_congr_left
    intro g _
    cases g <;> rfl
  | xMeasureReset q a b iha ihb => simp only [c2PathWeight, iha, ihb, toffoliCount]

theorem c2PathWeight_nonClifford (a : AdaptiveCircuit) :
    c2PathWeight c2NonCliffordWeight a = nonCliffordCount a := by
  induction a with
  | done => rfl
  | unitary gs next ih =>
    simp only [c2PathWeight, ih, nonCliffordCount, Nat.add_right_cancel_iff]
    congr 1
    apply List.map_congr_left
    intro g _
    cases g <;> rfl
  | xMeasureReset q a b iha ihb => simp only [c2PathWeight, iha, ihb, nonCliffordCount]

theorem c2_resources_qubits (c : AdaptiveCircuit) : (resources c).qubits = c.qubitCount := rfl

theorem c2_resources_toffoli (c : AdaptiveCircuit) : (resources c).toffoli = toffoliCount c := rfl

theorem c2_resources_nonClifford (c : AdaptiveCircuit) : (resources c).nonClifford = nonCliffordCount c := rfl

/-! ## Straight-line fragments -/

theorem c2_literalGates_pathWeight (wt : Gate → Nat) {n s e : Nat} (gs : List Gate) (next : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    c2PathWeight wt ((literalGates gs next).instantiate read history) =
      (gs.map wt).sum + c2PathWeight wt (next.instantiate read history) := by
  induction gs with
  | nil => simp only [literalGates, List.map_nil, List.sum_nil, Nat.zero_add]
  | cons g gs ih =>
    simp only [literalGates, Straight.instantiate, TemplateGate.instantiate, c2PathWeight, ih,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem c2_recordGates_pathWeight (wt : Gate → Nat) {n s e : Nat} (i : Fin s) (gs : Circuit)
    (next : Straight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    c2PathWeight wt ((recordGates i gs next).instantiate read history) =
      ((if history i then gs else []).map wt).sum + c2PathWeight wt (next.instantiate read history) := by
  induction gs with
  | nil => simp [recordGates]
  | cons g gs ih =>
    simp only [recordGates, Straight.instantiate, c2PathWeight, ih]
    cases history i <;> simp [Nat.add_assoc]

/-- Jones's Toffoli in front of a continuation `q`, under any gate weight: the twelve literal gates, then the worse
of the two measured branches. The `true` branch carries the controlled-Z correction. -/
theorem c2JonesStraight_append_pathWeight (wt : Gate → Nat) {n c e : Nat} (a b t w : Wire)
    (q : Straight n (c+1) e) (read : ConstantBit n → Bool) (h' : Fin c → Bool) :
    c2PathWeight wt (((c2JonesStraight n c a b t w).append q).instantiate read h') =
      ((c2AndGadget a b w ++ [Gate.CX w t]).map wt).sum +
        max (c2PathWeight wt (q.instantiate read (Fin.lastCases false h')))
          (((controlledZ a b).map wt).sum + c2PathWeight wt (q.instantiate read (Fin.lastCases true h'))) := by
  rw [c2JonesStraight_append, c2_literalGates_pathWeight]
  simp only [Straight.instantiate, c2PathWeight, c2_recordGates_pathWeight, Fin.lastCases_last]
  simp

/-! ## The transform under a gate weight -/

/-- **The transform under any gate weight.** If the twelve literal gates of a Jones block weigh `J`, the
controlled-Z correction weighs 0 and every `CCX` weighs `K`, then on compatible histories (`h' ∘ f = h`) the
transform's worst-path weight plus `K` per literal `CCX` equals the original's plus `J` per literal `CCX`. Both
measured branches of a Jones block keep the old history, and an old measurement pairs equal outcomes. -/
theorem c2Transform_pathWeight (wt : Gate → Nat) (J K : Nat)
    (hJ : ∀ a b t w : Wire, ((c2AndGadget a b w ++ [Gate.CX w t]).map wt).sum = J)
    (hZ : ∀ a b : Wire, ((controlledZ a b).map wt).sum = 0)
    (hK : ∀ a b t : Wire, wt (.CCX a b t) = K)
    {n s e : Nat} (w : Wire) (p : Straight n s e) (c : Nat) (f : Fin s → Fin c)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (h' : Fin c → Bool) (hh : ∀ i, h' (f i) = h i) :
    c2PathWeight wt ((c2Transform w p c f).instantiate read h') + K * literalCCX p =
      c2PathWeight wt (p.instantiate read h) + J * literalCCX p := by
  induction p generalizing c with
  | done => rfl
  | gate g next ih =>
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_instantiate_gate w hg]
      have hn := ih c f h h' hh
      simp only [Straight.instantiate, c2PathWeight, literalCCX, hg, Nat.zero_add]
      omega
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      rw [c2Transform_instantiate_ccx, c2JonesStraight_append_pathWeight, hJ, hZ, Nat.zero_add]
      have h0 := ih (c+1) (c2ShiftMap f) h (Fin.lastCases false h') (c2ShiftMap_compat hh false)
      have h1 := ih (c+1) (c2ShiftMap f) h (Fin.lastCases true h') (c2ShiftMap_compat hh true)
      have hl : literalCCX (Straight.gate (.literal (.CCX a b t)) next) = 1 + literalCCX next := rfl
      have ht : c2PathWeight wt ((Straight.gate (.literal (.CCX a b t)) next).instantiate read h) =
          K + c2PathWeight wt (next.instantiate read h) := by
        simp only [Straight.instantiate, TemplateGate.instantiate, c2PathWeight, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, hK, Nat.add_zero]
      rw [hl, ht]
      simp only [Nat.mul_add, Nat.mul_one]
      rw [Nat.max_def]
      split <;> omega
  | recordGate i v g next ih =>
    rw [c2Transform_instantiate_recordGate, hh]
    have hn := ih c f h h' hh
    simp only [Straight.instantiate, c2PathWeight, literalCCX]
    omega
  | measure q next ih =>
    rw [c2Transform_instantiate_measure]
    have h0 := ih (c+1) (c2MeasureMap f) (Fin.lastCases false h) (Fin.lastCases false h')
      (c2MeasureMap_compat hh false)
    have h1 := ih (c+1) (c2MeasureMap f) (Fin.lastCases true h) (Fin.lastCases true h')
      (c2MeasureMap_compat hh true)
    simp only [Straight.instantiate, c2PathWeight, literalCCX]
    rw [Nat.max_def, Nat.max_def]
    split <;> split <;> omega

/-- **The protected Toffoli count.** On compatible histories the transform has exactly `literalCCX p` fewer
protected Toffolis than `p` on the worst path: a Jones block has none. Guarded `CCX` stay. -/
theorem c2Transform_toffoliCount {n s e : Nat} (w : Wire) (p : Straight n s e) (c : Nat) (f : Fin s → Fin c)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (h' : Fin c → Bool) (hh : ∀ i, h' (f i) = h i) :
    toffoliCount ((c2Transform w p c f).instantiate read h') + literalCCX p =
      toffoliCount (p.instantiate read h) := by
  have hw := c2Transform_pathWeight c2ToffoliWeight 0 1 (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) w p c f read h h' hh
  rw [c2PathWeight_toffoli, c2PathWeight_toffoli] at hw
  omega

/-- **The protected non-Clifford count.** On compatible histories the transform has exactly `3 * literalCCX p`
more non-Clifford gates than `p` on the worst path: four `P` with `k = 3` replace one `CCX`. -/
theorem c2Transform_nonCliffordCount {n s e : Nat} (w : Wire) (p : Straight n s e) (c : Nat)
    (f : Fin s → Fin c) (read : ConstantBit n → Bool) (h : Fin s → Bool) (h' : Fin c → Bool)
    (hh : ∀ i, h' (f i) = h i) :
    nonCliffordCount ((c2Transform w p c f).instantiate read h') =
      nonCliffordCount (p.instantiate read h) + 3 * literalCCX p := by
  have hw := c2Transform_pathWeight c2NonCliffordWeight 4 1 (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) w p c f read h h' hh
  rw [c2PathWeight_nonClifford, c2PathWeight_nonClifford] at hw
  omega

theorem c2Program_toffoliCount {n s e : Nat} (w : Wire) (p : Straight n s e) (read : ConstantBit n → Bool)
    (history : Fin s → Bool) :
    toffoliCount ((c2Program w p).instantiate read history) + literalCCX p =
      toffoliCount (p.instantiate read history) :=
  c2Transform_toffoliCount w p s (fun i => i) read history history (fun _ => rfl)

theorem c2Program_nonCliffordCount {n s e : Nat} (w : Wire) (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    nonCliffordCount ((c2Program w p).instantiate read history) =
      nonCliffordCount (p.instantiate read history) + 3 * literalCCX p :=
  c2Transform_nonCliffordCount w p s (fun i => i) read history history (fun _ => rfl)

/-! ## Literal Toffolis against the protected counters -/

/-- Per path: if every gate's first weight plus `m` per Toffoli is at most its second weight, the first worst-path
weight plus `m` per literal `CCX` is at most the second. Every literal `CCX` runs on every path. -/
theorem c2PathWeight_add_literalCCX_le (wt₁ wt₂ : Gate → Nat) (m : Nat)
    (hw : ∀ g, wt₁ g + m * c2ToffoliWeight g ≤ wt₂ g) {n s e : Nat} (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    c2PathWeight wt₁ (p.instantiate read history) + m * literalCCX p ≤
      c2PathWeight wt₂ (p.instantiate read history) := by
  have hle : ∀ g, wt₁ g ≤ wt₂ g := fun g => (Nat.le_add_right _ _).trans (hw g)
  have hif : ∀ (P : Prop) [Decidable P] (g : Gate), ((if P then [g] else []).map wt₁).sum ≤
      ((if P then [g] else []).map wt₂).sum := by
    intro P _ g
    split <;> simp [hle g]
  induction p with
  | done => simp [Straight.instantiate, c2PathWeight, literalCCX]
  | gate g next ih =>
    have hn := ih history
    have hg : ((g.instantiate read).map wt₁).sum + m * templateLiteralCCX g ≤
        ((g.instantiate read).map wt₂).sum := by
      cases g with
      | literal g =>
        simp only [TemplateGate.instantiate, templateLiteralCCX, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        exact hw g
      | whenBit r v g =>
        simp only [TemplateGate.instantiate, templateLiteralCCX, Nat.mul_zero, Nat.add_zero]
        exact hif _ g
    simp only [Straight.instantiate, c2PathWeight, literalCCX, Nat.mul_add]
    omega
  | recordGate i v g next ih =>
    have hn := ih history
    have hg := hif (history i = v) g
    simp only [Straight.instantiate, c2PathWeight, literalCCX]
    omega
  | measure q next ih =>
    have h0 := ih (Fin.lastCases false history)
    have h1 := ih (Fin.lastCases true history)
    simp only [Straight.instantiate, c2PathWeight, literalCCX]
    rw [Nat.max_def, Nat.max_def]
    split <;> split <;> omega

/-- Every literal `CCX` is a protected Toffoli on every path. -/
theorem c2_literalCCX_le_toffoliCount {n s e : Nat} (p : Straight n s e) (read : ConstantBit n → Bool)
    (history : Fin s → Bool) : literalCCX p ≤ toffoliCount (p.instantiate read history) := by
  have h := c2PathWeight_add_literalCCX_le (fun _ => 0) c2ToffoliWeight 1
    (fun g => by show 0 + 1 * c2ToffoliWeight g ≤ c2ToffoliWeight g; omega) p read history
  rw [c2PathWeight_toffoli] at h
  omega

/-- Every literal `CCX` is a protected non-Clifford gate on every path. -/
theorem c2_literalCCX_le_nonCliffordCount {n s e : Nat} (p : Straight n s e) (read : ConstantBit n → Bool)
    (history : Fin s → Bool) : literalCCX p ≤ nonCliffordCount (p.instantiate read history) := by
  have h := c2PathWeight_add_literalCCX_le (fun _ => 0) c2NonCliffordWeight 1
    (fun g => by cases g <;> simp [c2ToffoliWeight, c2NonCliffordWeight]) p read history
  rw [c2PathWeight_nonClifford] at h
  omega

/-- Per path, a literal `CCX` costs one non-Clifford gate and 7 T, every other gate at least as much T as
non-Clifford weight: `nonCliffordCount + 6 * literalCCX ≤ tCount`. -/
theorem c2_nonCliffordCount_add_literalCCX_le_tCount {n s e : Nat} (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    nonCliffordCount (p.instantiate read history) + 6 * literalCCX p ≤ (p.instantiate read history).tCount := by
  have h := c2PathWeight_add_literalCCX_le c2NonCliffordWeight tCost 6
    (fun g => by
      cases g with
      | P d k q =>
        simp only [c2NonCliffordWeight, c2ToffoliWeight, tCost]
        split <;> omega
      | _ => simp [c2NonCliffordWeight, c2ToffoliWeight, tCost]) p read history
  rw [c2PathWeight_nonClifford, c2PathWeight_tCost] at h
  exact h

/-! ## Entries -/

theorem c2_literalCCX_le_toffoli (E : StraightEntry) (Q : Point) :
    literalCCX E.program ≤ (resources (E.instantiate Q)).toffoli :=
  c2_literalCCX_le_toffoliCount E.program _ Fin.elim0

theorem c2_literalCCX_le_nonClifford (E : StraightEntry) (Q : Point) :
    literalCCX E.program ≤ (resources (E.instantiate Q)).nonClifford :=
  c2_literalCCX_le_nonCliffordCount E.program _ Fin.elim0

theorem c2_nonClifford_add_literalCCX_le_tModel (E : StraightEntry) (Q : Point) :
    (resources (E.instantiate Q)).nonClifford + 6 * literalCCX E.program ≤ (resources (E.instantiate Q)).tModel :=
  c2_nonCliffordCount_add_literalCCX_le_tCount E.program _ Fin.elim0

theorem c2Entry_toffoli (w : Wire) (E : StraightEntry) (Q : Point) :
    (resources ((c2Entry w E).instantiate Q)).toffoli + literalCCX E.program =
      (resources (E.instantiate Q)).toffoli :=
  c2Program_toffoliCount w E.program _ Fin.elim0

theorem c2Entry_nonClifford (w : Wire) (E : StraightEntry) (Q : Point) :
    (resources ((c2Entry w E).instantiate Q)).nonClifford =
      (resources (E.instantiate Q)).nonClifford + 3 * literalCCX E.program :=
  c2Program_nonCliffordCount w E.program _ Fin.elim0

/-! ## Programs without guarded Toffolis -/

/-- A template gate is not a guarded Toffoli: a literal gate, or a constant-controlled gate other than `CCX`. -/
def C2TemplateNoGuardedCCX {n : Nat} : TemplateGate n → Prop
  | .literal _ => True
  | .whenBit _ _ g => c2ToffoliWeight g = 0

/-- No `CCX` of `p` is guarded: no constant-controlled (`whenBit`) or record-controlled gate is a `CCX`. -/
def C2NoGuardedCCX {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .gate g next => C2TemplateNoGuardedCCX g ∧ C2NoGuardedCCX next
  | .recordGate _ _ g next => c2ToffoliWeight g = 0 ∧ C2NoGuardedCCX next
  | .measure _ next => C2NoGuardedCCX next

theorem c2_toffoliWeight_eq_literalCCX {n s e : Nat} (p : Straight n s e) (read : ConstantBit n → Bool) :
    C2NoGuardedCCX p → ∀ history : Fin s → Bool,
      c2PathWeight c2ToffoliWeight (p.instantiate read history) = literalCCX p := by
  induction p with
  | done => intro _ _; rfl
  | gate g next ih =>
    intro hp history
    have hn := ih hp.2 history
    have hg : ((g.instantiate read).map c2ToffoliWeight).sum = templateLiteralCCX g := by
      cases g with
      | literal g => simp [TemplateGate.instantiate, templateLiteralCCX]
      | whenBit r v g =>
        have h1 : c2ToffoliWeight g = 0 := hp.1
        simp only [TemplateGate.instantiate, templateLiteralCCX]
        split <;> simp [h1]
    simp only [Straight.instantiate, c2PathWeight, literalCCX, hn, hg]
  | recordGate i v g next ih =>
    intro hp history
    have hn := ih hp.2 history
    have h1 : c2ToffoliWeight g = 0 := hp.1
    simp only [Straight.instantiate, c2PathWeight, literalCCX, hn]
    split <;> simp [h1]
  | measure q next ih =>
    intro hp history
    simp only [Straight.instantiate, c2PathWeight, literalCCX, ih hp, max_self]

/-- **Without guarded Toffolis, the protected Toffoli count is the literal count** on every path. -/
theorem c2_toffoliCount_eq_literalCCX {n s e : Nat} (p : Straight n s e) (hp : C2NoGuardedCCX p)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    toffoliCount (p.instantiate read history) = literalCCX p := by
  rw [← c2PathWeight_toffoli]
  exact c2_toffoliWeight_eq_literalCCX p read hp history

/-- Without guarded Toffolis in the source, the transform has no protected Toffoli on any path. -/
theorem c2Program_toffoliCount_eq_zero {n s e : Nat} (w : Wire) (p : Straight n s e) (hp : C2NoGuardedCCX p)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    toffoliCount ((c2Program w p).instantiate read history) = 0 := by
  have h1 := c2Program_toffoliCount w p read history
  have h2 := c2_toffoliCount_eq_literalCCX p hp read history
  omega

theorem c2Entry_toffoli_eq_zero (w : Wire) (E : StraightEntry) (hE : C2NoGuardedCCX E.program) (Q : Point) :
    (resources ((c2Entry w E).instantiate Q)).toffoli = 0 :=
  c2Program_toffoliCount_eq_zero w E.program hE _ Fin.elim0

/-- Non-triviality: one constant-controlled `CCX`. It is a guarded Toffoli, and the transform keeps it. -/
def c2ExampleGuarded : Straight 1 0 0 := .gate (.whenBit ⟨0, .infinity, 0⟩ true (.CCX 0 1 2)) .done

theorem not_c2NoGuardedCCX_c2ExampleGuarded : ¬ C2NoGuardedCCX c2ExampleGuarded := fun h => Nat.one_ne_zero h.1

/-- With its constant bit set, the transformed example still has one protected Toffoli, so
`c2Program_toffoliCount_eq_zero` needs its premise. -/
theorem c2ExampleGuarded_toffoli :
    toffoliCount ((c2Program 3 c2ExampleGuarded).instantiate (fun _ => true) Fin.elim0) = 1 := by
  have h := c2Program_toffoliCount 3 c2ExampleGuarded (fun _ => true) Fin.elim0
  have h0 : literalCCX c2ExampleGuarded = 0 := rfl
  have h1 : toffoliCount (c2ExampleGuarded.instantiate (fun _ => true) Fin.elim0) = 1 := rfl
  omega

/-! ### Closure under the combinators of R34's round -/

theorem c2NoGuardedCCX_append {n a b c : Nat} (p : Straight n a b) (q : Straight n b c) :
    C2NoGuardedCCX (p.append q) ↔ C2NoGuardedCCX p ∧ C2NoGuardedCCX q := by
  induction p with
  | done => simp only [Straight.append, C2NoGuardedCCX, true_and]
  | gate g p ih => simp only [Straight.append, C2NoGuardedCCX, ih, and_assoc]
  | recordGate i v g p ih => simp only [Straight.append, C2NoGuardedCCX, ih, and_assoc]
  | measure w p ih => simp only [Straight.append, C2NoGuardedCCX, ih]

theorem c2NoGuardedCCX_castFinish {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    C2NoGuardedCCX (castFinish h p) ↔ C2NoGuardedCCX p := by
  subst f; rfl

theorem c2NoGuardedCCX_of_zeroOtherT {n s e : Nat} (p : Straight n s e) (hp : ZeroOtherT p) :
    C2NoGuardedCCX p := by
  induction p with
  | done => trivial
  | gate g next ih =>
    refine ⟨?_, ih hp.2⟩
    cases g with
    | literal g => trivial
    | whenBit r v g =>
      have h : tCost g = 0 := hp.1
      have hs := c2_tCost_split g
      show c2ToffoliWeight g = 0
      omega
  | recordGate i v g next ih =>
    have h : tCost g = 0 := hp.1
    have hs := c2_tCost_split g
    exact ⟨by omega, ih hp.2⟩
  | measure q next ih => exact ih hp

theorem c2NoGuardedCCX_reindexStraight {n m s e : Nat} (f : Fin n → Fin m) (p : Straight n s e) :
    C2NoGuardedCCX (reindexStraight f p) ↔ C2NoGuardedCCX p := by
  induction p with
  | done => exact Iff.rfl
  | gate g p ih =>
    cases g <;> simp only [reindexStraight, reindexGate, C2NoGuardedCCX, C2TemplateNoGuardedCCX, ih]
  | recordGate i v g p ih => simp only [reindexStraight, C2NoGuardedCCX, ih]
  | measure w p ih => simp only [reindexStraight, C2NoGuardedCCX, ih]

theorem c2NoGuardedCCX_literalGates {n s e : Nat} (gs : List Gate) (next : Straight n s e) :
    C2NoGuardedCCX (literalGates gs next) ↔ C2NoGuardedCCX next := by
  induction gs with
  | nil => exact Iff.rfl
  | cons g gs ih => simp only [literalGates, C2NoGuardedCCX, C2TemplateNoGuardedCCX, ih, true_and]

theorem c2NoGuardedCCX_gateProgram {n cursor : Nat} (gs : List (TemplateGate n)) :
    C2NoGuardedCCX (gateProgram (cursor := cursor) gs) ↔ ∀ g ∈ gs, C2TemplateNoGuardedCCX g := by
  induction gs with
  | nil => simp only [gateProgram, C2NoGuardedCCX, List.not_mem_nil, false_imp_iff, implies_true]
  | cons g gs ih => simp only [gateProgram, C2NoGuardedCCX, ih, List.forall_mem_cons]

theorem c2NoGuardedCCX_recordGates {n s e : Nat} (i : Fin s) (gs : Circuit) (next : Straight n s e)
    (hgs : ∀ g ∈ gs, c2ToffoliWeight g = 0) (hn : C2NoGuardedCCX next) :
    C2NoGuardedCCX (recordGates i gs next) := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))⟩

theorem c2NoGuardedCCX_andEraseProgram (n start : Nat) (a b t : Wire) :
    C2NoGuardedCCX (andEraseProgram n start a b t) := by
  show C2NoGuardedCCX (recordGates (Fin.last start) (controlledZ a b) .done)
  exact c2NoGuardedCCX_recordGates _ _ _ (by simp [controlledZ, c2ToffoliWeight]) trivial

theorem c2NoGuardedCCX_resetProgram (n start : Nat) (ws : List Wire) :
    C2NoGuardedCCX (resetProgram n start ws) := by
  induction ws generalizing start with
  | nil => trivial
  | cons w ws ih => simpa only [resetProgram, c2NoGuardedCCX_castFinish, C2NoGuardedCCX] using ih (start + 1)

theorem c2NoGuardedCCX_feedbackProgram {n s e : Nat} (dir : PhaseDir) (w : Wire) (is : List (Fin s)) (k : Nat)
    (next : Straight n s e) : C2NoGuardedCCX (feedbackProgram dir w is k next) ↔ C2NoGuardedCCX next := by
  induction is generalizing k with
  | nil => exact Iff.rfl
  | cons i is ih => simp only [feedbackProgram, C2NoGuardedCCX, c2ToffoliWeight, ih, true_and]

theorem c2NoGuardedCCX_fourierProgram (n : Nat) (dir : PhaseDir) (ws : List Wire) (start : Nat)
    (prior : List (Fin start)) : C2NoGuardedCCX (fourierProgram n dir ws start prior) := by
  induction ws generalizing start prior with
  | nil => trivial
  | cons w ws ih =>
    simp only [fourierProgram, c2NoGuardedCCX_castFinish, c2NoGuardedCCX_feedbackProgram, C2NoGuardedCCX]
    exact ih _ _

theorem c2NoGuardedCCX_offsetPhases {n s e : Nat} (t : Nat) (ws : List Wire) (i : Nat) (next : Straight n s e) :
    C2NoGuardedCCX (offsetPhases t ws i next) ↔ C2NoGuardedCCX next := by
  induction ws generalizing i with
  | nil => exact Iff.rfl
  | cons w ws ih => simp only [offsetPhases, c2NoGuardedCCX_literalGates, ih]

theorem c2NoGuardedCCX_prepareOuterBank {n s e : Nat} (wires : List Wire) (next : Straight n s e) :
    C2NoGuardedCCX (prepareOuterBank wires next) ↔ C2NoGuardedCCX next := by
  induction wires with
  | nil => exact Iff.rfl
  | cons w ws ih =>
    change C2NoGuardedCCX (.gate (.literal (.H w)) (prepareOuterBank ws next)) ↔ _
    simp only [C2NoGuardedCCX, C2TemplateNoGuardedCCX, ih, true_and]

theorem c2NoGuardedCCX_offsetWindow {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n)
    (hW : ∀ s, C2NoGuardedCCX (W.program s)) (start : Nat) :
    C2NoGuardedCCX ((offsetWindow t i wires W).program start) := by
  show C2NoGuardedCCX ((W.program start).append (offsetPhases t wires i .done))
  exact (c2NoGuardedCCX_append _ _).mpr ⟨hW start, (c2NoGuardedCCX_offsetPhases t wires i _).mpr trivial⟩

theorem c2NoGuardedCCX_outerAxis {n : Nat} (wires : Vector Wire 16) (ws : List (OuterWindow n))
    (h : ∀ w ∈ ws, ∀ s, C2NoGuardedCCX (w.program s)) (start : Nat) (prior : List (Fin start)) :
    C2NoGuardedCCX (outerAxis wires ws start prior) := by
  induction ws generalizing start prior with
  | nil => trivial
  | cons w ws ih =>
    simp only [outerAxis, c2NoGuardedCCX_castFinish, c2NoGuardedCCX_append, c2NoGuardedCCX_prepareOuterBank,
      c2NoGuardedCCX_fourierProgram, true_and]
    exact ⟨h w List.mem_cons_self start, ih (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) _ _⟩

/-- A lookup operation has no guarded Toffoli: its template gates have none, and an erase is a measurement with a
record-controlled `CZ`. -/
def C2LookupOpNoGuardedCCX {n : Nat} : LookupOp n → Prop
  | .gates gs => ∀ g ∈ gs, C2TemplateNoGuardedCCX g
  | .erase _ _ _ => True

theorem c2NoGuardedCCX_lookupProgram (n : Nat) (ops : List (LookupOp n))
    (hops : ∀ op ∈ ops, C2LookupOpNoGuardedCCX op) (start : Nat) :
    C2NoGuardedCCX (lookupProgram n ops start) := by
  induction ops generalizing start with
  | nil => trivial
  | cons op ops ih =>
    have hrest := ih (fun op' h' => hops op' (List.mem_cons_of_mem _ h'))
    have hop := hops op List.mem_cons_self
    cases op with
    | gates gs =>
      simp only [lookupProgram]
      exact (c2NoGuardedCCX_append _ _).mpr ⟨(c2NoGuardedCCX_gateProgram gs).mpr hop, hrest start⟩
    | erase a b t =>
      simp only [lookupProgram, c2NoGuardedCCX_castFinish]
      exact (c2NoGuardedCCX_append _ _).mpr ⟨c2NoGuardedCCX_andEraseProgram n start a b t, hrest (start+1)⟩

theorem c2_ordinaryOp_noGuardedCCX {n : Nat} (gs : Circuit) : C2LookupOpNoGuardedCCX (ordinaryOp (n := n) gs) := by
  intro g hg
  obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
  trivial

/-- Unary iteration adds literal gates and erases; its leaves bring their own gates. -/
theorem c2_unaryLookupOps_noGuardedCCX {n : Nat} (leaf : Nat → Wire → List (TemplateGate n))
    (hleaf : ∀ l q, ∀ g ∈ leaf l q, C2TemplateNoGuardedCCX g) (tree : UnaryActionTree) (q : Wire)
    (anc : List Wire) : ∀ op ∈ unaryLookupOps leaf tree q anc, C2LookupOpNoGuardedCCX op := by
  induction tree generalizing q anc with
  | leaf l =>
    intro op hop
    simp only [unaryLookupOps, List.mem_cons, List.not_mem_nil, or_false] at hop
    subst hop
    exact hleaf l q
  | node bit zero one ihz iho =>
    cases anc with
    | nil =>
      intro op hop
      simp only [unaryLookupOps, List.not_mem_nil] at hop
    | cons path rest =>
      have hz := ihz path rest
      have ho := iho path rest
      intro op hop
      simp only [unaryLookupOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with (((rfl | h) | rfl) | h) | (rfl | rfl | rfl | rfl)
      · exact c2_ordinaryOp_noGuardedCCX _
      · exact hz op h
      · exact c2_ordinaryOp_noGuardedCCX _
      · exact ho op h
      · exact c2_ordinaryOp_noGuardedCCX _
      · exact c2_ordinaryOp_noGuardedCCX _
      · trivial
      · exact c2_ordinaryOp_noGuardedCCX _

theorem c2_lookupLeafGates_noGuardedCCX {n : Nat} (control : Wire) (ports : List (ConstantBit n × Wire)) :
    ∀ g ∈ lookupLeafGates control ports, C2TemplateNoGuardedCCX g := by
  intro g hg
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
  rfl

/-! ### R34's round has no guarded Toffoli

The concrete programs stay locally irreducible: closing a goal `C2NoGuardedCCX P` can unfold `P` through its
`castFinish`, whose index equation then evaluates the 65,535 lookup operations, the axis counts or the reset list. -/

attribute [local irreducible] a3FirstLookupProgram o3bRound o3bLeftAdditions o3bRightAxisWindows resetWires

theorem c2NoGuardedCCX_fixedTableEntry {n e : Nat} (f : Fin n → PointCoeff) (p : Straight n 0 e) :
    C2NoGuardedCCX (fixedTableEntry f p).program ↔ C2NoGuardedCCX p :=
  c2NoGuardedCCX_reindexStraight _ p

/-- The shape of an O3b/A3 round inside its final cast: `X q`, the first block, two axes, `X q` and a reset. -/
theorem c2NoGuardedCCX_roundShape {n s a b c d : Nat} (q : Wire) (first : Straight n s a)
    (left : Straight n a b) (right : Straight n b c) (reset : Straight n c d)
    (h1 : C2NoGuardedCCX first) (h2 : C2NoGuardedCCX left) (h3 : C2NoGuardedCCX right)
    (h4 : C2NoGuardedCCX reset) :
    C2NoGuardedCCX (.gate (.literal (.X q)) (first.append (left.append (right.append
      (.gate (.literal (.X q)) reset))))) :=
  ⟨trivial, (c2NoGuardedCCX_append _ _).mpr ⟨h1, (c2NoGuardedCCX_append _ _).mpr ⟨h2,
    (c2NoGuardedCCX_append _ _).mpr ⟨h3, trivial, h4⟩⟩⟩⟩

/-- The first window's operations: unary iteration whose leaves are constant-controlled `CX`. -/
theorem a3FirstLookupOps_noGuardedCCX : ∀ op ∈ a3FirstLookupOps, C2LookupOpNoGuardedCCX op := by
  apply c2_unaryLookupOps_noGuardedCCX
  intro l q
  simp only [a3FirstLeaf]
  exact c2_lookupLeafGates_noGuardedCCX q _

theorem a3FirstWindow_noGuardedCCX (start : Nat) : C2NoGuardedCCX (a3FirstWindow.program start) := by
  simp only [a3FirstWindow, c2NoGuardedCCX_reindexStraight, a3FirstLookupProgram, c2NoGuardedCCX_castFinish]
  exact c2NoGuardedCCX_lookupProgram 32768 a3FirstLookupOps a3FirstLookupOps_noGuardedCCX start

theorem a3FirstBlock_noGuardedCCX (start : Nat) : C2NoGuardedCCX (a3FirstBlock start) := by
  simp only [a3FirstBlock, c2NoGuardedCCX_castFinish, c2NoGuardedCCX_append, c2NoGuardedCCX_prepareOuterBank,
    c2NoGuardedCCX_offsetPhases, c2NoGuardedCCX_fourierProgram, and_true]
  exact a3FirstWindow_noGuardedCCX start

theorem o3bAddWindow_noGuardedCCX (W : A3AddWindow) (start : Nat) :
    C2NoGuardedCCX ((o3bAddWindow W).program start) :=
  c2NoGuardedCCX_of_zeroOtherT _ (o3bAddWindow_zeroOtherT W start)

/-- **R34's round has no guarded Toffoli**: the first block, both axes (the 29 addition windows and the right axis's
offset gates), the Fourier banks and the reset. -/
theorem o3bRound_noGuardedCCX (start : Nat) : C2NoGuardedCCX (o3bRound start) := by
  rw [o3bRound, c2NoGuardedCCX_castFinish]
  apply c2NoGuardedCCX_roundShape
  · exact a3FirstBlock_noGuardedCCX start
  · exact c2NoGuardedCCX_outerAxis a3BankWires o3bLeftAdditions
      (fun w hw s => by
        obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
        exact o3bAddWindow_noGuardedCCX W s) _ _
  · exact c2NoGuardedCCX_outerAxis a3BankWires o3bRightAxisWindows
      (fun w hw s => by
        obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
        exact c2NoGuardedCCX_offsetWindow _ _ _ _ (o3bAddWindow_noGuardedCCX W) s) _ _
  · exact c2NoGuardedCCX_resetProgram _ _ _

/-! ## R34 at the scratch wire 839: the certificate -/

attribute [local irreducible] o3bEntry

/-- Declared bounds of C2's entry: B1's 855 labels and the scratch wire, R34's T bound less two per replaced
Toffoli, and R34's records plus one per replaced Toffoli. -/
def o3bJBounds : Bounds := ⟨856, 10569018759, 2991749427⟩

/-- **C2's one-round certificate** (C2e): the protected certificate of `o3bJEntry` (Jones's Toffoli in every
literal `CCX` of R34's program, scratch wire 839) with `⟨856, 10569018759, 2991749427⟩`, read through the
translated layout `o3bJLayout`. -/
theorem o3bJEntry_certificate_unconditional : Certificate officialLimits o3bJLayout o3bJEntry o3bJBounds where
  gateBudget := by
    have h := o3bJEntry_gateSlots
    show o3bJEntry.program.gateSlots ≤ 4000000000000000
    omega
  recordBudget := by
    have h := o3bJEntry_finalCursor.2
    show o3bJEntry.finalCursor ≤ 50000000000
    omega
  tableBudget := by
    rw [o3bJEntry_coefficients]
    exact o3bEntry_certificate_unconditional.tableBudget
  candidateBudget := by
    rw [o3bJLayout_candidateBudget]
    exact o3bEntry_certificate_unconditional.candidateBudget
  wellFormed := o3bJEntry_wellFormed
  resources := fun Q => ⟨by rw [c2_resources_qubits]; exact o3bJEntry_qubitCount Q, o3bJEntry_tModel Q,
    o3bJEntry_measurements Q⟩
  success := o3bJEntry_success

/-- The declared score is the T-model bound. -/
theorem o3bJEntry_declaredScore : declaredScore o3bJBounds = 10569018759 := rfl

/-- C2 against R34 (`o3bBounds = ⟨855, 14796419403, 877975227⟩`): a lower declared T bound, one more qubit and a
larger measurement bound. -/
theorem o3bJBounds_vs_o3bBounds :
    o3bJBounds.tModel < o3bBounds.tModel ∧ o3bBounds.qubits < o3bJBounds.qubits ∧
      o3bBounds.measurements < o3bJBounds.measurements := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The T bound falls by 4,227,400,644 = 2 × 2,113,700,322, two per literal Toffoli of R36's lower bound. -/
theorem o3bJBounds_tModel_saving : o3bJBounds.tModel + 4227400644 = o3bBounds.tModel := rfl

/-- The measurement bound rises by 2,113,774,200, one per literal Toffoli of R36's upper bound. -/
theorem o3bJBounds_measurements_growth : o3bBounds.measurements + 2113774200 = o3bJBounds.measurements := rfl

/-- Every instantiation has 877,975,227 + L measurements on its worst path, where L is R34's literal Toffoli count.
L is only bounded (R36), so the certificate states the bound 2,991,749,427. -/
theorem o3bJEntry_measurements_eq (Q : Point) :
    (resources (o3bJEntry.instantiate Q)).measurements = 877975227 + literalCCX o3bEntry.program := by
  have h1 := c2Entry_measurements 839 o3bEntry Q
  have h2 := o3bEntry_measurements Q
  rw [o3bJEntry]
  omega

/-! ## The diagnostics (D-024) -/

/-- R34's program has no guarded Toffoli (`o3bRound_noGuardedCCX`). -/
theorem o3bEntry_noGuardedCCX : C2NoGuardedCCX o3bEntry.program := by
  rw [o3bEntry, c2NoGuardedCCX_fixedTableEntry]
  exact o3bRound_noGuardedCCX 0

/-- **R34's protected Toffoli count is its literal count** `L = literalCCX o3bEntry.program`, for every `Q`. -/
theorem o3bEntry_toffoli_eq (Q : Point) :
    (resources (o3bEntry.instantiate Q)).toffoli = literalCCX o3bEntry.program :=
  c2_toffoliCount_eq_literalCCX o3bEntry.program o3bEntry_noGuardedCCX _ Fin.elim0

/-- R34's protected Toffoli count, for every `Q`: R36's interval for L. Its upper end is ⌊14,796,419,403 / 7⌋
(`literalCCX_o3bEntry_le`). -/
theorem o3bEntry_toffoli (Q : Point) :
    2113700322 ≤ (resources (o3bEntry.instantiate Q)).toffoli ∧
      (resources (o3bEntry.instantiate Q)).toffoli ≤ 2113774200 := by
  rw [o3bEntry_toffoli_eq]
  exact literalCCX_o3bEntry_bounds

/-- R34's protected non-Clifford count, for every `Q`: at least its literal Toffolis, and at most its T bound less
6 per literal Toffoli. -/
theorem o3bEntry_nonClifford (Q : Point) :
    2113700322 ≤ (resources (o3bEntry.instantiate Q)).nonClifford ∧
      (resources (o3bEntry.instantiate Q)).nonClifford ≤ 2114217471 := by
  have h1 := c2_literalCCX_le_nonClifford o3bEntry Q
  have h2 := c2_nonClifford_add_literalCCX_le_tModel o3bEntry Q
  have h3 := o3bEntry_tModel Q
  have h4 := literalCCX_o3bEntry_ge
  omega

/-- C2's protected Toffoli count is R34's less L, for every `Q`. -/
theorem o3bJEntry_toffoli_add (Q : Point) :
    (resources (o3bJEntry.instantiate Q)).toffoli + literalCCX o3bEntry.program =
      (resources (o3bEntry.instantiate Q)).toffoli := by
  rw [o3bJEntry]
  exact c2Entry_toffoli 839 o3bEntry Q

/-- C2's protected non-Clifford count is R34's plus 3L, for every `Q`. -/
theorem o3bJEntry_nonClifford_eq (Q : Point) :
    (resources (o3bJEntry.instantiate Q)).nonClifford =
      (resources (o3bEntry.instantiate Q)).nonClifford + 3 * literalCCX o3bEntry.program := by
  rw [o3bJEntry]
  exact c2Entry_nonClifford 839 o3bEntry Q

/-- **C2's protected Toffoli count is 0**, for every `Q`: R34's program has no guarded Toffoli, and the transform
replaces every literal one. -/
theorem o3bJEntry_toffoli (Q : Point) : (resources (o3bJEntry.instantiate Q)).toffoli = 0 := by
  rw [o3bJEntry]
  exact c2Entry_toffoli_eq_zero 839 o3bEntry o3bEntry_noGuardedCCX Q

/-- **C2's protected non-Clifford count**, for every `Q`: between 4 × 2,113,700,322 and
14,796,419,403 − 3 × 2,113,700,322. -/
theorem o3bJEntry_nonClifford (Q : Point) :
    8454801288 ≤ (resources (o3bJEntry.instantiate Q)).nonClifford ∧
      (resources (o3bJEntry.instantiate Q)).nonClifford ≤ 8455318437 := by
  have h1 := o3bJEntry_nonClifford_eq Q
  have h2 := c2_literalCCX_le_nonClifford o3bEntry Q
  have h3 := c2_nonClifford_add_literalCCX_le_tModel o3bEntry Q
  have h4 := o3bEntry_tModel Q
  have h5 := literalCCX_o3bEntry_ge
  omega

/-- The diagnostics move against the T score: for every `Q`, C2 has fewer protected Toffolis and more
non-Clifford gates than R34. -/
theorem o3bJEntry_diagnostics_vs_o3bEntry (Q : Point) :
    (resources (o3bJEntry.instantiate Q)).toffoli < (resources (o3bEntry.instantiate Q)).toffoli ∧
      (resources (o3bEntry.instantiate Q)).nonClifford < (resources (o3bJEntry.instantiate Q)).nonClifford := by
  have h1 := o3bJEntry_toffoli Q
  have h2 := (o3bEntry_toffoli Q).1
  have h3 := (o3bEntry_nonClifford Q).2
  have h4 := (o3bJEntry_nonClifford Q).1
  omega

/-- R34's diagnostic bounds: Toffoli ≤ 2,113,774,200 and non-Clifford ≤ 2,114,217,471. -/
def o3bExtendedBounds : ExtendedBounds := ⟨2113774200, 2114217471⟩

/-- C2's diagnostic bounds: Toffoli ≤ 0 and non-Clifford ≤ 8,455,318,437. -/
def o3bJExtendedBounds : ExtendedBounds := ⟨0, 8455318437⟩

/-- R34's certificate with its diagnostics, as the protected `ExtendedCertificate`. -/
theorem o3bEntry_extended_certificate :
    ExtendedCertificate officialLimits o3bLayout o3bEntry o3bBounds o3bExtendedBounds where
  certificate := o3bEntry_certificate_unconditional
  diagnostics := fun Q => ⟨(o3bEntry_toffoli Q).2, (o3bEntry_nonClifford Q).2⟩

/-- **C2's certificate with its diagnostics** (D-024), as the protected `ExtendedCertificate`. -/
theorem o3bJEntry_extended_certificate :
    ExtendedCertificate officialLimits o3bJLayout o3bJEntry o3bJBounds o3bJExtendedBounds where
  certificate := o3bJEntry_certificate_unconditional
  diagnostics := fun Q => ⟨(o3bJEntry_toffoli Q).le, (o3bJEntry_nonClifford Q).2⟩

/-! ## Non-vacuity -/

/-- Non-vacuity: at the generator `Q = G` (`d = 1`) the certificate's success premise holds. Its resource and
diagnostic bounds apply to the same instantiated circuit. -/
theorem o3bJEntry_generator :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((o3bJEntry.instantiate G).run.filter
        (fun b => (verifiedCandidate o3bJLayout G b.history).isSome)) (ket zeroBasisState) ∧
      (resources (o3bJEntry.instantiate G)).qubits ≤ 856 ∧
      (resources (o3bJEntry.instantiate G)).tModel ≤ 10569018759 ∧
      (resources (o3bJEntry.instantiate G)).measurements ≤ 2991749427 ∧
      (resources (o3bJEntry.instantiate G)).toffoli = 0 ∧
      8454801288 ≤ (resources (o3bJEntry.instantiate G)).nonClifford := by
  have hc := o3bJEntry_certificate_unconditional
  exact ⟨hc.success G 1 G_ne_zero (one_nsmul G).symm, (hc.resources G).1, (hc.resources G).2.1,
    (hc.resources G).2.2, o3bJEntry_toffoli G, (o3bJEntry_nonClifford G).1⟩

end ShorECDLP.Paper2607_13816.ChallengeMigration
