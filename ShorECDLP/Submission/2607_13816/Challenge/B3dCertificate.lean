import ShorECDLP.Submission.«2607_13816».Challenge.B3dCount

/-!
# B3d, part 2: C2 on the 853-qubit entry (R43)

Task B3d (D-030). **The entry** `b3dEntry := c2Entry 839 b3abEntry` replaces every literal `CCX` of B3ab's program (R42)
by Jones's Toffoli on the scratch wire 839 (C2, R35–R39). **The layout** `b3dLayout := c2Layout b3abEntry b3bLayout`
reads B3ab's decoder layout through B3ab's own record map `c2RecordIndex b3abEntry.program`, not R34's (R38's
stale-layout check). The coefficient table is B3ab's, which is R34's.

**The certificate** `b3dEntry_certificate_unconditional` is the protected `Certificate officialLimits b3dLayout b3dEntry
b3dBounds` with `b3dBounds = ⟨854, 10569018759, 2991749427⟩`: R39's T-model and measurement ceilings with two fewer
qubits. With `L = literalCCX b3abEntry.program` (`literalCCX_b3abEntry_bounds`: 2,113,700,322 ≤ L ≤ 2,113,774,200):
- qubits: every instantiated circuit uses only `839 :: b3abSupport`, 854 labels (`c2Entry_wires`,
  `b3abEntry_straightWires`). It uses all of them (`b3dEntry_wireSet`): the transform keeps every source wire
  (`c2Transform_wires_superset`), B3ab's terminal reset names its 853 labels, and the first Jones gadget names 839
  (`c2Transform_scratch_mem`). So the count is exactly 854 (`b3dEntry_qubits_eq`);
- T-model: B3ab's T less 2L on every path (`c2Entry_tModel`), at most 14,796,419,403 − 2 × 2,113,700,322;
- measurements: exactly 877,975,227 + L (`b3dEntry_measurements_eq`), at most 2,991,749,427;
- gate slots: B3ab's + 14L (`b3dEntry_gateSlots_eq`), which is R39's + 117 (`b3dEntry_gateSlots_vs_o3bJEntry`);
- success: C2's transfer (`c2Entry_success_transfer`, which needs `b3abEntry_wellFormed` and `b3abEntry_fresh839`)
  gives B3ab's accepted mass for every `Q` (`b3dEntry_transfer_b3ab`), and R42's `b3abEntry_success` gives 99/100.

**The diagnostics** (D-024, as for R39): the protected Toffoli count is 0 for every `Q` (`b3dEntry_toffoli`; B3ab's
program has no guarded `CCX`, `b3abEntry_noGuardedCCX`, R37 N1), and the non-Clifford count lies in
[8,454,801,288, 8,455,318,437] (`b3dEntry_nonClifford`). `b3dEntry_extended_certificate` packages them as the
protected `ExtendedCertificate` with ⟨0, 8455318437⟩.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] b3abEntry o3bEntry

/-! ## The entry, the layout and the bounds -/

/-- **The B3d entry**: Jones's Toffoli in every literal `CCX` of B3ab's program (R42), on the scratch wire 839. -/
def b3dEntry : StraightEntry := c2Entry 839 b3abEntry

/-- B3ab's decoder layout `b3bLayout`, translated to `b3dEntry`'s records by B3ab's own record map. -/
def b3dLayout : DecodeLayout := c2Layout b3abEntry b3bLayout

/-- Declared bounds: B3ab's 853 labels and the scratch wire, R39's T bound and R39's measurement bound. -/
def b3dBounds : Bounds := ⟨854, 10569018759, 2991749427⟩

/-! ## Well-formedness, table and records -/

theorem b3dEntry_wellFormed : b3dEntry.program.WellFormed := by
  rw [b3dEntry]
  exact c2Entry_wellFormed 839 b3abEntry b3abEntry_wellFormed b3abEntry_fresh839

theorem b3dEntry_coefficients : b3dEntry.coefficients = b3abEntry.coefficients := by
  rw [b3dEntry]
  exact c2Entry_coefficients 839 b3abEntry

/-- The new final cursor is `877,975,227 + L ≤ 2,991,749,427`. -/
theorem b3dEntry_finalCursor :
    b3dEntry.finalCursor = 877975227 + literalCCX b3abEntry.program ∧ b3dEntry.finalCursor ≤ 2991749427 := by
  have h := c2Entry_finalCursor 839 b3abEntry
  have h2 := b3abEntry_finalCursor
  have hl := literalCCX_b3abEntry_le
  rw [b3dEntry]
  exact ⟨by omega, by omega⟩

/-! ## Resources -/

/-- On every path the T count is B3ab's less two per literal Toffoli. -/
theorem b3dEntry_tModel_eq (Q : Point) :
    (resources (b3dEntry.instantiate Q)).tModel + 2 * literalCCX b3abEntry.program =
      (resources (b3abEntry.instantiate Q)).tModel := by
  rw [b3dEntry]
  exact c2Entry_tModel 839 b3abEntry Q

theorem b3dEntry_tModel (Q : Point) : (resources (b3dEntry.instantiate Q)).tModel ≤ 10569018759 := by
  have h1 := b3dEntry_tModel_eq Q
  have h2 := b3abEntry_tModel Q
  have h3 := literalCCX_b3abEntry_ge
  omega

/-- **Exactly 877,975,227 + L measurements** on the worst path, for every `Q`. -/
theorem b3dEntry_measurements_eq (Q : Point) :
    (resources (b3dEntry.instantiate Q)).measurements = 877975227 + literalCCX b3abEntry.program := by
  have h1 := c2Entry_measurements 839 b3abEntry Q
  have h2 := b3abEntry_measurements Q
  rw [b3dEntry]
  omega

theorem b3dEntry_measurements (Q : Point) :
    (resources (b3dEntry.instantiate Q)).measurements ≤ 2991749427 := by
  have h1 := b3dEntry_measurements_eq Q
  have h2 := literalCCX_b3abEntry_le
  omega

/-- **Gate slots: B3ab's + 14L**, twelve gates and a correction in place of each literal Toffoli. -/
theorem b3dEntry_gateSlots_eq :
    b3dEntry.program.gateSlots = b3abEntry.program.gateSlots + 14 * literalCCX b3abEntry.program := by
  rw [b3dEntry]
  exact c2Entry_gateSlots 839 b3abEntry

theorem b3dEntry_gateSlots : b3dEntry.program.gateSlots ≤ 73127175377 := by
  have h1 := b3dEntry_gateSlots_eq
  have h2 := b3abEntry_gateSlots
  have h3 := o3bEntry_gateSlots
  have h4 := literalCCX_b3abEntry_le
  omega

/-- Every instantiated circuit uses only B3ab's 853 labels and the scratch wire. -/
theorem b3dEntry_wires (Q : Point) : (b3dEntry.instantiate Q).wires ⊆ 839 :: b3abSupport := by
  intro x hx
  rw [b3dEntry] at hx
  rcases List.mem_insert_iff.mp (c2Entry_wires 839 b3abEntry Q hx) with rfl | hx'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (b3abEntry_straightWires hx')

/-- **At most 854 qubits**, for every `Q`: B3ab's 853 labels and the scratch wire 839. -/
theorem b3dEntry_qubitCount (Q : Point) : (b3dEntry.instantiate Q).qubitCount ≤ 854 := by
  have hs := b3dEntry_wires Q
  have hfin : (b3dEntry.instantiate Q).wires.toFinset ⊆ (839 :: b3abSupport).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hx))
  have hlen : (839 :: b3abSupport).length = 854 := by rw [List.length_cons, b3abSupport_length]
  have hc := (Finset.card_le_card hfin).trans ((List.toFinset_card_le _).trans_eq hlen)
  simpa only [AdaptiveCircuit.qubitCount, List.card_toFinset] using hc

/-- The two flags stay out: neither 837 nor 838 is a wire of any instantiated B3d circuit. -/
theorem b3dEntry_837_838 (Q : Point) :
    (837 : Wire) ∉ (b3dEntry.instantiate Q).wires ∧ (838 : Wire) ∉ (b3dEntry.instantiate Q).wires := by
  constructor
  · intro h
    rcases List.mem_cons.mp (b3dEntry_wires Q h) with h | h
    · exact absurd h (by decide)
    · exact b3abSupport_837 h
  · intro h
    rcases List.mem_cons.mp (b3dEntry_wires Q h) with h | h
    · exact absurd h (by decide)
    · exact b3abSupport_838 h

/-! ## Every label is used: exactly 854 qubits -/

theorem b3d_mem_literalGates_gates {n s e : Nat} (gs : List Gate) (next : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) {x : Wire} (hx : x ∈ circuitWires gs) :
    x ∈ ((literalGates gs next).instantiate read h).wires := by
  induction gs with
  | nil => simp [circuitWires] at hx
  | cons g gs ih =>
    change x ∈ circuitWires [g] ++ ((literalGates gs next).instantiate read h).wires
    simp only [circuitWires, List.flatMap_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact List.mem_append_left _ (by simpa [circuitWires] using hx)
    · exact List.mem_append_right _ (ih hx)

theorem b3d_mem_literalGates_next {n s e : Nat} (gs : List Gate) (next : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) {x : Wire} (hx : x ∈ (next.instantiate read h).wires) :
    x ∈ ((literalGates gs next).instantiate read h).wires := by
  induction gs with
  | nil => exact hx
  | cons g gs ih =>
    change x ∈ circuitWires [g] ++ ((literalGates gs next).instantiate read h).wires
    exact List.mem_append_right _ ih

theorem b3d_mem_recordGates_next {n s e : Nat} (i : Fin s) (gs : Circuit) (next : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) {x : Wire} (hx : x ∈ (next.instantiate read h).wires) :
    x ∈ ((recordGates i gs next).instantiate read h).wires := by
  induction gs with
  | nil => exact hx
  | cons g gs ih =>
    change x ∈ circuitWires _ ++ ((recordGates i gs next).instantiate read h).wires
    exact List.mem_append_right _ ih

/-- A template gate with a literal Toffoli is a literal `CCX`. -/
theorem b3d_ccx_of_templateLiteralCCX {n : Nat} (g : TemplateGate n) (hg : ¬ templateLiteralCCX g = 0) :
    ∃ a b t, g = .literal (.CCX a b t) := by
  cases g with
  | literal g =>
    cases g with
    | CCX a b t => exact ⟨a, b, t, rfl⟩
    | X _ => exact absurd rfl hg
    | H _ => exact absurd rfl hg
    | CX _ _ => exact absurd rfl hg
    | P _ _ _ => exact absurd rfl hg
  | whenBit _ _ _ => exact absurd rfl hg

/-- **C2's transform keeps every source wire**: on compatible histories, every wire of the instantiated source is a
wire of the instantiated transform. A literal `CCX a b t` becomes a gadget that names `a`, `b` and `t`, and both
outcomes of its measurement continue with the transformed rest. -/
theorem c2Transform_wires_superset {n : Nat} (w : Wire) {s e : Nat} (p : Straight n s e) :
    ∀ (c : Nat) (f : Fin s → Fin c) (read : ConstantBit n → Bool) (h : Fin s → Bool) (h' : Fin c → Bool),
      (∀ i, h' (f i) = h i) → (p.instantiate read h).wires ⊆ ((c2Transform w p c f).instantiate read h').wires := by
  induction p with
  | done => intro c f read h h' _; exact List.nil_subset _
  | gate g next ih =>
    intro c f read h h' hh x hx
    change x ∈ circuitWires (g.instantiate read) ++ (next.instantiate read h).wires at hx
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_instantiate_gate w hg]
      change x ∈ circuitWires (g.instantiate read) ++ ((c2Transform w next c f).instantiate read h').wires
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (ih c f read h h' hh hx)
    · obtain ⟨a, b, t, rfl⟩ := b3d_ccx_of_templateLiteralCCX g hg
      rw [c2Transform_instantiate_ccx, c2JonesStraight_append]
      rcases List.mem_append.mp hx with hx | hx
      · apply b3d_mem_literalGates_gates
        have hx' : x = a ∨ x = b ∨ x = t := by
          simpa [TemplateGate.instantiate, circuitWires, gateWires] using hx
        rcases hx' with rfl | rfl | rfl <;> simp [c2AndGadget, c2AndDiag, circuitWires, gateWires]
      · apply b3d_mem_literalGates_next
        change x ∈ w :: (_ ++ _)
        apply List.mem_cons_of_mem
        apply List.mem_append_left
        apply b3d_mem_recordGates_next
        exact ih (c+1) (c2ShiftMap f) read h (Fin.lastCases false h') (c2ShiftMap_compat hh false) hx
  | recordGate i v g next ih =>
    intro c f read h h' hh x hx
    rw [c2Transform_instantiate_recordGate]
    change x ∈ circuitWires (if h i = v then [g] else []) ++ (next.instantiate read h).wires at hx
    change x ∈ circuitWires (if h' (f i) = v then [g] else []) ++
      ((c2Transform w next c f).instantiate read h').wires
    rw [hh i]
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih c f read h h' hh hx)
  | measure q next ih =>
    intro c f read h h' hh x hx
    rw [c2Transform_instantiate_measure]
    change x ∈ q :: ((next.instantiate read (Fin.lastCases false h)).wires ++
      (next.instantiate read (Fin.lastCases true h)).wires) at hx
    change x ∈ q :: (((c2Transform w next (c+1) (c2MeasureMap f)).instantiate read (Fin.lastCases false h')).wires ++
      ((c2Transform w next (c+1) (c2MeasureMap f)).instantiate read (Fin.lastCases true h')).wires)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (ih (c+1) (c2MeasureMap f) read (Fin.lastCases false h)
          (Fin.lastCases false h') (c2MeasureMap_compat hh false) hx)
      · exact List.mem_append_right _ (ih (c+1) (c2MeasureMap f) read (Fin.lastCases true h)
          (Fin.lastCases true h') (c2MeasureMap_compat hh true) hx)

/-- **C2's transform names its scratch wire** as soon as the source has a literal Toffoli: the first gadget acts on
`w`, on every path. -/
theorem c2Transform_scratch_mem {n : Nat} (w : Wire) {s e : Nat} (p : Straight n s e) :
    ∀ (c : Nat) (f : Fin s → Fin c) (read : ConstantBit n → Bool) (h' : Fin c → Bool),
      1 ≤ literalCCX p → w ∈ ((c2Transform w p c f).instantiate read h').wires := by
  induction p with
  | done => intro c f read h' hl; simp [literalCCX] at hl
  | gate g next ih =>
    intro c f read h' hl
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_instantiate_gate w hg]
      have h2 : literalCCX (Straight.gate g next) = templateLiteralCCX g + literalCCX next := rfl
      have hn : 1 ≤ literalCCX next := by omega
      exact List.mem_append_right _ (ih c f read h' hn)
    · obtain ⟨a, b, t, rfl⟩ := b3d_ccx_of_templateLiteralCCX g hg
      rw [c2Transform_instantiate_ccx, c2JonesStraight_append]
      apply b3d_mem_literalGates_gates
      simp [c2AndGadget, c2AndDiag, circuitWires, gateWires]
  | recordGate i v g next ih =>
    intro c f read h' hl
    rw [c2Transform_instantiate_recordGate]
    exact List.mem_append_right _ (ih c f read h' hl)
  | measure q next ih =>
    intro c f read h' hl
    rw [c2Transform_instantiate_measure]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih (c+1) (c2MeasureMap f) read (Fin.lastCases false h') hl))

theorem b3dSupport_nodup : (839 :: b3abSupport).Nodup := by
  refine List.nodup_cons.mpr ⟨fun h => ?_, b3abSupport_nodup⟩
  have := (mem_b3abSupport 839).mp h
  omega

/-- **Every one of the 854 labels occurs** in every instantiated B3d circuit: B3ab's 853 through its terminal reset
(`b3abEntry_wireSet`, kept by the transform), and the scratch wire through the first Jones gadget (L ≥ 1). -/
theorem b3dEntry_wireSet (Q : Point) :
    (b3dEntry.instantiate Q).wires.toFinset = (839 :: b3abSupport).toFinset := by
  apply Finset.ext
  intro x
  simp only [List.mem_toFinset]
  refine ⟨fun hx => b3dEntry_wires Q hx, fun hx => ?_⟩
  rw [b3dEntry, c2Entry_instantiate]
  rcases List.mem_cons.mp hx with rfl | hx
  · exact c2Transform_scratch_mem 839 b3abEntry.program 0 (fun i => i) _ Fin.elim0
      (le_trans (by norm_num) literalCCX_b3abEntry_ge)
  · have hsrc : x ∈ (b3abEntry.instantiate Q).wires := by
      rw [← List.mem_toFinset, b3abEntry_wireSet Q, List.mem_toFinset]
      exact hx
    exact c2Transform_wires_superset 839 b3abEntry.program 0 (fun i => i) _ Fin.elim0 Fin.elim0
      (fun i => i.elim0) hsrc

/-- **Exactly 854 qubits** for every public key. -/
theorem b3dEntry_qubits_eq (Q : Point) : (resources (b3dEntry.instantiate Q)).qubits = 854 := by
  rw [c2_resources_qubits]
  simp only [AdaptiveCircuit.qubitCount]
  rw [← List.card_toFinset, b3dEntry_wireSet Q, List.toFinset_card_of_nodup b3dSupport_nodup,
    List.length_cons, b3abSupport_length]

/-! ## The layout and the success transfer -/

/-- The layout keeps B3ab's kind and parameters, and moves every position of every trial, in order, by B3ab's own
record map `c2RecordIndex b3abEntry.program`. -/
theorem b3dLayout_positions :
    b3dLayout.kind = b3bLayout.kind ∧ b3dLayout.params = b3bLayout.params ∧
      b3dLayout.trials.map (fun t => (t.left.toList, t.right.toList)) =
        b3bLayout.trials.map (fun t => (t.left.toList.map (c2RecordIndex b3abEntry.program),
          t.right.toList.map (c2RecordIndex b3abEntry.program))) := by
  refine ⟨rfl, rfl, ?_⟩
  show (b3bLayout.trials.map (c2MapTrial (c2RecordIndex b3abEntry.program))).map
    (fun t => (t.left.toList, t.right.toList)) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  simp [c2MapTrial, Vector.toList_map]

/-- One decoder trial, as for R34, R42 and R39. -/
theorem b3dLayout_trials_length : b3dLayout.trials.length = 1 := by
  show (b3bLayout.trials.map (c2MapTrial (c2RecordIndex b3abEntry.program))).length = 1
  rw [List.length_map, b3bLayout_trials, List.length_singleton]

theorem b3dLayout_candidateBudget :
    b3dLayout.trials.length * decoderCandidateLimit b3dLayout.kind b3dLayout.params =
      b3bLayout.trials.length * decoderCandidateLimit b3bLayout.kind b3bLayout.params := by
  rw [b3dLayout]
  exact c2Layout_candidateBudget b3abEntry b3bLayout

/-- **The C2 step on B3ab**: for every public key `Q`, the protected decoder accepts `b3dEntry` through `b3dLayout`
with exactly B3ab's accepted mass through `b3bLayout`. -/
theorem b3dEntry_transfer_b3ab (Q : Point) :
    Instrument.bornMass ((b3dEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3dLayout Q b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((b3abEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [b3dEntry, b3dLayout]
  exact c2Entry_success_transfer 839 b3abEntry b3bLayout b3abEntry_wellFormed b3abEntry_fresh839 Q

/-- **The B3d transfer**: for every `Q` with `order • Q = 0`, R34's accepted mass (the C2 step, then R42's
`b3abEntry_transfer`). -/
theorem b3dEntry_transfer (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((b3dEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3dLayout Q b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) :=
  (b3dEntry_transfer_b3ab Q).trans (b3abEntry_transfer Q hQ)

/-- Against R39 on its own layout: for every `Q` with `order • Q = 0`, the same accepted mass. -/
theorem b3dEntry_transfer_o3bJ (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((b3dEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3dLayout Q b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((o3bJEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bJLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [b3dEntry_transfer Q hQ, o3bJEntry, o3bJLayout,
    c2Entry_success_transfer 839 o3bEntry o3bLayout o3bEntry_wellFormed o3bEntry_fresh839 Q]

/-- **B3d's success** (R43): for every public key `Q = d • G`, `Q ≠ 0`, the protected decoder accepts one B3d round
with probability at least 99/100. -/
theorem b3dEntry_success (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3dEntry.instantiate Q).run.filter
      (fun b => (verifiedCandidate b3dLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [b3dEntry_transfer_b3ab Q]
  exact b3abEntry_success Q d hn hd

/-! ## The certificate -/

/-- **R43: C2 on the 853-qubit entry**, the protected certificate with `⟨854, 10569018759, 2991749427⟩`: R39's
T-model and measurement ceilings with two fewer qubits, read through the translated layout `b3dLayout`. -/
theorem b3dEntry_certificate_unconditional : Certificate officialLimits b3dLayout b3dEntry b3dBounds where
  gateBudget := by
    have h := b3dEntry_gateSlots
    show b3dEntry.program.gateSlots ≤ 4000000000000000
    omega
  recordBudget := by
    have h := b3dEntry_finalCursor.2
    show b3dEntry.finalCursor ≤ 50000000000
    omega
  tableBudget := by
    rw [b3dEntry_coefficients]
    exact b3abEntry_tableBudget
  candidateBudget := by
    rw [b3dLayout_candidateBudget]
    exact b3bLayout_candidateBudget
  wellFormed := b3dEntry_wellFormed
  resources := fun Q => ⟨by rw [c2_resources_qubits]; exact b3dEntry_qubitCount Q, b3dEntry_tModel Q,
    b3dEntry_measurements Q⟩
  success := b3dEntry_success

/-- The declared score is the T-model bound, R39's. -/
theorem b3dBounds_declaredScore : declaredScore b3dBounds = 10569018759 := rfl

/-- B3d against R39 (`o3bJBounds = ⟨856, 10569018759, 2991749427⟩`): two qubits fewer, the same T-model and
measurement bounds. -/
theorem b3dBounds_vs_o3bJBounds :
    b3dBounds.qubits + 2 = o3bJBounds.qubits ∧ b3dBounds.tModel = o3bJBounds.tModel ∧
      b3dBounds.measurements = o3bJBounds.measurements := ⟨rfl, rfl, rfl⟩

/-- B3d against R42 (`b3abBounds = ⟨853, 14796419403, 877975227⟩`): the scratch wire, a T-model bound lower by
4,227,400,644 = 2 × 2,113,700,322 and a measurement bound higher by 2,113,774,200. -/
theorem b3dBounds_vs_b3abBounds :
    b3abBounds.qubits + 1 = b3dBounds.qubits ∧ b3dBounds.tModel + 4227400644 = b3abBounds.tModel ∧
      b3abBounds.measurements + 2113774200 = b3dBounds.measurements := ⟨rfl, rfl, rfl⟩

/-- B3d against R34 (`o3bBounds = ⟨855, 14796419403, 877975227⟩`): one qubit fewer, the same T saving and the same
measurement growth as R39. -/
theorem b3dBounds_vs_o3bBounds :
    b3dBounds.qubits + 1 = o3bBounds.qubits ∧ b3dBounds.tModel + 4227400644 = o3bBounds.tModel ∧
      o3bBounds.measurements + 2113774200 = b3dBounds.measurements := ⟨rfl, rfl, rfl⟩

/-! ## Against R39, instance by instance -/

/-- B3ab has R34's literal Toffolis (`literalCCX_b3abEntry_eq`), so B3d and R39 have the same record count. -/
theorem b3dEntry_finalCursor_eq_o3bJ : b3dEntry.finalCursor = o3bJEntry.finalCursor := by
  have h1 := b3dEntry_finalCursor.1
  have h2 := o3bJEntry_finalCursor.1
  have h3 := literalCCX_b3abEntry_eq
  omega

/-- The same worst-path measurement count as R39, for every `Q`. -/
theorem b3dEntry_measurements_eq_o3bJ (Q : Point) :
    (resources (b3dEntry.instantiate Q)).measurements = (resources (o3bJEntry.instantiate Q)).measurements := by
  have h1 := b3dEntry_measurements_eq Q
  have h2 := o3bJEntry_measurements_eq Q
  have h3 := literalCCX_b3abEntry_eq
  omega

/-- R39's gate slots plus B3ab's 117: B3a's 116 `X 836` and B3b's inserted `H`. -/
theorem b3dEntry_gateSlots_vs_o3bJEntry : b3dEntry.program.gateSlots = o3bJEntry.program.gateSlots + 117 := by
  have h1 := b3dEntry_gateSlots_eq
  have h2 := b3abEntry_gateSlots
  have h3 := literalCCX_b3abEntry_eq
  have h4 : o3bJEntry.program.gateSlots = o3bEntry.program.gateSlots + 14 * literalCCX o3bEntry.program := by
    rw [o3bJEntry]
    exact c2Entry_gateSlots 839 o3bEntry
  omega

/-! ## The diagnostics (D-024) -/

/-- B3d's protected Toffoli count is B3ab's less L, for every `Q`. -/
theorem b3dEntry_toffoli_add (Q : Point) :
    (resources (b3dEntry.instantiate Q)).toffoli + literalCCX b3abEntry.program =
      (resources (b3abEntry.instantiate Q)).toffoli := by
  rw [b3dEntry]
  exact c2Entry_toffoli 839 b3abEntry Q

/-- B3d's protected non-Clifford count is B3ab's plus 3L, for every `Q`. -/
theorem b3dEntry_nonClifford_eq (Q : Point) :
    (resources (b3dEntry.instantiate Q)).nonClifford =
      (resources (b3abEntry.instantiate Q)).nonClifford + 3 * literalCCX b3abEntry.program := by
  rw [b3dEntry]
  exact c2Entry_nonClifford 839 b3abEntry Q

/-- **B3d's protected Toffoli count is 0**, for every `Q`: B3ab's program has no guarded Toffoli
(`b3abEntry_noGuardedCCX`), and the transform replaces every literal one. -/
theorem b3dEntry_toffoli (Q : Point) : (resources (b3dEntry.instantiate Q)).toffoli = 0 := by
  rw [b3dEntry]
  exact c2Entry_toffoli_eq_zero 839 b3abEntry b3abEntry_noGuardedCCX Q

/-- **B3d's protected non-Clifford count**, for every `Q`: between 4 × 2,113,700,322 and
14,796,419,403 − 3 × 2,113,700,322, R39's interval. -/
theorem b3dEntry_nonClifford (Q : Point) :
    8454801288 ≤ (resources (b3dEntry.instantiate Q)).nonClifford ∧
      (resources (b3dEntry.instantiate Q)).nonClifford ≤ 8455318437 := by
  have h1 := b3dEntry_nonClifford_eq Q
  have h2 := c2_literalCCX_le_nonClifford b3abEntry Q
  have h3 := c2_nonClifford_add_literalCCX_le_tModel b3abEntry Q
  have h4 := b3abEntry_tModel Q
  have h5 := literalCCX_b3abEntry_ge
  omega

/-- The diagnostics move against the T score: for every `Q`, B3d has fewer protected Toffolis and more non-Clifford
gates than B3ab. -/
theorem b3dEntry_diagnostics_vs_b3abEntry (Q : Point) :
    (resources (b3dEntry.instantiate Q)).toffoli < (resources (b3abEntry.instantiate Q)).toffoli ∧
      (resources (b3abEntry.instantiate Q)).nonClifford < (resources (b3dEntry.instantiate Q)).nonClifford := by
  have h1 := b3dEntry_toffoli Q
  have h2 := (b3abEntry_toffoli Q).1
  have h3 := (b3abEntry_nonClifford Q).2
  have h4 := (b3dEntry_nonClifford Q).1
  omega

/-- B3d's diagnostic bounds: Toffoli ≤ 0 and non-Clifford ≤ 8,455,318,437, R39's. -/
def b3dExtendedBounds : ExtendedBounds := ⟨0, 8455318437⟩

theorem b3dExtendedBounds_eq_o3bJ : b3dExtendedBounds = o3bJExtendedBounds := rfl

/-- **B3d's certificate with its diagnostics** (D-024), as the protected `ExtendedCertificate`. -/
theorem b3dEntry_extended_certificate :
    ExtendedCertificate officialLimits b3dLayout b3dEntry b3dBounds b3dExtendedBounds where
  certificate := b3dEntry_certificate_unconditional
  diagnostics := fun Q => ⟨(b3dEntry_toffoli Q).le, (b3dEntry_nonClifford Q).2⟩

/-- R42's certificate with its diagnostics, R34's intervals: Toffoli ≤ 2,113,774,200, non-Clifford ≤ 2,114,217,471. -/
theorem b3abEntry_extended_certificate :
    ExtendedCertificate officialLimits b3bLayout b3abEntry b3abBounds o3bExtendedBounds where
  certificate := b3abEntry_certificate_unconditional
  diagnostics := fun Q => ⟨(b3abEntry_toffoli Q).2, (b3abEntry_nonClifford Q).2⟩

/-! ## Non-vacuity -/

/-- At the generator `Q = G` (`d = 1`) the certificate's success premise holds. Its resource and diagnostic bounds
apply to the same instantiated circuit. -/
theorem b3dEntry_generator :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3dEntry.instantiate G).run.filter
        (fun b => (verifiedCandidate b3dLayout G b.history).isSome)) (ket zeroBasisState) ∧
      (resources (b3dEntry.instantiate G)).qubits ≤ 854 ∧
      (resources (b3dEntry.instantiate G)).tModel ≤ 10569018759 ∧
      (resources (b3dEntry.instantiate G)).measurements ≤ 2991749427 ∧
      (resources (b3dEntry.instantiate G)).toffoli = 0 ∧
      8454801288 ≤ (resources (b3dEntry.instantiate G)).nonClifford := by
  have hc := b3dEntry_certificate_unconditional
  exact ⟨hc.success G 1 G_ne_zero (one_nsmul G).symm, (hc.resources G).1, (hc.resources G).2.1,
    (hc.resources G).2.2, b3dEntry_toffoli G, (b3dEntry_nonClifford G).1⟩

/-- An eligible key whose first window has 128 infinity rows, so the moved infinity bit on wire 7 is 1 on some first
digits: `a3FirstZeroKey • G` is nonzero and meets the hypotheses of the success bound. -/
theorem b3dEntry_success_zeroKey :
    o3bcORowCount (a3FirstZeroKey • G) = 128 ∧
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3dEntry.instantiate (a3FirstZeroKey • G)).run.filter
      (fun b => (verifiedCandidate b3dLayout (a3FirstZeroKey • G) b.history).isSome)) (ket zeroBasisState) :=
  ⟨o3bcORowCount_zeroKey, b3dEntry_success _ a3FirstZeroKey a3FirstZeroKey_point_ne_zero rfl⟩

/-- The transfer's order premise holds at the generator. -/
theorem b3dEntry_transfer_generator :
    Instrument.bornMass ((b3dEntry.instantiate G).run.filter
        (fun b => (verifiedCandidate b3dLayout G b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((o3bEntry.instantiate G).run.filter
        (fun b => (verifiedCandidate o3bLayout G b.history).isSome)) (ket zeroBasisState) :=
  b3dEntry_transfer G generator_nsmul_eq_zero

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
