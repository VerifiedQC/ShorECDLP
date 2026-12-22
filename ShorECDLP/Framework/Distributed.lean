import ShorECDLP.Framework.Quantum.Adaptive

/-!
# Distributed quantum circuits over multi-QPU topologies

This module extends the protected adaptive quantum framework with physically
sound inter-QPU entanglement generation (`epr`) and explicit QPU wire layouts
(`QpuLayout`).  An `epr a b` instruction first resets both endpoint wires to
`|00⟩` in the computational basis (via `zResetKraus`) before preparing the Bell
pair `H a; CX a b`, ensuring that live quantum data cannot be smuggled across
QPUs without consuming entanglement.
-/

namespace ShorECDLP.Distributed

open Quantum

noncomputable section

/-! ## Z-basis measurement/reset Kraus operator -/

/-- One branch of Z-basis measurement followed by reset to `|0⟩`. -/
def zResetKraus (target : Wire) (outcome : Bool) : State →ₗ[ℂ] State :=
  (Quantum.run (resetCircuit target outcome)).comp (projectZ target outcome)

private theorem upd_eq_self (s : BasisState) (target : Wire) (b : Bool)
    (h : s target = b) : s[target ↦ b] = s := by
  funext i
  by_cases hi : i = target
  · subst i
    simpa using h.symm
  · simp [upd, hi]

/-- Exact Z-basis measurement/reset rule on a computational-basis ket. -/
theorem zResetKraus_ket (target : Wire) (outcome : Bool) (s : BasisState) :
    zResetKraus target outcome (ket s) =
      if s target = outcome then ket (s[target ↦ false]) else 0 := by
  unfold zResetKraus
  simp only [LinearMap.comp_apply, projectZ_ket]
  cases outcome with
  | false =>
    cases h : s target with
    | false =>
      have hself : s[target ↦ false] = s := upd_eq_self s target false h
      simp [resetCircuit, hself]
    | true =>
      simp [resetCircuit]
  | true =>
    cases h : s target with
    | false =>
      simp [resetCircuit]
    | true =>
      simp [resetCircuit, onKet, h]

private theorem zResetKraus_apply_eq_zero_of_true
    (target : Wire) (outcome : Bool) (ψ : State)
    (u : BasisState) (hu : u target = true) :
    zResetKraus target outcome ψ u = 0 := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add ψ φ ihψ ihφ =>
    rw [map_add]
    simp [ihψ, ihφ]
  | single s c =>
    have hsingle : Finsupp.single s c = c • ket s := by
      ext v
      simp [ket]
    rw [hsingle, map_smul, zResetKraus_ket]
    by_cases hs : s target = outcome
    · rw [if_pos hs]
      have hne : s[target ↦ false] ≠ u := by
        intro h
        have hbit := congrFun h target
        simp [hu] at hbit
      have hket : ket (s[target ↦ false]) u = 0 := ket_ne hne
      simp [hket]
    · simp [hs]

/-- Z-measure/reset releases its target wire in the computational basis. -/
theorem zResetKraus_clean (target : Wire) (outcome : Bool) (ψ : State) :
    ∀ s, zResetKraus target outcome ψ s ≠ 0 → s target = false := by
  intro u hu
  cases hut : u target with
  | false => rfl
  | true =>
    exact (hu (zResetKraus_apply_eq_zero_of_true target outcome ψ u hut)).elim

private theorem resetCircuit_wellFormed (target : Wire) (outcome : Bool) :
    CircuitWellFormed (resetCircuit target outcome) := by
  cases outcome <;> simp [resetCircuit, CircuitWellFormed, Gate.WellFormed]

/-- Z-basis measurement followed by reset preserves total Born mass. -/
theorem normSq_zResetKraus_false_add_true (target : Wire) (ψ : State) :
    normSq (zResetKraus target false ψ) +
        normSq (zResetKraus target true ψ) =
      normSq ψ := by
  unfold zResetKraus
  simp only [LinearMap.comp_apply]
  rw [normSq_run _ (resetCircuit_wellFormed target false)]
  rw [normSq_run _ (resetCircuit_wellFormed target true)]
  exact normSq_projectZ_false_add_true target ψ

/-- On a state already clean on `target`, the `false` Z-reset branch is the identity. -/
theorem zResetKraus_false_of_clean (target : Wire) (ψ : State)
    (h : ∀ s, ψ s ≠ 0 → s target = false) :
    zResetKraus target false ψ = ψ := by
  classical
  change projectZ target false ψ = ψ
  ext s
  rw [projectZ_apply]
  by_cases hs : s target = false
  · simp [hs]
  · have hzero : ψ s = 0 := by
      by_contra hne
      exact hs (h s hne)
    simp [hs, hzero]

/-- On a state already clean on `target`, the `true` Z-reset branch vanishes. -/
theorem zResetKraus_true_of_clean (target : Wire) (ψ : State)
    (h : ∀ s, ψ s ≠ 0 → s target = false) :
    zResetKraus target true ψ = 0 := by
  classical
  have hproj : projectZ target true ψ = 0 := by
    ext s
    rw [projectZ_apply]
    by_cases hs : s target = true
    · have hzero : ψ s = 0 := by
        by_contra hne
        have hf := h s hne
        rw [hf] at hs
        exact Bool.false_ne_true hs
      simp [hs, hzero]
    · simp [hs]
  unfold zResetKraus
  simp [hproj]

/-- Pre-composing X-basis measure/reset with Hadamard yields Z-basis measure/reset. -/
theorem xResetKraus_apply_H (target : Wire) (outcome : Bool) (ψ : State) :
    xResetKraus target outcome (applyGate (.H target) ψ) =
      zResetKraus target outcome ψ := by
  unfold xResetKraus zResetKraus
  simp only [LinearMap.comp_apply]
  have hH : applyGate (.H target) (applyGate (.H target) ψ) = ψ :=
    applyGate_adjoint_applyGate (.H target) trivial ψ
  rw [hH]

/-! ## EPR / Bell-pair generation Kraus operator -/

/-- One Kraus branch of physically sound Bell-pair preparation on `(a, b)`:
both endpoints are first reset to `|00⟩` in the computational basis before
applying `H a; CX a b`. -/
def eprKraus (a b : Wire) (ra rb : Bool) : State →ₗ[ℂ] State :=
  (Quantum.run [.H a, .CX a b]).comp
    ((zResetKraus b rb).comp (zResetKraus a ra))

/-- The four EPR reset branches partition total Born mass when `a ≠ b`. -/
theorem normSq_eprKraus_sum (a b : Wire) (hab : a ≠ b) (ψ : State) :
    normSq (eprKraus a b false false ψ) +
        normSq (eprKraus a b false true ψ) +
        normSq (eprKraus a b true false ψ) +
        normSq (eprKraus a b true true ψ) =
      normSq ψ := by
  have hwf : CircuitWellFormed [.H a, .CX a b] := by
    simp [CircuitWellFormed, Gate.WellFormed, hab]
  unfold eprKraus
  simp only [LinearMap.comp_apply]
  rw [normSq_run _ hwf, normSq_run _ hwf, normSq_run _ hwf, normSq_run _ hwf]
  rw [normSq_zResetKraus_false_add_true b (zResetKraus a false ψ)]
  rw [add_assoc, normSq_zResetKraus_false_add_true b (zResetKraus a true ψ)]
  exact normSq_zResetKraus_false_add_true a ψ

/-- On a state clean on both endpoints, the `(false, false)` EPR branch acts as `H a; CX a b`. -/
theorem eprKraus_ff_of_clean (a b : Wire) (ψ : State)
    (ha : ∀ s, ψ s ≠ 0 → s a = false)
    (hb : ∀ s, ψ s ≠ 0 → s b = false) :
    eprKraus a b false false ψ = Quantum.run [.H a, .CX a b] ψ := by
  unfold eprKraus
  simp only [LinearMap.comp_apply]
  rw [zResetKraus_false_of_clean a ψ ha, zResetKraus_false_of_clean b ψ hb]

/-- On a state clean on both endpoints, the `(false, true)` EPR branch vanishes. -/
theorem eprKraus_ft_of_clean (a b : Wire) (ψ : State)
    (ha : ∀ s, ψ s ≠ 0 → s a = false)
    (hb : ∀ s, ψ s ≠ 0 → s b = false) :
    eprKraus a b false true ψ = 0 := by
  unfold eprKraus
  simp only [LinearMap.comp_apply]
  rw [zResetKraus_false_of_clean a ψ ha, zResetKraus_true_of_clean b ψ hb, map_zero]

/-- On a state clean on `a`, the `(true, false)` EPR branch vanishes. -/
theorem eprKraus_tf_of_clean (a b : Wire) (ψ : State)
    (ha : ∀ s, ψ s ≠ 0 → s a = false) :
    eprKraus a b true false ψ = 0 := by
  unfold eprKraus
  simp only [LinearMap.comp_apply]
  rw [zResetKraus_true_of_clean a ψ ha, map_zero, map_zero]

/-- On a state clean on `a`, the `(true, true)` EPR branch vanishes. -/
theorem eprKraus_tt_of_clean (a b : Wire) (ψ : State)
    (ha : ∀ s, ψ s ≠ 0 → s a = false) :
    eprKraus a b true true ψ = 0 := by
  unfold eprKraus
  simp only [LinearMap.comp_apply]
  rw [zResetKraus_true_of_clean a ψ ha, map_zero, map_zero]

/-! ## QPU topology -/

/-- A multi-QPU layout assigns a list of local physical wires to each QPU. -/
abbrev QpuLayout := List (List Wire)

/-- Total allocated physical qubits across all QPUs in the layout. -/
def totalQubits (qpus : QpuLayout) : Nat := qpus.flatten.length

/-- First-order physical interconnect topology restricting which QPU pairs may
directly generate cross-QPU EPR pairs. -/
inductive InterconnectTopology where
  /-- Full optical-switch connectivity between any two distinct QPUs. -/
  | allToAll
  /-- Nearest-neighbor ring interconnect (`i` adjacent to `(i + 1) % n`). -/
  | ring
  /-- Nearest-neighbor 2D grid (`rows × cols = numQpus`, row-major indexing). -/
  | grid2D (rows cols : Nat)
  deriving DecidableEq, Repr

/-- Decidable adjacency relation for `InterconnectTopology` on `numQpus` nodes. -/
def InterconnectTopology.adjacent : InterconnectTopology → Nat → Nat → Nat → Bool
  | .allToAll, _, i, j => i != j
  | .ring, n, i, j =>
      decide (0 < n) && i != j && ((i + 1) % n == j || (j + 1) % n == i)
  | .grid2D rows cols, n, i, j =>
      decide (rows * cols = n) && decide (0 < cols) && i != j &&
        let ri := i / cols
        let ci := i % cols
        let rj := j / cols
        let cj := j % cols
        (ri == rj && (ci + 1 == cj || cj + 1 == ci)) ||
        (ci == cj && (ri + 1 == rj || rj + 1 == ri))

theorem InterconnectTopology.adjacent_ne (topo : InterconnectTopology) (n i j : Nat)
    (h : topo.adjacent n i j = true) : i ≠ j := by
  cases topo with
  | allToAll => simpa [InterconnectTopology.adjacent] using h
  | ring =>
      simp only [InterconnectTopology.adjacent, Bool.and_eq_true, bne_iff_ne] at h
      exact h.1.2
  | grid2D rows cols =>
      simp only [InterconnectTopology.adjacent, Bool.and_eq_true, bne_iff_ne] at h
      exact h.1.2

theorem InterconnectTopology.adjacent_symm (topo : InterconnectTopology) (n i j : Nat) :
    topo.adjacent n i j = topo.adjacent n j i := by
  apply Bool.eq_iff_iff.mpr
  cases topo with
  | allToAll =>
      simp only [InterconnectTopology.adjacent, bne_iff_ne]
      exact ne_comm
  | ring =>
      simp only [InterconnectTopology.adjacent, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
      constructor <;> rintro ⟨⟨h0, hne⟩, h1 | h2⟩
      · exact ⟨⟨h0, hne.symm⟩, Or.inr h1⟩
      · exact ⟨⟨h0, hne.symm⟩, Or.inl h2⟩
      · exact ⟨⟨h0, hne.symm⟩, Or.inr h1⟩
      · exact ⟨⟨h0, hne.symm⟩, Or.inl h2⟩
  | grid2D rows cols =>
      simp only [InterconnectTopology.adjacent, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
      constructor <;> rintro ⟨⟨⟨h0, h1⟩, hne⟩, ⟨hr, hc1 | hc2⟩ | ⟨hc, hr1 | hr2⟩⟩
      · exact ⟨⟨⟨h0, h1⟩, hne.symm⟩, Or.inl ⟨hr.symm, Or.inr hc1⟩⟩
      · exact ⟨⟨⟨h0, h1⟩, hne.symm⟩, Or.inl ⟨hr.symm, Or.inl hc2⟩⟩
      · exact ⟨⟨⟨h0, h1⟩, hne.symm⟩, Or.inr ⟨hc.symm, Or.inr hr1⟩⟩
      · exact ⟨⟨⟨h0, h1⟩, hne.symm⟩, Or.inr ⟨hc.symm, Or.inl hr2⟩⟩
      · exact ⟨⟨⟨h0, h1⟩, hne.symm⟩, Or.inl ⟨hr.symm, Or.inr hc1⟩⟩
      · exact ⟨⟨⟨h0, h1⟩, hne.symm⟩, Or.inl ⟨hr.symm, Or.inl hc2⟩⟩
      · exact ⟨⟨⟨h0, h1⟩, hne.symm⟩, Or.inr ⟨hc.symm, Or.inr hr1⟩⟩
      · exact ⟨⟨⟨h0, h1⟩, hne.symm⟩, Or.inr ⟨hc.symm, Or.inl hr2⟩⟩

/-- Maximum number of physical qubits hosted on any single QPU in the layout. -/
def peakQubits : QpuLayout → Nat
  | [] => 0
  | ws :: rest => max ws.length (peakQubits rest)

/-- `peakQubits qpus ≤ q` iff every QPU holds at most `q` wires. -/
theorem peakQubits_le_iff (qpus : QpuLayout) (q : Nat) :
    peakQubits qpus ≤ q ↔ ∀ ws ∈ qpus, ws.length ≤ q := by
  induction qpus with
  | nil => simp [peakQubits]
  | cons ws rest ih =>
    constructor
    · intro h u hu
      simp only [peakQubits] at h
      rcases List.mem_cons.mp hu with rfl | hrest
      · omega
      · exact ih.mp (by omega) u hrest
    · intro h
      have h1 : ws.length ≤ q := h ws (List.mem_cons.mpr (Or.inl rfl))
      have h2 : peakQubits rest ≤ q :=
        ih.mpr (fun u hu => h u (List.mem_cons.mpr (Or.inr hu)))
      simp only [peakQubits]
      omega

/-- Total wire slots across all QPUs are bounded by `qpus.length * peakQubits qpus`. -/
theorem qpu_flatten_length_le (qpus : QpuLayout) :
    qpus.flatten.length ≤ qpus.length * peakQubits qpus := by
  induction qpus with
  | nil => simp [peakQubits]
  | cons ws rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, peakQubits]
    have hws : ws.length ≤ max ws.length (peakQubits rest) := Nat.le_max_left _ _
    have hrest : peakQubits rest ≤ max ws.length (peakQubits rest) := Nat.le_max_right _ _
    have hmul : rest.length * peakQubits rest ≤
        rest.length * max ws.length (peakQubits rest) :=
      Nat.mul_le_mul_left rest.length hrest
    have hstep : (rest.length + 1) * max ws.length (peakQubits rest) =
        rest.length * max ws.length (peakQubits rest) + max ws.length (peakQubits rest) :=
      Nat.succ_mul _ _
    omega

/-- Distinct lists inside a duplicate-free flattened layout are pairwise disjoint. -/
theorem nodup_flatten_disjoint {α : Type*} :
    ∀ {ls : List (List α)}, ls.flatten.Nodup →
      ∀ {i j : Fin ls.length}, i ≠ j →
        ∀ {a b : α}, a ∈ ls[i] → b ∈ ls[j] → a ≠ b
  | [], _, i, _, _, _, _, _, _ => Fin.elim0 i
  | hd :: tl, hnd, i, j, hij, a, b, ha, hb => by
    simp only [List.flatten_cons] at hnd
    have hdisj : ∀ x ∈ hd, ∀ y ∈ tl.flatten, x ≠ y :=
      (List.nodup_append.mp hnd).2.2
    have hnd_tl : tl.flatten.Nodup := (List.nodup_append.mp hnd).2.1
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j' =>
        have ha' : a ∈ hd := by simpa using ha
        have hb' : b ∈ tl[j'] := by simpa using hb
        have hbf : b ∈ tl.flatten :=
          List.mem_flatten.mpr ⟨tl[j'], List.getElem_mem j'.isLt, hb'⟩
        exact hdisj a ha' b hbf
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        have ha' : a ∈ tl[i'] := by simpa using ha
        have hb' : b ∈ hd := by simpa using hb
        have haf : a ∈ tl.flatten :=
          List.mem_flatten.mpr ⟨tl[i'], List.getElem_mem i'.isLt, ha'⟩
        exact (hdisj b hb' a haf).symm
      | succ j' =>
        have hij' : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
        have ha' : a ∈ tl[i'] := by simpa using ha
        have hb' : b ∈ tl[j'] := by simpa using hb
        exact nodup_flatten_disjoint hnd_tl hij' ha' hb'

/-! ## Distributed circuits -/

/-- Adaptive quantum programs extended with inter-QPU Bell-pair generation. -/
inductive DistributedCircuit where
  | done
  | unitary (circuit : Circuit) (next : DistributedCircuit)
  | xMeasureReset (target : Wire) (onFalse onTrue : DistributedCircuit)
  | epr (a b : Wire) (next : DistributedCircuit)

namespace DistributedCircuit

/-- Sequential composition of distributed circuits. -/
def seq : DistributedCircuit → DistributedCircuit → DistributedCircuit
  | .done, second => second
  | .unitary circuit next, second => .unitary circuit (seq next second)
  | .xMeasureReset target onFalse onTrue, second =>
      .xMeasureReset target (seq onFalse second) (seq onTrue second)
  | .epr a b next, second => .epr a b (seq next second)

/-- Embed an adaptive circuit into `DistributedCircuit` with no EPR instructions. -/
def ofAdaptive : AdaptiveCircuit → DistributedCircuit
  | .done => .done
  | .unitary circuit next => .unitary circuit (ofAdaptive next)
  | .xMeasureReset target onFalse onTrue =>
      .xMeasureReset target (ofAdaptive onFalse) (ofAdaptive onTrue)

/-- Interpret a distributed circuit as a finite quantum instrument. -/
def run : DistributedCircuit → Instrument
  | .done => [{ history := [], kraus := LinearMap.id }]
  | .unitary gs next =>
      (run next).map fun b =>
        { history := b.history, kraus := b.kraus.comp (Quantum.run gs) }
  | .xMeasureReset w f t =>
      (run f).map (fun b =>
          { history := false :: b.history, kraus := b.kraus.comp (xResetKraus w false) }) ++
      (run t).map (fun b =>
          { history := true :: b.history, kraus := b.kraus.comp (xResetKraus w true) })
  | .epr a b next =>
      (run next).map (fun br =>
          { history := br.history, kraus := br.kraus.comp (eprKraus a b false false) }) ++
      (run next).map (fun br =>
          { history := br.history, kraus := br.kraus.comp (eprKraus a b false true) }) ++
      (run next).map (fun br =>
          { history := br.history, kraus := br.kraus.comp (eprKraus a b true false) }) ++
      (run next).map (fun br =>
          { history := br.history, kraus := br.kraus.comp (eprKraus a b true true) })

private theorem map_comp_flatMap_seq
    (instrument rest : Instrument)
    (before : State →ₗ[ℂ] State) :
    ((instrument.map fun b =>
        ({ history := b.history, kraus := b.kraus.comp before } : InstrumentBranch)).flatMap
          fun first => rest.map fun second => first.seq second) =
      (instrument.flatMap fun first => rest.map fun second => first.seq second).map
        fun b => ({ history := b.history, kraus := b.kraus.comp before } : InstrumentBranch) := by
  induction instrument with
  | nil => rfl
  | cons first tail ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append]
    rw [ih]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro second _
    simp [InstrumentBranch.seq, LinearMap.comp_assoc]

private theorem map_cons_flatMap_seq
    (instrument rest : Instrument)
    (bit : Bool)
    (before : State →ₗ[ℂ] State) :
    ((instrument.map fun b =>
        ({ history := bit :: b.history, kraus := b.kraus.comp before } : InstrumentBranch)).flatMap
          fun first => rest.map fun second => first.seq second) =
      (instrument.flatMap fun first => rest.map fun second => first.seq second).map
        fun b => ({ history := bit :: b.history, kraus := b.kraus.comp before } : InstrumentBranch) := by
  induction instrument with
  | nil => rfl
  | cons first tail ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append]
    rw [ih]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro second _
    simp [InstrumentBranch.seq, LinearMap.comp_assoc]

/-- Denotation of sequential composition is sequential composition of instruments. -/
theorem run_seq (first second : DistributedCircuit) :
    (first.seq second).run = Instrument.seq first.run second.run := by
  induction first with
  | done =>
    simp [seq, run, Instrument.seq, InstrumentBranch.seq]
  | unitary circuit next ih =>
    simp only [seq, run, ih]
    exact (map_comp_flatMap_seq next.run second.run (Quantum.run circuit)).symm
  | xMeasureReset target onFalse onTrue ihFalse ihTrue =>
    simp only [seq, run, ihFalse, ihTrue]
    unfold Instrument.seq
    rw [List.flatMap_append]
    rw [map_cons_flatMap_seq onFalse.run second.run false (xResetKraus target false)]
    rw [map_cons_flatMap_seq onTrue.run second.run true (xResetKraus target true)]
  | epr a b next ih =>
    simp only [seq, run, ih]
    unfold Instrument.seq
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_append]
    rw [map_comp_flatMap_seq next.run second.run (eprKraus a b false false)]
    rw [map_comp_flatMap_seq next.run second.run (eprKraus a b false true)]
    rw [map_comp_flatMap_seq next.run second.run (eprKraus a b true false)]
    rw [map_comp_flatMap_seq next.run second.run (eprKraus a b true true)]

/-- Embedding an `AdaptiveCircuit` preserves its instrument semantics identically. -/
theorem run_ofAdaptive (a : AdaptiveCircuit) :
    (ofAdaptive a).run = a.run := by
  induction a with
  | done => rfl
  | unitary gs next ih =>
    simp only [ofAdaptive, run, AdaptiveCircuit.run, ih]
    rfl
  | xMeasureReset w f t ihf iht =>
    simp only [ofAdaptive, run, AdaptiveCircuit.run, ihf, iht]
    rfl

/-- Physical well-formedness of a distributed circuit. -/
def WellFormed : DistributedCircuit → Prop
  | .done => True
  | .unitary circuit next => CircuitWellFormed circuit ∧ WellFormed next
  | .xMeasureReset _ onFalse onTrue => WellFormed onFalse ∧ WellFormed onTrue
  | .epr a b next => a ≠ b ∧ WellFormed next

/-- Sequential composition preserves distributed well-formedness. -/
theorem WellFormed.seq {first second : DistributedCircuit}
    (hfirst : first.WellFormed) (hsecond : second.WellFormed) :
    (first.seq second).WellFormed := by
  induction first with
  | done => exact hsecond
  | unitary circuit next ih => exact ⟨hfirst.1, ih hfirst.2⟩
  | xMeasureReset _ _ _ ihFalse ihTrue => exact ⟨ihFalse hfirst.1, ihTrue hfirst.2⟩
  | epr _ _ _ ih => exact ⟨hfirst.1, ih hfirst.2⟩

private theorem bornMass_map_comp
    (instrument : Instrument) (before : State →ₗ[ℂ] State) (ψ : State) :
    Instrument.bornMass
        (instrument.map fun b =>
          ({ history := b.history, kraus := b.kraus.comp before } : InstrumentBranch)) ψ =
      Instrument.bornMass instrument (before ψ) := by
  induction instrument with
  | nil => rfl
  | cons branch rest ih =>
    change normSq ((branch.kraus.comp before) ψ) +
        Instrument.bornMass
          (rest.map fun b =>
            ({ history := b.history, kraus := b.kraus.comp before } : InstrumentBranch)) ψ =
      normSq (branch.kraus (before ψ)) + Instrument.bornMass rest (before ψ)
    rw [ih]
    rfl

private theorem bornMass_map_cons
    (instrument : Instrument) (bit : Bool) (before : State →ₗ[ℂ] State) (ψ : State) :
    Instrument.bornMass
        (instrument.map fun b =>
          ({ history := bit :: b.history, kraus := b.kraus.comp before } : InstrumentBranch)) ψ =
      Instrument.bornMass instrument (before ψ) := by
  induction instrument with
  | nil => rfl
  | cons branch rest ih =>
    change normSq ((branch.kraus.comp before) ψ) +
        Instrument.bornMass
          (rest.map fun b =>
            ({ history := bit :: b.history, kraus := b.kraus.comp before } : InstrumentBranch)) ψ =
      normSq (branch.kraus (before ψ)) + Instrument.bornMass rest (before ψ)
    rw [ih]
    rfl

private theorem bornMass_append (first second : Instrument) (ψ : State) :
    Instrument.bornMass (first ++ second) ψ =
      Instrument.bornMass first ψ + Instrument.bornMass second ψ := by
  simp [Instrument.bornMass]

/-- Every well-formed distributed circuit preserves total Born mass. -/
theorem run_preservesBornMass (dc : DistributedCircuit) (h : dc.WellFormed) (ψ : State) :
    Instrument.bornMass dc.run ψ = normSq ψ := by
  induction dc generalizing ψ with
  | done => simp [run, Instrument.bornMass]
  | unitary circuit next ih =>
    rw [run, bornMass_map_comp, ih h.2]
    exact normSq_run circuit h.1 ψ
  | xMeasureReset target onFalse onTrue ihFalse ihTrue =>
    rw [run, bornMass_append, bornMass_map_cons, bornMass_map_cons]
    rw [ihFalse h.1, ihTrue h.2]
    exact normSq_xResetKraus_false_add_true target ψ
  | epr a b next ih =>
    rw [run, bornMass_append, bornMass_append, bornMass_append]
    rw [bornMass_map_comp, bornMass_map_comp, bornMass_map_comp, bornMass_map_comp]
    rw [ih h.2, ih h.2, ih h.2, ih h.2]
    exact normSq_eprKraus_sum a b h.1 ψ

/-- A well-formed distributed circuit maps a normalized state to total Born mass `1`. -/
theorem run_bornMass_eq_one (dc : DistributedCircuit) (h : dc.WellFormed)
    (ψ : State) (hψ : normSq ψ = 1) :
    Instrument.bornMass dc.run ψ = 1 := by
  rw [run_preservesBornMass dc h ψ, hψ]

/-! ## Topology placement -/

/-- A distributed circuit is placed on `qpus` when every unitary gate acts
strictly within a single QPU, every measurement targets a wire in the layout,
and every `epr` bridges two distinct QPUs. -/
def Placed (qpus : QpuLayout) : DistributedCircuit → Prop
  | .done => True
  | .unitary gs next =>
      (∀ g ∈ gs, g.WellFormed ∧ ∃ ws ∈ qpus, ∀ w ∈ gateWires g, w ∈ ws) ∧ Placed qpus next
  | .xMeasureReset w f t =>
      w ∈ qpus.flatten ∧ Placed qpus f ∧ Placed qpus t
  | .epr a b next =>
      (∃ i j : Fin qpus.length, i ≠ j ∧ a ∈ qpus[i] ∧ b ∈ qpus[j]) ∧ Placed qpus next

/-- Any distributed circuit placed on a duplicate-free QPU layout is well formed. -/
theorem Placed.wellFormed {qpus : QpuLayout} {dc : DistributedCircuit}
    (hnd : qpus.flatten.Nodup) (h : dc.Placed qpus) : dc.WellFormed := by
  induction dc with
  | done => trivial
  | unitary gs next ih =>
    refine ⟨?_, ih h.2⟩
    intro g hg
    exact (h.1 g hg).1
  | xMeasureReset _ _ _ ihf iht =>
    exact ⟨ihf h.2.1, iht h.2.2⟩
  | epr _ _ _ ih =>
    obtain ⟨⟨i, j, hij, ha, hb⟩, hnext⟩ := h
    exact ⟨nodup_flatten_disjoint hnd hij ha hb, ih hnext⟩

/-- A distributed circuit is placed on `qpus` under interconnect topology `topo` and
per-QPU communication ports `commPorts` when every unitary gate acts strictly within
a single QPU, every measurement targets a wire in the layout, and every `epr` bridges
two topologically adjacent distinct QPUs using their dedicated communication port wires. -/
def NetworkPlaced (qpus : QpuLayout) (topo : InterconnectTopology) (commPorts : QpuLayout) :
    DistributedCircuit → Prop
  | .done => True
  | .unitary gs next =>
      (∀ g ∈ gs, g.WellFormed ∧ ∃ ws ∈ qpus, ∀ w ∈ gateWires g, w ∈ ws) ∧
        NetworkPlaced qpus topo commPorts next
  | .xMeasureReset w f t =>
      w ∈ qpus.flatten ∧ NetworkPlaced qpus topo commPorts f ∧
        NetworkPlaced qpus topo commPorts t
  | .epr a b next =>
      (∃ i j : Fin qpus.length,
        topo.adjacent qpus.length i.val j.val = true ∧
        ∃ hi : i.val < commPorts.length, ∃ hj : j.val < commPorts.length,
          a ∈ commPorts[i.val]'hi ∧ b ∈ commPorts[j.val]'hj) ∧
        NetworkPlaced qpus topo commPorts next

/-- Network placement implies base QPU placement whenever `commPorts[i] ⊆ qpus[i]`. -/
theorem NetworkPlaced.placed {qpus : QpuLayout} {topo : InterconnectTopology}
    {commPorts : QpuLayout} {dc : DistributedCircuit}
    (hsub : ∀ (i : Fin qpus.length) (hi : i.val < commPorts.length),
      commPorts[i.val]'hi ⊆ qpus[i])
    (h : dc.NetworkPlaced qpus topo commPorts) : dc.Placed qpus := by
  induction dc with
  | done => trivial
  | unitary gs next ih => exact ⟨h.1, ih h.2⟩
  | xMeasureReset _ _ _ ihf iht => exact ⟨h.1, ihf h.2.1, iht h.2.2⟩
  | epr _ _ _ ih =>
      obtain ⟨⟨i, j, hadj, hi, hj, ha, hb⟩, hnext⟩ := h
      have hne : i ≠ j := fun heq =>
        topo.adjacent_ne qpus.length i.val j.val hadj (congrArg Fin.val heq)
      exact ⟨⟨i, j, hne, hsub i hi ha, hsub j hj hb⟩, ih hnext⟩

/-- Any distributed circuit network-placed on a duplicate-free QPU layout is well formed. -/
theorem NetworkPlaced.wellFormed {qpus : QpuLayout} {topo : InterconnectTopology}
    {commPorts : QpuLayout} {dc : DistributedCircuit}
    (hnd : qpus.flatten.Nodup)
    (hsub : ∀ (i : Fin qpus.length) (hi : i.val < commPorts.length),
      commPorts[i.val]'hi ⊆ qpus[i])
    (h : dc.NetworkPlaced qpus topo commPorts) : dc.WellFormed :=
  (h.placed hsub).wellFormed hnd

/-! ## Resource counters -/

/-- Worst-path naive T-count (EPR pairs are counted separately by `entanglementCount`). -/
def tCount : DistributedCircuit → Nat
  | .done => 0
  | .unitary circuit next => ShorECDLP.tCount circuit + tCount next
  | .xMeasureReset _ onFalse onTrue => max (tCount onFalse) (tCount onTrue)
  | .epr _ _ next => tCount next

/-- Worst-path realistic Clifford-free, rotation-synthesis-aware T-count. -/
def realisticTCount : DistributedCircuit → Nat
  | .done => 0
  | .unitary circuit next => ShorECDLP.realisticTCount circuit + realisticTCount next
  | .xMeasureReset _ onFalse onTrue => max (realisticTCount onFalse) (realisticTCount onTrue)
  | .epr _ _ next => realisticTCount next

/-- Worst-path total primitive unitary gate count. -/
def allGateCount : DistributedCircuit → Nat
  | .done => 0
  | .unitary gs next => gs.length + allGateCount next
  | .xMeasureReset _ onFalse onTrue => max (allGateCount onFalse) (allGateCount onTrue)
  | .epr _ _ next => allGateCount next

/-- Worst-path number of inter-QPU EPR pairs generated. -/
def entanglementCount : DistributedCircuit → Nat
  | .done => 0
  | .unitary _ next => entanglementCount next
  | .xMeasureReset _ onFalse onTrue =>
      max (entanglementCount onFalse) (entanglementCount onTrue)
  | .epr _ _ next => 1 + entanglementCount next

/-- Worst-path number of X-basis measurement/reset events. -/
def measurementCount : DistributedCircuit → Nat
  | .done => 0
  | .unitary _ next => measurementCount next
  | .xMeasureReset _ onFalse onTrue =>
      1 + max (measurementCount onFalse) (measurementCount onTrue)
  | .epr _ _ next => measurementCount next

/-- Worst-path syntactic Toffoli (`CCX`) count. -/
def toffoliCount : DistributedCircuit → Nat
  | .done => 0
  | .unitary gs next =>
      (gs.map fun g => match g with | .CCX _ _ _ => 1 | _ => 0).sum + toffoliCount next
  | .xMeasureReset _ onFalse onTrue => max (toffoliCount onFalse) (toffoliCount onTrue)
  | .epr _ _ next => toffoliCount next

/-- Worst-path non-Clifford primitive count (`CCX` and `P` with `k ≥ 3`). -/
def nonCliffordCount : DistributedCircuit → Nat
  | .done => 0
  | .unitary gs next =>
      (gs.map fun g => match g with
        | .CCX _ _ _ => 1
        | .P _ k _ => if 3 ≤ k then 1 else 0
        | _ => 0).sum + nonCliffordCount next
  | .xMeasureReset _ onFalse onTrue =>
      max (nonCliffordCount onFalse) (nonCliffordCount onTrue)
  | .epr _ _ next => nonCliffordCount next

/-- All physical wire labels appearing anywhere in the distributed circuit tree. -/
def wires : DistributedCircuit → List Wire
  | .done => []
  | .unitary circuit next => circuitWires circuit ++ wires next
  | .xMeasureReset target onFalse onTrue => target :: (wires onFalse ++ wires onTrue)
  | .epr a b next => a :: b :: wires next

/-- Wire membership distributes over sequential composition. -/
theorem wires_seq (a b : DistributedCircuit) (w : Wire) :
    w ∈ (a.seq b).wires ↔ w ∈ a.wires ∨ w ∈ b.wires := by
  induction a with
  | done => simp [seq, wires]
  | unitary gs next ih =>
    simp only [seq, wires, List.mem_append, ih, or_assoc]
  | xMeasureReset t f g ihf ihg =>
    simp only [seq, wires, List.mem_cons, List.mem_append, ihf, ihg]
    constructor
    · rintro (h | ((h | h) | (h | h)))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr h
    · rintro ((h | h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
  | epr x y next ih =>
    simp only [seq, wires, List.mem_cons, ih, or_assoc]

/-- Every wire touched by a placed distributed circuit lies in the QPU layout. -/
theorem Placed.wires_subset {qpus : QpuLayout} {dc : DistributedCircuit}
    (h : dc.Placed qpus) : dc.wires ⊆ qpus.flatten := by
  induction dc with
  | done =>
    intro w hw
    simp [wires] at hw
  | unitary gs next ih =>
    intro w hw
    simp only [wires, List.mem_append] at hw
    rcases hw with hgs | hnext
    · simp only [circuitWires, List.mem_flatMap] at hgs
      obtain ⟨g, hg, hwg⟩ := hgs
      obtain ⟨_, ws, hws, hsub⟩ := h.1 g hg
      exact List.mem_flatten.mpr ⟨ws, hws, hsub w hwg⟩
    · exact ih h.2 hnext
  | xMeasureReset target f t ihf iht =>
    intro w hw
    simp only [wires, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hf | ht
    · exact h.1
    · exact ihf h.2.1 hf
    · exact iht h.2.2 ht
  | epr a b next ih =>
    obtain ⟨⟨i, j, _, ha, hb⟩, hnext⟩ := h
    intro w hw
    simp only [wires, List.mem_cons] at hw
    rcases hw with rfl | rfl | hn
    · exact List.mem_flatten.mpr ⟨qpus[i], List.getElem_mem i.isLt, ha⟩
    · exact List.mem_flatten.mpr ⟨qpus[j], List.getElem_mem j.isLt, hb⟩
    · exact ih hnext hn

private theorem list_toffoli_cost (gs : Circuit) :
    7 * (gs.map fun g => match g with | .CCX _ _ _ => 1 | _ => 0).sum ≤
      ShorECDLP.tCount gs := by
  induction gs with
  | nil => simp [ShorECDLP.tCount]
  | cons g gs ih =>
    cases g <;> simp_all [List.map_cons, List.sum_cons, tCount_cons, tCost] <;> omega

/-- Worst-path Toffoli count is bounded by one seventh of the protected T model. -/
theorem toffoliCount_mul_seven_le (dc : DistributedCircuit) :
    7 * dc.toffoliCount ≤ dc.tCount := by
  induction dc with
  | done => simp [toffoliCount, tCount]
  | unitary gs next ih =>
    have hg := list_toffoli_cost gs
    simpa only [toffoliCount, tCount, Nat.mul_add] using Nat.add_le_add hg ih
  | xMeasureReset _ _ _ ihf iht =>
    simp only [toffoliCount, tCount]
    omega
  | epr _ _ _ ih =>
    exact ih

private theorem list_toffoli_realistic_cost (gs : Circuit) :
    7 * (gs.map fun g => match g with | .CCX _ _ _ => 1 | _ => 0).sum ≤
      ShorECDLP.realisticTCount gs := by
  induction gs with
  | nil => simp [ShorECDLP.realisticTCount]
  | cons g gs ih =>
    cases g <;> simp_all [List.map_cons, List.sum_cons, realisticTCount_cons, realisticTCost] <;> omega

/-- Worst-path Toffoli count is bounded by one seventh of the realistic T model. -/
theorem toffoliCount_mul_seven_le_realisticTCount (dc : DistributedCircuit) :
    7 * dc.toffoliCount ≤ dc.realisticTCount := by
  induction dc with
  | done => simp [toffoliCount, realisticTCount]
  | unitary gs next ih =>
    have hg := list_toffoli_realistic_cost gs
    simpa only [toffoliCount, realisticTCount, Nat.mul_add] using Nat.add_le_add hg ih
  | xMeasureReset _ _ _ ihf iht =>
    simp only [toffoliCount, realisticTCount]
    omega
  | epr _ _ _ ih =>
    exact ih

private theorem list_nonClifford_length (gs : Circuit) :
    (gs.map fun g => match g with
      | .CCX _ _ _ => 1
      | .P _ k _ => if 3 ≤ k then 1 else 0
      | _ => 0).sum ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    cases g <;> simp_all [List.map_cons, List.sum_cons] <;> first | omega | (split <;> omega)

/-- Every counted non-Clifford primitive is a gate on the same path. -/
theorem nonCliffordCount_le_allGateCount (dc : DistributedCircuit) :
    dc.nonCliffordCount ≤ dc.allGateCount := by
  induction dc with
  | done => simp [nonCliffordCount, allGateCount]
  | unitary gs next ih =>
    have hg := list_nonClifford_length gs
    exact Nat.add_le_add hg ih
  | xMeasureReset _ _ _ ihf iht =>
    simp only [nonCliffordCount, allGateCount]
    omega
  | epr _ _ _ ih =>
    exact ih

/-! ## Branch frame theorem -/

private theorem support_add {V : BasisState → Prop} {ψ φ : State}
    (hψ : ∀ s, ψ s ≠ 0 → V s) (hφ : ∀ s, φ s ≠ 0 → V s) :
    ∀ s, (ψ + φ) s ≠ 0 → V s := by
  intro s hs
  by_cases h : ψ s = 0
  · exact hφ s (by simpa [h] using hs)
  · exact hψ s h

private theorem support_smul {V : BasisState → Prop} {ψ : State} (c : ℂ)
    (hψ : ∀ s, ψ s ≠ 0 → V s) :
    ∀ s, (c • ψ) s ≠ 0 → V s := by
  intro s hs
  apply hψ s
  intro h
  exact hs (by simp [h])

private theorem support_ket {V : BasisState → Prop} {s : BasisState} (hs : V s) :
    ∀ u, ket s u ≠ 0 → V u := by
  intro u hu
  have h : s = u := by
    by_contra hne
    exact hu (ket_ne hne)
  subst h
  exact hs

private theorem support_linear (V : BasisState → Prop) (L : State →ₗ[ℂ] State)
    (hL : ∀ s, V s → ∀ u, L (ket s) u ≠ 0 → V u)
    (ψ : State) (hψ : ∀ s, ψ s ≠ 0 → V s) :
    ∀ u, L ψ u ≠ 0 → V u := by
  classical
  induction ψ using Finsupp.induction with
  | zero =>
    intro u hu
    simp at hu
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hvs : V s := hψ s (by simp [hz, hc])
    have hvψ : ∀ u, ψ u ≠ 0 → V u := by
      intro u hu
      apply hψ u
      by_cases he : u = s
      · subst u; exact (hu hz).elim
      · simpa [Ne.symm he] using hu
    have he : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [map_add, he, map_smul]
    exact support_add (support_smul c (hL s hvs)) (ih hvψ)

private theorem gate_frame (g : Gate) (w : Wire) (val : Bool) (hw : w ∉ gateWires g)
    (ψ : State) (hψ : ∀ s, ψ s ≠ 0 → s w = val) :
    ∀ s, applyGate g ψ s ≠ 0 → s w = val := by
  apply support_linear (fun s => s w = val) (applyGate g) ?_ ψ hψ
  intro s hs
  have hup (t : Wire) (h : w ≠ t) (b : Bool) :
      ∀ u, ket (s[t ↦ b]) u ≠ 0 → u w = val :=
    support_ket (by simpa [upd, h] using hs)
  rw [applyGate_ket]
  cases g with
  | X t => exact hup t (by simpa [gateWires] using hw) _
  | H t =>
    have h : w ≠ t := by simpa [gateWires] using hw
    exact support_add (support_smul _ (hup t h _)) (support_smul _ (hup t h _))
  | CX c t =>
    exact hup t
      (by simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw; exact hw.2) _
  | CCX a b t =>
    exact hup t
      (by simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw; exact hw.2.2) _
  | P dir k t => exact support_smul _ (support_ket hs)

private theorem circuit_frame (gs : Circuit) (w : Wire) (val : Bool) (hw : w ∉ circuitWires gs)
    (ψ : State) (hψ : ∀ s, ψ s ≠ 0 → s w = val) :
    ∀ s, Quantum.run gs ψ s ≠ 0 → s w = val := by
  induction gs generalizing ψ with
  | nil => exact hψ
  | cons g gs ih =>
    have h : w ∉ gateWires g ∧ w ∉ circuitWires gs := by
      simpa only [circuitWires, List.flatMap_cons, List.mem_append, not_or] using hw
    exact ih h.2 _ (gate_frame g w val h.1 ψ hψ)

private theorem xReset_frame (t w : Wire) (val out : Bool) (hw : w ≠ t)
    (ψ : State) (hψ : ∀ s, ψ s ≠ 0 → s w = val) :
    ∀ s, xResetKraus t out ψ s ≠ 0 → s w = val := by
  apply support_linear (fun s => s w = val) (xResetKraus t out) ?_ ψ hψ
  intro s hs
  rw [xResetKraus_ket]
  exact support_smul _ (support_ket (by simpa [upd, hw] using hs))

private theorem zReset_frame (t w : Wire) (val out : Bool) (hw : w ≠ t)
    (ψ : State) (hψ : ∀ s, ψ s ≠ 0 → s w = val) :
    ∀ s, zResetKraus t out ψ s ≠ 0 → s w = val := by
  apply support_linear (fun s => s w = val) (zResetKraus t out) ?_ ψ hψ
  intro s hs
  rw [zResetKraus_ket]
  by_cases hst : s t = out
  · rw [if_pos hst]
    exact support_ket (by simpa [upd, hw] using hs)
  · rw [if_neg hst]
    intro u hu
    simp at hu

private theorem epr_frame (a b w : Wire) (val ra rb : Bool)
    (hwa : w ≠ a) (hwb : w ≠ b)
    (ψ : State) (hψ : ∀ s, ψ s ≠ 0 → s w = val) :
    ∀ s, eprKraus a b ra rb ψ s ≠ 0 → s w = val := by
  unfold eprKraus
  simp only [LinearMap.comp_apply]
  have h1 := zReset_frame a w val ra hwa ψ hψ
  have h2 := zReset_frame b w val rb hwb _ h1
  have hcw : w ∉ circuitWires [.H a, .CX a b] := by
    simp [circuitWires, gateWires, hwa, hwb]
  exact circuit_frame [.H a, .CX a b] w val hcw _ h2

/-- Every branch of a distributed circuit preserves any wire outside its support. -/
theorem branch_frame (dc : DistributedCircuit) (w : Wire) (val : Bool)
    (hw : w ∉ dc.wires) (b : InstrumentBranch) (hb : b ∈ dc.run)
    (ψ : State) (hψ : ∀ s, ψ s ≠ 0 → s w = val) :
    ∀ s, b.kraus ψ s ≠ 0 → s w = val := by
  induction dc generalizing b ψ with
  | done =>
    simp only [run, List.mem_singleton] at hb
    subst b
    exact hψ
  | unitary gs next ih =>
    have h : w ∉ circuitWires gs ∧ w ∉ next.wires := by
      simpa only [wires, List.mem_append, not_or] using hw
    obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb
    exact ih h.2 br hbr _ (circuit_frame gs w val h.1 ψ hψ)
  | xMeasureReset t f g ihf ihg =>
    have h : w ≠ t ∧ w ∉ f.wires ∧ w ∉ g.wires := by
      simpa only [wires, List.mem_cons, List.mem_append, not_or] using hw
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb
      exact ihf h.2.1 br hbr _ (xReset_frame t w val false h.1 ψ hψ)
    · obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb
      exact ihg h.2.2 br hbr _ (xReset_frame t w val true h.1 ψ hψ)
  | epr a c next ih =>
    have h : w ≠ a ∧ w ≠ c ∧ w ∉ next.wires := by
      simpa only [wires, List.mem_cons, not_or] using hw
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb
          exact ih h.2.2 br hbr _ (epr_frame a c w val false false h.1 h.2.1 ψ hψ)
        · obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb
          exact ih h.2.2 br hbr _ (epr_frame a c w val false true h.1 h.2.1 ψ hψ)
      · obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb
        exact ih h.2.2 br hbr _ (epr_frame a c w val true false h.1 h.2.1 ψ hψ)
    · obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp hb
      exact ih h.2.2 br hbr _ (epr_frame a c w val true true h.1 h.2.1 ψ hψ)

end DistributedCircuit

end

end ShorECDLP.Distributed
