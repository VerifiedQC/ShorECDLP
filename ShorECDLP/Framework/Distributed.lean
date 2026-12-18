import ShorECDLP.Framework.Quantum.Adaptive

/-!
# Local quantum operations with classical communication and preshared Bell pairs

A node owns a fixed list of logical wire labels. The initial state starts at
zero with one Φ⁺ on each disjoint pair of endpoints. Only the initializer
may cross node boundaries. The body uses the existing adaptive semantics,
so a measurement result can control later local operations at any node.
-/

namespace ShorECDLP.Distributed
open Quantum

structure Program where
  nodes : List (List Wire)
  pairs : List (Wire × Wire)
  body : AdaptiveCircuit

def endpoints (pairs : List (Wire × Wire)) : List Wire :=
  pairs.flatMap fun (a, b) => [a, b]

/-- Denotation of the supplied Bell states. This is fixed by the model. -/
def prepare (pairs : List (Wire × Wire)) : Circuit :=
  pairs.flatMap fun (a, b) => [.H a, .CX a b]

def Program.circuit (p : Program) : AdaptiveCircuit :=
  .unitary (prepare p.pairs) p.body

/-- Each history carries an unnormalized state. Its squared norm is the
probability of the history. There is no externally supplied quantum input. -/
noncomputable def Program.output (p : Program) : List (List Bool × State) :=
  p.circuit.run.map fun b => (b.history, b.kraus (ket zeroBasisState))

/-- Require an explicit decomposition for finer phase rotations. -/
def Supported : Gate → Prop
  | .P _ k _ => k ≤ 3
  | _ => True

/-- Each gate acts within a single node. Different gates of the same block
may use different nodes. Both measurement continuations must be legal. -/
def Placed (nodes : List (List Wire)) : AdaptiveCircuit → Prop
  | .done => True
  | .unitary gs next =>
      (∀ g ∈ gs, g.WellFormed ∧ Supported g ∧
        ∃ ws ∈ nodes, ∀ w ∈ gateWires g, w ∈ ws) ∧ Placed nodes next
  | .xMeasureReset w a b =>
      w ∈ nodes.flatten ∧ Placed nodes a ∧ Placed nodes b

private instance (g : Gate) : Decidable g.WellFormed := by
  cases g <;> unfold Gate.WellFormed <;> infer_instance

private instance (g : Gate) : Decidable (Supported g) := by
  cases g <;> unfold Supported <;> infer_instance

instance placedDecidable (nodes : List (List Wire)) :
    (a : AdaptiveCircuit) → Decidable (Placed nodes a)
  | .done => isTrue trivial
  | .unitary _ next => by
      letI := placedDecidable nodes next
      unfold Placed
      infer_instance
  | .xMeasureReset _ a b => by
      letI := placedDecidable nodes a
      letI := placedDecidable nodes b
      unfold Placed
      infer_instance

/-- Every endpoint is allocated, each occurs once, and no node contains
both endpoints of a pair. All provisioned slots count, including idle ones. -/
def Program.Legal (p : Program) : Prop :=
  p.nodes ≠ [] ∧ p.nodes.flatten.Nodup ∧
  (endpoints p.pairs).Nodup ∧ (∀ w ∈ endpoints p.pairs, w ∈ p.nodes.flatten) ∧
  (∀ e ∈ p.pairs, ∀ ws ∈ p.nodes, e.1 ∈ ws → e.2 ∉ ws) ∧
  Placed p.nodes p.body

instance (p : Program) : Decidable p.Legal := by
  unfold Program.Legal
  infer_instance

theorem Placed.wellFormed {nodes : List (List Wire)} {a : AdaptiveCircuit}
    (h : Placed nodes a) : a.WellFormed := by
  induction a with
  | done => trivial
  | unitary gs next ih => exact ⟨fun g hg => (h.1 g hg).1, ih h.2⟩
  | xMeasureReset w a b ia ib => exact ⟨ia h.2.1, ib h.2.2⟩

theorem prepare_wellFormed {pairs : List (Wire × Wire)}
    (h : (endpoints pairs).Nodup) : CircuitWellFormed (prepare pairs) := by
  induction pairs with
  | nil => exact circuitWellFormed_nil
  | cons e es ih =>
    change (e.1 :: e.2 :: endpoints es).Nodup at h
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    exact (circuitWellFormed_cons _ _).mpr
      ⟨trivial, (circuitWellFormed_cons _ _).mpr ⟨h.1.1, ih h.2.2⟩⟩

theorem Program.Legal.wellFormed {p : Program} (h : p.Legal) :
    p.circuit.WellFormed :=
  ⟨prepare_wellFormed h.2.2.1, h.2.2.2.2.2.wellFormed⟩

theorem Program.Legal.normalized {p : Program} (h : p.Legal) :
    (p.output.map fun r => normSq r.2).sum = 1 := by
  unfold Program.output
  rw [List.map_map]
  exact p.circuit.run_bornMass_eq_one h.wellFormed _ (normSq_ket zeroBasisState)

/-- An individual supply edge prepares (|00⟩ + |11⟩)/√2 on clean wires. -/
theorem prepare_pair (s : BasisState) (a b : Wire) (hab : a ≠ b)
    (ha : s a = false) (hb : s b = false) :
    Quantum.run (prepare [(a, b)]) (ket s) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket s + ket (s[a ↦ true][b ↦ true])) := by
  have clear (w : Wire) (hw : s w = false) : s[w ↦ false] = s := by
    funext i
    by_cases hi : w = i
    · subst i; simp [hw]
    · exact upd_other _ _ _ (Ne.symm hi)
  change Quantum.run [.H a, .CX a b] (ket s) = _
  rw [run_cons, run_singleton, applyGate_H_ket, clear a ha, map_add, map_smul,
    map_smul, applyGate_CX_ket, applyGate_CX_ket, upd_other _ _ _ hab.symm, upd_same]
  simp [ha, hb, clear b hb, smul_add]

theorem Placed.wires {nodes : List (List Wire)} {a : AdaptiveCircuit}
    (h : Placed nodes a) : a.wires ⊆ nodes.flatten := by
  induction a with
  | done => exact List.nil_subset _
  | unitary gs next ih =>
    intro w hw
    rcases List.mem_append.mp hw with hgs | hn
    · obtain ⟨g, hg, hwg⟩ := List.mem_flatMap.mp hgs
      obtain ⟨ws, hws, hlocal⟩ := (h.1 g hg).2.2
      exact List.mem_flatten.mpr ⟨ws, hws, hlocal w hwg⟩
    · exact ih h.2 hn
  | xMeasureReset w a b ia ib =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hab
    · exact h.1
    · exact (List.mem_append.mp hab).elim (fun ha => ia h.2.1 ha) (fun hb => ib h.2.2 hb)

theorem Program.Legal.qubits_le {p : Program} (h : p.Legal) :
    p.circuit.qubitCount ≤ p.nodes.flatten.length := by
  refine ((List.nodup_dedup p.circuit.wires).subperm ?_).length_le
  intro w hw
  rcases List.mem_append.mp (List.mem_dedup.mp hw) with hi | hb
  · apply h.2.2.2.1 w
    obtain ⟨g, hg, hwg⟩ := List.mem_flatMap.mp hi
    obtain ⟨e, he, hge⟩ := List.mem_flatMap.mp hg
    apply List.mem_flatMap.mpr
    refine ⟨e, he, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hge
    rcases hge with rfl | rfl
    · simp [gateWires] at hwg
      simp [hwg]
    · exact hwg
  · exact h.2.2.2.2.2.wires hb

theorem Program.Legal.pairSlots {p : Program} (h : p.Legal) :
    2 * p.pairs.length ≤ p.nodes.flatten.length := by
  have len (es : List (Wire × Wire)) : (endpoints es).length = 2 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change (e.1 :: e.2 :: endpoints es).length = _
      simp only [List.length_cons, ih]
      omega
  rw [← len]
  exact (h.2.2.1.subperm (fun {_} he => h.2.2.2.1 _ he)).length_le

end ShorECDLP.Distributed
