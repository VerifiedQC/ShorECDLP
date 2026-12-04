import ShorECDLP.Submission.«2607_13816».Challenge.O3bProgram
import ShorECDLP.Submission.«2607_13816».Challenge.C2Gadget

/-!
# C2a: literal Toffolis of straight-line programs and of R34's entry

C2 (`research/notes/C2-design.md`, D-024, D-025) replaces every literal `CCX` of R34's program
`o3bEntry.program` by Jones's Toffoli (`Challenge/C2Gadget.lean`). This module counts those gates.

* `literalCCX p` counts the `.gate (.literal (.CCX _ _ _))` nodes of a `Straight` program. A straight
  program runs every literal gate once on every measurement path, so each literal Toffoli costs 7 there.
* `ZeroOtherT p`: every other gate of `p` costs no T. A literal gate other than `CCX` has `c2OtherT` 0
  (it is not a `P`), and every constant-controlled (`whenBit`) or record-controlled (`recordGate`) gate
  has `tCost` 0. So `p` has no guarded `CCX`.
* `literalCCX_le_tCount`: `7 * literalCCX p ≤ tCount` for every read and history.
* `tCount_eq_of_zeroOtherT`: under `ZeroOtherT p`, `tCount = 7 * literalCCX p` for every read and history.
* Additivity and closure lemmas for the combinators of R34's round.
* R34's round: `literalCCX_o3bEntry_le` (L ≤ ⌊14,796,419,403 / 7⌋ = 2,113,774,200) and the syntactic
  freshness `o3bEntry_fresh839` of the scratch wire 839.
* The window's shape: `ZeroOtherT` for every compiler of the coordinate program's nine segments. The
  arithmetic compilers (Gidney adders and comparators, modular arithmetic, Horner, squaring, negation,
  EEA centring) are proved for all arguments. The measured EEA follows its `*_wellFormed` proofs
  (`MeasuredEEAPhysical`, `EEAIntervalPhysical`, `EEAStructuralPhysical`) with the source premise
  `C2PFree` (no `P` in any unitary block), which the sources' `*_primitive_exact` counts give (`phase = 0`).
* `o3bAddWindow_zeroOtherT`, `literalCCX_o3bAddWindow` (72,886,218 per addition window, from
  `o3bAddWindow_tCount_uniform`), and `literalCCX_o3bEntry_bounds`:
  2,113,700,322 ≤ `literalCCX o3bEntry.program` ≤ 2,113,774,200.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## Gate weights -/

/-- 1 for a Toffoli, 0 for every other primitive gate. -/
def c2ToffoliWeight : Gate → Nat
  | .X _ => 0
  | .H _ => 0
  | .CX _ _ => 0
  | .CCX _ _ _ => 1
  | .P _ _ _ => 0

/-- The T cost of a gate beyond its Toffoli part: 1 for `P`, 0 for every other gate. -/
def c2OtherT : Gate → Nat
  | .X _ => 0
  | .H _ => 0
  | .CX _ _ => 0
  | .CCX _ _ _ => 0
  | .P _ _ _ => 1

theorem c2_tCost_split (g : Gate) : tCost g = 7 * c2ToffoliWeight g + c2OtherT g := by
  cases g <;> rfl

/-- No gate of the circuit costs T beyond its Toffolis, i.e. the circuit has no `P`. -/
def C2NoOtherT (gs : Circuit) : Prop := ∀ g ∈ gs, c2OtherT g = 0

/-- Every gate of the circuit costs no T. -/
def C2TFree (gs : Circuit) : Prop := ∀ g ∈ gs, tCost g = 0

/-- Literal Toffolis of a template gate; a constant-controlled gate counts 0. -/
def templateLiteralCCX {n : Nat} : TemplateGate n → Nat
  | .literal g => c2ToffoliWeight g
  | .whenBit _ _ _ => 0

/-- A template gate charges no T beyond its literal Toffoli. -/
def TemplateZeroOtherT {n : Nat} : TemplateGate n → Prop
  | .literal g => c2OtherT g = 0
  | .whenBit _ _ g => tCost g = 0

/-! ## The count and the predicate -/

/-- The number of literal `CCX` nodes of a straight-line program. -/
def literalCCX {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate g next => templateLiteralCCX g + literalCCX next
  | .recordGate _ _ _ next => literalCCX next
  | .measure _ next => literalCCX next

/-- Every gate other than a literal `CCX` costs no T: no literal `P`, and every constant- or
record-controlled gate has `tCost` 0. -/
def ZeroOtherT {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .gate g next => TemplateZeroOtherT g ∧ ZeroOtherT next
  | .recordGate _ _ g next => tCost g = 0 ∧ ZeroOtherT next
  | .measure _ next => ZeroOtherT next

theorem templateLiteralCCX_le_tCount {n : Nat} (g : TemplateGate n) (read : ConstantBit n → Bool) :
    7 * templateLiteralCCX g ≤ ShorECDLP.tCount (g.instantiate read) := by
  cases g with
  | literal g =>
    simp only [templateLiteralCCX, TemplateGate.instantiate, tCount_cons, tCount_nil, c2_tCost_split]
    omega
  | whenBit r v g => simp only [templateLiteralCCX, Nat.mul_zero, Nat.zero_le]

theorem templateLiteralCCX_tCount {n : Nat} (g : TemplateGate n) (hg : TemplateZeroOtherT g)
    (read : ConstantBit n → Bool) :
    ShorECDLP.tCount (g.instantiate read) = 7 * templateLiteralCCX g := by
  cases g with
  | literal g =>
    simp only [TemplateZeroOtherT] at hg
    simp only [templateLiteralCCX, TemplateGate.instantiate, tCount_cons, tCount_nil, c2_tCost_split, hg,
      Nat.add_zero]
  | whenBit r v g =>
    simp only [TemplateZeroOtherT] at hg
    simp only [templateLiteralCCX, TemplateGate.instantiate]
    split <;> simp [hg]

/-- Every measurement path runs every literal gate once, so each literal Toffoli costs 7 on it:
`7 * literalCCX p` is at most the worst-path T count, for every read and history. -/
theorem literalCCX_le_tCount {n s e : Nat} (p : Straight n s e) (read : ConstantBit n → Bool)
    (history : Fin s → Bool) : 7 * literalCCX p ≤ (p.instantiate read history).tCount := by
  induction p with
  | done => simp only [literalCCX, Nat.mul_zero, Nat.zero_le]
  | gate g p ih =>
    simp only [literalCCX, Straight.instantiate, AdaptiveCircuit.tCount]
    have hg := templateLiteralCCX_le_tCount g read
    have hp := ih history
    omega
  | recordGate i v g p ih =>
    simp only [literalCCX, Straight.instantiate, AdaptiveCircuit.tCount]
    have hp := ih history
    omega
  | measure w p ih =>
    simp only [literalCCX, Straight.instantiate, AdaptiveCircuit.tCount]
    exact le_max_of_le_left (ih _)

theorem tCount_eq_of_zeroOtherT_aux {n s e : Nat} (p : Straight n s e) (read : ConstantBit n → Bool) :
    ZeroOtherT p → ∀ history : Fin s → Bool, (p.instantiate read history).tCount = 7 * literalCCX p := by
  induction p with
  | done => intro _ _; rfl
  | gate g p ih =>
    intro hp history
    simp only [ZeroOtherT] at hp
    simp only [literalCCX, Straight.instantiate, AdaptiveCircuit.tCount,
      templateLiteralCCX_tCount g hp.1 read, ih hp.2 history, Nat.mul_add]
  | recordGate i v g p ih =>
    intro hp history
    simp only [ZeroOtherT] at hp
    simp only [literalCCX, Straight.instantiate, AdaptiveCircuit.tCount, ih hp.2 history]
    split <;> simp [hp.1]
  | measure w p ih =>
    intro hp history
    simp only [ZeroOtherT] at hp
    simp only [literalCCX, Straight.instantiate, AdaptiveCircuit.tCount, ih hp, max_self]

/-- Without other T, the worst-path T count is exactly 7 per literal Toffoli, for every read and history. -/
theorem tCount_eq_of_zeroOtherT {n s e : Nat} (p : Straight n s e) (hp : ZeroOtherT p)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.instantiate read history).tCount = 7 * literalCCX p :=
  tCount_eq_of_zeroOtherT_aux p read hp history

/-- Under `ZeroOtherT`, one T count of `p` fixes its literal Toffolis. -/
theorem literalCCX_eq_of_tCount {n s e : Nat} (p : Straight n s e) (hp : ZeroOtherT p)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) (c : Nat)
    (hc : (p.instantiate read history).tCount = 7 * c) : literalCCX p = c := by
  rw [tCount_eq_of_zeroOtherT p hp read history] at hc
  omega

/-! ## Appending -/

theorem literalCCX_append {n a b c : Nat} (p : Straight n a b) (q : Straight n b c) :
    literalCCX (p.append q) = literalCCX p + literalCCX q := by
  induction p with
  | done => simp only [Straight.append, literalCCX, Nat.zero_add]
  | gate g p ih => simp only [Straight.append, literalCCX, ih, Nat.add_assoc]
  | recordGate i v g p ih => simp only [Straight.append, literalCCX, ih]
  | measure w p ih => simp only [Straight.append, literalCCX, ih]

theorem zeroOtherT_append {n a b c : Nat} (p : Straight n a b) (q : Straight n b c) :
    ZeroOtherT (p.append q) ↔ ZeroOtherT p ∧ ZeroOtherT q := by
  induction p with
  | done => simp only [Straight.append, ZeroOtherT, true_and]
  | gate g p ih => simp only [Straight.append, ZeroOtherT, ih, and_assoc]
  | recordGate i v g p ih => simp only [Straight.append, ZeroOtherT, ih, and_assoc]
  | measure w p ih => simp only [Straight.append, ZeroOtherT, ih]

theorem literalCCX_castFinish {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    literalCCX (castFinish h p) = literalCCX p := by
  subst f; rfl

theorem zeroOtherT_castFinish {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    ZeroOtherT (castFinish h p) ↔ ZeroOtherT p := by
  subst f; rfl

theorem literalCCX_appendCompiled {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (q : (count : Nat) × Straight n (start+p.1) (start+p.1+count)) :
    literalCCX (appendCompiled p q).2 = literalCCX p.2 + literalCCX q.2 := by
  simp only [appendCompiled, literalCCX_castFinish, literalCCX_append]

theorem zeroOtherT_appendCompiled {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (q : (count : Nat) × Straight n (start+p.1) (start+p.1+count)) :
    ZeroOtherT (appendCompiled p q).2 ↔ ZeroOtherT p.2 ∧ ZeroOtherT q.2 := by
  simp only [appendCompiled, zeroOtherT_castFinish, zeroOtherT_append]

theorem literalCCX_sequenceProgram (n : Nat) (ps : List (FixedSegment n)) (c : FixedSegment n → Nat)
    (h : ∀ p ∈ ps, ∀ start, literalCCX (p start).2 = c p) (start : Nat) :
    literalCCX (sequenceProgram n ps start).2 = (ps.map c).sum := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    rw [sequenceProgram, literalCCX_appendCompiled, h p List.mem_cons_self start,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), List.map_cons, List.sum_cons]

theorem zeroOtherT_sequenceProgram (n : Nat) (ps : List (FixedSegment n))
    (h : ∀ p ∈ ps, ∀ start, ZeroOtherT (p start).2) (start : Nat) :
    ZeroOtherT (sequenceProgram n ps start).2 := by
  induction ps generalizing start with
  | nil => trivial
  | cons p ps ih =>
    rw [sequenceProgram, zeroOtherT_appendCompiled]
    exact ⟨h p List.mem_cons_self start, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _⟩

/-! ## Gate lists -/

theorem c2NoOtherT_nil : C2NoOtherT [] := fun _ h => absurd h List.not_mem_nil

theorem c2NoOtherT_cons (g : Gate) (gs : Circuit) :
    C2NoOtherT (g :: gs) ↔ c2OtherT g = 0 ∧ C2NoOtherT gs := List.forall_mem_cons

theorem c2NoOtherT_append (a b : Circuit) :
    C2NoOtherT (a ++ b) ↔ C2NoOtherT a ∧ C2NoOtherT b := List.forall_mem_append

/-- A classical circuit (no `H`, no `P`) charges no T beyond its Toffolis. -/
theorem c2NoOtherT_of_HPFree (gs : Circuit) (h : Classical.HPFree gs) : C2NoOtherT gs := by
  intro g hg
  have hc := h g hg
  cases g <;> simp_all [Classical.IsClassicalGate, c2OtherT]

theorem c2TFree_nil : C2TFree [] := fun _ h => absurd h List.not_mem_nil

theorem c2TFree_cons (g : Gate) (gs : Circuit) :
    C2TFree (g :: gs) ↔ tCost g = 0 ∧ C2TFree gs := List.forall_mem_cons

theorem c2TFree_append (a b : Circuit) :
    C2TFree (a ++ b) ↔ C2TFree a ∧ C2TFree b := List.forall_mem_append

theorem c2TFree_controlledZ (a b : Wire) : C2TFree (controlledZ a b) := by
  intro g hg
  simp only [controlledZ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

theorem literalCCX_literalGates {n s e : Nat} (gs : List Gate) (next : Straight n s e) :
    literalCCX (literalGates gs next) = (gs.map c2ToffoliWeight).sum + literalCCX next := by
  induction gs with
  | nil => simp only [literalGates, List.map_nil, List.sum_nil, Nat.zero_add]
  | cons g gs ih =>
    simp only [literalGates, literalCCX, templateLiteralCCX, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem zeroOtherT_literalGates {n s e : Nat} (gs : List Gate) (next : Straight n s e) :
    ZeroOtherT (literalGates gs next) ↔ C2NoOtherT gs ∧ ZeroOtherT next := by
  induction gs with
  | nil => simp only [literalGates, c2NoOtherT_nil, true_and]
  | cons g gs ih =>
    simp only [literalGates, ZeroOtherT, TemplateZeroOtherT, ih, c2NoOtherT_cons, and_assoc]

theorem literalCCX_gateProgram {n cursor : Nat} (gs : List (TemplateGate n)) :
    literalCCX (gateProgram (cursor := cursor) gs) = (gs.map templateLiteralCCX).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [gateProgram, literalCCX, ih, List.map_cons, List.sum_cons]

theorem zeroOtherT_gateProgram {n cursor : Nat} (gs : List (TemplateGate n)) :
    ZeroOtherT (gateProgram (cursor := cursor) gs) ↔ ∀ g ∈ gs, TemplateZeroOtherT g := by
  induction gs with
  | nil => simp only [gateProgram, ZeroOtherT, List.not_mem_nil, false_imp_iff, implies_true]
  | cons g gs ih => simp only [gateProgram, ZeroOtherT, ih, List.forall_mem_cons]

theorem literalCCX_literalProgram {n s : Nat} (gs : Circuit) :
    literalCCX (literalProgram (n := n) (s := s) gs) = (gs.map c2ToffoliWeight).sum := by
  rw [literalProgram, literalCCX_gateProgram, List.map_map]
  rfl

theorem zeroOtherT_literalProgram {n s : Nat} (gs : Circuit) :
    ZeroOtherT (literalProgram (n := n) (s := s) gs) ↔ C2NoOtherT gs := by
  rw [literalProgram, zeroOtherT_gateProgram]
  simp only [List.forall_mem_map, TemplateZeroOtherT, C2NoOtherT]

theorem literalCCX_recordGates {n s e : Nat} (i : Fin s) (gs : Circuit) (next : Straight n s e) :
    literalCCX (recordGates i gs next) = literalCCX next := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [recordGates, literalCCX, ih]

theorem zeroOtherT_recordGates {n s e : Nat} (i : Fin s) (gs : Circuit) (next : Straight n s e) :
    ZeroOtherT (recordGates i gs next) ↔ C2TFree gs ∧ ZeroOtherT next := by
  induction gs with
  | nil => simp only [recordGates, c2TFree_nil, true_and]
  | cons g gs ih => simp only [recordGates, ZeroOtherT, ih, c2TFree_cons, and_assoc]

theorem literalCCX_andEraseProgram (n start : Nat) (a b t : Wire) :
    literalCCX (andEraseProgram n start a b t) = 0 := by
  simp only [andEraseProgram, literalCCX, literalCCX_recordGates]

theorem zeroOtherT_andEraseProgram (n start : Nat) (a b t : Wire) :
    ZeroOtherT (andEraseProgram n start a b t) := by
  simp only [andEraseProgram, ZeroOtherT, zeroOtherT_recordGates]
  exact ⟨c2TFree_controlledZ a b, trivial⟩

theorem literalCCX_prependCompiled {n start : Nat} (gs : Circuit)
    (p : (count : Nat) × Straight n start (start+count)) :
    literalCCX (prependCompiled gs p).2 = (gs.map c2ToffoliWeight).sum + literalCCX p.2 := by
  simp only [prependCompiled, literalCCX_append, literalCCX_literalProgram]

theorem zeroOtherT_prependCompiled {n start : Nat} (gs : Circuit)
    (p : (count : Nat) × Straight n start (start+count)) :
    ZeroOtherT (prependCompiled gs p).2 ↔ C2NoOtherT gs ∧ ZeroOtherT p.2 := by
  simp only [prependCompiled, zeroOtherT_append, zeroOtherT_literalProgram]

theorem literalCCX_surroundCompiled {n start : Nat} (before after : Circuit)
    (p : (count : Nat) × Straight n start (start+count)) :
    literalCCX (surroundCompiled before after p).2 =
      (before.map c2ToffoliWeight).sum + literalCCX p.2 + (after.map c2ToffoliWeight).sum := by
  simp only [surroundCompiled, literalCCX_prependCompiled, literalCCX_appendCompiled,
    literalCCX_literalProgram, Nat.add_assoc]

theorem zeroOtherT_surroundCompiled {n start : Nat} (before after : Circuit)
    (p : (count : Nat) × Straight n start (start+count)) :
    ZeroOtherT (surroundCompiled before after p).2 ↔
      C2NoOtherT before ∧ ZeroOtherT p.2 ∧ C2NoOtherT after := by
  simp only [surroundCompiled, zeroOtherT_prependCompiled, zeroOtherT_appendCompiled,
    zeroOtherT_literalProgram]

/-- The count is not trivial: one literal Toffoli counts 1. -/
theorem literalCCX_literalProgram_CCX (a b t : Wire) :
    literalCCX (literalProgram (n := 0) (s := 0) [.CCX a b t]) = 1 := rfl

/-- The predicate is not trivial: a literal phase gate violates it. -/
theorem not_zeroOtherT_literalProgram_P (dir : PhaseDir) (k : Nat) (t : Wire) :
    ¬ ZeroOtherT (literalProgram (n := 0) (s := 0) [.P dir k t]) := by
  rw [zeroOtherT_literalProgram, c2NoOtherT_cons]
  intro h
  exact absurd h.1 (by simp [c2OtherT])

/-- The predicate is not trivial: a record-controlled Toffoli violates it. -/
theorem not_zeroOtherT_recordGate_CCX (a b t : Wire) :
    ¬ ZeroOtherT (Straight.recordGate (n := 0) (start := 1) (finish := 1) 0 true (.CCX a b t) .done) := by
  intro h
  exact absurd h.1 (by simp [tCost])

/-! ## Gate maps -/

theorem c2ToffoliWeight_constantControl (q : Wire) (g : Gate) :
    c2ToffoliWeight (constantControlGate q g) = c2ToffoliWeight g := by
  cases g <;> first | rfl | (simp only [constantControlGate]; split <;> rfl)

theorem c2OtherT_constantControl (q : Wire) (g : Gate) :
    c2OtherT (constantControlGate q g) = c2OtherT g := by
  cases g <;> first | rfl | (simp only [constantControlGate]; split <;> rfl)

theorem c2_tCost_constantControl (q : Wire) (g : Gate) :
    tCost (constantControlGate q g) = tCost g := by
  cases g <;> first | rfl | (simp only [constantControlGate]; split <;> rfl)

theorem literalCCX_constantStraight {n s e : Nat} (q : Wire) (p : Straight n s e) :
    literalCCX (constantStraight q p) = literalCCX p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g <;> simp only [constantStraight, constantTemplateGate, literalCCX, templateLiteralCCX,
      c2ToffoliWeight_constantControl, ih]
  | recordGate i v g p ih => simp only [constantStraight, literalCCX, ih]
  | measure w p ih => simp only [constantStraight, literalCCX, ih]

theorem zeroOtherT_constantStraight {n s e : Nat} (q : Wire) (p : Straight n s e) :
    ZeroOtherT (constantStraight q p) ↔ ZeroOtherT p := by
  induction p with
  | done => exact Iff.rfl
  | gate g p ih =>
    cases g <;> simp only [constantStraight, constantTemplateGate, ZeroOtherT, TemplateZeroOtherT,
      c2OtherT_constantControl, c2_tCost_constantControl, ih]
  | recordGate i v g p ih =>
    simp only [constantStraight, ZeroOtherT, c2_tCost_constantControl, ih]
  | measure w p ih => simp only [constantStraight, ZeroOtherT, ih]

theorem literalCCX_reindexStraight {n m s e : Nat} (f : Fin n → Fin m) (p : Straight n s e) :
    literalCCX (reindexStraight f p) = literalCCX p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> simp only [reindexStraight, reindexGate, literalCCX, templateLiteralCCX, ih]
  | recordGate i v g p ih => simp only [reindexStraight, literalCCX, ih]
  | measure w p ih => simp only [reindexStraight, literalCCX, ih]

theorem zeroOtherT_reindexStraight {n m s e : Nat} (f : Fin n → Fin m) (p : Straight n s e) :
    ZeroOtherT (reindexStraight f p) ↔ ZeroOtherT p := by
  induction p with
  | done => exact Iff.rfl
  | gate g p ih => cases g <;> simp only [reindexStraight, reindexGate, ZeroOtherT, TemplateZeroOtherT, ih]
  | recordGate i v g p ih => simp only [reindexStraight, ZeroOtherT, ih]
  | measure w p ih => simp only [reindexStraight, ZeroOtherT, ih]

theorem literalCCX_reindexCompiled {n m start : Nat} (f : Fin n → Fin m)
    (p : (count : Nat) × Straight n start (start+count)) :
    literalCCX (reindexCompiled f p).2 = literalCCX p.2 :=
  literalCCX_reindexStraight f p.2

theorem zeroOtherT_reindexCompiled {n m start : Nat} (f : Fin n → Fin m)
    (p : (count : Nat) × Straight n start (start+count)) :
    ZeroOtherT (reindexCompiled f p).2 ↔ ZeroOtherT p.2 :=
  zeroOtherT_reindexStraight f p.2

theorem c2ToffoliWeight_relabel (e : Wire ≃ Wire) (g : Gate) :
    c2ToffoliWeight (g.relabel e) = c2ToffoliWeight g := by
  cases g <;> rfl

theorem c2OtherT_relabel (e : Wire ≃ Wire) (g : Gate) : c2OtherT (g.relabel e) = c2OtherT g := by
  cases g <;> rfl

theorem c2_tCost_relabel (e : Wire ≃ Wire) (g : Gate) : tCost (g.relabel e) = tCost g := by
  cases g <;> rfl

theorem literalCCX_relabelStraight {n s t : Nat} (e : Wire ≃ Wire) (p : Straight n s t) :
    literalCCX (relabelStraight e p) = literalCCX p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g <;> simp only [relabelStraight, relabelTemplateGate, literalCCX, templateLiteralCCX,
      c2ToffoliWeight_relabel, ih]
  | recordGate i v g p ih => simp only [relabelStraight, literalCCX, ih]
  | measure w p ih => simp only [relabelStraight, literalCCX, ih]

theorem zeroOtherT_relabelStraight {n s t : Nat} (e : Wire ≃ Wire) (p : Straight n s t) :
    ZeroOtherT (relabelStraight e p) ↔ ZeroOtherT p := by
  induction p with
  | done => exact Iff.rfl
  | gate g p ih =>
    cases g <;> simp only [relabelStraight, relabelTemplateGate, ZeroOtherT, TemplateZeroOtherT,
      c2OtherT_relabel, c2_tCost_relabel, ih]
  | recordGate i v g p ih => simp only [relabelStraight, ZeroOtherT, c2_tCost_relabel, ih]
  | measure w p ih => simp only [relabelStraight, ZeroOtherT, ih]

theorem literalCCX_relabelCompiled {n start : Nat} (e : Wire ≃ Wire)
    (p : (count : Nat) × Straight n start (start+count)) :
    literalCCX (relabelCompiled e p).2 = literalCCX p.2 :=
  literalCCX_relabelStraight e p.2

theorem zeroOtherT_relabelCompiled {n start : Nat} (e : Wire ≃ Wire)
    (p : (count : Nat) × Straight n start (start+count)) :
    ZeroOtherT (relabelCompiled e p).2 ↔ ZeroOtherT p.2 :=
  zeroOtherT_relabelStraight e p.2

theorem literalCCX_shiftStraight {n s e : Nat} (p : Straight n s e) (offset : Nat) :
    literalCCX (shiftStraight offset p) = literalCCX p := by
  induction p <;> simp_all only [shiftStraight, literalCCX]

theorem zeroOtherT_shiftStraight {n s e : Nat} (p : Straight n s e) (offset : Nat) :
    ZeroOtherT (shiftStraight offset p) ↔ ZeroOtherT p := by
  induction p <;> simp_all only [shiftStraight, ZeroOtherT]

theorem literalCCX_closedWindow {n count : Nat} (p : Straight n 0 count) (start : Nat) :
    literalCCX ((closedWindow p).program start) = literalCCX p :=
  literalCCX_shiftStraight p start

theorem zeroOtherT_closedWindow {n count : Nat} (p : Straight n 0 count) (start : Nat) :
    ZeroOtherT ((closedWindow p).program start) ↔ ZeroOtherT p :=
  zeroOtherT_shiftStraight p start

theorem literalCCX_fixedTableEntry {n e : Nat} (f : Fin n → PointCoeff) (p : Straight n 0 e) :
    literalCCX (fixedTableEntry f p).program = literalCCX p :=
  literalCCX_reindexStraight _ p

/-! ## Measurements, Fourier banks and offsets -/

theorem literalCCX_resetProgram (n start : Nat) (ws : List Wire) :
    literalCCX (resetProgram n start ws) = 0 := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp only [resetProgram, literalCCX_castFinish, literalCCX, ih]

theorem zeroOtherT_resetProgram (n start : Nat) (ws : List Wire) :
    ZeroOtherT (resetProgram n start ws) := by
  induction ws generalizing start with
  | nil => trivial
  | cons w ws ih => simpa only [resetProgram, zeroOtherT_castFinish, ZeroOtherT] using ih (start + 1)

theorem literalCCX_feedbackProgram {n s e : Nat} (dir : PhaseDir) (w : Wire) (is : List (Fin s)) (k : Nat)
    (next : Straight n s e) : literalCCX (feedbackProgram dir w is k next) = literalCCX next := by
  induction is generalizing k with
  | nil => rfl
  | cons i is ih => simp only [feedbackProgram, literalCCX, ih]

theorem literalCCX_fourierProgram (n : Nat) (dir : PhaseDir) (ws : List Wire) (start : Nat)
    (prior : List (Fin start)) : literalCCX (fourierProgram n dir ws start prior) = 0 := by
  induction ws generalizing start prior with
  | nil => rfl
  | cons w ws ih =>
    simp only [fourierProgram, literalCCX_castFinish, literalCCX_feedbackProgram, literalCCX, ih]

theorem literalCCX_offsetPhases {n s e : Nat} (t : Nat) (ws : List Wire) (i : Nat) (next : Straight n s e) :
    literalCCX (offsetPhases t ws i next) = literalCCX next := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih =>
    simp only [offsetPhases, literalCCX_literalGates, ih, offsetGates]
    split <;> simp [c2ToffoliWeight]

theorem literalCCX_prepareOuterBank {n s e : Nat} (wires : List Wire) (next : Straight n s e) :
    literalCCX (prepareOuterBank wires next) = literalCCX next := by
  induction wires with
  | nil => rfl
  | cons w ws ih =>
    change literalCCX (.gate (.literal (.H w)) (prepareOuterBank ws next)) = _
    simp only [literalCCX, templateLiteralCCX, c2ToffoliWeight, ih, Nat.zero_add]

theorem zeroOtherT_prepareOuterBank {n s e : Nat} (wires : List Wire) (next : Straight n s e) :
    ZeroOtherT (prepareOuterBank wires next) ↔ ZeroOtherT next := by
  induction wires with
  | nil => exact Iff.rfl
  | cons w ws ih =>
    change ZeroOtherT (.gate (.literal (.H w)) (prepareOuterBank ws next)) ↔ _
    simp only [ZeroOtherT, TemplateZeroOtherT, c2OtherT, ih, true_and]

theorem literalCCX_offsetWindow {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n) (start : Nat) :
    literalCCX ((offsetWindow t i wires W).program start) = literalCCX (W.program start) := by
  simp only [offsetWindow, literalCCX_append, literalCCX_offsetPhases, literalCCX, Nat.add_zero]

/-- Each window of an axis contributes its literal Toffolis; the Fourier banks contribute none. -/
theorem literalCCX_outerAxis_ge {n : Nat} (wires : Vector Wire 16) (c : Nat) (ws : List (OuterWindow n))
    (h : ∀ w ∈ ws, ∀ s, c ≤ literalCCX (w.program s)) (start : Nat) (prior : List (Fin start)) :
    ws.length * c ≤ literalCCX (outerAxis wires ws start prior) := by
  induction ws generalizing start prior with
  | nil => simp only [List.length_nil, Nat.zero_mul, Nat.zero_le]
  | cons w ws ih =>
    simp only [outerAxis, literalCCX_castFinish, literalCCX_append, literalCCX_prepareOuterBank,
      literalCCX_fourierProgram, List.length_cons, Nat.succ_mul, Nat.zero_add]
    have h1 := h w List.mem_cons_self start
    have h2 := ih (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) (start + w.count + 16)
      (nextBankPrior w.count prior)
    omega

/-! ## R34's round and entry -/

/-- The shape of an O3b/A3 round: `X q`, the first block, two axes, `X q` and a reset. -/
theorem literalCCX_roundShape {n s a b c d f : Nat} (h : d = f) (q : Wire) (first : Straight n s a)
    (left : Straight n a b) (right : Straight n b c) (reset : Straight n c d) :
    literalCCX (castFinish h (.gate (.literal (.X q)) (first.append (left.append (right.append
      (.gate (.literal (.X q)) reset)))))) =
      literalCCX first + literalCCX left + literalCCX right + literalCCX reset := by
  simp only [literalCCX_castFinish, literalCCX, templateLiteralCCX, c2ToffoliWeight, literalCCX_append]
  omega

/-- R34's round has at least 16 + 13 windows' worth of literal Toffolis. -/
theorem literalCCX_o3bRound_ge (start c : Nat)
    (hc : ∀ (W : A3AddWindow) (s : Nat), c ≤ literalCCX ((o3bAddWindow W).program s)) :
    29 * c ≤ literalCCX (o3bRound start) := by
  rw [o3bRound, literalCCX_roundShape]
  have hl := literalCCX_outerAxis_ge a3BankWires c o3bLeftAdditions
    (fun w hw s => by
      obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
      exact hc W s) (start + 65551) (a3LeftPrior start)
  have hr := literalCCX_outerAxis_ge a3BankWires c o3bRightAxisWindows
    (fun w hw s => by
      obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
      rw [literalCCX_offsetWindow]
      exact hc W s) (start + 65551 + axisCount o3bLeftAdditions)
    (a3RightPrior start (axisCount o3bLeftAdditions))
  rw [o3bLeftAdditions_length] at hl
  rw [o3bRightAxisWindows_length] at hr
  omega

theorem literalCCX_o3bEntry : literalCCX o3bEntry.program = literalCCX (o3bRound 0) := by
  rw [o3bEntry]
  exact literalCCX_fixedTableEntry _ _

theorem c2_resources_tModel (c : AdaptiveCircuit) : (resources c).tModel = c.tCount := rfl

theorem c2_entry_instantiate (e : StraightEntry) (Q : Point) :
    e.instantiate Q = e.program.instantiate (readConstant e.coefficients.get Q) Fin.elim0 := rfl

/-- **The record-field bound.** R34's entry has at most ⌊14,796,419,403 / 7⌋ literal Toffolis. -/
theorem literalCCX_o3bEntry_le : literalCCX o3bEntry.program ≤ 2113774200 := by
  have h1 := literalCCX_le_tCount o3bEntry.program (readConstant o3bEntry.coefficients.get 0) Fin.elim0
  have h2 := o3bEntry_tModel 0
  rw [c2_resources_tModel, c2_entry_instantiate] at h2
  omega

/-! ## Static support of the round: the scratch wire 839 is fresh -/

theorem c2_straightWires_prepareOuterBank {n s e : Nat} (wires : List Wire) (next : Straight n s e) :
    straightWires (prepareOuterBank wires next) = wires ++ straightWires next := by
  induction wires with
  | nil => rfl
  | cons w ws ih =>
    change straightWires (.gate (.literal (.H w)) (prepareOuterBank ws next)) = _
    simp only [straightWires, templateGateWires, gateWires, ih, List.cons_append, List.nil_append]

theorem c2_mem_straightWires_feedbackProgram {n s e : Nat} (dir : PhaseDir) (w : Wire) (is : List (Fin s))
    (k : Nat) (next : Straight n s e) (x : Wire) (hx : x ∈ straightWires (feedbackProgram dir w is k next)) :
    x = w ∨ x ∈ straightWires next := by
  induction is generalizing k with
  | nil => exact Or.inr hx
  | cons i is ih =>
    simp only [feedbackProgram, straightWires, gateWires, List.cons_append, List.nil_append,
      List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact ih _ hx

theorem c2_straightWires_fourierProgram (n : Nat) (dir : PhaseDir) (ws : List Wire) (start : Nat)
    (prior : List (Fin start)) : straightWires (fourierProgram n dir ws start prior) ⊆ ws := by
  induction ws generalizing start prior with
  | nil => exact List.nil_subset _
  | cons w ws ih =>
    intro x hx
    simp only [fourierProgram, straightWires_castFinish] at hx
    rcases c2_mem_straightWires_feedbackProgram dir w prior 2 _ x hx with rfl | hx
    · exact List.mem_cons_self
    · simp only [straightWires, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ hx)

theorem c2_mem_straightWires_offsetPhases {n s e : Nat} (t : Nat) (ws : List Wire) (i : Nat)
    (next : Straight n s e) (x : Wire) (hx : x ∈ straightWires (offsetPhases t ws i next)) :
    x ∈ ws ∨ x ∈ straightWires next := by
  induction ws generalizing i with
  | nil => exact Or.inr hx
  | cons w ws ih =>
    simp only [offsetPhases, c2_straightWires_literalGates, List.mem_append] at hx
    rcases hx with hx | hx
    · left
      have hw : ∀ g ∈ offsetGates t i w, gateWires g = [w] := by
        intro g hg
        simp only [offsetGates, List.mem_cons] at hg
        rcases hg with rfl | hg
        · rfl
        · split at hg
          · simp only [List.mem_singleton] at hg
            subst hg
            rfl
          · simp at hg
      simp only [circuitWires, List.mem_flatMap] at hx
      obtain ⟨g, hg, hxg⟩ := hx
      rw [hw g hg, List.mem_singleton] at hxg
      subst hxg
      exact List.mem_cons_self
    · rcases ih _ hx with hx | hx
      · exact Or.inl (List.mem_cons_of_mem _ hx)
      · exact Or.inr hx

theorem c2_straightWires_outerAxis {n : Nat} (wires : Vector Wire 16) (S : List Wire)
    (hb : wires.toList ⊆ S) (ws : List (OuterWindow n))
    (hw : ∀ w ∈ ws, ∀ s, straightWires (w.program s) ⊆ S) (start : Nat) (prior : List (Fin start)) :
    straightWires (outerAxis wires ws start prior) ⊆ S := by
  induction ws generalizing start prior with
  | nil => exact List.nil_subset _
  | cons w ws ih =>
    intro x hx
    simp only [outerAxis, straightWires_castFinish, straightWires_append,
      c2_straightWires_prepareOuterBank, List.mem_append, List.mem_reverse] at hx
    rcases hx with (hx | hx) | hx | hx
    · exact hb hx
    · exact hw w List.mem_cons_self start hx
    · exact hb (c2_straightWires_fourierProgram _ _ _ _ _ hx)
    · exact ih (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw')) _ _ hx

theorem c2_straightWires_offsetWindow {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n)
    (start : Nat) (S : List Wire) (hb : wires ⊆ S) (hW : straightWires (W.program start) ⊆ S) :
    straightWires ((offsetWindow t i wires W).program start) ⊆ S := by
  intro x hx
  simp only [offsetWindow, straightWires_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact hW hx
  · rcases c2_mem_straightWires_offsetPhases t wires i .done x hx with hx | hx
    · exact hb hx
    · simp [straightWires] at hx

theorem c2_straightWires_a3FirstBlock (start : Nat) : straightWires (a3FirstBlock start) ⊆ b1Support := by
  intro x hx
  simp only [a3FirstBlock, straightWires_castFinish, straightWires_append,
    c2_straightWires_prepareOuterBank, List.mem_append, List.mem_reverse] at hx
  rcases hx with (hx | hx) | hx | hx
  · exact o3bBank_support hx
  · exact resetWires_subset_b1Support (a3FirstWindow_support_static start hx)
  · exact o3bFirstLeft_support (c2_straightWires_fourierProgram _ _ _ _ _ hx)
  · rcases c2_mem_straightWires_offsetPhases 12 a3FirstRightWires 0 _ x hx with hx | hx
    · exact o3bFirstRight_support hx
    · exact o3bFirstRight_support (c2_straightWires_fourierProgram _ _ _ _ _ hx)

theorem c2_straightWires_roundShape {n s a b c d f : Nat} (h : d = f) (q : Wire) (first : Straight n s a)
    (left : Straight n a b) (right : Straight n b c) (reset : Straight n c d) (S : List Wire) (hq : q ∈ S)
    (h1 : straightWires first ⊆ S) (h2 : straightWires left ⊆ S) (h3 : straightWires right ⊆ S)
    (h4 : straightWires reset ⊆ S) :
    straightWires (castFinish h (.gate (.literal (.X q)) (first.append (left.append (right.append
      (.gate (.literal (.X q)) reset)))))) ⊆ S := by
  intro x hx
  simp only [straightWires_castFinish, straightWires, templateGateWires, gateWires, straightWires_append,
    List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx | hx | rfl | hx
  · exact hq
  · exact h1 hx
  · exact h2 hx
  · exact h3 hx
  · exact hq
  · exact h4 hx

theorem c2_straightWires_fixedTableEntry {n e : Nat} (f : Fin n → PointCoeff) (p : Straight n 0 e) :
    straightWires (fixedTableEntry f p).program = straightWires p :=
  straightWires_reindex _ p

/-- R34's round mentions only B1's 855 labels, statically. -/
theorem c2_straightWires_o3bRound (start : Nat) : straightWires (o3bRound start) ⊆ b1Support := by
  rw [o3bRound]
  apply c2_straightWires_roundShape
  · rw [mem_b1Support]; left; decide
  · exact c2_straightWires_a3FirstBlock start
  · exact c2_straightWires_outerAxis a3BankWires b1Support o3bBank_support o3bLeftAdditions
      (fun w hw s => by
        obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
        exact o3bAddWindow_support_static W s) _ _
  · exact c2_straightWires_outerAxis a3BankWires b1Support o3bBank_support o3bRightAxisWindows
      (fun w hw s => by
        obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
        exact c2_straightWires_offsetWindow _ _ _ _ s b1Support o3bBank_support
          (o3bAddWindow_support_static W s)) _ _
  · rw [resetProgram_support_static]
    exact resetWires_subset_b1Support

/-- **Freshness of the scratch wire.** Wire 839 occurs nowhere in R34's program: no gate, guarded gate or
measurement mentions it (`mem_b1Support`: B1's labels are 0–838 and 855–870). -/
theorem o3bEntry_fresh839 : 839 ∉ straightWires o3bEntry.program := by
  intro h
  rw [o3bEntry, c2_straightWires_fixedTableEntry] at h
  have hm := (mem_b1Support 839).mp (c2_straightWires_o3bRound 0 h)
  dsimp only [Wire] at hm
  omega

/-! # The shape of R34's addition window -/

/-! ## Sources without `P` -/

/-- No unitary block of an adaptive circuit has a `P` gate (the shape of `AdaptiveCircuit.WellFormed`). -/
def C2PFree : AdaptiveCircuit → Prop
  | .done => True
  | .unitary c next => C2NoOtherT c ∧ C2PFree next
  | .xMeasureReset _ a b => C2PFree a ∧ C2PFree b

theorem c2OtherT_eq_phaseCost (g : Gate) : c2OtherT g = primitivePhaseCost g := by
  cases g <;> rfl

theorem c2NoOtherT_iff_sum (gs : Circuit) : C2NoOtherT gs ↔ (gs.map c2OtherT).sum = 0 := by
  rw [List.sum_eq_zero_iff]
  simp only [C2NoOtherT, List.mem_map, forall_exists_index, and_imp]
  constructor
  · rintro h _ g hg rfl
    exact h g hg
  · intro h g hg
    exact h _ g hg rfl

/-- A circuit with no phase gates on any measurement path has none anywhere. -/
theorem c2PFree_of_phase (a : AdaptiveCircuit) (h : gidneyGateCount primitivePhaseCost a = 0) : C2PFree a := by
  induction a with
  | done => trivial
  | unitary gs next ih =>
    simp only [gidneyGateCount] at h
    refine ⟨?_, ih (by omega)⟩
    rw [c2NoOtherT_iff_sum]
    have hm : gs.map c2OtherT = gs.map primitivePhaseCost :=
      List.map_congr_left (fun g _ => c2OtherT_eq_phaseCost g)
    rw [hm]
    omega
  | xMeasureReset w a b iha ihb =>
    simp only [gidneyGateCount] at h
    exact ⟨iha (Nat.eq_zero_of_le_zero (h ▸ le_max_left _ _)),
      ihb (Nat.eq_zero_of_le_zero (h ▸ le_max_right _ _))⟩

theorem c2PFree_of_primitive (a : AdaptiveCircuit) (h : (primitiveResources a).phase = 0) : C2PFree a :=
  c2PFree_of_phase a h

theorem c2NoOtherT_of_unitary_primitive (gs : Circuit)
    (h : (primitiveResources (.unitary gs .done)).phase = 0) : C2NoOtherT gs :=
  (c2PFree_of_primitive _ h).1

theorem c2PFree_seq_parts (first second : AdaptiveCircuit) (h : C2PFree (first.seq second)) :
    C2PFree first ∧ C2PFree second := by
  induction first with
  | done => exact ⟨trivial, h⟩
  | unitary gs next ih =>
    have hh := ih h.2
    exact ⟨⟨h.1, hh.1⟩, hh.2⟩
  | xMeasureReset w p q ihp ihq =>
    have hp := ihp h.1
    have hq := ihq h.2
    exact ⟨⟨hp.1, hq.1⟩, hp.2⟩

theorem c2PFree_sequenceCircuit_members (sources : List AdaptiveCircuit)
    (h : C2PFree (sequenceCircuit sources)) : ∀ source ∈ sources, C2PFree source := by
  induction sources with
  | nil => simp
  | cons source rest ih =>
    have hs := c2PFree_seq_parts source (sequenceCircuit rest) h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hs.1
    · exact ih hs.2 c hc

/-! ## Circuits without `P` -/

theorem c2NoOtherT_adjoint (gs : Circuit) : C2NoOtherT (Circuit.adjoint gs) ↔ C2NoOtherT gs := by
  have hg (g : Gate) : c2OtherT g.adjoint = c2OtherT g := by cases g <;> rfl
  simp only [C2NoOtherT, Circuit.adjoint, List.forall_mem_map, List.mem_reverse, hg]

theorem c2NoOtherT_map_CX (q : Wire) (ws : List Wire) : C2NoOtherT (ws.map (Gate.CX q)) := by
  intro g hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  rfl

theorem c2NoOtherT_map_X (ws : List Wire) : C2NoOtherT (ws.map Gate.X) := by
  intro g hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  rfl

theorem c2NoOtherT_controlledConstCarryXor (input dirty : List Wire) (constant : List Bool) (q c : Wire) :
    C2NoOtherT (controlledConstCarryXor input dirty constant q c) :=
  (c2NoOtherT_iff_sum _).2
    (controlledConstCarryXor_cost_zero c2OtherT (fun _ _ => rfl) (fun _ _ _ => rfl) input dirty constant q c)

theorem c2NoOtherT_gidneyAddCarryCell (q current spare ancilla input dirty : Wire) (constant : Bool) :
    C2NoOtherT (gidneyAddCarryCell q current spare ancilla input dirty constant) := by
  unfold gidneyAddCarryCell
  cases constant <;> simp [C2NoOtherT, c2OtherT]

theorem c2NoOtherT_gidneyAddCleanup (input dirty : List Wire) (constant : List Bool) (q carry : Wire) :
    C2NoOtherT (gidneyAddCleanup input dirty constant q carry) := by
  unfold gidneyAddCleanup gidneyFlipWord
  rw [c2NoOtherT_append, c2NoOtherT_append]
  exact ⟨⟨c2NoOtherT_map_X _, c2NoOtherT_controlledConstCarryXor _ _ _ _ _⟩, c2NoOtherT_map_X _⟩

theorem c2NoOtherT_gidneyCompareCarryCell (q current spare ancilla input dirty flag : Wire)
    (constant last : Bool) :
    C2NoOtherT (gidneyCompareCarryCell q current spare ancilla input dirty flag constant last) := by
  unfold gidneyCompareCarryCell
  cases constant <;> cases last <;> simp [C2NoOtherT, c2OtherT]

theorem c2_gidneyCarryCells (q current spare ancilla : Wire) (input dirty : List Wire) (constant : List Bool) :
    ∀ cell ∈ gidneyCarryCells q current spare ancilla input dirty constant, C2NoOtherT cell.1 := by
  induction current, spare, input, dirty, constant using gidneyCarryCells.induct with
  | case1 current spare a k =>
    intro cell hc
    simp only [gidneyCarryCells, List.mem_singleton] at hc
    subst hc
    cases k <;> simp [C2NoOtherT, c2OtherT]
  | case2 current spare a as d ds k ks ih =>
    intro cell hc
    simp only [gidneyCarryCells, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact c2NoOtherT_gidneyAddCarryCell _ _ _ _ _ _ _
    · exact ih cell hc
  | case3 t current spare x x_1 h1 h2 =>
    intro cell hc
    rw [gidneyCarryCells.eq_3 _ _ _ _ _ _ _ h1 h2] at hc
    simp at hc

theorem c2_compareCarryCells (q current spare ancilla flag : Wire) (input dirty : List Wire)
    (constant : List Bool) :
    ∀ cell ∈ compareCarryCells q current spare ancilla flag input dirty constant, C2NoOtherT cell.1 := by
  induction input generalizing current spare dirty constant with
  | nil =>
    intro cell hc
    cases dirty <;> cases constant <;> simp [compareCarryCells] at hc
    subst hc
    exact c2NoOtherT_nil
  | cons a input ih =>
    intro cell hc
    cases dirty with
    | nil => cases constant <;> simp [compareCarryCells] at hc
    | cons d dirty =>
      cases constant with
      | nil => simp [compareCarryCells] at hc
      | cons k constant =>
        simp only [compareCarryCells, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact c2NoOtherT_gidneyCompareCarryCell _ _ _ _ _ _ _ _ _
        · exact ih _ _ _ _ cell hc

/-! ## Straight-line combinators -/

theorem c2_literalProgram {n s : Nat} (gs : Circuit) (h : C2NoOtherT gs) :
    ZeroOtherT (literalProgram (n := n) (s := s) gs) :=
  (zeroOtherT_literalProgram gs).2 h

theorem c2_append {n a b c : Nat} (p : Straight n a b) (q : Straight n b c) (hp : ZeroOtherT p)
    (hq : ZeroOtherT q) : ZeroOtherT (p.append q) :=
  (zeroOtherT_append p q).2 ⟨hp, hq⟩

theorem c2_appendCompiled {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (q : (count : Nat) × Straight n (start+p.1) (start+p.1+count))
    (hp : ZeroOtherT p.2) (hq : ZeroOtherT q.2) : ZeroOtherT (appendCompiled p q).2 :=
  (zeroOtherT_appendCompiled p q).2 ⟨hp, hq⟩

theorem c2_prependCompiled {n start : Nat} (gs : Circuit)
    (p : (count : Nat) × Straight n start (start+count))
    (hg : C2NoOtherT gs) (hp : ZeroOtherT p.2) : ZeroOtherT (prependCompiled gs p).2 :=
  (zeroOtherT_prependCompiled gs p).2 ⟨hg, hp⟩

theorem c2_surroundCompiled {n start : Nat} (before after : Circuit)
    (p : (count : Nat) × Straight n start (start+count))
    (hb : C2NoOtherT before) (ha : C2NoOtherT after) (hp : ZeroOtherT p.2) :
    ZeroOtherT (surroundCompiled before after p).2 :=
  (zeroOtherT_surroundCompiled before after p).2 ⟨hb, hp, ha⟩

theorem c2_sequenceProgram_of_source (n start : Nat) (ps : List (FixedSegment n))
    (sources : List AdaptiveCircuit) (h : C2PFree (sequenceCircuit sources))
    (hp : List.Forall₂ (fun p source => ∀ start, C2PFree source → ZeroOtherT (p start).2) ps sources) :
    ZeroOtherT (sequenceProgram n ps start).2 := by
  induction hp generalizing start with
  | nil => trivial
  | @cons p source ps sources hp hps ih =>
    have hs := c2PFree_seq_parts _ _ h
    exact c2_appendCompiled _ _ (hp _ hs.1) (ih _ hs.2)

theorem c2TFree_pauliZ (w : Wire) : C2TFree (pauliZ w) := by
  intro g hg
  simp only [pauliZ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

theorem c2_registerCorrectionProgram {n s e : Nat} (ws : List Wire) (indices : List (Fin s))
    (next : Straight n s e) (hn : ZeroOtherT next) : ZeroOtherT (registerCorrectionProgram ws indices next) := by
  induction ws generalizing indices with
  | nil => exact hn
  | cons w ws ih =>
    cases indices with
    | nil => exact hn
    | cons i is => exact (zeroOtherT_recordGates i (pauliZ w) _).2 ⟨c2TFree_pauliZ w, ih is⟩

theorem c2_deferredCorrectionProgram (n : Nat) (targets : List Wire) (cleanup : Circuit)
    (cells : List (Circuit × Wire)) (hc : C2NoOtherT cleanup)
    (hcs : ∀ cell ∈ cells, C2NoOtherT cell.1) (start : Nat) (prior : List (Fin start)) :
    ZeroOtherT (deferredCorrectionProgram n targets cleanup cells start prior) := by
  induction cells generalizing start with
  | nil =>
    exact c2_registerCorrectionProgram _ _ _
      (c2_append _ _ (c2_literalProgram cleanup hc) (c2_registerCorrectionProgram _ _ _ trivial))
  | cons cell cells ih =>
    rcases cell with ⟨gs, w⟩
    simp only [deferredCorrectionProgram, zeroOtherT_castFinish]
    exact c2_append _ _ (c2_literalProgram gs (hcs (gs, w) (by simp)))
      (ih (fun c h => hcs c (by simp [h])) _ _)

/-! ## Gidney adders and comparators -/

theorem c2_gidneyNontrivialProgram (n start : Nat) (a d q carry spare ancilla : Wire)
    (as ds : List Wire) (k : Bool) (ks : List Bool) :
    ZeroOtherT (gidneyNontrivialProgram n start a d q carry spare ancilla as ds k ks) := by
  unfold gidneyNontrivialProgram
  exact c2_append _ _ (c2_literalProgram _ (c2NoOtherT_gidneyAddCarryCell _ _ _ _ _ _ _))
    (c2_deferredCorrectionProgram n _ _ _ (c2NoOtherT_gidneyAddCleanup _ _ _ _ _)
      (c2_gidneyCarryCells _ _ _ _ _ _ _) start List.nil)

theorem c2_gidneyProgram (n start : Nat) (input dirty : List Wire) (constant : List Bool)
    (q carry spare ancilla : Wire) :
    ZeroOtherT (gidneyProgram n start input dirty constant q carry spare ancilla).2 := by
  let Z : ((count : Nat) × Straight n start (start+count)) → Prop := fun p => ZeroOtherT p.2
  change Z (gidneyProgram n start input dirty constant q carry spare ancilla)
  unfold gidneyProgram
  split
  · trivial
  · split
    · exact c2_literalProgram _ (by split <;> simp [C2NoOtherT, c2OtherT])
    · exact c2_gidneyNontrivialProgram _ _ _ _ _ _ _ _ _ _ _ _
    · trivial

theorem c2_compareCarryProgram (n start : Nat) (a d q carry spare ancilla flag : Wire)
    (input dirty : List Wire) (k : Bool) (constant : List Bool) :
    ZeroOtherT (compareCarryProgram n start a d q carry spare ancilla flag input dirty k constant) := by
  unfold compareCarryProgram
  exact c2_append _ _ (c2_literalProgram _ (c2NoOtherT_gidneyCompareCarryCell _ _ _ _ _ _ _ _ _))
    (c2_deferredCorrectionProgram n _ _ _ (c2NoOtherT_controlledConstCarryXor _ _ _ _ _)
      (c2_compareCarryCells _ _ _ _ _ _ _ _) start List.nil)

theorem c2_compareCoreProgram (n start : Nat) (input dirty : List Wire) (constant : List Bool)
    (q carry spare ancilla flag : Wire) :
    ZeroOtherT (compareCoreProgram n start input dirty constant q carry spare ancilla flag).2 := by
  let Z : ((count : Nat) × Straight n start (start+count)) → Prop := fun p => ZeroOtherT p.2
  change Z (compareCoreProgram n start input dirty constant q carry spare ancilla flag)
  unfold compareCoreProgram
  split
  · exact c2_compareCarryProgram _ _ _ _ _ _ _ _ _ _ _ _ _
  · trivial

theorem c2_compareGEProgram (n start : Nat) (input dirty : List Wire) (threshold : Nat)
    (q carry spare ancilla flag : Wire) :
    ZeroOtherT (compareGEProgram n start input dirty threshold q carry spare ancilla flag).2 := by
  let Z : ((count : Nat) × Straight n start (start+count)) → Prop := fun p => ZeroOtherT p.2
  change Z (compareGEProgram n start input dirty threshold q carry spare ancilla flag)
  unfold compareGEProgram
  split
  · exact c2_literalProgram _ (by simp [C2NoOtherT, c2OtherT])
  · split
    · trivial
    · exact c2_compareCoreProgram _ _ _ _ _ _ _ _ _ _

theorem c2_uncontrolledCompareProgram (n start : Nat) (input dirty : List Wire) (threshold : Nat)
    (carry spare ancilla flag : Wire) :
    ZeroOtherT (uncontrolledCompareProgram n start input dirty threshold carry spare ancilla flag).2 :=
  (zeroOtherT_constantStraight _ _).2 (c2_compareGEProgram _ _ _ _ _ _ _ _ _ _)

/-! ## Modular arithmetic -/

theorem c2_modularAddProgram (n start : Nat) (input acc : List Wire) (correction : List Bool) (p : Nat)
    (q c r t f : Wire) : ZeroOtherT (modularAddProgram n start input acc correction p q c r t f).2 := by
  unfold modularAddProgram
  apply c2_append
  · exact c2_literalProgram _ (c2NoOtherT_of_HPFree _ (controlledAddCarry_HPFree _ _ _ _ _))
  · apply c2_appendCompiled
    · exact c2_uncontrolledCompareProgram _ _ _ _ _ _ _ _ _
    · apply c2_append
      · exact c2_gidneyProgram _ _ _ _ _ _ _ _ _
      · exact c2_literalProgram _ (c2NoOtherT_of_HPFree _ (controlledCompareLT_HPFree _ _ _ _ _))

theorem c2_modularSubProgram (n start : Nat) (input acc : List Wire) (modulus : List Bool) (p : Nat)
    (q c r t f : Wire) : ZeroOtherT (modularSubProgram n start input acc modulus p q c r t f).2 := by
  unfold modularSubProgram
  apply c2_prependCompiled
  · exact c2NoOtherT_of_HPFree _ (controlledCompareLT_HPFree _ _ _ _ _)
  · apply c2_appendCompiled
    · exact c2_gidneyProgram _ _ _ _ _ _ _ _ _
    · apply c2_appendCompiled
      · exact c2_uncontrolledCompareProgram _ _ _ _ _ _ _ _ _
      · exact c2_literalProgram _ (c2NoOtherT_of_HPFree _ (controlledSubCarry_HPFree _ _ _ _ _))

theorem c2_modularDoubleProgram (n start : Nat) (acc dirty : List Wire) (bits : List Bool)
    (p : Nat) (c r t f : Wire) : ZeroOtherT (modularDoubleProgram n start acc dirty bits p c r t f).2 := by
  cases acc with
  | nil => trivial
  | cons a rest =>
    unfold modularDoubleProgram
    apply c2_prependCompiled
    · exact c2NoOtherT_of_HPFree _ (doublingShift_HPFree _ _)
    · apply c2_appendCompiled
      · exact c2_uncontrolledCompareProgram _ _ _ _ _ _ _ _ _
      · apply c2_appendCompiled
        · exact c2_gidneyProgram _ _ _ _ _ _ _ _ _
        · exact c2_literalProgram _ (by simp [C2NoOtherT, c2OtherT])

theorem c2_modularHalveProgram (n start : Nat) (acc dirty : List Wire) (bits : List Bool)
    (p : Nat) (c r t f : Wire) : ZeroOtherT (modularHalveProgram n start acc dirty bits p c r t f).2 := by
  cases acc with
  | nil => trivial
  | cons a rest =>
    unfold modularHalveProgram
    apply c2_prependCompiled
    · simp [C2NoOtherT, c2OtherT]
    · apply c2_appendCompiled
      · exact c2_gidneyProgram _ _ _ _ _ _ _ _ _
      · apply c2_appendCompiled
        · exact c2_uncontrolledCompareProgram _ _ _ _ _ _ _ _ _
        · exact c2_literalProgram _ ((c2NoOtherT_adjoint _).2
            (c2NoOtherT_of_HPFree _ (doublingShift_HPFree _ _)))

theorem c2_hornerProgram (n start : Nat) (controls input acc : List Wire) (bits : List Bool)
    (p : Nat) (c r t f : Wire) :
    ZeroOtherT (hornerProgram n start controls input acc bits p c r t f).2 := by
  induction controls generalizing start with
  | nil => trivial
  | cons q qs ih =>
    rw [hornerProgram]
    apply c2_appendCompiled
    · exact ih _
    · let Z := fun (cp : (count : Nat) × Straight n
          (start+(hornerProgram n start qs input acc bits p c r t f).1)
          (start+(hornerProgram n start qs input acc bits p c r t f).1+count)) => ZeroOtherT cp.2
      change Z _
      split
      · exact c2_modularAddProgram _ _ _ _ _ _ _ _ _ _ _
      · exact c2_appendCompiled _ _ (c2_modularDoubleProgram _ _ _ _ _ _ _ _ _ _)
          (c2_modularAddProgram _ _ _ _ _ _ _ _ _ _ _)

theorem c2_hornerInverseProgram (n start : Nat) (controls input acc : List Wire) (bits : List Bool)
    (p : Nat) (c r t f : Wire) :
    ZeroOtherT (hornerInverseProgram n start controls input acc bits p c r t f).2 := by
  induction controls generalizing start with
  | nil => trivial
  | cons q qs ih =>
    rw [hornerInverseProgram]
    apply c2_appendCompiled
    · exact c2_modularSubProgram _ _ _ _ _ _ _ _ _ _ _
    · let Z := fun (cp : (count : Nat) × Straight n
          (start+(modularSubProgram n start input acc bits p q c r t f).1)
          (start+(modularSubProgram n start input acc bits p q c r t f).1+count)) => ZeroOtherT cp.2
      change Z _
      split
      · trivial
      · exact c2_appendCompiled _ _ (c2_modularHalveProgram _ _ _ _ _ _ _ _ _ _) (ih _)

theorem c2_squareAddProgram (n start : Nat) (input acc : List Wire) (bits : List Bool) (p : Nat)
    (q copied c r t f : Wire) : ZeroOtherT (squareAddProgram n start input acc bits p q copied c r t f).2 := by
  have hg : C2NoOtherT [.CX q copied] := by simp [C2NoOtherT, c2OtherT]
  exact c2_prependCompiled _ _ hg
    (c2_appendCompiled _ _ (c2_modularAddProgram _ _ _ _ _ _ _ _ _ _ _) (c2_literalProgram _ hg))

theorem c2_squareSubProgram (n start : Nat) (input acc : List Wire) (bits : List Bool) (p : Nat)
    (q copied c r t f : Wire) : ZeroOtherT (squareSubProgram n start input acc bits p q copied c r t f).2 := by
  have hg : C2NoOtherT [.CX q copied] := by simp [C2NoOtherT, c2OtherT]
  exact c2_prependCompiled _ _ hg
    (c2_appendCompiled _ _ (c2_modularSubProgram _ _ _ _ _ _ _ _ _ _ _) (c2_literalProgram _ hg))

theorem c2_squareProgram (n start : Nat) (controls input acc : List Wire) (bits : List Bool)
    (p : Nat) (copied c r t f : Wire) :
    ZeroOtherT (squareProgram n start controls input acc bits p copied c r t f).2 := by
  induction controls generalizing start with
  | nil => trivial
  | cons q qs ih =>
    rw [squareProgram]
    apply c2_appendCompiled
    · exact ih _
    · let Z := fun (cp : (count : Nat) × Straight n
          (start+(squareProgram n start qs input acc bits p copied c r t f).1)
          (start+(squareProgram n start qs input acc bits p copied c r t f).1+count)) => ZeroOtherT cp.2
      change Z _
      split
      · exact c2_squareAddProgram _ _ _ _ _ _ _ _ _ _ _ _
      · exact c2_appendCompiled _ _ (c2_modularDoubleProgram _ _ _ _ _ _ _ _ _ _)
          (c2_squareAddProgram _ _ _ _ _ _ _ _ _ _ _ _)

theorem c2_squareInverseProgram (n start : Nat) (controls input acc : List Wire) (bits : List Bool)
    (p : Nat) (copied c r t f : Wire) :
    ZeroOtherT (squareInverseProgram n start controls input acc bits p copied c r t f).2 := by
  induction controls generalizing start with
  | nil => trivial
  | cons q qs ih =>
    rw [squareInverseProgram]
    apply c2_appendCompiled
    · exact c2_squareSubProgram _ _ _ _ _ _ _ _ _ _ _ _
    · let Z := fun (cp : (count : Nat) × Straight n
          (start+(squareSubProgram n start input acc bits p q copied c r t f).1)
          (start+(squareSubProgram n start input acc bits p q copied c r t f).1+count)) => ZeroOtherT cp.2
      change Z _
      split
      · trivial
      · exact c2_appendCompiled _ _ (c2_modularHalveProgram _ _ _ _ _ _ _ _ _ _) (ih _)

theorem c2_squareSubtractProgram (n start : Nat) (x y acc : List Wire) (correction modulus : List Bool)
    (p : Nat) (q copied c r t f : Wire) :
    ZeroOtherT (squareSubtractProgram n start x y acc correction modulus p q copied c r t f).2 := by
  unfold squareSubtractProgram
  exact c2_appendCompiled _ _ (c2_squareProgram _ _ _ _ _ _ _ _ _ _ _ _)
    (c2_appendCompiled _ _ (c2_modularSubProgram _ _ _ _ _ _ _ _ _ _ _)
      (c2_squareInverseProgram _ _ _ _ _ _ _ _ _ _ _ _))

theorem c2_modularNegateProgram (n start : Nat) (target dirty : List Wire) (modulus : List Bool)
    (q c r t f : Wire) : ZeroOtherT (modularNegateProgram n start target dirty modulus q c r t f).2 := by
  unfold modularNegateProgram
  apply c2_appendCompiled
  · exact c2_compareGEProgram _ _ _ _ _ _ _ _ _ _
  · apply c2_prependCompiled
    · exact c2NoOtherT_map_CX _ _
    · apply c2_appendCompiled
      · exact c2_gidneyProgram _ _ _ _ _ _ _ _ _
      · apply c2_appendCompiled
        · exact c2_gidneyProgram _ _ _ _ _ _ _ _ _
        · exact c2_compareGEProgram _ _ _ _ _ _ _ _ _ _

theorem c2_negativeNegateProgram (n start : Nat) (target dirty : List Wire) (modulus : List Bool)
    (q c r t f : Wire) : ZeroOtherT (negativeNegateProgram n start target dirty modulus q c r t f).2 := by
  have hg : C2NoOtherT [.X q] := by simp [C2NoOtherT, c2OtherT]
  exact c2_prependCompiled _ _ hg
    (c2_appendCompiled _ _ (c2_modularNegateProgram _ _ _ _ _ _ _ _ _ _) (c2_literalProgram _ hg))

theorem c2_constMinusProgram (n start : Nat) (input dirty : List Wire) (bits : List Bool) (q c r t : Wire) :
    ZeroOtherT (constMinusProgram n start input dirty bits q c r t).2 := by
  unfold constMinusProgram
  exact c2_prependCompiled _ _ (c2NoOtherT_map_CX _ _)
    (c2_appendCompiled _ _ (c2_gidneyProgram _ _ _ _ _ _ _ _ _) (c2_gidneyProgram _ _ _ _ _ _ _ _ _))

theorem c2_eeaCenterProgram (n start : Nat) (input dirty : List Wire) (bits : List Bool)
    (p : Nat) (c r t iter : Wire) : ZeroOtherT (eeaCenterProgram n start input dirty bits p c r t iter).2 := by
  unfold eeaCenterProgram
  exact c2_appendCompiled _ _ (c2_uncontrolledCompareProgram _ _ _ _ _ _ _ _ _)
    (c2_constMinusProgram _ _ _ _ _ _ _ _ _)

theorem c2_eeaUncenterProgram (n start : Nat) (input dirty : List Wire) (bits : List Bool)
    (p : Nat) (c r t iter : Wire) : ZeroOtherT (eeaUncenterProgram n start input dirty bits p c r t iter).2 := by
  unfold eeaUncenterProgram
  exact c2_appendCompiled _ _ (c2_constMinusProgram _ _ _ _ _ _ _ _ _)
    (c2_uncontrolledCompareProgram _ _ _ _ _ _ _ _ _)

theorem c2_eeaParityProgram (n start : Nat) (input dirty : List Wire) (bits : List Bool)
    (c r t iter : Wire) : ZeroOtherT (eeaParityProgram n start input dirty bits c r t iter).2 := by
  have hg : C2NoOtherT [.X iter] := by simp [C2NoOtherT, c2OtherT]
  unfold eeaParityProgram
  exact c2_prependCompiled _ _ hg
    (c2_appendCompiled _ _ (c2_constMinusProgram _ _ _ _ _ _ _ _ _) (c2_literalProgram _ hg))

attribute [local irreducible] eeaCenterProgram eeaUncenterProgram eeaParityProgram
  eeaCenter eeaUncenter eeaLengthSetup eeaLengthUndo workRegistersPrepare workRegistersRestore

theorem c2_preprocessProgram (n start : Nat) : ZeroOtherT (preprocessProgram n start).2 := by
  unfold preprocessProgram
  apply c2_surroundCompiled
  · exact c2NoOtherT_of_unitary_primitive _ (by rw [workRegistersPrepare_primitive])
  · exact c2NoOtherT_of_unitary_primitive _ (by rw [eeaLengthSetup_primitive])
  · exact c2_eeaCenterProgram _ _ _ _ _ _ _ _ _ _

theorem c2_unpreprocessProgram (n start : Nat) : ZeroOtherT (unpreprocessProgram n start).2 := by
  unfold unpreprocessProgram
  apply c2_surroundCompiled
  · exact c2NoOtherT_of_unitary_primitive _ (by rw [eeaLengthUndo_primitive])
  · exact c2NoOtherT_of_unitary_primitive _ (by rw [workRegistersRestore_primitive])
  · exact c2_eeaUncenterProgram _ _ _ _ _ _ _ _ _ _

theorem c2_productionParityProgram (n start : Nat) : ZeroOtherT (productionParityProgram n start).2 :=
  c2_eeaParityProgram _ _ _ _ _ _ _ _ _


/-! ## EEA structure (following `EEAStructuralPhysical`) -/


theorem c2_vchainTailProgram (n : Nat) (controls : List Wire) (acc target : Wire)
    (scratch : List Wire) (start : Nat)
    (h : C2PFree (mcxVChainTailAdaptive acc controls target scratch)) :
    ZeroOtherT (vchainTailProgram n controls acc target scratch start).2 := by
  induction controls generalizing acc scratch start with
  | nil => trivial
  | cons control controls ih =>
    cases controls with
    | nil => exact c2_literalProgram _ h.1
    | cons next controls =>
      cases scratch with
      | nil => trivial
      | cons work scratch =>
        have hs := c2PFree_seq_parts _ _ h.2
        apply c2_prependCompiled
        · exact h.1
        · apply c2_appendCompiled
          · exact ih work scratch start hs.1
          · exact zeroOtherT_andEraseProgram _ _ _ _ _

theorem c2_vchainProgram (n start : Nat) (controls : List Wire) (target : Wire)
    (scratch : List Wire) (h : C2PFree (mcxVChainAdaptive controls target scratch)) :
    ZeroOtherT (vchainProgram n start controls target scratch).2 := by
  cases controls with
  | nil => exact c2_literalProgram _ h.1
  | cons first rest =>
    cases rest with
    | nil => exact c2_literalProgram _ h.1
    | cons second rest => exact c2_vchainTailProgram _ _ _ _ _ _ h

attribute [local irreducible] vchainProgram

theorem c2_rippleMajProgram (n start : Nat) (control target addend carry scratch : Wire)
    (h : C2PFree (controlledMajAdaptive control target addend carry scratch)) :
    ZeroOtherT (rippleMajProgram n start control target addend carry scratch).2 := by
  unfold rippleMajProgram
  exact c2_prependCompiled _ _ h.1 (c2_vchainProgram _ _ _ _ _ h.2)

theorem c2_rippleUmaInvProgram (n start : Nat) (control target addend carry scratch : Wire)
    (h : C2PFree (controlledUmaInvAdaptive control target addend carry scratch)) :
    ZeroOtherT (rippleUmaInvProgram n start control target addend carry scratch).2 := by
  unfold rippleUmaInvProgram
  exact c2_prependCompiled _ _ h.1 (c2_vchainProgram _ _ _ _ _ h.2)

theorem c2_rippleUmaProgram (n start : Nat) (control target addend carry scratch : Wire)
    (h : C2PFree (controlledUmaAdaptive control target addend carry scratch)) :
    ZeroOtherT (rippleUmaProgram n start control target addend carry scratch).2 := by
  unfold rippleUmaProgram
  have hs := c2PFree_seq_parts _ _ h
  exact c2_appendCompiled _ _ (c2_vchainProgram _ _ _ _ _ hs.1)
    (c2_literalProgram _ hs.2.1)

theorem c2_rippleMajInvProgram (n start : Nat) (control target addend carry scratch : Wire)
    (h : C2PFree (controlledMajInvAdaptive control target addend carry scratch)) :
    ZeroOtherT (rippleMajInvProgram n start control target addend carry scratch).2 := by
  unfold rippleMajInvProgram
  have hs := c2PFree_seq_parts _ _ h
  exact c2_appendCompiled _ _ (c2_vchainProgram _ _ _ _ _ hs.1)
    (c2_literalProgram _ hs.2.1)

theorem c2_rippleFirstProgram (n start : Nat) (mode : RippleMode) (control target addend carry scratch : Wire)
    (h : C2PFree (rippleFirstCellAdaptive mode control target addend carry scratch)) :
    ZeroOtherT (rippleFirstProgram n start mode control target addend carry scratch).2 := by
  cases mode with
  | add => exact c2_rippleMajProgram _ _ _ _ _ _ _ h
  | sub => exact c2_rippleUmaInvProgram _ _ _ _ _ _ _ h

theorem c2_rippleSecondProgram (n start : Nat) (mode : RippleMode) (control target addend carry scratch : Wire)
    (h : C2PFree (rippleSecondCellAdaptive mode control target addend carry scratch)) :
    ZeroOtherT (rippleSecondProgram n start mode control target addend carry scratch).2 := by
  cases mode with
  | add => exact c2_rippleUmaProgram _ _ _ _ _ _ _ h
  | sub => exact c2_rippleMajInvProgram _ _ _ _ _ _ _ h


theorem c2_phaseSegments (n : Nat) (r : PhaseUpdateRegisters) (shift : Wire) (core : Circuit)
    (h : C2PFree (sequenceCircuit (phaseSources r shift core))) :
    ∀ seg ∈ phaseSegments n r shift core, ∀ start, ZeroOtherT (seg start).2 := by
  have hs := c2PFree_sequenceCircuit_members _ h
  have ha := hs (mcxVChainAdaptive (r.withShiftEpoch shift).lengthQ (r.withShiftEpoch shift).zeroQ (r.withShiftEpoch shift).equalityScratch) (by simp [phaseSources])
  have hb := hs (mcxVChainAdaptive (r.withShiftEpoch shift).lengthRPrime (r.withShiftEpoch shift).zeroRPrime (r.withShiftEpoch shift).equalityScratch) (by simp [phaseSources])
  have hc := hs (mcxVChainAdaptive (r.withShiftEpoch shift).lengthS (r.withShiftEpoch shift).zeroS (r.withShiftEpoch shift).equalityScratch) (by simp [phaseSources])
  have hg := (hs (.unitary core .done) (by simp [phaseSources])).1
  intro seg hm start
  simp only [phaseSegments,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact c2_vchainProgram _ _ _ _ _ ha
    | exact c2_vchainProgram _ _ _ _ _ hb
    | exact c2_vchainProgram _ _ _ _ _ hc
    | exact c2_literalProgram _ hg
    | exact c2_literalProgram _ (by simp [C2NoOtherT,c2OtherT])

theorem c2_phaseProgram (n start : Nat) (r : PhaseUpdateRegisters) (shift : Wire)
    (h : C2PFree (phaseUpdateEpochAdaptive r shift)) : ZeroOtherT (phaseProgram n start r shift).2 := by
  apply zeroOtherT_sequenceProgram
  apply c2_phaseSegments
  rwa [phaseSources_forward]

theorem c2_phaseInverseProgram (n start : Nat) (r : PhaseUpdateRegisters) (shift : Wire)
    (h : C2PFree (phaseUpdateEpochInverseAdaptive r shift)) : ZeroOtherT (phaseInverseProgram n start r shift).2 := by
  apply zeroOtherT_sequenceProgram
  apply c2_phaseSegments
  rwa [phaseSources_inverse]


theorem c2_zeroEraseProgram (n start : Nat) (a b w : Wire) :
    ZeroOtherT (zeroEraseProgram n start a b w).2 := by
  apply c2_prependCompiled
  · simp [C2NoOtherT,c2OtherT]
  · exact c2_appendCompiled _ _ (zeroOtherT_andEraseProgram _ _ _ _ _)
      (c2_literalProgram _ (by simp [C2NoOtherT,c2OtherT]))

theorem c2_unaryProgram (n : Nat) (order : UnaryOrder)
    (leaf : Nat → Wire → (start : Nat) → (count : Nat) × Straight n start (start+count))
    (source : Nat → Wire → AdaptiveCircuit)
    (hleaf : ∀ label control start, C2PFree (source label control) → ZeroOtherT (leaf label control start).2)
    (tree : UnaryActionTree) (control : Wire) (paths : List Wire) (start : Nat)
    (h : C2PFree (unaryAdaptiveAction order source tree control paths)) :
    ZeroOtherT (unaryProgram n order leaf tree control paths start).2 := by
  let WF := fun (start : Nat) (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF start _
  induction tree generalizing control paths start with
  | leaf label =>
    simp only [unaryProgram]
    exact hleaf label control start h
  | node bit zero one ihz iho =>
    cases paths with
    | nil => simp only [unaryProgram]; trivial
    | cons path rest =>
      cases order with
      | inc =>
        have hs := c2PFree_seq_parts _ _ h.2
        have ht := c2PFree_seq_parts _ _ hs.2.2
        simp only [unaryProgram]
        apply c2_prependCompiled _ _ h.1
        apply c2_appendCompiled _ _ (ihz _ _ _ hs.1)
        apply c2_prependCompiled _ _ hs.2.1
        apply c2_appendCompiled _ _ (iho _ _ _ ht.1)
        exact c2_prependCompiled _ _ ht.2.1 (c2_zeroEraseProgram _ _ _ _ _)
      | dec =>
        have hs := c2PFree_seq_parts _ _ h.2.2
        have ht := c2PFree_seq_parts _ _ hs.2.2
        simp only [unaryProgram]
        apply c2_prependCompiled _ _ h.1
        apply c2_prependCompiled _ _ h.2.1
        apply c2_appendCompiled _ _ (iho _ _ _ hs.1)
        apply c2_prependCompiled _ _ hs.2.1
        exact c2_appendCompiled _ _ (ihz _ _ _ ht.1) (c2_zeroEraseProgram _ _ _ _ _)


attribute [local irreducible] rippleFirstProgram rippleSecondProgram

theorem c2_coefficientFirstProgram (n start : Nat) (r : CoefficientPrefixRegisters) (k K : Nat)
    (mode : RippleMode) (target : CoefficientTarget) (label : Nat) (control : Wire)
    (h : C2PFree (coefficientPrefixFirstLeafAdaptive r k K mode target label control)) :
    ZeroOtherT (coefficientFirstProgram n start r k K mode target label control).2 := by
  have hs := c2PFree_seq_parts _ _ h
  exact c2_appendCompiled _ _ (c2_rippleFirstProgram _ _ _ _ _ _ _ _ hs.1)
    (c2_literalProgram _ hs.2.1)

theorem c2_coefficientSecondProgram (n start : Nat) (r : CoefficientPrefixRegisters) (k K : Nat)
    (mode : RippleMode) (target : CoefficientTarget) (label : Nat) (control : Wire)
    (h : C2PFree (coefficientPrefixSecondLeafAdaptive r k K mode target label control)) :
    ZeroOtherT (coefficientSecondProgram n start r k K mode target label control).2 :=
  c2_prependCompiled _ _ h.1 (c2_rippleSecondProgram _ _ _ _ _ _ _ _ h.2)

attribute [local irreducible] coefficientFirstProgram coefficientSecondProgram

theorem c2_coefficientProgram (n start : Nat) (r : CoefficientPrefixRegisters) (k K : Nat)
    (mode : RippleMode) (signUpdate : Bool) (target : CoefficientTarget)
    (h : C2PFree (coefficientPrefixAdaptive r k K mode signUpdate target)) :
    ZeroOtherT (coefficientProgram n start r k K mode signUpdate target).2 := by
  have hs := c2PFree_seq_parts _ _ h.2
  have ht := c2PFree_seq_parts _ _ hs.2.2
  unfold coefficientProgram
  apply c2_prependCompiled _ _ h.1
  apply c2_appendCompiled
  · exact c2_unaryProgram _ _ _ _
      (fun label control cursor h => c2_coefficientFirstProgram n cursor r k K mode target label control h) _ _ _ _ hs.1
  · apply c2_prependCompiled _ _ hs.2.1
    apply c2_appendCompiled
    · exact c2_unaryProgram _ _ _ _
        (fun label control cursor h => c2_coefficientSecondProgram n cursor r k K mode target label control h) _ _ _ _ ht.1
    · exact c2_literalProgram _ ht.2.1

theorem c2_coefficientInverseProgram (n start : Nat) (r : CoefficientPrefixRegisters) (k K : Nat)
    (mode : RippleMode) (signUpdate : Bool) (target : CoefficientTarget)
    (h : C2PFree (coefficientPrefixInverseAdaptive r k K mode signUpdate target)) :
    ZeroOtherT (coefficientInverseProgram n start r k K mode signUpdate target).2 :=
  c2_coefficientProgram _ _ _ _ _ _ _ _ h

/-! ## EEA intervals (following `EEAIntervalPhysical`) -/

attribute [local irreducible] terminalWork1Clear

theorem c2_dualEraseProgram (n start : Nat) (a i x b j y : Wire) :
    ZeroOtherT (dualEraseProgram n start a i x b j y).2 :=
  c2_appendCompiled _ _ (c2_zeroEraseProgram _ _ _ _ _)
    (c2_zeroEraseProgram _ _ _ _ _)

theorem c2_dualProgram (n : Nat) (order : UnaryOrder)
    (leaf : Nat → Wire → Wire → (start : Nat) → (count : Nat) × Straight n start (start+count))
    (source : Nat → Wire → Wire → AdaptiveCircuit)
    (hleaf : ∀ label a b start, C2PFree (source label a b) → ZeroOtherT (leaf label a b start).2)
    (tree : DualUnaryActionTree) (a b : Wire) (xs ys : List Wire) (start : Nat)
    (h : C2PFree (dualUnaryAdaptiveAction order source tree a b xs ys)) :
    ZeroOtherT (dualProgram n order leaf tree a b xs ys start).2 := by
  let WF := fun (start : Nat) (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF start _
  induction tree generalizing a b xs ys start with
  | leaf label => simp only [dualProgram]; exact hleaf label a b start h
  | node i j zero one ihz iho =>
    cases xs with
    | nil => simp only [dualProgram]; trivial
    | cons x xs =>
      cases ys with
      | nil => simp only [dualProgram]; trivial
      | cons y ys =>
        cases order with
        | inc =>
          have hs := c2PFree_seq_parts _ _ h.2.2
          have ht := c2PFree_seq_parts _ _ hs.2.2
          simp only [dualProgram]
          apply c2_prependCompiled _ _ h.1
          apply c2_prependCompiled _ _ h.2.1
          apply c2_appendCompiled _ _ (ihz _ _ _ _ _ hs.1)
          apply c2_prependCompiled _ _ hs.2.1
          apply c2_appendCompiled _ _ (iho _ _ _ _ _ ht.1)
          exact c2_prependCompiled _ _ ht.2.1 (c2_dualEraseProgram _ _ _ _ _ _ _ _)
        | dec =>
          have hs := c2PFree_seq_parts _ _ h.2.2.2
          have ht := c2PFree_seq_parts _ _ hs.2.2
          simp only [dualProgram]
          apply c2_prependCompiled _ _ h.1
          apply c2_prependCompiled _ _ h.2.1
          apply c2_prependCompiled _ _ h.2.2.1
          apply c2_appendCompiled _ _ (iho _ _ _ _ _ hs.1)
          apply c2_prependCompiled _ _ hs.2.1
          exact c2_appendCompiled _ _ (ihz _ _ _ _ _ ht.1) (c2_dualEraseProgram _ _ _ _ _ _ _ _)


theorem c2_equalityProgram (n start : Nat) (register : List Wire) (value : Nat) (flag : Wire)
    (scratch : List Wire)
    (h : C2PFree (computeEqConstAdaptive register value flag scratch)) :
    ZeroOtherT (equalityProgram n start register value flag scratch).2 := by
  have hs := c2PFree_seq_parts _ _ h.2
  exact c2_prependCompiled _ _ h.1
    (c2_appendCompiled _ _ (c2_vchainProgram _ _ _ _ _ hs.1)
      (c2_literalProgram _ hs.2.1))

theorem c2_toggleEqualityProgram (n start : Nat) (root : Wire) (register : List Wire) (value : Nat)
    (acc flag : Wire) (scratch : List Wire)
    (h : C2PFree (toggleEqConstUnderControlAdaptive root register value acc flag scratch)) :
    ZeroOtherT (toggleEqualityProgram n start root register value acc flag scratch).2 := by
  have hs := c2PFree_seq_parts _ _ h
  exact c2_appendCompiled _ _ (c2_equalityProgram _ _ _ _ _ _ hs.1)
    (c2_prependCompiled _ _ hs.2.1 (c2_equalityProgram _ _ _ _ _ _ hs.2.2))

theorem c2_intervalFirstProgram (n start : Nat) (mode : RippleMode) (topSpecial : Bool)
    (rightTop leftTop acc target addend carry scratch : Wire) (label : Nat)
    (rightControl leftControl : Wire)
    (h : C2PFree (intervalFirstLeafAdaptive mode topSpecial rightTop leftTop acc target addend carry scratch label rightControl leftControl)) :
    ZeroOtherT (intervalFirstProgram n start mode topSpecial rightTop leftTop acc target addend carry scratch label rightControl leftControl).2 := by
  have hs := c2PFree_seq_parts _ _ h.2
  exact c2_prependCompiled _ _ h.1
    (c2_appendCompiled _ _ (c2_rippleFirstProgram _ _ _ _ _ _ _ _ hs.1)
      (c2_literalProgram _ hs.2.1))

theorem c2_intervalSecondProgram (n start : Nat) (mode : RippleMode) (topSpecial : Bool)
    (rightTop leftTop acc target addend carry scratch : Wire) (label : Nat)
    (rightControl leftControl : Wire)
    (h : C2PFree (intervalSecondLeafAdaptive mode topSpecial rightTop leftTop acc target addend carry scratch label rightControl leftControl)) :
    ZeroOtherT (intervalSecondProgram n start mode topSpecial rightTop leftTop acc target addend carry scratch label rightControl leftControl).2 := by
  have hs := c2PFree_seq_parts _ _ h.2
  exact c2_prependCompiled _ _ h.1
    (c2_appendCompiled _ _ (c2_rippleSecondProgram _ _ _ _ _ _ _ _ hs.1)
      (c2_literalProgram _ hs.2.1))

theorem c2_topFirstProgram (n start : Nat) (mode : RippleMode) (value : Nat)
    (rightRegister leftRegister : List Wire) (acc target addend carry work flag : Wire)
    (scratch : List Wire) (rightRoot leftRoot : Wire)
    (h : C2PFree (topSpecialFirstLeafAdaptive mode value rightRegister leftRegister acc target addend carry work flag scratch rightRoot leftRoot)) :
    ZeroOtherT (topFirstProgram n start mode value rightRegister leftRegister acc target addend carry work flag scratch rightRoot leftRoot).2 := by
  have hs := c2PFree_seq_parts _ _ h
  have ht := c2PFree_seq_parts _ _ hs.2
  exact c2_appendCompiled _ _ (c2_toggleEqualityProgram _ _ _ _ _ _ _ _ hs.1)
    (c2_appendCompiled _ _ (c2_rippleFirstProgram _ _ _ _ _ _ _ _ ht.1)
      (c2_toggleEqualityProgram _ _ _ _ _ _ _ _ ht.2))

theorem c2_topSecondProgram (n start : Nat) (mode : RippleMode) (value : Nat)
    (rightRegister leftRegister : List Wire) (acc target addend carry work flag : Wire)
    (scratch : List Wire) (rightRoot leftRoot : Wire)
    (h : C2PFree (topSpecialSecondLeafAdaptive mode value rightRegister leftRegister acc target addend carry work flag scratch rightRoot leftRoot)) :
    ZeroOtherT (topSecondProgram n start mode value rightRegister leftRegister acc target addend carry work flag scratch rightRoot leftRoot).2 := by
  have hs := c2PFree_seq_parts _ _ h
  have ht := c2PFree_seq_parts _ _ hs.2
  exact c2_appendCompiled _ _ (c2_toggleEqualityProgram _ _ _ _ _ _ _ _ hs.1)
    (c2_appendCompiled _ _ (c2_rippleSecondProgram _ _ _ _ _ _ _ _ ht.1)
      (c2_toggleEqualityProgram _ _ _ _ _ _ _ _ ht.2))


theorem c2_traversalFirstProgram (n start : Nat) (mode : RippleMode) (topSpecial : Bool)
    (rightTop leftTop acc carry scratch : Wire) (targetAt addendAt : Nat → Wire)
    (tree : DualUnaryActionTree) (rightRoot leftRoot : Wire) (rightPaths leftPaths : List Wire)
    (h : C2PFree (intervalFirstTraversalAdaptive mode topSpecial rightTop leftTop acc carry scratch targetAt addendAt tree rightRoot leftRoot rightPaths leftPaths)) :
    ZeroOtherT (traversalFirstProgram n start mode topSpecial rightTop leftTop acc carry scratch targetAt addendAt tree rightRoot leftRoot rightPaths leftPaths).2 := by
  unfold traversalFirstProgram
  apply c2_dualProgram _ _ _ _ ?_ _ _ _ _ _ _ h
  intro label right left cursor hh
  exact c2_intervalFirstProgram n cursor mode topSpecial rightTop leftTop acc (targetAt label) (addendAt label) carry scratch label right left hh

theorem c2_traversalSecondProgram (n start : Nat) (mode : RippleMode) (topSpecial : Bool)
    (rightTop leftTop acc carry scratch : Wire) (targetAt addendAt : Nat → Wire)
    (tree : DualUnaryActionTree) (rightRoot leftRoot : Wire) (rightPaths leftPaths : List Wire)
    (h : C2PFree (intervalSecondTraversalAdaptive mode topSpecial rightTop leftTop acc carry scratch targetAt addendAt tree rightRoot leftRoot rightPaths leftPaths)) :
    ZeroOtherT (traversalSecondProgram n start mode topSpecial rightTop leftTop acc carry scratch targetAt addendAt tree rightRoot leftRoot rightPaths leftPaths).2 := by
  unfold traversalSecondProgram
  apply c2_dualProgram _ _ _ _ ?_ _ _ _ _ _ _ h
  intro label right left cursor hh
  exact c2_intervalSecondProgram n cursor mode topSpecial rightTop leftTop acc (targetAt label) (addendAt label) carry scratch label right left hh


theorem c2_intervalTopFirstProgram (n start : Nat) (r : IntervalRegisters) (k K : Nat)
    (mode : RippleMode) (target : IntervalTarget)
    (h : C2PFree (if intervalHasTopSpecial k K then topSpecialFirstLeafAdaptive mode (intervalTopRelative k K) r.lengthS r.lengthQ (r.accumulator k K) (r.targetAt target (intervalTopRelative k K)) (r.addendAt target (intervalTopRelative k K)) (r.carry k K) (r.cellScratch k K) (r.cellScratch k K) (r.equalityScratch k K) r.control r.control else .unitary [] .done)) :
    ZeroOtherT (intervalTopFirstProgram n start r k K mode target).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold intervalTopFirstProgram
  split
  · rename_i he
    simp only [he,ite_true] at h
    exact c2_topFirstProgram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · trivial

theorem c2_intervalTopSecondProgram (n start : Nat) (r : IntervalRegisters) (k K : Nat)
    (mode : RippleMode) (target : IntervalTarget)
    (h : C2PFree (if intervalHasTopSpecial k K then topSpecialSecondLeafAdaptive mode (intervalTopRelative k K) r.lengthS r.lengthQ (r.accumulator k K) (r.targetAt target (intervalTopRelative k K)) (r.addendAt target (intervalTopRelative k K)) (r.carry k K) (r.cellScratch k K) (r.cellScratch k K) (r.equalityScratch k K) r.control r.control else .unitary [] .done)) :
    ZeroOtherT (intervalTopSecondProgram n start r k K mode target).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold intervalTopSecondProgram
  split
  · rename_i he
    simp only [he,ite_true] at h
    exact c2_topSecondProgram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  · trivial

attribute [local irreducible] intervalTopFirstProgram intervalTopSecondProgram traversalFirstProgram traversalSecondProgram

theorem c2_intervalProgram (n start : Nat) (r : IntervalRegisters) (width k K : Nat)
    (mode : RippleMode) (signUpdate : Bool) (target : IntervalTarget)
    (h : C2PFree (intervalAddSub r width k K mode signUpdate target)) :
    ZeroOtherT (intervalProgram n start r width k K mode signUpdate target).2 := by
  have h0 := c2PFree_seq_parts _ _ h
  have h1 := c2PFree_seq_parts _ _ h0.2
  have h2 := c2PFree_seq_parts _ _ h1.2
  have h3 := c2PFree_seq_parts _ _ h2.2
  have h4 := c2PFree_seq_parts _ _ h3.2
  have h5 := c2PFree_seq_parts _ _ h4.2
  unfold intervalProgram
  apply c2_prependCompiled _ _ h0.1.1
  apply c2_appendCompiled _ _ (c2_intervalTopFirstProgram _ _ _ _ _ _ _ h1.1)
  apply c2_appendCompiled
  · exact c2_traversalFirstProgram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2.1
  · apply c2_prependCompiled _ _ h3.1.1
    apply c2_appendCompiled
    · exact c2_traversalSecondProgram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4.1
    · exact c2_appendCompiled _ _ (c2_intervalTopSecondProgram _ _ _ _ _ _ _ h5.1)
        (c2_literalProgram _ h5.2.1)


theorem c2_intervalInverseProgram (n start : Nat) (r : IntervalRegisters) (width k K : Nat)
    (mode : RippleMode) (signUpdate : Bool) (target : IntervalTarget)
    (h : C2PFree (intervalAddSubInverse r width k K mode signUpdate target)) :
    ZeroOtherT (intervalInverseProgram n start r width k K mode signUpdate target).2 :=
  c2_intervalProgram _ _ _ _ _ _ _ _ _ h

attribute [local irreducible] intervalProgram intervalInverseProgram coefficientProgram coefficientInverseProgram
  phaseProgram phaseInverseProgram intervalAddSub intervalAddSubInverse coefficientPrefixAdaptive coefficientPrefixInverseAdaptive
  phaseUpdateEpochAdaptive phaseUpdateEpochInverseAdaptive

theorem c2_remainderBlockProgram (n start : Nat) (r : IndexedStepRegisters) (width : Nat) (w : ActiveWindow)
    (h : C2PFree (blockBAdaptive r width w)) :
    ZeroOtherT (remainderBlockProgram n start r width w).2 := by
  unfold remainderBlockProgram
  rw [← remainderBlockSources_eq r width w] at h
  apply c2_sequenceProgram_of_source _ _ _ _ h
  unfold remainderBlockSegments remainderBlockSources
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.nil)))))))
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_intervalProgram n cursor (r.remainder w) width w.start w.stop .sub true .work1 hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_intervalProgram n cursor (r.remainder w) width w.start w.stop .add false .work1 hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1

theorem c2_coefficientBlockProgram (n start : Nat) (r : IndexedStepRegisters) (width : Nat) (w : ActiveWindow)
    (h : C2PFree (blockEAdaptive r width w)) :
    ZeroOtherT (coefficientBlockProgram n start r width w).2 := by
  unfold coefficientBlockProgram
  rw [← coefficientBlockSources_eq r width w] at h
  apply c2_sequenceProgram_of_source _ _ _ _ h
  unfold coefficientBlockSegments coefficientBlockSources
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.nil)))))
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_coefficientProgram n cursor (r.coefficient w) w.start w.stop .sub false .work2 hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_coefficientProgram n cursor (r.coefficient w) w.start w.stop .add true .work2 hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1

attribute [local irreducible] remainderBlockProgram coefficientBlockProgram blockBAdaptive blockEAdaptive


/-! ## Measured EEA (following `MeasuredEEAPhysical`) -/


theorem c2_zeroCellProgram (n start : Nat) (base : Bool) (r bit guard target temporary : Wire)
    (h : C2PFree (measuredZeroCell base r bit guard target temporary)) :
    ZeroOtherT (zeroCellProgram n start base r bit guard target temporary).2 := by
  apply c2_prependCompiled _ _ h.1
  exact zeroOtherT_andEraseProgram _ _ _ _ _

theorem c2_upperForwardLeafProgram (n start : Nat) (k K : Nat) (control temporary : Wire) (bitAt dirtyAt : Nat → Wire) (label : Nat) (r : Wire)
    (h : C2PFree (measuredUpperForwardLeaf k K control temporary bitAt dirtyAt label r)) :
    ZeroOtherT (upperForwardLeafProgram n start k K control temporary bitAt dirtyAt label r).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold upperForwardLeafProgram
  unfold measuredUpperForwardLeaf at h
  split <;> rename_i hc <;> (first | rw [if_pos hc] at h | rw [if_neg hc] at h)
  · split <;> rename_i hd <;> (first | rw [if_pos hd] at h | rw [if_neg hd] at h)
    all_goals exact c2_zeroCellProgram _ _ _ _ _ _ _ _ h
  · trivial

theorem c2_upperReverseLeafProgram (n start : Nat) (k K : Nat) (temporary : Wire) (bitAt dirtyAt : Nat → Wire) (label : Nat) (r : Wire)
    (h : C2PFree (measuredUpperReverseLeaf k K temporary bitAt dirtyAt label r)) :
    ZeroOtherT (upperReverseLeafProgram n start k K temporary bitAt dirtyAt label r).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold upperReverseLeafProgram
  unfold measuredUpperReverseLeaf at h
  split <;> rename_i hc <;> (first | rw [if_pos hc] at h | rw [if_neg hc] at h)
  · exact c2_zeroCellProgram _ _ _ _ _ _ _ _ h
  · trivial

theorem c2_lowerForwardLeafProgram (n start : Nat) (k K : Nat) (control temporary : Wire) (bitAt dirtyAt : Nat → Wire) (label : Nat) (r : Wire)
    (h : C2PFree (measuredLowerForwardLeaf k K control temporary bitAt dirtyAt label r)) :
    ZeroOtherT (lowerForwardLeafProgram n start k K control temporary bitAt dirtyAt label r).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold lowerForwardLeafProgram
  unfold measuredLowerForwardLeaf at h
  split <;> rename_i hc <;> (first | rw [if_pos hc] at h | rw [if_neg hc] at h)
  · split <;> rename_i hd <;> (first | rw [if_pos hd] at h | rw [if_neg hd] at h)
    all_goals exact c2_zeroCellProgram _ _ _ _ _ _ _ _ h
  · trivial

theorem c2_lowerReverseLeafProgram (n start : Nat) (k K : Nat) (temporary : Wire) (bitAt dirtyAt : Nat → Wire) (label : Nat) (r : Wire)
    (h : C2PFree (measuredLowerReverseLeaf k K temporary bitAt dirtyAt label r)) :
    ZeroOtherT (lowerReverseLeafProgram n start k K temporary bitAt dirtyAt label r).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold lowerReverseLeafProgram
  unfold measuredLowerReverseLeaf at h
  split <;> rename_i hc <;> (first | rw [if_pos hc] at h | rw [if_neg hc] at h)
  · exact c2_zeroCellProgram _ _ _ _ _ _ _ _ h
  · trivial

theorem c2_rangeLeafProgram (n : Nat) (after : Bool) (r : Wire)
    (leaf : Nat → Wire → FixedSegment n) (source : Nat → Wire → AdaptiveCircuit)
    (hl : ∀ label control start, C2PFree (source label control) → ZeroOtherT (leaf label control start).2)
    (label : Nat) (dynamic : Wire) (start : Nat)
    (h : C2PFree (measuredRangeLeaf after r source label dynamic)) :
    ZeroOtherT (rangeLeafProgram n after r leaf label dynamic start).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold rangeLeafProgram
  unfold measuredRangeLeaf at h
  split <;> rename_i hc <;> (first | rw [if_pos hc] at h | rw [if_neg hc] at h)
  · have hs := c2PFree_seq_parts _ _ h
    exact c2_appendCompiled _ _ (hl _ _ _ hs.1) (c2_literalProgram _ hs.2.1)
  · exact c2_prependCompiled _ _ h.1 (hl _ _ _ h.2)

theorem c2_rangeScanProgram (n : Nat) (after : Bool) (order : UnaryOrder)
    (tree : UnaryActionTree) (control r : Wire) (path : List Wire)
    (leaf : Nat → Wire → FixedSegment n) (source : Nat → Wire → AdaptiveCircuit)
    (hl : ∀ label control start, C2PFree (source label control) → ZeroOtherT (leaf label control start).2)
    (start : Nat) (h : C2PFree (measuredRangeScan after order tree control r path source)) :
    ZeroOtherT (rangeScanProgram n after order tree control r path leaf start).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold rangeScanProgram
  unfold measuredRangeScan at h
  split <;> rename_i hc <;> (first | rw [if_pos hc] at h | rw [if_neg hc] at h)
  · apply c2_prependCompiled _ _ h.1
    exact c2_unaryProgram n order _ _ (c2_rangeLeafProgram n true r leaf source hl) tree control path start h.2
  · have hs := c2PFree_seq_parts _ _ h
    exact c2_appendCompiled _ _
      (c2_unaryProgram n order _ _ (c2_rangeLeafProgram n false r leaf source hl) tree control path start hs.1)
      (c2_literalProgram _ hs.2.1)

theorem c2_upperMapProgram (n : Nat) (k K : Nat) (tree : UnaryActionTree) (control r t : Wire) (path : List Wire) (bitAt dirtyAt : Nat → Wire) (start : Nat)
    (h : C2PFree (measuredUpperZeroMap k K tree control r t path bitAt dirtyAt)) :
    ZeroOtherT (upperMapProgram n k K tree control r t path bitAt dirtyAt start).2 := by
  have hs := c2PFree_seq_parts _ _ h
  unfold upperMapProgram
  apply c2_appendCompiled
  · exact c2_rangeScanProgram _ _ _ _ _ _ _ _ _
      (fun label dynamic cursor hh => c2_upperForwardLeafProgram n cursor k K control t bitAt dirtyAt label dynamic hh) _ hs.1
  · exact c2_rangeScanProgram _ _ _ _ _ _ _ _ _
      (fun label dynamic cursor hh => c2_upperReverseLeafProgram n cursor k K t bitAt dirtyAt label dynamic hh) _ hs.2

theorem c2_lowerMapProgram (n : Nat) (k K : Nat) (tree : UnaryActionTree) (control r t : Wire) (path : List Wire) (bitAt dirtyAt : Nat → Wire) (start : Nat)
    (h : C2PFree (measuredLowerZeroMap k K tree control r t path bitAt dirtyAt)) :
    ZeroOtherT (lowerMapProgram n k K tree control r t path bitAt dirtyAt start).2 := by
  have hs := c2PFree_seq_parts _ _ h
  unfold lowerMapProgram
  apply c2_appendCompiled
  · exact c2_rangeScanProgram _ _ _ _ _ _ _ _ _
      (fun label dynamic cursor hh => c2_lowerForwardLeafProgram n cursor k K control t bitAt dirtyAt label dynamic hh) _ hs.1
  · exact c2_rangeScanProgram _ _ _ _ _ _ _ _ _
      (fun label dynamic cursor hh => c2_lowerReverseLeafProgram n cursor k K t bitAt dirtyAt label dynamic hh) _ hs.2

theorem c2_upperWriterProgram (n : Nat) (k K : Nat) (tree : UnaryActionTree) (control r t : Wire) (path : List Wire) (bitAt dirtyAt : Nat → Wire) (targets : List Wire) (start : Nat)
    (h : C2PFree (measuredHighestPositionWrite k K tree control r t path bitAt dirtyAt targets)) :
    ZeroOtherT (upperWriterProgram n k K tree control r t path bitAt dirtyAt targets start).2 := by
  unfold measuredHighestPositionWrite at h
  have hs := c2PFree_seq_parts _ _ h.2
  unfold upperWriterProgram
  apply c2_prependCompiled _ _ h.1
  apply c2_appendCompiled
  · exact c2_upperMapProgram _ _ _ _ _ _ _ _ _ _ _ hs.1
  · exact c2_prependCompiled _ _ hs.2.1 (c2_upperMapProgram _ _ _ _ _ _ _ _ _ _ _ hs.2.2)

theorem c2_lowerWriterProgram (n : Nat) (width : Nat) (k K : Nat) (tree : UnaryActionTree) (control r t : Wire) (path : List Wire) (bitAt dirtyAt : Nat → Wire) (targets : List Wire) (start : Nat)
    (h : C2PFree (measuredRightLengthWrite width k K tree control r t path bitAt dirtyAt targets)) :
    ZeroOtherT (lowerWriterProgram n width k K tree control r t path bitAt dirtyAt targets start).2 := by
  unfold measuredRightLengthWrite at h
  have hs := c2PFree_seq_parts _ _ h.2
  unfold lowerWriterProgram
  apply c2_prependCompiled _ _ h.1
  apply c2_appendCompiled
  · exact c2_lowerMapProgram _ _ _ _ _ _ _ _ _ _ _ hs.1
  · exact c2_prependCompiled _ _ hs.2.1 (c2_lowerMapProgram _ _ _ _ _ _ _ _ _ _ _ hs.2.2)

theorem c2_ltUpdateProgram (n : Nat) (width k K : Nat) (tree : UnaryActionTree) (control r t carry : Wire) (path : List Wire) (work1At work2At : Nat → Wire) (lengthT lengthRP constants : List Wire) (start : Nat)
    (h : C2PFree (measuredLenUpdateLtUnary width k K tree control r t carry path work1At work2At lengthT lengthRP constants)) :
    ZeroOtherT (ltUpdateProgram n width k K tree control r t carry path work1At work2At lengthT lengthRP constants start).2 := by
  unfold measuredLenUpdateLtUnary at h
  have hs := c2PFree_seq_parts _ _ h.2
  unfold ltUpdateProgram
  have ht := c2PFree_seq_parts _ _ hs.2
  apply c2_surroundCompiled _ _ _ h.1 ht.2.1
  exact c2_appendCompiled _ _ (c2_upperWriterProgram _ _ _ _ _ _ _ _ _ _ _ _ hs.1)
    (c2_upperWriterProgram _ _ _ _ _ _ _ _ _ _ _ _ ht.1)

theorem c2_lrpUpdateProgram (n : Nat) (width k K : Nat) (tree : UnaryActionTree) (control r t carry : Wire) (path : List Wire) (work1At work2At : Nat → Wire) (lengthT lengthRP constants : List Wire) (start : Nat)
    (h : C2PFree (measuredLenUpdateLrpUnary width k K tree control r t carry path work1At work2At lengthT lengthRP constants)) :
    ZeroOtherT (lrpUpdateProgram n width k K tree control r t carry path work1At work2At lengthT lengthRP constants start).2 := by
  unfold measuredLenUpdateLrpUnary at h
  have hs := c2PFree_seq_parts _ _ h.2
  unfold lrpUpdateProgram
  have ht := c2PFree_seq_parts _ _ hs.2
  apply c2_surroundCompiled _ _ _ h.1 ht.2.1
  exact c2_appendCompiled _ _ (c2_lowerWriterProgram _ _ _ _ _ _ _ _ _ _ _ _ _ hs.1)
    (c2_lowerWriterProgram _ _ _ _ _ _ _ _ _ _ _ _ _ ht.1)

theorem c2_upperEndProgram (n start : Nat) (r : EndIterationRegisters) (width : Nat) (w : EndIterationWindows)
    (h : C2PFree (measuredEndUpper r width w)) :
    ZeroOtherT (upperEndProgram n start r width w).2 := by
  exact c2_ltUpdateProgram n width w.k4 w.K4 (r.upperTree w) r.control (r.rangeAccumulator w.k4 w.K4) (r.temporary w.k4 w.K4) r.carry (r.path w.k4 w.K4) r.work1At r.work2At r.lengthT r.lengthRP r.constants start h

theorem c2_lowerEndProgram (n start : Nat) (r : EndIterationRegisters) (width : Nat) (w : EndIterationWindows)
    (h : C2PFree (measuredEndLower r width w)) :
    ZeroOtherT (lowerEndProgram n start r width w).2 := by
  exact c2_lrpUpdateProgram n width w.k5 (w.K5Decode width) (r.lowerTree width w) r.control (r.rangeAccumulator w.k5 (w.K5Decode width)) (r.temporary w.k5 (w.K5Decode width)) r.carry (r.path w.k5 (w.K5Decode width)) r.work1At r.work2At r.lengthT r.lengthRP r.constants start h

theorem c2_endProgram (n start : Nat) (r : EndIterationRegisters) (width : Nat) (w : EndIterationWindows)
    (h : C2PFree (measuredEndIteration r width w)) :
    ZeroOtherT (endProgram n start r width w).2 := by
  have hs := c2PFree_seq_parts _ _ h.2
  unfold endProgram
  exact c2_prependCompiled _ _ h.1
    (c2_appendCompiled _ _ (c2_upperEndProgram _ _ _ _ _ hs.1)
      (c2_lowerEndProgram _ _ _ _ _ hs.2))

theorem c2_endInverseProgram (n start : Nat) (r : EndIterationRegisters) (width : Nat) (w : EndIterationWindows)
    (h : C2PFree (measuredEndIterationInverse r width w)) :
    ZeroOtherT (endInverseProgram n start r width w).2 := by
  have hs := c2PFree_seq_parts _ _ h
  have ht := c2PFree_seq_parts _ _ hs.2
  unfold endInverseProgram
  exact c2_appendCompiled _ _ (c2_lowerEndProgram _ _ _ _ _ hs.1)
    (c2_appendCompiled _ _ (c2_upperEndProgram _ _ _ _ _ ht.1)
      (c2_literalProgram _ ht.2.1))

theorem c2_hProgram (n start : Nat) (r : IndexedStepRegisters) (width T : Nat)
    (h : C2PFree (measuredBlockHForward r width T)) :
    ZeroOtherT (hProgram n start r width T).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold hProgram
  unfold measuredBlockHForward at h
  split <;> rename_i hc <;> (first | rw [if_pos hc] at h | rw [if_neg hc] at h)
  · have hs := c2PFree_seq_parts _ _ h.2
    exact c2_surroundCompiled _ _ _ h.1 hs.2.1 (c2_endProgram _ _ _ _ _ hs.1)
  · trivial

theorem c2_hInverseProgram (n start : Nat) (r : IndexedStepRegisters) (width T : Nat)
    (h : C2PFree (measuredBlockHInverse r width T)) :
    ZeroOtherT (hInverseProgram n start r width T).2 := by
  let WF := fun (cp : (count : Nat) × Straight n start (start+count)) => ZeroOtherT cp.2
  change WF _
  unfold hInverseProgram
  unfold measuredBlockHInverse at h
  split <;> rename_i hc <;> (first | rw [if_pos hc] at h | rw [if_neg hc] at h)
  · have hs := c2PFree_seq_parts _ _ h.2
    exact c2_surroundCompiled _ _ _ h.1 hs.2.1 (c2_endInverseProgram _ _ _ _ _ hs.1)
  · trivial

theorem c2_measuredStepProgram (n start : Nat) (r : IndexedStepRegisters) (width T : Nat)
    (h : C2PFree (measuredIndexedStep r width T)) :
    ZeroOtherT (measuredStepProgram n start r width T).2 := by
  unfold measuredStepProgram
  rw [← measuredStepSources_eq r width T] at h
  apply c2_sequenceProgram_of_source _ _ _ _ h
  unfold measuredStepSegments measuredStepSources
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.nil)))))))
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_remainderBlockProgram n cursor r width (certifiedActiveWindows width T).remainder hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_coefficientBlockProgram n cursor r width (certifiedActiveWindows width T).coefficient hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_phaseProgram n cursor r.phaseUpdate r.shiftEpoch hh
  · intro cursor hh
    exact c2_hProgram n cursor r width T hh

theorem c2_measuredInverseStepProgram (n start : Nat) (r : IndexedStepRegisters) (T : Nat)
    (h : C2PFree (measuredIndexedStepInverse r 256 T)) :
    ZeroOtherT (measuredInverseStepProgram n start r T).2 := by
  unfold measuredInverseStepProgram
  rw [← measuredInverseStepSources_eq r T] at h
  apply c2_sequenceProgram_of_source _ _ _ _ h
  unfold measuredInverseStepSegments measuredInverseStepSources
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.nil)))))))))))
  · intro cursor hh
    exact c2_hInverseProgram n cursor r 256 T hh
  · intro cursor hh
    exact c2_phaseInverseProgram n cursor r.phaseUpdate r.shiftEpoch hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_coefficientInverseProgram n cursor (r.coefficient (certifiedActiveWindows 256 T).coefficient) (certifiedActiveWindows 256 T).coefficient.start (certifiedActiveWindows 256 T).coefficient.stop .add true .work2 hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_coefficientInverseProgram n cursor (r.coefficient (certifiedActiveWindows 256 T).coefficient) (certifiedActiveWindows 256 T).coefficient.start (certifiedActiveWindows 256 T).coefficient.stop .sub false .work2 hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_intervalInverseProgram n cursor (r.remainder (certifiedActiveWindows 256 T).remainder) 256 (certifiedActiveWindows 256 T).remainder.start (certifiedActiveWindows 256 T).remainder.stop .add false .work1 hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_intervalInverseProgram n cursor (r.remainder (certifiedActiveWindows 256 T).remainder) 256 (certifiedActiveWindows 256 T).remainder.start (certifiedActiveWindows 256 T).remainder.stop .sub true .work1 hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1

attribute [local irreducible] measuredStepProgram measuredInverseStepProgram measuredIndexedStep measuredIndexedStepInverse

theorem c2_measuredScheduleProgram (n : Nat) (r : IndexedStepRegisters) (width count first start : Nat)
    (h : C2PFree (measuredIndexedSchedule r width first count)) :
    ZeroOtherT (measuredScheduleProgram n r width count first start).2 := by
  induction count generalizing first start with
  | zero => trivial
  | succ count ih =>
    have hs := c2PFree_seq_parts _ _ h
    exact c2_appendCompiled _ _ (c2_measuredStepProgram _ _ _ _ _ hs.1)
      (ih _ _ hs.2)

theorem c2_measuredInverseScheduleProgram (n : Nat) (r : IndexedStepRegisters) (count first start : Nat)
    (h : C2PFree (measuredIndexedScheduleInverse r 256 first count)) :
    ZeroOtherT (measuredInverseScheduleProgram n r count first start).2 := by
  induction count generalizing first start with
  | zero => trivial
  | succ count ih =>
    have hs := c2PFree_seq_parts _ _ h
    exact c2_appendCompiled _ _ (ih _ _ hs.1)
      (c2_measuredInverseStepProgram _ _ _ _ hs.2)

attribute [local irreducible] measuredScheduleProgram measuredInverseScheduleProgram measuredIndexedSchedule measuredIndexedScheduleInverse

theorem c2_measuredEEAForwardProgram (n start : Nat) (r : IndexedStepRegisters)
    (h : C2PFree (secp256k1MeasuredEEAForward r)) : ZeroOtherT (measuredEEAForwardProgram n start r).2 :=
  c2_measuredScheduleProgram _ _ _ _ _ _ h

theorem c2_measuredEEAReverseProgram (n start : Nat) (r : IndexedStepRegisters)
    (h : C2PFree (secp256k1MeasuredEEAReverse r)) : ZeroOtherT (measuredEEAReverseProgram n start r).2 :=
  c2_measuredInverseScheduleProgram _ _ _ _ _ h


attribute [local irreducible] measuredEEAForwardProgram measuredEEAReverseProgram preprocessProgram unpreprocessProgram productionParityProgram
  secp256k1MeasuredEEAForward secp256k1MeasuredEEAReverse eeaPreprocess eeaUnpreprocess secp256k1EEAParityCorrection

theorem c2_measuredForwardWrapperProgram (n start : Nat) : ZeroOtherT (measuredForwardWrapperProgram n start).2 := by
  have h := c2PFree_of_primitive _ (by rw [secp256k1MeasuredEEAForwardWrapper_primitive_exact])
  unfold measuredForwardWrapperProgram
  rw [← measuredForwardWrapperSources_eq ] at h
  apply c2_sequenceProgram_of_source _ _ _ _ h
  unfold measuredForwardWrapperSegments measuredForwardWrapperSources
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.nil)))))
  · intro cursor hh
    exact c2_preprocessProgram n cursor
  · intro cursor hh
    exact c2_measuredEEAForwardProgram n cursor indexedStepProductionRegisters hh
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_productionParityProgram n cursor
  · intro cursor hh
    exact c2_literalProgram _ hh.1

theorem c2_measuredReverseWrapperProgram (n start : Nat) : ZeroOtherT (measuredReverseWrapperProgram n start).2 := by
  have h := c2PFree_of_primitive _ (by rw [secp256k1MeasuredEEAReverseWrapper_primitive_exact])
  unfold measuredReverseWrapperProgram
  rw [← measuredReverseWrapperSources_eq ] at h
  apply c2_sequenceProgram_of_source _ _ _ _ h
  unfold measuredReverseWrapperSegments measuredReverseWrapperSources
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.nil)))))
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_productionParityProgram n cursor
  · intro cursor hh
    exact c2_literalProgram _ hh.1
  · intro cursor hh
    exact c2_measuredEEAReverseProgram n cursor indexedStepProductionRegisters hh
  · intro cursor hh
    exact c2_unpreprocessProgram n cursor
theorem c2_measuredForwardDataBankProgram (n start : Nat) :
    ZeroOtherT (measuredForwardDataBankProgram n start).2 :=
  (zeroOtherT_relabelCompiled eeaWorkspaceExchange _).2 (c2_measuredForwardWrapperProgram n start)

theorem c2_measuredReverseDataBankProgram (n start : Nat) :
    ZeroOtherT (measuredReverseDataBankProgram n start).2 :=
  (zeroOtherT_relabelCompiled eeaWorkspaceExchange _).2 (c2_measuredReverseWrapperProgram n start)



/-! ## In-place division and multiplication -/

attribute [local irreducible] hornerProgram hornerInverseProgram squareSubtractProgram modularNegateProgram

theorem c2_collectProgram (n : Nat)
    (next : (cursor : Nat) → List (Fin cursor) → (count : Nat) × Straight n cursor (cursor+count))
    (hn : ∀ cursor prior, ZeroOtherT (next cursor prior).2)
    (ws : List Wire) (start : Nat) (prior : List (Fin start)) :
    ZeroOtherT (collectProgram n next ws start prior).2 := by
  induction ws generalizing start with
  | nil => exact hn _ _
  | cons w ws ih => simpa only [collectProgram, zeroOtherT_castFinish, ZeroOtherT] using ih (start+1) _

theorem c2_appendRetaining {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (next : (cursor : Nat) → List (Fin cursor) → (count : Nat) × Straight n cursor (cursor+count))
    (prior : List (Fin start)) (hp : ZeroOtherT p.2)
    (hn : ∀ cursor prior, ZeroOtherT (next cursor prior).2) :
    ZeroOtherT (appendRetaining p next prior).2 :=
  c2_appendCompiled _ _ hp (hn _ _)

theorem c2_appendLiteral {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (gs : Circuit) (hp : ZeroOtherT p.2) (hg : C2NoOtherT gs) : ZeroOtherT (appendLiteral p gs).2 :=
  c2_appendCompiled _ _ hp (c2_literalProgram _ hg)

theorem c2_correctionCompiled (n start : Nat) (ws : List Wire) (prior : List (Fin start)) :
    ZeroOtherT (correctionCompiled n start ws prior).2 :=
  c2_registerCorrectionProgram _ _ _ trivial

theorem c2NoOtherT_fig15SwapOutput : C2NoOtherT fig15SwapOutput :=
  c2NoOtherT_of_unitary_primitive _ (by rw [fig15SwapOutput_primitive])

theorem c2_multiplyWorkProgram (n start : Nat) : ZeroOtherT (multiplyWorkProgram n start).2 := by
  unfold multiplyWorkProgram
  exact c2_hornerProgram _ _ _ _ _ _ _ _ _ _ _

theorem c2_multiplyDataProgram (n start : Nat) : ZeroOtherT (multiplyDataProgram n start).2 := by
  unfold multiplyDataProgram
  exact c2_hornerProgram _ _ _ _ _ _ _ _ _ _ _

theorem c2_unmultiplyDataProgram (n start : Nat) : ZeroOtherT (unmultiplyDataProgram n start).2 := by
  unfold unmultiplyDataProgram
  exact c2_hornerInverseProgram _ _ _ _ _ _ _ _ _ _ _

attribute [local irreducible] multiplyWorkProgram multiplyDataProgram unmultiplyDataProgram
  measuredForwardWrapperProgram measuredReverseWrapperProgram measuredForwardDataBankProgram
  measuredReverseDataBankProgram

theorem c2_divisionCleanupProgram (n start : Nat) : ZeroOtherT (divisionCleanupProgram n start).2 :=
  c2_appendLiteral _ _ (c2_unmultiplyDataProgram _ _) c2NoOtherT_fig15SwapOutput

theorem c2_multiplicationCleanupProgram (n start : Nat) :
    ZeroOtherT (multiplicationCleanupProgram n start).2 := by
  unfold multiplicationCleanupProgram
  exact c2_appendCompiled _ _ (c2_unmultiplyDataProgram _ _)
    (c2_appendLiteral _ _ (c2_measuredReverseDataBankProgram _ _) c2NoOtherT_fig15SwapOutput)

attribute [local irreducible] divisionCleanupProgram multiplicationCleanupProgram

theorem c2_divisionCorrectionProgram (n start : Nat) (prior : List (Fin start)) :
    ZeroOtherT (divisionCorrectionProgram n start prior).2 :=
  c2_appendCompiled _ _ (c2_correctionCompiled _ _ _ _) (c2_divisionCleanupProgram _ _)

theorem c2_divisionAfterResetProgram (n start : Nat) (prior : List (Fin start)) :
    ZeroOtherT (divisionAfterResetProgram n start prior).2 := by
  unfold divisionAfterResetProgram
  apply c2_appendRetaining
  · exact c2_appendCompiled _ _ (c2_measuredReverseDataBankProgram _ _) (c2_multiplyDataProgram _ _)
  · exact c2_divisionCorrectionProgram n

theorem c2_multiplicationCorrectionProgram (n start : Nat) (prior : List (Fin start)) :
    ZeroOtherT (multiplicationCorrectionProgram n start prior).2 :=
  c2_appendCompiled _ _ (c2_correctionCompiled _ _ _ _) (c2_multiplicationCleanupProgram _ _)

theorem c2_multiplicationAfterResetProgram (n start : Nat) (prior : List (Fin start)) :
    ZeroOtherT (multiplicationAfterResetProgram n start prior).2 := by
  unfold multiplicationAfterResetProgram
  apply c2_appendRetaining
  · exact c2_appendCompiled _ _ (c2_measuredForwardDataBankProgram _ _) (c2_multiplyDataProgram _ _)
  · exact c2_multiplicationCorrectionProgram n

attribute [local irreducible] divisionAfterResetProgram multiplicationAfterResetProgram collectProgram

theorem c2_divisionProgram (n start : Nat) : ZeroOtherT (divisionProgram n start).2 := by
  unfold divisionProgram
  apply c2_appendCompiled
  · exact c2_appendCompiled _ _ (c2_measuredForwardWrapperProgram _ _) (c2_multiplyWorkProgram _ _)
  · exact c2_collectProgram _ _ (c2_divisionAfterResetProgram n) _ _ _

theorem c2_multiplicationProgram (n start : Nat) : ZeroOtherT (multiplicationProgram n start).2 := by
  unfold multiplicationProgram
  exact c2_appendCompiled _ _ (c2_multiplyWorkProgram _ _)
    (c2_collectProgram _ _ (c2_multiplicationAfterResetProgram n) _ _ _)

attribute [local irreducible] divisionProgram multiplicationProgram

theorem c2_zeroDivisionProgram (n start : Nat) : ZeroOtherT (zeroDivisionProgram n start).2 :=
  c2_surroundCompiled _ _ _ (c2NoOtherT_of_unitary_primitive _ (by rw [fig15ZeroPrepare_primitive]))
    (c2NoOtherT_of_unitary_primitive _ (by rw [fig15ZeroRestore_primitive])) (c2_divisionProgram _ _)

theorem c2_zeroMultiplicationProgram (n start : Nat) : ZeroOtherT (zeroMultiplicationProgram n start).2 :=
  c2_surroundCompiled _ _ _ (c2NoOtherT_of_unitary_primitive _ (by rw [fig15ZeroPrepare_primitive]))
    (c2NoOtherT_of_unitary_primitive _ (by rw [fig15ZeroRestore_primitive])) (c2_multiplicationProgram _ _)

theorem c2_pointSquareProgram (n start : Nat) : ZeroOtherT (pointSquareProgram n start).2 := by
  unfold pointSquareProgram
  exact c2_squareSubtractProgram _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem c2_xNegateProgram (n start : Nat) : ZeroOtherT (xNegateProgram n start).2 := by
  unfold xNegateProgram
  exact c2_modularNegateProgram _ _ _ _ _ _ _ _ _ _

/-! ## Table lookups -/

/-- A lookup operation charges no T beyond its literal Toffolis. -/
def LookupOp.C2Zero {n : Nat} : LookupOp n → Prop
  | .gates gs => ∀ g ∈ gs, TemplateZeroOtherT g
  | .erase _ _ _ => True

theorem c2_lookupProgram {n : Nat} (ops : List (LookupOp n)) (h : ∀ op ∈ ops, op.C2Zero) (start : Nat) :
    ZeroOtherT (lookupProgram n ops start) := by
  induction ops generalizing start with
  | nil => trivial
  | cons op ops ih =>
    have ho := h op (by simp)
    have ht := ih (fun o hm => h o (by simp [hm]))
    cases op with
    | gates gs => exact c2_append _ _ ((zeroOtherT_gateProgram gs).2 ho) (ht start)
    | erase a b t =>
      simp only [lookupProgram, zeroOtherT_castFinish]
      exact c2_append _ _ (zeroOtherT_andEraseProgram n start a b t) (ht (start+1))

theorem c2_ordinaryOp {n : Nat} (gs : Circuit) (h : C2NoOtherT gs) : (@ordinaryOp n gs).C2Zero := by
  intro g hg
  change g ∈ gs.map TemplateGate.literal at hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact h a ha

theorem c2_unaryLookupOps {n : Nat} (leaf : Nat → Wire → List (TemplateGate n))
    (hleaf : ∀ l c, ∀ g ∈ leaf l c, TemplateZeroOtherT g) (tree : UnaryActionTree) (q : Wire)
    (paths : List Wire) : ∀ op ∈ unaryLookupOps leaf tree q paths, op.C2Zero := by
  induction tree generalizing q paths with
  | leaf l => simpa only [unaryLookupOps, List.forall_mem_singleton] using hleaf l q
  | node bit zero one ihz iho =>
    cases paths with
    | nil => simp [unaryLookupOps]
    | cons path rest =>
      have hc : (@ordinaryOp n (computeZeroAnd q bit path)).C2Zero :=
        c2_ordinaryOp _ (c2NoOtherT_of_HPFree _ (computeZeroAnd_HPFree _ _ _))
      have hcx : (@ordinaryOp n ([Gate.CX q path])).C2Zero := c2_ordinaryOp _ (by simp [C2NoOtherT, c2OtherT])
      have hxb : (@ordinaryOp n ([Gate.X bit])).C2Zero := c2_ordinaryOp _ (by simp [C2NoOtherT, c2OtherT])
      have hx := ihz path rest
      have hy := iho path rest
      simp only [unaryLookupOps, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff, false_implies]
      exact ⟨⟨⟨⟨⟨hc, fun _ => trivial⟩, hx⟩, ⟨hcx, fun _ => trivial⟩⟩, hy⟩, hcx, hxb, trivial, hxb,
        fun _ => trivial⟩

theorem c2_lookupLeafGates {n : Nat} (control : Wire) (ports : List (ConstantBit n × Wire)) :
    ∀ g ∈ lookupLeafGates control ports, TemplateZeroOtherT g := by
  intro g hg
  simp only [lookupLeafGates, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  exact rfl

theorem c2_fieldLoadProgram (field : PointField) (start : Nat) : ZeroOtherT (fieldLoadProgram field start) := by
  unfold fieldLoadProgram fieldLoadOps
  rw [zeroOtherT_castFinish]
  exact c2_lookupProgram _ (c2_unaryLookupOps _ (fun l q g hg => c2_lookupLeafGates q _ g hg) _ _ _) _

attribute [local irreducible] fieldLoadProgram

section FieldLookup

attribute [local irreducible] modularAddProgram appendCompiled

theorem c2_fieldLookupAddProgram (field : PointField) (acc : List Wire) (start : Nat) :
    ZeroOtherT (fieldLookupAddProgram field acc start).2 := by
  let add := modularAddProgram 32768 (start+32767) (List.range' 7 256) acc
    secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558
  exact c2_appendCompiled ⟨32767, fieldLoadProgram field start⟩
    (appendCompiled add ⟨32767, fieldLoadProgram field (start+32767+add.1)⟩)
    (c2_fieldLoadProgram _ _)
    (c2_appendCompiled add ⟨32767, fieldLoadProgram field (start+32767+add.1)⟩
      (c2_modularAddProgram _ _ _ _ _ _ _ _ _ _ _) (c2_fieldLoadProgram _ _))

end FieldLookup

theorem c2_yNegateProgram (start : Nat) : ZeroOtherT (yNegateProgram start).2 := by
  unfold yNegateProgram
  exact c2_negativeNegateProgram _ _ _ _ _ _ _ _ _ _

attribute [local irreducible] fieldLookupAddProgram yNegateProgram

theorem c2_signedFieldProgram (field : PointField) (start : Nat) :
    ZeroOtherT (signedFieldProgram field start).2 := by
  unfold signedFieldProgram
  exact c2_appendCompiled _ _ (c2_yNegateProgram _)
    (c2_appendCompiled _ _ (c2_fieldLookupAddProgram _ _ _) (c2_yNegateProgram _))

/-! ## The coordinate program and R34's addition window -/

attribute [local irreducible] zeroDivisionProgram zeroMultiplicationProgram pointSquareProgram
  signedFieldProgram xNegateProgram

/-- The nine segments of the coordinate program charge no T beyond their literal Toffolis. -/
theorem coordinateProgram_zeroOtherT (start : Nat) : ZeroOtherT (coordinateProgram start).2 := by
  unfold coordinateProgram
  apply zeroOtherT_sequenceProgram
  intro p hp cursor
  simp only [coordinateSegments, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c2_fieldLookupAddProgram _ _ _
  · exact c2_signedFieldProgram _ _
  · exact c2_zeroDivisionProgram _ _
  · exact c2_pointSquareProgram _ _
  · exact c2_fieldLookupAddProgram _ _ _
  · exact c2_zeroMultiplicationProgram _ _
  · exact c2_xNegateProgram _ _
  · exact c2_fieldLookupAddProgram _ _ _
  · exact c2_signedFieldProgram _ _

theorem c2NoOtherT_signedAddressCircuit (q sign : Wire) (bits : List Wire) :
    C2NoOtherT (signedAddressCircuit q sign bits) := by
  unfold signedAddressCircuit tableXorGates
  rw [c2NoOtherT_append]
  exact ⟨c2NoOtherT_map_CX _ _, c2NoOtherT_map_CX _ _⟩

attribute [local irreducible] coordinateProgram

theorem b1RowWindowPrepared_zeroOtherT (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    ZeroOtherT (b1RowWindowPrepared ρ start).2 := by
  unfold b1RowWindowPrepared
  exact c2_surroundCompiled _ _ _ (c2NoOtherT_signedAddressCircuit _ _ _) (c2NoOtherT_signedAddressCircuit _ _ _)
    ((zeroOtherT_reindexCompiled _ _).2 (coordinateProgram_zeroOtherT start))

/-- **The shape of R34's addition window.** Every gate other than a literal `CCX` costs no T. -/
theorem o3bAddWindow_zeroOtherT (W : A3AddWindow) (start : Nat) :
    ZeroOtherT ((o3bAddWindow W).program start) := by
  unfold o3bAddWindow b1RowWindow
  rw [zeroOtherT_closedWindow, zeroOtherT_relabelStraight]
  exact b1RowWindowPrepared_zeroOtherT _ _

/-- **Each addition window has exactly 72,886,218 literal Toffolis**, by `o3bAddWindow_tCount_uniform`
(510,203,526 T under every read and history) and `o3bAddWindow_zeroOtherT`. -/
theorem literalCCX_o3bAddWindow (W : A3AddWindow) (start : Nat) :
    literalCCX ((o3bAddWindow W).program start) = 72886218 :=
  literalCCX_eq_of_tCount _ (o3bAddWindow_zeroOtherT W start) (fun _ => false) (fun _ => false) 72886218
    (by rw [o3bAddWindow_tCount_uniform])

/-- **The T-field bound.** R34's entry has at least 29 × 72,886,218 literal Toffolis. -/
theorem literalCCX_o3bEntry_ge : 2113700322 ≤ literalCCX o3bEntry.program := by
  rw [literalCCX_o3bEntry]
  have h := literalCCX_o3bRound_ge 0 72886218 (fun W s => (literalCCX_o3bAddWindow W s).ge)
  omega

/-- R34's entry has between 2,113,700,322 and 2,113,774,200 literal Toffolis. -/
theorem literalCCX_o3bEntry_bounds :
    2113700322 ≤ literalCCX o3bEntry.program ∧ literalCCX o3bEntry.program ≤ 2113774200 :=
  ⟨literalCCX_o3bEntry_ge, literalCCX_o3bEntry_le⟩

end ShorECDLP.Paper2607_13816.ChallengeMigration
