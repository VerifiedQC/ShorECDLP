import ShorECDLP.Submission.Entrant.WideBank8

set_option Elab.async false

/-! ### Local 4-T Catalyst Compiler (`LocalFour`) -/
section
namespace ShorECDLP.Entrant.LocalFour
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

attribute [local irreducible] Quantum.run Quantum.applyGate Quantum.ket

/-- Preparing the local `|S⟩` catalyst state on wire `y`. -/
abbrev Prep (y : Wire) : State →ₗ[ℂ] State := Quantum.run (Catalyst.prepare y)

theorem prepare_wellFormed (y : Wire) : CircuitWellFormed (Catalyst.prepare y) := by
  simp [Catalyst.prepare, CircuitWellFormed, Gate.WellFormed]

theorem normSq_prep (y : Wire) (psi : State) : normSq (Prep y psi) = normSq psi :=
  normSq_run (Catalyst.prepare y) (prepare_wellFormed y) psi

theorem prep_circuit (y : Wire) (gs : Circuit) (hy : y ∉ circuitWires gs) (psi : State) :
    Quantum.run gs (Prep y psi) = Prep y (Quantum.run gs psi) := by
  induction gs generalizing psi with
  | nil => simp [Quantum.run_nil]
  | cons g gs ih =>
    have h1 : y ∉ gateWires g ∧ y ∉ circuitWires gs := by
      simpa [circuitWires, List.mem_append, not_or] using hy
    rw [Quantum.run_cons, Quantum.run_cons, Catalyst.prepare_gate y g h1.1 psi, ih h1.2]

theorem gate_frame_pair (q y : Wire) (g : Gate) (hq : q ∉ gateWires g) (hy : y ∉ gateWires g)
    (psi : State) (hp : SupportedOn (fun s => s q = false ∧ s y = false) psi) :
    SupportedOn (fun s => s q = false ∧ s y = false) (applyGate g psi) := by
  have h1 := ConditionalCatalyst.gate_frame q g hq psi (fun s hs => (hp s hs).1)
  have h2 := ConditionalCatalyst.gate_frame y g hy psi (fun s hs => (hp s hs).2)
  exact fun s hs => ⟨h1 s hs, h2 s hs⟩

theorem circuit_frame (y : Wire) (gs : Circuit) (hy : y ∉ circuitWires gs)
    (psi : State) (hp : SupportedOn (fun s => s y = false) psi) :
    SupportedOn (fun s => s y = false) (Quantum.run gs psi) := by
  induction gs generalizing psi with
  | nil => simpa [Quantum.run_nil] using hp
  | cons g gs ih =>
    have hy' : y ∉ gateWires g ∧ y ∉ circuitWires gs := by
      simpa [circuitWires, List.mem_append, not_or] using hy
    rw [Quantum.run_cons]
    exact ih hy'.2 _ (ConditionalCatalyst.gate_frame y g hy'.1 psi hp)


theorem reset_frame_pair (q y w : Wire) (hq : q ≠ w) (hy : y ≠ w) (outcome : Bool)
    (psi : State) (hp : SupportedOn (fun s => s q = false ∧ s y = false) psi) :
    SupportedOn (fun s => s q = false ∧ s y = false) (xResetKraus w outcome psi) := by
  have h1 := ConditionalCatalyst.reset_frame q w hq outcome psi (fun s hs => (hp s hs).1)
  have h2 := ConditionalCatalyst.reset_frame y w hy outcome psi (fun s hs => (hp s hs).2)
  exact fun s hs => ⟨h1 s hs, h2 s hs⟩

/-- Branch-level simulation under local `(q, y)` lowering + catalyst compilation. -/
def BranchLift (q y : Wire) (b' b : InstrumentBranch) (α : ℂ) : Prop :=
  ∀ psi : State, SupportedOn (fun s => s q = false ∧ s y = false) psi →
    b'.kraus (Prep y psi) = α • Prep y (b.kraus psi)

/-- Coherent implementation preserving `|S⟩` on catalyst wire `y`. -/
def CatCoherent (y : Wire) (C : AdaptiveCircuit) (U : State →ₗ[ℂ] State) (V : BasisState → Prop) : Prop :=
  ∃ cs : List ℂ, List.Forall₂
    (fun b c => ∀ s, V s → b.kraus (Prep y (ket s)) = c • Prep y (U (ket s)))
    C.run cs ∧ (cs.map Complex.normSq).sum = 1

/-- Literal `ECDSAAdd.Program` simulation preserving `|S⟩` on catalyst wire `y`. -/
def CatLitSim (y : Wire) (C : AdaptiveCircuit) (p : ECDSAAdd.Program) (V : BasisState → Prop) : Prop :=
  ∃ cs : List ℂ, List.Forall₂
    (fun b c => ∃ m : List Bool, m.length = ECDSAAdd.measurementCount p ∧
      ∀ st : ECDSAAdd.State, V st.basis →
        b.kraus (Prep y (Bridge.signedKet st)) = c • Prep y (Bridge.signedKet (ECDSAAdd.run p m st)))
    C.run cs ∧ (cs.map Complex.normSq).sum = 1

/-! #### Pure circuit compilation helpers (`compileCircuit`, `literals`, `whenLiterals`, `recordLiterals`) -/

def compileCircuit (y : Wire) : Circuit → Circuit
  | [] => []
  | g :: gs => ConditionalCatalyst.replacement y g ++ compileCircuit y gs

theorem compileCircuit_prep (y : Wire) (gs : Circuit) (hy : y ∉ circuitWires gs)
    (psi : State) (hp : SupportedOn (fun s => s y = false) psi) :
    Quantum.run (compileCircuit y gs) (Prep y psi) = Prep y (Quantum.run gs psi) := by
  induction gs generalizing psi with
  | nil => simp [compileCircuit, Quantum.run_nil]
  | cons g gs ih =>
    have h1 : y ∉ gateWires g ∧ y ∉ circuitWires gs := by
      simpa [circuitWires, List.mem_append, not_or] using hy
    rw [compileCircuit, Quantum.run_append, Quantum.run_cons,
      ConditionalCatalyst.replacement_correct y g h1.1 psi hp]
    exact ih h1.2 _ (ConditionalCatalyst.gate_frame y g h1.1 psi hp)

theorem compile_literals {n s e : Nat} (y : Wire) (gs : Circuit) (p : Straight n s e) :
    ConditionalCatalyst.compile y (AndGadget.literals gs p) =
      AndGadget.literals (compileCircuit y gs) (ConditionalCatalyst.compile y p) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change AndGadget.literals (ConditionalCatalyst.replacement y g)
        (ConditionalCatalyst.compile y (AndGadget.literals gs p)) =
      AndGadget.literals (ConditionalCatalyst.replacement y g ++ compileCircuit y gs)
        (ConditionalCatalyst.compile y p)
    rw [ih]
    have hl (a b : Circuit) (tail : Straight n s e) :
        AndGadget.literals (a ++ b) tail = AndGadget.literals a (AndGadget.literals b tail) := by
      induction a with
      | nil => rfl
      | cons x xs ihx => exact congrArg (Straight.gate (.literal x)) ihx
    exact (hl _ _ _).symm

private def preBranch (outcome : Option Bool) (before : State →ₗ[ℂ] State) (b : InstrumentBranch) :
    InstrumentBranch :=
  ⟨outcome.toList ++ b.history, b.kraus.comp before⟩

private theorem run_nil_eq : Quantum.run ([] : Circuit) = LinearMap.id := by
  apply LinearMap.ext; intro psi; exact Quantum.run_nil psi

theorem literals_instantiate_run {n s e : Nat} (read : ConstantBit n → Bool)
    (gs : Circuit) (p : Straight n s e) (h : Fin s → Bool) :
    ((AndGadget.literals gs p).instantiate read h).run =
      (p.instantiate read h).run.map (preBranch none (Quantum.run gs)) := by
  induction gs with
  | nil =>
    simp only [AndGadget.literals, List.foldr_nil, run_nil_eq]
    have he : preBranch none LinearMap.id = id := funext fun b => by cases b; simp [preBranch]
    rw [he, List.map_id]
  | cons g gs ih =>
    change (AdaptiveCircuit.unitary [g] ((AndGadget.literals gs p).instantiate read h)).run = _
    change ((AndGadget.literals gs p).instantiate read h).run.map (preBranch none (Quantum.run ([g]))) = _
    rw [ih, List.map_map]
    apply List.map_congr_left
    intro b _
    cases b with
    | mk hist k =>
      simp only [Function.comp_def, preBranch, Option.toList_none, List.nil_append,
        InstrumentBranch.mk.injEq, true_and]
      apply LinearMap.ext; intro psi
      simp only [LinearMap.comp_apply, Quantum.run_cons, Quantum.run_singleton, Quantum.run_nil]

theorem whenLiterals_instantiate_run {n s e : Nat} (read : ConstantBit n → Bool)
    (r : ConstantBit n) (v : Bool) (gs : Circuit) (p : Straight n s e) (h : Fin s → Bool) :
    ((ConditionalCatalyst.whenLiterals r v gs p).instantiate read h).run =
      (p.instantiate read h).run.map (preBranch none (if read r = v then Quantum.run gs else LinearMap.id)) := by
  induction gs with
  | nil =>
    simp only [ConditionalCatalyst.whenLiterals, run_nil_eq, ite_self]
    have he : preBranch none LinearMap.id = id := funext fun b => by cases b; simp [preBranch]
    rw [he, List.map_id]
  | cons g gs ih =>
    by_cases hr : read r = v
    · simp only [ConditionalCatalyst.whenLiterals, Straight.instantiate, TemplateGate.instantiate, hr, if_true]
      change ((ConditionalCatalyst.whenLiterals r v gs p).instantiate read h).run.map
        (preBranch none (Quantum.run ([g]))) = _
      rw [ih, if_pos hr, List.map_map]
      apply List.map_congr_left
      intro b _; cases b with
      | mk hist k =>
        simp only [Function.comp_def, preBranch, Option.toList_none, List.nil_append,
          InstrumentBranch.mk.injEq, true_and]
        apply LinearMap.ext; intro psi
        simp only [LinearMap.comp_apply, Quantum.run_cons, Quantum.run_singleton, Quantum.run_nil]
    · simp only [ConditionalCatalyst.whenLiterals, Straight.instantiate, TemplateGate.instantiate, hr, if_false]
      change ((ConditionalCatalyst.whenLiterals r v gs p).instantiate read h).run.map
        (preBranch none (Quantum.run ([] : Circuit))) = _
      rw [ih, if_neg hr, List.map_map]
      apply List.map_congr_left
      intro b _; cases b with
      | mk hist k =>
        simp only [Function.comp_def, preBranch, Option.toList_none, List.nil_append,
          run_nil_eq, InstrumentBranch.mk.injEq, true_and]
        apply LinearMap.ext; intro psi; simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq]

theorem recordLiterals_instantiate_run {n s e : Nat} (read : ConstantBit n → Bool)
    (i : Fin s) (v : Bool) (gs : Circuit) (p : Straight n s e) (h : Fin s → Bool) :
    ((ConditionalCatalyst.recordLiterals i v gs p).instantiate read h).run =
      (p.instantiate read h).run.map (preBranch none (if h i = v then Quantum.run gs else LinearMap.id)) := by
  induction gs with
  | nil =>
    simp only [ConditionalCatalyst.recordLiterals, run_nil_eq, ite_self]
    have he : preBranch none LinearMap.id = id := funext fun b => by cases b; simp [preBranch]
    rw [he, List.map_id]
  | cons g gs ih =>
    by_cases hr : h i = v
    · simp only [ConditionalCatalyst.recordLiterals, Straight.instantiate, hr, if_true]
      change ((ConditionalCatalyst.recordLiterals i v gs p).instantiate read h).run.map
        (preBranch none (Quantum.run ([g]))) = _
      rw [ih, if_pos hr, List.map_map]
      apply List.map_congr_left
      intro b _; cases b with
      | mk hist k =>
        simp only [Function.comp_def, preBranch, Option.toList_none, List.nil_append,
          InstrumentBranch.mk.injEq, true_and]
        apply LinearMap.ext; intro psi
        simp only [LinearMap.comp_apply, Quantum.run_cons, Quantum.run_singleton, Quantum.run_nil]
    · simp only [ConditionalCatalyst.recordLiterals, Straight.instantiate, hr, if_false]
      change ((ConditionalCatalyst.recordLiterals i v gs p).instantiate read h).run.map
        (preBranch none (Quantum.run ([] : Circuit))) = _
      rw [ih, if_neg hr, List.map_map]
      apply List.map_congr_left
      intro b _; cases b with
      | mk hist k =>
        simp only [Function.comp_def, preBranch, Option.toList_none, List.nil_append,
          run_nil_eq, InstrumentBranch.mk.injEq, true_and]
        apply LinearMap.ext; intro psi; simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq]

private theorem normSq_invSqrt2 : Complex.normSq (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  simp only [Complex.normSq_ofReal]
  have h : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem map_normSq_scale (α : ℂ) (cs : List ℂ) :
    ((cs.map (α * ·)).map Complex.normSq).sum = Complex.normSq α * (cs.map Complex.normSq).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Complex.normSq_mul, ih, mul_add]

private theorem forall₂_map_left {α β γ : Type*} (f : α → β) (R : β → γ → Prop)
    (xs : List α) (ys : List γ) :
    List.Forall₂ R (xs.map f) ys ↔ List.Forall₂ (fun a c => R (f a) c) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

private theorem forall₂_map_right {α β γ : Type*} (g : β → γ) (R : α → γ → Prop)
    (xs : List α) (ys : List β) :
    List.Forall₂ R xs (ys.map g) ↔ List.Forall₂ (fun a b => R a (g b)) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

private theorem forall₂_append_split {α β : Type*} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys : List β} (h : List.Forall₂ R (xs₁ ++ xs₂) ys) :
    ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction xs₁ generalizing ys with
  | nil => exact ⟨[], ys, rfl, .nil, h⟩
  | cons x xs₁ ih =>
    cases h with
    | cons hx hrest =>
      rename_i y ys'
      obtain ⟨ys₁, ys₂, rfl, h1, h2⟩ := ih hrest
      exact ⟨y :: ys₁, ys₂, rfl, .cons hx h1, h2⟩

/-- Combined local lowering (`q`) + catalyst compilation (`y`). -/
def compileLower {n oldStart oldFinish : Nat} (q y : Wire) (p : Straight n oldStart oldFinish)
    (start : Nat) (records : Fin oldStart → Fin start) : AndGadget.Lowered n oldFinish start :=
  let r := AndGadget.lower q p start records
  ⟨r.finish, ConditionalCatalyst.compile y r.program, r.records⟩

private theorem circuitWires_append (c₁ c₂ : Circuit) :
    circuitWires (c₁ ++ c₂) = circuitWires c₁ ++ circuitWires c₂ :=
  List.flatMap_append

private theorem parityPhase_wires (a b c : Wire) :
    circuitWires (AndGadget.parityPhase a b c) ⊆ [a, b, c] := by
  intro w hw
  simp only [AndGadget.parityPhase, AndGadget.xorPhase, circuitWires, List.cons_append, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem parityPhase_wellFormed (a b c : Wire) (hac : a ≠ c) (hbc : b ≠ c) :
    CircuitWellFormed (AndGadget.parityPhase a b c) := by
  simp only [AndGadget.parityPhase, AndGadget.xorPhase, List.cons_append, List.nil_append,
    CircuitWellFormed, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    Gate.WellFormed, and_true, true_and]
  exact ⟨hac, hac, hac, hbc, hbc, hac, hbc, hbc⟩

private theorem parityPhase_tCount (a b c : Wire) : ShorECDLP.tCount (AndGadget.parityPhase a b c) = 4 := rfl

private theorem parityPhase_removed18 (a b c : Wire) :
    ((AndGadget.parityPhase a b c).map (fun g => (largePhase 21 g).toNat)).sum = 0 := by
  simp only [AndGadget.parityPhase, AndGadget.xorPhase, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, largePhase]
  rfl

private theorem andCompute_cx_wires_not_mem (q y a b t : Wire)
    (hys : y ≠ a ∧ y ≠ b ∧ y ≠ t) (hqy : q ≠ y) :
    y ∉ circuitWires (andCompute a b q ++ [.CX q t]) := by
  intro hm
  simp only [andCompute, circuitWires_append, List.mem_append] at hm
  rcases hm with (((h | h) | h) | h)
  · simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
      List.mem_cons, List.not_mem_nil, or_false] at h
    exact hqy h.symm
  · have h' := parityPhase_wires a b q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl
    · exact hys.1 rfl
    · exact hys.2.1 rfl
    · exact hqy rfl
  · simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact hqy rfl
  · simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hqy rfl
    · exact hys.2.2 rfl

private theorem ccx_step_false (q y a b t : Wire) (hwg : a ≠ b ∧ a ≠ t ∧ b ≠ t)
    (hqs : q ≠ a ∧ q ≠ b ∧ q ≠ t) (hys : y ≠ a ∧ y ≠ b ∧ y ≠ t) (hqy : q ≠ y)
    (psi : State) (hpsi : SupportedOn (fun s => s q = false ∧ s y = false) psi) :
    xResetKraus q false (Quantum.run (compileCircuit y (andCompute a b q ++ [.CX q t])) (Prep y psi)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Prep y (applyGate (.CCX a b t) psi) := by
  have hy_pre := andCompute_cx_wires_not_mem q y a b t hys hqy
  have htb := AndGadget.toffoliBranch_supported a b t q false hwg.1 hqs.1.symm hqs.2.1.symm
    hwg.2.1 hwg.2.2 hqs.2.2 psi (fun s hs => (hpsi s hs).1)
  rw [AndGadget.toffoliBranch, LinearMap.comp_apply, LinearMap.comp_apply,
    if_neg Bool.false_ne_true, Quantum.run_nil] at htb
  rw [compileCircuit_prep y _ hy_pre psi (fun s hs => (hpsi s hs).2),
    Catalyst.prepare_reset y q hqy.symm false, htb, map_smul]

private theorem ccx_step_true (q y a b t : Wire) (hwg : a ≠ b ∧ a ≠ t ∧ b ≠ t)
    (hqs : q ≠ a ∧ q ≠ b ∧ q ≠ t) (hys : y ≠ a ∧ y ≠ b ∧ y ≠ t) (hqy : q ≠ y)
    (psi : State) (hpsi : SupportedOn (fun s => s q = false ∧ s y = false) psi) :
    Quantum.run (controlledZ a b)
        (xResetKraus q true (Quantum.run (compileCircuit y (andCompute a b q ++ [.CX q t])) (Prep y psi))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • Prep y (applyGate (.CCX a b t) psi) := by
  have hy_pre := andCompute_cx_wires_not_mem q y a b t hys hqy
  have hcz : y ∉ circuitWires (controlledZ a b) := by
    simp only [controlledZ, circuitWires, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.append_nil, gateWires, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hys.2.1, hys.1, hys.2.1, hys.2.1⟩
  have htb := AndGadget.toffoliBranch_supported a b t q true hwg.1 hqs.1.symm hqs.2.1.symm
    hwg.2.1 hwg.2.2 hqs.2.2 psi (fun s hs => (hpsi s hs).1)
  rw [AndGadget.toffoliBranch, LinearMap.comp_apply, LinearMap.comp_apply, if_pos rfl] at htb
  rw [compileCircuit_prep y _ hy_pre psi (fun s hs => (hpsi s hs).2),
    Catalyst.prepare_reset y q hqy.symm true, prep_circuit y (controlledZ a b) hcz, htb, map_smul]

private theorem ccx_lift_false (q y a b t : Wire) (hwg : a ≠ b ∧ a ≠ t ∧ b ≠ t)
    (hqg : q ∉ gateWires (.CCX a b t)) (hyg : y ∉ gateWires (.CCX a b t))
    (hqs : q ≠ a ∧ q ≠ b ∧ q ≠ t) (hys : y ≠ a ∧ y ≠ b ∧ y ≠ t) (hqy : q ≠ y)
    (br' br : InstrumentBranch) (α : ℂ) (hlift : BranchLift q y br' br α) :
    BranchLift q y
      (preBranch (some false) ((xResetKraus q false).comp (Quantum.run (compileCircuit y (andCompute a b q ++ [.CX q t])))) br')
      (preBranch none (Quantum.run ([.CCX a b t])) br)
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * α) := by
  intro psi hpsi
  dsimp only [preBranch]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ccx_step_false q y a b t hwg hqs hys hqy psi hpsi, map_smul,
    hlift _ (gate_frame_pair q y (.CCX a b t) hqg hyg psi hpsi), smul_smul, Quantum.run_singleton]

private theorem ccx_lift_true (q y a b t : Wire) (hwg : a ≠ b ∧ a ≠ t ∧ b ≠ t)
    (hqg : q ∉ gateWires (.CCX a b t)) (hyg : y ∉ gateWires (.CCX a b t))
    (hqs : q ≠ a ∧ q ≠ b ∧ q ≠ t) (hys : y ≠ a ∧ y ≠ b ∧ y ≠ t) (hqy : q ≠ y)
    (br' br : InstrumentBranch) (α : ℂ) (hlift : BranchLift q y br' br α) :
    BranchLift q y
      (preBranch (some true) (((Quantum.run (controlledZ a b)).comp (xResetKraus q true)).comp
        (Quantum.run (compileCircuit y (andCompute a b q ++ [.CX q t])))) br')
      (preBranch none (Quantum.run ([.CCX a b t])) br)
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * α) := by
  intro psi hpsi
  dsimp only [preBranch]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ccx_step_true q y a b t hwg hqs hys hqy psi hpsi, map_smul,
    hlift _ (gate_frame_pair q y (.CCX a b t) hqg hyg psi hpsi), smul_smul, Quantum.run_singleton]

/-- Master lifting theorem: `compileLower q y p` lifts EVERY `Forall₂ P` alignment on `p`
to a matching `Forall₂` alignment preserving `|S⟩` on `y` and total Born mass! -/
theorem compileLower_lift_raw {n oldStart oldFinish : Nat} (q y : Wire)
    (p : Straight n oldStart oldFinish) (start : Nat) (records : Fin oldStart → Fin start)
    (read : ConstantBit n → Bool) (h : Fin oldStart → Bool) (h' : Fin start → Bool)
    (hmap : ∀ i, h' (records i) = h i)
    (hwf : p.WellFormed) (hq : Fresh q p) (hy : Fresh y p) (hqy : q ≠ y)
    (P : InstrumentBranch → ℂ → Prop) (cs : List ℂ)
    (hal : List.Forall₂ P (p.instantiate read h).run cs) :
    ∃ cs' : List ℂ,
      List.Forall₂ (fun b' c' => ∃ b c α, P b c ∧ c' = α * c ∧ BranchLift q y b' b α)
        ((compileLower q y p start records).program.instantiate read h').run cs' ∧
      (cs'.map Complex.normSq).sum = (cs.map Complex.normSq).sum := by
  induction p generalizing start h' P cs with
  | done =>
    cases hal with
    | cons h0 hnil =>
      cases hnil
      rename_i c0
      refine ⟨[c0], .cons ⟨⟨[], LinearMap.id⟩, c0, 1, h0, (one_mul c0).symm, ?_⟩ .nil, rfl⟩
      intro psi _; simp [LinearMap.id_coe]
  | gate g next ih =>
    cases g with
    | literal g =>
      have stepNonCCX
          (hrun_eq :
            ((compileLower q y (.gate (.literal g) next) start records).program.instantiate read h').run =
              ((compileLower q y next start records).program.instantiate read h').run.map
                (preBranch none (Quantum.run (ConditionalCatalyst.replacement y g)))) :
          ∃ cs' : List ℂ,
            List.Forall₂ (fun b' c' => ∃ b c α, P b c ∧ c' = α * c ∧ BranchLift q y b' b α)
              ((compileLower q y (.gate (.literal g) next) start records).program.instantiate read h').run cs' ∧
            (cs'.map Complex.normSq).sum = (cs.map Complex.normSq).sum := by
        change List.Forall₂ P ((next.instantiate read h).run.map (preBranch none (Quantum.run ([g])))) cs at hal
        rw [forall₂_map_left] at hal
        obtain ⟨cs', hal', hm'⟩ := ih start records h h' hmap hwf.2 hq.2 hy.2
          (fun br c => P (preBranch none (Quantum.run ([g])) br) c) cs hal
        refine ⟨cs', ?_, hm'⟩
        rw [hrun_eq, forall₂_map_left]
        refine List.Forall₂.imp ?_ hal'
        intro br' c' ⟨br, c, α, hp', hc', hlift⟩
        refine ⟨preBranch none (Quantum.run ([g])) br, c, α, hp', hc', ?_⟩
        intro psi hpsi
        dsimp only [preBranch]
        rw [LinearMap.comp_apply, LinearMap.comp_apply,
          ConditionalCatalyst.replacement_correct y g hy.1 psi (fun s hs => (hpsi s hs).2),
          hlift _ (gate_frame_pair q y g hq.1 hy.1 psi hpsi), Quantum.run_singleton]
      cases g with
      | CCX a b t =>
        obtain ⟨hqg, hqnext⟩ := hq
        obtain ⟨hyg, hynext⟩ := hy
        have hqs : q ≠ a ∧ q ≠ b ∧ q ≠ t := by simpa [gateWires] using hqg
        have hys : y ≠ a ∧ y ≠ b ∧ y ≠ t := by simpa [gateWires] using hyg
        have hwg : a ≠ b ∧ a ≠ t ∧ b ≠ t := hwf.1
        change List.Forall₂ P ((next.instantiate read h).run.map (preBranch none (Quantum.run ([.CCX a b t])))) cs at hal
        rw [forall₂_map_left] at hal
        let h0' : Fin (start + 1) → Bool := Fin.lastCases (motive := fun _ => Bool) false h'
        let h1' : Fin (start + 1) → Bool := Fin.lastCases (motive := fun _ => Bool) true h'
        have hmap0 : ∀ i, h0' ((records i).castSucc) = h i := fun i => by
          simp [h0', Fin.lastCases_castSucc, hmap i]
        have hmap1 : ∀ i, h1' ((records i).castSucc) = h i := fun i => by
          simp [h1', Fin.lastCases_castSucc, hmap i]
        obtain ⟨cs0, hal0, hm0⟩ := ih (start + 1) (fun i => (records i).castSucc) h h0'
          hmap0 hwf.2 hqnext hynext (fun br c => P (preBranch none (Quantum.run ([.CCX a b t])) br) c) cs hal
        obtain ⟨cs1, hal1, hm1⟩ := ih (start + 1) (fun i => (records i).castSucc) h h1'
          hmap1 hwf.2 hqnext hynext (fun br c => P (preBranch none (Quantum.run ([.CCX a b t])) br) c) cs hal
        let r := AndGadget.lower q next (start + 1) (fun i => (records i).castSucc)
        let preC : Circuit := andCompute a b q ++ [.CX q t]
        have hrun_eq :
            ((compileLower q y (.gate (.literal (.CCX a b t)) next) start records).program.instantiate read h').run =
              ((((ConditionalCatalyst.compile y r.program).instantiate read h0').run.map
                  (preBranch (some false) ((xResetKraus q false).comp (Quantum.run (compileCircuit y preC))))) ++
               (((ConditionalCatalyst.compile y r.program).instantiate read h1').run.map
                  (preBranch (some true) (((Quantum.run (controlledZ a b)).comp (xResetKraus q true)).comp
                    (Quantum.run (compileCircuit y preC)))))) := by
          have hc : (compileLower q y (.gate (.literal (.CCX a b t)) next) start records).program =
              AndGadget.literals (compileCircuit y preC)
                (.measure q
                  (.recordGate (Fin.last start) true (.H b)
                    (.recordGate (Fin.last start) true (.CX a b)
                      (.recordGate (Fin.last start) true (.H b)
                        (ConditionalCatalyst.compile y r.program))))) := by
            simp only [compileLower, AndGadget.lower, AndGadget.toffoliPrefix, preC, r]
            rw [compile_literals]
            rfl
          rw [hc, literals_instantiate_run]
          simp only [Straight.instantiate, Fin.lastCases_last, Bool.false_eq_true, if_false, if_true]
          let B0 := ((ConditionalCatalyst.compile y r.program).instantiate read h0').run
          let B1 := ((ConditionalCatalyst.compile y r.program).instantiate read h1').run
          change ((((B0.map (preBranch none (Quantum.run ([] : Circuit)))).map
              (preBranch none (Quantum.run ([] : Circuit)))).map
              (preBranch none (Quantum.run ([] : Circuit)))).map
              (preBranch (some false) (xResetKraus q false)) ++
            (((B1.map (preBranch none (Quantum.run ([.H b])))).map
              (preBranch none (Quantum.run ([.CX a b])))).map
              (preBranch none (Quantum.run ([.H b])))).map
              (preBranch (some true) (xResetKraus q true))).map
              (preBranch none (Quantum.run (compileCircuit y preC))) = _
          rw [List.map_append]
          congr 1
          · simp only [List.map_map]
            apply List.map_congr_left
            intro br _; cases br with
            | mk hist k =>
              simp only [Function.comp_def, preBranch, Option.toList_none, Option.toList_some,
                List.nil_append, List.cons_append, InstrumentBranch.mk.injEq, true_and]
              apply LinearMap.ext; intro psi
              simp only [LinearMap.comp_apply, Quantum.run_nil]
          · simp only [List.map_map]
            apply List.map_congr_left
            intro br _; cases br with
            | mk hist k =>
              simp only [Function.comp_def, preBranch, Option.toList_none, Option.toList_some,
                List.nil_append, List.cons_append, InstrumentBranch.mk.injEq, true_and]
              apply LinearMap.ext; intro psi
              simp only [LinearMap.comp_apply, controlledZ, Quantum.run_cons, Quantum.run_singleton, Quantum.run_nil]
        let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        refine ⟨cs0.map (s2 * ·) ++ cs1.map (s2 * ·), ?_, ?_⟩
        · rw [hrun_eq]
          apply WEX.simulationAligned_append
          · rw [forall₂_map_left, forall₂_map_right]
            refine List.Forall₂.imp ?_ hal0
            intro br' c0' ⟨br, c, α, hp0, hc0, hlift⟩
            refine ⟨preBranch none (Quantum.run ([.CCX a b t])) br, c, s2 * α, hp0, by rw [hc0]; ring, ?_⟩
            exact ccx_lift_false q y a b t hwg hqg hyg hqs hys hqy br' br α hlift
          · rw [forall₂_map_left, forall₂_map_right]
            refine List.Forall₂.imp ?_ hal1
            intro br' c1' ⟨br, c, α, hp1, hc1, hlift⟩
            refine ⟨preBranch none (Quantum.run ([.CCX a b t])) br, c, s2 * α, hp1, by rw [hc1]; ring, ?_⟩
            exact ccx_lift_true q y a b t hwg hqg hyg hqs hys hqy br' br α hlift
        · rw [List.map_append, List.sum_append, map_normSq_scale, map_normSq_scale,
            normSq_invSqrt2, hm0, hm1]
          ring
      | X t =>
        exact stepNonCCX (by
          simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
          exact literals_instantiate_run read _ _ h')
      | H t =>
        exact stepNonCCX (by
          simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
          exact literals_instantiate_run read _ _ h')
      | CX a t =>
        exact stepNonCCX (by
          simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
          exact literals_instantiate_run read _ _ h')
      | P dir k t =>
        exact stepNonCCX (by
          simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
          exact literals_instantiate_run read _ _ h')
    | whenBit r v g =>
      change List.Forall₂ P ((next.instantiate read h).run.map
        (preBranch none (Quantum.run (if read r = v then [g] else [])))) cs at hal
      rw [forall₂_map_left] at hal
      obtain ⟨cs', hal', hm'⟩ := ih start records h h' hmap hwf.2 hq.2 hy.2
        (fun br c => P (preBranch none (Quantum.run (if read r = v then [g] else [])) br) c) cs hal
      refine ⟨cs', ?_, hm'⟩
      have hrun_eq :
          ((compileLower q y (.gate (.whenBit r v g) next) start records).program.instantiate read h').run =
            ((compileLower q y next start records).program.instantiate read h').run.map
              (preBranch none (if read r = v then Quantum.run (ConditionalCatalyst.replacement y g) else LinearMap.id)) := by
        simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
        exact whenLiterals_instantiate_run read r v _ _ h'
      rw [hrun_eq, forall₂_map_left]
      refine List.Forall₂.imp ?_ hal'
      intro br' c' ⟨br, c, α, hp', hc', hlift⟩
      refine ⟨preBranch none (Quantum.run (if read r = v then [g] else [])) br, c, α, hp', hc', ?_⟩
      intro psi hpsi
      by_cases hrv : read r = v
      · simp only [preBranch, hrv, if_true, LinearMap.comp_apply, Quantum.run_singleton]
        rw [ConditionalCatalyst.replacement_correct y g hy.1 psi (fun s hs => (hpsi s hs).2)]
        exact hlift _ (gate_frame_pair q y g hq.1 hy.1 psi hpsi)
      · simp only [preBranch, hrv, if_false, LinearMap.comp_apply, LinearMap.id_coe, id_eq, Quantum.run_nil]
        exact hlift psi hpsi
  | recordGate i v g next ih =>
    change List.Forall₂ P ((next.instantiate read h).run.map
      (preBranch none (Quantum.run (if h i = v then [g] else [])))) cs at hal
    rw [forall₂_map_left] at hal
    obtain ⟨cs', hal', hm'⟩ := ih start records h h' hmap hwf.2 hq.2 hy.2
      (fun br c => P (preBranch none (Quantum.run (if h i = v then [g] else [])) br) c) cs hal
    refine ⟨cs', ?_, hm'⟩
    have hrun_eq :
        ((compileLower q y (.recordGate i v g next) start records).program.instantiate read h').run =
          ((compileLower q y next start records).program.instantiate read h').run.map
            (preBranch none (if h' (records i) = v then Quantum.run (ConditionalCatalyst.replacement y g) else LinearMap.id)) := by
      simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
      exact recordLiterals_instantiate_run read (records i) v _ _ h'
    rw [hrun_eq, hmap i, forall₂_map_left]
    refine List.Forall₂.imp ?_ hal'
    intro br' c' ⟨br, c, α, hp', hc', hlift⟩
    refine ⟨preBranch none (Quantum.run (if h i = v then [g] else [])) br, c, α, hp', hc', ?_⟩
    intro psi hpsi
    by_cases hiv : h i = v
    · simp only [preBranch, hiv, if_true, LinearMap.comp_apply, Quantum.run_singleton]
      rw [ConditionalCatalyst.replacement_correct y g hy.1 psi (fun s hs => (hpsi s hs).2)]
      exact hlift _ (gate_frame_pair q y g hq.1 hy.1 psi hpsi)
    · simp only [preBranch, hiv, if_false, LinearMap.comp_apply, LinearMap.id_coe, id_eq, Quantum.run_nil]
      exact hlift psi hpsi
  | measure w next ih =>
    let hm0 : Fin _ → Bool := Fin.lastCases (motive := fun _ => Bool) false h
    let hm1 : Fin _ → Bool := Fin.lastCases (motive := fun _ => Bool) true h
    let hm0' : Fin (start + 1) → Bool := Fin.lastCases (motive := fun _ => Bool) false h'
    let hm1' : Fin (start + 1) → Bool := Fin.lastCases (motive := fun _ => Bool) true h'
    let rec' : Fin _ → Fin (start + 1) :=
      Fin.lastCases (motive := fun _ => Fin (start + 1)) (Fin.last start) (fun j => (records j).castSucc)
    change List.Forall₂ P
      ((next.instantiate read hm0).run.map (preBranch (some false) (xResetKraus w false)) ++
       (next.instantiate read hm1).run.map (preBranch (some true) (xResetKraus w true))) cs at hal
    obtain ⟨cs0, cs1, rfl, hal0, hal1⟩ := forall₂_append_split hal
    rw [forall₂_map_left] at hal0 hal1
    have hmap_ext (o : Bool) : ∀ i,
        (Fin.lastCases (motive := fun _ => Bool) o h') (rec' i) =
          Fin.lastCases (motive := fun _ => Bool) o h i := fun i =>
      Fin.lastCases (by simp [rec']) (fun j => by simp [rec', hmap j]) i
    obtain ⟨cs0', hal0', hmass0'⟩ := ih (start + 1) rec' hm0 hm0' (hmap_ext false) hwf hq.2 hy.2
      (fun br c => P (preBranch (some false) (xResetKraus w false) br) c) cs0 hal0
    obtain ⟨cs1', hal1', hmass1'⟩ := ih (start + 1) rec' hm1 hm1' (hmap_ext true) hwf hq.2 hy.2
      (fun br c => P (preBranch (some true) (xResetKraus w true) br) c) cs1 hal1
    refine ⟨cs0' ++ cs1', ?_, by rw [List.map_append, List.sum_append, hmass0', hmass1', List.map_append, List.sum_append]⟩
    change List.Forall₂ _
      (((compileLower q y next (start + 1) rec').program.instantiate read hm0').run.map
          (preBranch (some false) (xResetKraus w false)) ++
       ((compileLower q y next (start + 1) rec').program.instantiate read hm1').run.map
          (preBranch (some true) (xResetKraus w true))) (cs0' ++ cs1')
    apply WEX.simulationAligned_append
    · rw [forall₂_map_left]
      refine List.Forall₂.imp ?_ hal0'
      intro br' c' ⟨br, c, α, hp', hc', hlift⟩
      refine ⟨preBranch (some false) (xResetKraus w false) br, c, α, hp', hc', ?_⟩
      intro psi hpsi
      dsimp only [preBranch]
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        Catalyst.prepare_reset y w hy.1 false psi, hlift _ (reset_frame_pair q y w hq.1 hy.1 false psi hpsi)]
    · rw [forall₂_map_left]
      refine List.Forall₂.imp ?_ hal1'
      intro br' c' ⟨br, c, α, hp', hc', hlift⟩
      refine ⟨preBranch (some true) (xResetKraus w true) br, c, α, hp', hc', ?_⟩
      intro psi hpsi
      dsimp only [preBranch]
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        Catalyst.prepare_reset y w hy.1 true psi, hlift _ (reset_frame_pair q y w hq.1 hy.1 true psi hpsi)]

/-! #### Static properties of `compileLower` -/

theorem fresh_of_not_mem_straightWires {n s e : Nat} (w : Wire) (p : Straight n s e)
    (h : w ∉ ChallengeMigration.straightWires p) : Fresh w p := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [ChallengeMigration.straightWires, templateGateWires, List.mem_append, not_or] at h
      exact ⟨h.1, ih h.2⟩
    | whenBit r v g =>
      simp only [ChallengeMigration.straightWires, templateGateWires, List.mem_append, not_or] at h
      exact ⟨h.1, ih h.2⟩
  | recordGate i v g p ih =>
    simp only [ChallengeMigration.straightWires, List.mem_append, not_or] at h
    exact ⟨h.1, ih h.2⟩
  | measure t p ih =>
    simp only [ChallengeMigration.straightWires, List.mem_cons, not_or] at h
    exact ⟨h.1, ih h.2⟩

theorem within_of_straightWires {n s e : Nat} (ws : List Wire) (p : Straight n s e)
    (h : ChallengeMigration.straightWires p ⊆ ws) : Within ws p := by
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [ChallengeMigration.straightWires, templateGateWires, List.append_subset] at h
      exact ⟨h.1, ih h.2⟩
    | whenBit r v g =>
      simp only [ChallengeMigration.straightWires, templateGateWires, List.append_subset] at h
      exact ⟨h.1, ih h.2⟩
  | recordGate i v g p ih =>
    simp only [ChallengeMigration.straightWires, List.append_subset] at h
    exact ⟨h.1, ih h.2⟩
  | measure t p ih =>
    simp only [ChallengeMigration.straightWires, List.cons_subset] at h
    exact ⟨h.1, ih h.2⟩

theorem straightWires_of_within {n s e : Nat} (ws : List Wire) (p : Straight n s e)
    (h : Within ws p) : ChallengeMigration.straightWires p ⊆ ws := by
  induction p with
  | done => exact List.nil_subset _
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [ChallengeMigration.straightWires, templateGateWires, List.append_subset]
      exact ⟨h.1, ih h.2⟩
    | whenBit r v g =>
      simp only [ChallengeMigration.straightWires, templateGateWires, List.append_subset]
      exact ⟨h.1, ih h.2⟩
  | recordGate i v g p ih =>
    simp only [ChallengeMigration.straightWires, List.append_subset]
    exact ⟨h.1, ih h.2⟩
  | measure t p ih =>
    simp only [ChallengeMigration.straightWires, List.cons_subset]
    exact ⟨h.1, ih h.2⟩

theorem compileLower_finish {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start) :
    (compileLower q y p start records).finish + s = start + e + AndGadget.added p :=
  AndGadget.lower_finish q p start records

theorem compileLower_wellFormed {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start)
    (hq : Fresh q p) (hy : Fresh y p) (hqy : q ≠ y) (hp : p.WellFormed) :
    (compileLower q y p start records).program.WellFormed := by
  apply ConditionalCatalyst.compile_wellFormed y _ _ (AndGadget.lower_wellFormed q p start records hq hp)
  have hsub : ChallengeMigration.straightWires (AndGadget.lower q p start records).program ⊆
      q :: ChallengeMigration.straightWires p :=
    straightWires_of_within _ _ (AndGadget.lower_within q p _ (within_of_straightWires _ p (List.Subset.refl _)) start records)
  apply fresh_of_not_mem_straightWires
  intro hm
  have hm' := hsub hm
  simp only [List.mem_cons] at hm'
  rcases hm' with rfl | hm'
  · exact hqy rfl
  · exact (fresh_of_not_mem_straightWires_iff y p).mp hy hm'
where
  fresh_of_not_mem_straightWires_iff {n s e : Nat} (w : Wire) (p : Straight n s e) :
      Fresh w p ↔ w ∉ ChallengeMigration.straightWires p := by
    induction p with
    | done => simp [Fresh, ChallengeMigration.straightWires]
    | gate g p ih =>
      cases g <;> simp [Fresh, ChallengeMigration.straightWires, templateGateWires, ih]
    | recordGate i v g p ih =>
      simp [Fresh, ChallengeMigration.straightWires, ih]
    | measure t p ih =>
      simp [Fresh, ChallengeMigration.straightWires, ih]

theorem compileLower_within {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (ws : List Wire) (hp : Within ws p) (start : Nat) (records : Fin s → Fin start) :
    Within (y :: q :: ws) (compileLower q y p start records).program :=
  ConditionalCatalyst.compile_within y _ (q :: ws) (AndGadget.lower_within q p ws hp start records)

theorem compileLower_straightWires {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (ws : List Wire) (hp : ChallengeMigration.straightWires p ⊆ ws)
    (hq : q ∈ ws) (hy : y ∈ ws) (start : Nat) (records : Fin s → Fin start) :
    ChallengeMigration.straightWires (compileLower q y p start records).program ⊆ ws := by
  have h := straightWires_of_within _ _ (compileLower_within q y p ws (within_of_straightWires ws p hp) start records)
  intro w hw
  have hm := h hw
  simp only [List.mem_cons] at hm
  rcases hm with rfl | rfl | hm
  · exact hy
  · exact hq
  · exact hm

theorem compileLower_tCount {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((compileLower q y p start records).program.instantiate read h).tCount ≤ ConditionalCatalyst.weight4 p := by
  have h1 := ConditionalCatalyst.compile_t y (AndGadget.lower q p start records).program read h
  rwa [ConditionalCatalyst.weight7_lower] at h1

theorem compileLower_slots {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start) :
    (compileLower q y p start records).program.gateSlots ≤ 4 * (p.gateSlots + 18 * AndGadget.added p) := by
  have h1 := ConditionalCatalyst.compile_slots y (AndGadget.lower q p start records).program
  have h2 := ConditionalCatalyst.phaseTwos_le_slots (AndGadget.lower q p start records).program
  have h3 := AndGadget.lower_slots q p start records
  change (ConditionalCatalyst.compile y (AndGadget.lower q p start records).program).gateSlots ≤ _
  omega

theorem removed_literals {n s e : Nat} (cutoff : Nat) (gs : Circuit) (p : Straight n s e) :
    removed cutoff (AndGadget.literals gs p) = (gs.map (fun g => (largePhase cutoff g).toNat)).sum + removed cutoff p := by
  induction gs with
  | nil => simp [AndGadget.literals]
  | cons g gs ih =>
    simp only [AndGadget.literals] at ih ⊢
    simp [List.foldr_cons, removed, ih, Nat.add_assoc]

theorem removed_whenLiterals {n s e : Nat} (cutoff : Nat) (r : ConstantBit n) (v : Bool)
    (gs : Circuit) (p : Straight n s e) :
    removed cutoff (ConditionalCatalyst.whenLiterals r v gs p) =
      (gs.map (fun g => (largePhase cutoff g).toNat)).sum + removed cutoff p := by
  induction gs with
  | nil => simp [ConditionalCatalyst.whenLiterals]
  | cons g gs ih => simp [ConditionalCatalyst.whenLiterals, removed, ih, Nat.add_assoc]

theorem removed_recordLiterals {n s e : Nat} (cutoff : Nat) (i : Fin s) (v : Bool)
    (gs : Circuit) (p : Straight n s e) :
    removed cutoff (ConditionalCatalyst.recordLiterals i v gs p) =
      (gs.map (fun g => (largePhase cutoff g).toNat)).sum + removed cutoff p := by
  induction gs with
  | nil => simp [ConditionalCatalyst.recordLiterals]
  | cons g gs ih => simp [ConditionalCatalyst.recordLiterals, removed, ih, Nat.add_assoc]

theorem removed_replacement (cutoff : Nat) (hc : 2 ≤ cutoff) (y : Wire) (g : Gate) :
    ((ConditionalCatalyst.replacement y g).map (fun x => (largePhase cutoff x).toNat)).sum =
      (largePhase cutoff g).toNat := by
  cases g with
  | X _ | H _ | CX _ _ | CCX _ _ _ => rfl
  | P dir k t =>
    by_cases hk : k = 2
    · subst k
      have hlt : ¬(cutoff < 2) := by omega
      cases dir <;> simp [ConditionalCatalyst.replacement, ConditionalCatalyst.inverseKick,
        Catalyst.kick, controlledZ, Circuit.adjoint, largePhase, hlt]
    · unfold ConditionalCatalyst.replacement
      split <;> simp_all [largePhase]

theorem removed_compile {n s e : Nat} (cutoff : Nat) (hc : 2 ≤ cutoff) (y : Wire) (p : Straight n s e) :
    removed cutoff (ConditionalCatalyst.compile y p) = removed cutoff p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [ConditionalCatalyst.compile, removed_literals, removed_replacement cutoff hc y g, removed, ih]
    | whenBit r v g =>
      simp only [ConditionalCatalyst.compile, removed_whenLiterals, removed_replacement cutoff hc y g, removed, ih]
  | recordGate i v g p ih =>
    simp only [ConditionalCatalyst.compile, removed_recordLiterals, removed_replacement cutoff hc y g, removed, ih]
  | measure w p ih =>
    simp only [ConditionalCatalyst.compile, removed, ih]

theorem removed_lower {n s e : Nat} (cutoff : Nat) (hc : 3 ≤ cutoff) (q : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start) :
    removed cutoff (AndGadget.lower q p start records).program = removed cutoff p := by
  induction p generalizing start with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      cases g with
      | CCX a b t =>
        have h3 : ¬(cutoff < 3) := by omega
        have h2 : ¬(cutoff < 2) := by omega
        simp only [AndGadget.lower, AndGadget.toffoliPrefix, removed_literals, removed,
          andCompute, parityPhase, xorPhase, largePhase, h3, h2, decide_false, Bool.toNat_false,
          List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
          Nat.zero_add, Nat.add_zero]
        exact ih _ _
      | X _ | H _ | CX _ _ | P _ _ _ => simp only [AndGadget.lower, removed, ih]
    | whenBit r v g => simp only [AndGadget.lower, removed, ih]
  | recordGate i v g p ih => simp only [AndGadget.lower, removed, ih]
  | measure w p ih => simp only [AndGadget.lower, removed, ih]

theorem compileLower_removed18 {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (start : Nat) (records : Fin s → Fin start) :
    removed 21 (compileLower q y p start records).program = removed 21 p := by
  rw [compileLower, removed_compile 21 (by decide), removed_lower 21 (by decide)]

theorem removed18_zero_of_residue {n s e : Nat} (p : Straight n s e) (hz : AndGadget.residue p = 0) :
    removed 21 p = 0 := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [AndGadget.residue] at hz
      have h1 : primitivePhaseCost g = 0 := by omega
      have h2 : largePhase 21 g = false := by
        cases g with
        | P dir k t =>
          simp only [primitivePhaseCost, tCost] at h1
          have : k < 2 := by by_contra hc; simp [show 2 ≤ k by omega] at h1
          simp [largePhase, show ¬(21 < k) by omega]
        | _ => rfl
      simp only [removed, h2, Bool.toNat_false, Nat.zero_add]
      exact ih (by omega)
    | whenBit r v g =>
      simp only [AndGadget.residue] at hz
      have h1 : tCost g = 0 := by omega
      have h2 : largePhase 21 g = false := by
        cases g with
        | P dir k t =>
          simp only [tCost] at h1
          have : k < 2 := by by_contra hc; simp [show 2 ≤ k by omega] at h1
          simp [largePhase, show ¬(21 < k) by omega]
        | _ => rfl
      simp only [removed, h2, Bool.toNat_false, Nat.zero_add]
      exact ih (by omega)
  | recordGate i v g p ih =>
    simp only [AndGadget.residue] at hz
    have h1 : tCost g = 0 := by omega
    have h2 : largePhase 21 g = false := by
      cases g with
      | P dir k t =>
        simp only [tCost] at h1
        have : k < 2 := by by_contra hc; simp [show 2 ≤ k by omega] at h1
        simp [largePhase, show ¬(21 < k) by omega]
      | _ => rfl
    simp only [removed, h2, Bool.toNat_false, Nat.zero_add]
    exact ih (by omega)
  | measure w p ih => exact ih hz

theorem removed_append {n s m e : Nat} (cutoff : Nat) (p : Straight n s m) (q : Straight n m e) :
    removed cutoff (p.append q) = removed cutoff p + removed cutoff q := by
  induction p with
  | done => simp [Straight.append, removed]
  | gate g p ih => cases g <;> simp [Straight.append, removed, ih, Nat.add_assoc]
  | recordGate i v g p ih => simp [Straight.append, removed, ih, Nat.add_assoc]
  | measure w p ih => simp [Straight.append, removed, ih]

theorem removed_castFinish {n s e f : Nat} (cutoff : Nat) (h : e = f) (p : Straight n s e) :
    removed cutoff (castFinish h p) = removed cutoff p := by subst h; rfl


/-! #### `CatCoherent` and `CatLitSim` from `compileLower` and composition -/

theorem compileLower_catCoherent {n oldStart oldFinish : Nat} (q y : Wire)
    (p : Straight n oldStart oldFinish) (start : Nat) (records : Fin oldStart → Fin start)
    (read : ConstantBit n → Bool) (h : Fin oldStart → Bool) (h' : Fin start → Bool)
    (hmap : ∀ i, h' (records i) = h i)
    (hwf : p.WellFormed) (hq : Fresh q p) (hy : Fresh y p) (hqy : q ≠ y)
    (U : State →ₗ[ℂ] State) (V : BasisState → Prop)
    (hclean : ∀ s, V s → s q = false ∧ s y = false)
    (hcoh : CoherentlyImplementsOn (p.instantiate read h) U V) :
    CatCoherent y ((compileLower q y p start records).program.instantiate read h') U V := by
  obtain ⟨cs, hal, hmass⟩ := hcoh
  obtain ⟨cs', hal', hmass'⟩ := compileLower_lift_raw q y p start records read h h' hmap hwf hq hy hqy
    (fun b c => ∀ s, V s → b.kraus (ket s) = c • U (ket s)) cs hal
  refine ⟨cs', ?_, hmass'.trans hmass⟩
  refine List.Forall₂.imp ?_ hal'
  intro b' c' ⟨b, c, α, hb, hc', hlift⟩ s hs
  rw [hlift (ket s) (supportedOn_ket _ _ (hclean s hs)), hb s hs, map_smul, smul_smul, hc']

theorem compileLower_catLitSim {n oldStart oldFinish : Nat} (q y : Wire)
    (p : Straight n oldStart oldFinish) (start : Nat) (records : Fin oldStart → Fin start)
    (read : ConstantBit n → Bool) (h : Fin oldStart → Bool) (h' : Fin start → Bool)
    (hmap : ∀ i, h' (records i) = h i)
    (hwf : p.WellFormed) (hq : Fresh q p) (hy : Fresh y p) (hqy : q ≠ y)
    (P : ECDSAAdd.Program) (V : BasisState → Prop)
    (hclean : ∀ s, V s → s q = false ∧ s y = false)
    (hsim : ∃ cs : List ℂ, List.Forall₂
      (fun b c => ∃ m : List Bool, m.length = ECDSAAdd.measurementCount P ∧
        ∀ st : ECDSAAdd.State, V st.basis →
          b.kraus (Bridge.signedKet st) = c • Bridge.signedKet (ECDSAAdd.run P m st))
      (p.instantiate read h).run cs ∧ (cs.map Complex.normSq).sum = 1) :
    CatLitSim y ((compileLower q y p start records).program.instantiate read h') P V := by
  obtain ⟨cs, hal, hmass⟩ := hsim
  obtain ⟨cs', hal', hmass'⟩ := compileLower_lift_raw q y p start records read h h' hmap hwf hq hy hqy
    (fun b c => ∃ m : List Bool, m.length = ECDSAAdd.measurementCount P ∧
      ∀ st : ECDSAAdd.State, V st.basis →
        b.kraus (Bridge.signedKet st) = c • Bridge.signedKet (ECDSAAdd.run P m st)) cs hal
  refine ⟨cs', ?_, hmass'.trans hmass⟩
  refine List.Forall₂.imp ?_ hal'
  intro b' c' ⟨b, c, α, ⟨m, lm, hb⟩, hc', hlift⟩
  refine ⟨m, lm, fun st hst => ?_⟩
  have hsup : SupportedOn (fun s => s q = false ∧ s y = false) (Bridge.signedKet st) := by
    intro s hs
    apply supportedOn_ket (fun s => s q = false ∧ s y = false) st.basis (hclean st.basis hst) s
    simp only [Bridge.signedKet, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hs
    exact right_ne_zero_of_mul hs
  rw [hlift _ hsup, hb st hst, map_smul, smul_smul, hc']


theorem catLitSim_seq {y : Wire} {C₁ C₂ : AdaptiveCircuit} {P₁ P₂ : ECDSAAdd.Program}
    {V₁ V₂ : BasisState → Prop}
    (h1 : CatLitSim y C₁ P₁ V₁) (h2 : CatLitSim y C₂ P₂ V₂)
    (hstep : ∀ st m, V₁ st.basis → m.length = ECDSAAdd.measurementCount P₁ → V₂ (ECDSAAdd.run P₁ m st).basis) :
    CatLitSim y (C₁.seq C₂) (P₁ ++ P₂) V₁ := by
  obtain ⟨c1, a1, m1⟩ := h1
  obtain ⟨c2, a2, m2⟩ := h2
  refine ⟨coherentSeqCoefficients c1 c2, ?_, by rw [WEX.simulationCoefficients_mass, m1, m2]; norm_num⟩
  rw [AdaptiveCircuit.run_seq]
  apply WEX.simulationAligned_seq a1 a2
  intro b1 k1 b2 k2 ⟨m₁, lm₁, hb1⟩ ⟨m₂, lm₂, hb2⟩
  refine ⟨m₁ ++ m₂, by rw [List.length_append, ECDSAAdd.measurementCount_append, lm₁, lm₂], fun st hst => ?_⟩
  change b2.kraus (b1.kraus (Prep y (Bridge.signedKet st))) = _
  rw [hb1 st hst, map_smul, hb2 _ (hstep st m₁ hst lm₁), smul_smul,
    WEX.run_append_records P₁ P₂ m₁ m₂ st lm₁, mul_comm k1 k2]

/-! #### Zero-T catalyst move (`swapCircuit`, `flipSwap`) and clean-target 4-T AND / `majorityCat` -/

/-- 3-CNOT wire swap (0 T-gates, 0 measurements) moving `|S⟩` between two clean `|0⟩` wires. -/
def swapCircuit (y₁ y₂ : Wire) : Circuit := [.CX y₁ y₂, .CX y₂ y₁, .CX y₁ y₂]

theorem swapCircuit_wellFormed (y₁ y₂ : Wire) (hne : y₁ ≠ y₂) : CircuitWellFormed (swapCircuit y₁ y₂) := by
  simp [swapCircuit, CircuitWellFormed, Gate.WellFormed, hne, hne.symm]

theorem swapCircuit_tCount (y₁ y₂ : Wire) : ShorECDLP.tCount (swapCircuit y₁ y₂) = 0 := rfl

theorem swapCircuit_length (y₁ y₂ : Wire) : (swapCircuit y₁ y₂).length = 3 := rfl

theorem swapCircuit_wires (y₁ y₂ : Wire) : circuitWires (swapCircuit y₁ y₂) ⊆ [y₁, y₂] := by
  intro w hw; simp [swapCircuit, circuitWires, gateWires] at hw ⊢; tauto

theorem swapCircuit_ket (y₁ y₂ : Wire) (hne : y₁ ≠ y₂) (s : BasisState) :
    Quantum.run (swapCircuit y₁ y₂) (ket s) = ket (s[y₁ ↦ s y₂][y₂ ↦ s y₁]) := by
  have he : s[y₂ ↦ s y₂ ^^ s y₁][y₁ ↦ s y₁ ^^ (s y₂ ^^ s y₁)][y₂ ↦ (s y₂ ^^ s y₁) ^^ (s y₁ ^^ (s y₂ ^^ s y₁))] =
      s[y₁ ↦ s y₂][y₂ ↦ s y₁] := by
    funext w
    by_cases h1 : w = y₁
    · subst h1; simp [upd, hne, Bool.xor_assoc, Bool.xor_left_comm]
    · by_cases h2 : w = y₂
      · subst h2; simp [upd, hne.symm, Bool.xor_assoc, Bool.xor_left_comm]
      · simp [upd, h1, h2]
  simp only [swapCircuit, Quantum.run_cons, Quantum.run_nil, LinearMap.id_coe, id_eq,
    applyGate_CX_ket, upd_same, upd_other _ _ _ hne, upd_other _ _ _ hne.symm, he]

theorem swapCircuit_prep_ket (y₁ y₂ : Wire) (hne : y₁ ≠ y₂) (s : BasisState)
    (h1 : s y₁ = false) (h2 : s y₂ = false) :
    Quantum.run (swapCircuit y₁ y₂) (Prep y₁ (ket s)) = Prep y₂ (ket s) := by
  have h1s : s[y₁ ↦ false] = s := by funext w; by_cases hw : w = y₁ <;> simp [upd, hw, h1]
  have h2s : s[y₂ ↦ false] = s := by funext w; by_cases hw : w = y₂ <;> simp [upd, hw, h2]
  have hsw0 : s[y₁ ↦ s y₂][y₂ ↦ s y₁] = s := by
    funext w; by_cases hw1 : w = y₁
    · subst hw1; simp [upd, hne, h1, h2]
    · by_cases hw2 : w = y₂
      · subst hw2; simp [upd, hne.symm, h1, h2]
      · simp [upd, hw1, hw2]
  have hsw1 : s[y₁ ↦ true][y₁ ↦ s[y₁ ↦ true] y₂][y₂ ↦ true] = s[y₂ ↦ true] := by
    funext w; by_cases hw1 : w = y₁
    · subst hw1; simp [upd, hne, hne.symm, h1, h2]
    · by_cases hw2 : w = y₂
      · subst hw2; simp [upd, hne.symm, h1, h2]
      · simp [upd, hw1, hw2]
  simp only [Prep, Catalyst.prepare, Quantum.run_cons, Quantum.run_nil, LinearMap.id_coe, id_eq,
    applyGate_H_ket, map_smul, map_add, applyGate_P_ket, upd_same, h1, h2, h1s, h2s,
    Bool.false_eq_true, if_false, if_true, one_smul, swapCircuit_ket y₁ y₂ hne, hsw0, hsw1]


/-- Clean-target 4-T AND using catalyst `y` (0 scratch wire, 0 measurements!). -/
def andComputeCat (y a b c : Wire) : Circuit :=
  [.H c] ++ AndGadget.parityPhase a b c ++ [.H c] ++ Catalyst.kick c y

theorem andComputeCat_tCount (y a b c : Wire) : ShorECDLP.tCount (andComputeCat y a b c) = 4 := by
  rw [andComputeCat, ShorECDLP.tCount_append, ShorECDLP.tCount_append, ShorECDLP.tCount_append,
    parityPhase_tCount]
  rfl

theorem andComputeCat_length (y a b c : Wire) : (andComputeCat y a b c).length = 18 := rfl

theorem andComputeCat_wellFormed (y a b c : Wire) (hac : a ≠ c) (hbc : b ≠ c) (hcy : c ≠ y) :
    CircuitWellFormed (andComputeCat y a b c) := by
  rw [andComputeCat, circuitWellFormed_append, circuitWellFormed_append, circuitWellFormed_append]
  refine ⟨⟨⟨by simp [CircuitWellFormed, Gate.WellFormed],
    parityPhase_wellFormed a b c hac hbc⟩,
    by simp [CircuitWellFormed, Gate.WellFormed]⟩,
    by simp [Catalyst.kick, controlledZ, CircuitWellFormed, Gate.WellFormed, hcy]⟩

theorem andComputeCat_wires (y a b c : Wire) : circuitWires (andComputeCat y a b c) ⊆ [y, a, b, c] := by
  intro w hw
  simp only [andComputeCat, circuitWires_append, List.mem_append] at hw
  rcases hw with ((h | h) | h) | h
  · simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
      List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp
  · have h' := parityPhase_wires a b c h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢
    tauto
  · simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
      List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp
  · simp only [Catalyst.kick, controlledZ, circuitWires, List.cons_append, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, gateWires, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto

theorem andComputeCat_removed18 (y a b c : Wire) :
    ((andComputeCat y a b c).map (fun g => (largePhase 21 g).toNat)).sum = 0 := by
  simp only [andComputeCat, List.map_append, List.sum_append, parityPhase_removed18]
  rfl

theorem andComputeCat_prep_ket (y a b c : Wire)
    (hac : a ≠ c) (hbc : b ≠ c) (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (s : BasisState) (hc : s c = false) (hy : s y = false) :
    Quantum.run (andComputeCat y a b c) (Prep y (ket s)) = Prep y (ket (s[c ↦ s a && s b])) := by
  let pre : Circuit := [.H c] ++ AndGadget.parityPhase a b c ++ [.H c]
  have hy_pre : y ∉ circuitWires pre := by
    intro hm
    simp only [pre, circuitWires_append, List.mem_append] at hm
    rcases hm with (h | h) | h
    · simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
        List.mem_cons, List.not_mem_nil, or_false] at h
      exact hyc h
    · have h' := parityPhase_wires a b c h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl <;> first | exact hya rfl | exact hyb rfl | exact hyc rfl
    · simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
        List.mem_cons, List.not_mem_nil, or_false] at h
      exact hyc h
  have hpre_sup : SupportedOn (fun t => t y = false) (Quantum.run pre (ket s)) :=
    circuit_frame y pre hy_pre (ket s) (supportedOn_ket _ _ hy)
  have hrun : Quantum.run (andComputeCat y a b c) (Prep y (ket s)) =
      Quantum.run (Catalyst.kick c y) (Quantum.run pre (Prep y (ket s))) := by
    simp only [andComputeCat, pre, Quantum.run_append]
  rw [hrun, prep_circuit y pre hy_pre, Catalyst.kick_supported c y hyc.symm _ hpre_sup]
  have hand : applyGate (.P .forward 2 c) (Quantum.run pre (ket s)) = Quantum.run (AndGadget.andCompute a b c) (ket s) := by
    simp only [AndGadget.andCompute, pre, Quantum.run_append, Quantum.run_cons, Quantum.run_nil,
      LinearMap.id_coe, id_eq]
  rw [hand, AndGadget.andCompute_ket a b c hac hbc s hc]

/-- Clean-target 4-T `majority` using catalyst `y` (0 scratch wire, 0 measurements!). -/
def majorityCat (y a b cin c : Wire) : Circuit :=
  [.CX a b, .CX a cin] ++ andComputeCat y b cin c ++ [.CX a c, .CX a cin, .CX a b]

theorem majorityCat_tCount (y a b cin c : Wire) : ShorECDLP.tCount (majorityCat y a b cin c) = 4 := by
  rw [majorityCat, ShorECDLP.tCount_append, ShorECDLP.tCount_append, andComputeCat_tCount]; rfl

theorem majorityCat_length (y a b cin c : Wire) : (majorityCat y a b cin c).length = 23 := by
  simp [majorityCat, andComputeCat_length]

theorem majorityCat_wellFormed (y a b cin c : Wire) (hnd : [y, a, b, cin, c].Nodup) :
    CircuitWellFormed (majorityCat y a b cin c) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hya, hyb, hyi, hyc⟩, ⟨hab, hai, hac⟩, ⟨hbi, hbc⟩, hic⟩ := hnd
  rw [majorityCat, circuitWellFormed_append, circuitWellFormed_append]
  refine ⟨⟨by simp [CircuitWellFormed, Gate.WellFormed, hab, hai],
    andComputeCat_wellFormed y b cin c hbc hic (Ne.symm hyc)⟩,
    by simp [CircuitWellFormed, Gate.WellFormed, hac, hai, hab]⟩

theorem majorityCat_wires (y a b cin c : Wire) :
    circuitWires (majorityCat y a b cin c) ⊆ [y, a, b, cin, c] := by
  intro w hw
  simp only [majorityCat, circuitWires, List.flatMap_append, List.mem_append] at hw
  rcases hw with (h | h) | h
  · simp [gateWires, List.mem_cons] at h ⊢; tauto
  · have h' := andComputeCat_wires y b cin c h; simp [List.mem_cons] at h' ⊢; tauto
  · simp [gateWires, List.mem_cons] at h ⊢; tauto

theorem majorityCat_removed18 (y a b cin c : Wire) :
    ((majorityCat y a b cin c).map (fun g => (largePhase 21 g).toNat)).sum = 0 := by
  simp only [majorityCat, List.map_append, List.sum_append, andComputeCat_removed18]; rfl

theorem majorityCat_prep_ket (y a b cin c : Wire) (hnd : [y, a, b, cin, c].Nodup)
    (s : BasisState) (hc : s c = false) (hy : s y = false) :
    Quantum.run (majorityCat y a b cin c) (Prep y (ket s)) =
      Prep y (ket (s[c ↦ ECDSAAdd.Arithmetic.carryBit (s a) (s b) (s cin)])) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hya, hyb, hyi, hyc⟩, ⟨hab, hai, hac⟩, ⟨hbi, hbc⟩, hic⟩ := hnd
  let c1 : Circuit := [.CX a b, .CX a cin]
  let c2 : Circuit := [.CX a c, .CX a cin, .CX a b]
  have hy1 : y ∉ circuitWires c1 := by simp [c1, circuitWires, gateWires, hya, hyb, hyi]
  have hy2 : y ∉ circuitWires c2 := by simp [c2, circuitWires, gateWires, hya, hyb, hyi, hyc]
  rw [majorityCat, Quantum.run_append, Quantum.run_append, prep_circuit y c1 hy1]
  have h1 : Quantum.run c1 (ket s) = ket (s[b ↦ s b ^^ s a][cin ↦ s cin ^^ s a]) := by
    simp only [c1, Quantum.run_cons, Quantum.run_nil, LinearMap.id_coe, id_eq,
      applyGate_CX_ket, upd_other _ _ _ hab, upd_other _ _ _ (Ne.symm hbi)]
  rw [h1, andComputeCat_prep_ket y b cin c hbc hic hyb hyi hyc _
    (by simp [upd, Ne.symm hic, Ne.symm hbc, hc]) (by simp [upd, hyi, hyb, hy]),
    prep_circuit y c2 hy2]
  let s1 := s[b ↦ s b ^^ s a][cin ↦ s cin ^^ s a]
  have hs1b : s1 b = (s b ^^ s a) := by simp [s1, upd, hbi]
  have hs1i : s1 cin = (s cin ^^ s a) := by simp [s1, upd]
  have hs1a : s1 a = s a := by simp [s1, upd, hai, hab]
  have h2 : Quantum.run c2 (ket (s1[c ↦ s1 b && s1 cin])) =
      ket (s[c ↦ ECDSAAdd.Arithmetic.carryBit (s a) (s b) (s cin)]) := by
    rw [hs1b, hs1i]
    let v : Bool := (s b ^^ s a) && (s cin ^^ s a)
    let s2 : BasisState := s1[c ↦ v]
    have hs2a : s2 a = s a := by simp [s2, upd, hac, hs1a]
    have hs2b : s2 b = (s b ^^ s a) := by simp [s2, upd, hbc, hs1b]
    have hs2i : s2 cin = (s cin ^^ s a) := by simp [s2, upd, hic, hs1i]
    have hs2c : s2 c = v := by simp [s2, upd]
    have hrun2 : Quantum.run c2 (ket s2) =
        ket (s2[c ↦ v ^^ s a][cin ↦ (s cin ^^ s a) ^^ s a][b ↦ (s b ^^ s a) ^^ s a]) := by
      simp only [c2, Quantum.run_cons, Quantum.run_nil, LinearMap.id_coe, id_eq, applyGate_CX_ket,
        upd_other _ _ _ hac, upd_other _ _ _ hai, upd_other _ _ _ hic, upd_other _ _ _ hbc,
        upd_other _ _ _ hbi, hs2a, hs2b, hs2i, hs2c]
    rw [hrun2]
    congr 1
    funext w
    by_cases hwc : w = c
    · rw [hwc]; simp only [upd, Ne.symm hbc, Ne.symm hic, if_true, if_false, v, ECDSAAdd.Arithmetic.carryBit]
      cases s a <;> cases s b <;> cases s cin <;> rfl
    · by_cases hwi : w = cin
      · rw [hwi]; simp only [upd, Ne.symm hbi, hic, if_true, if_false, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · by_cases hwb : w = b
        · rw [hwb]; simp only [upd, hbc, if_true, if_false, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · simp [s2, s1, upd, hwc, hwi, hwb]
  exact congrArg (Prep y) h2

/-! #### Generalized injective wire renaming (`mapStraight`) via `relabelStraight` -/

def mapGate (f : Wire → Wire) : Gate → Gate
  | .X t => .X (f t)
  | .H t => .H (f t)
  | .CX a b => .CX (f a) (f b)
  | .CCX a b t => .CCX (f a) (f b) (f t)
  | .P d k t => .P d k (f t)

def mapStraight {n s e : Nat} (f : Wire → Wire) : Straight n s e → Straight n s e
  | .done => .done
  | .gate (.literal g) p => .gate (.literal (mapGate f g)) (mapStraight f p)
  | .gate (.whenBit r v g) p => .gate (.whenBit r v (mapGate f g)) (mapStraight f p)
  | .recordGate i v g p => .recordGate i v (mapGate f g) (mapStraight f p)
  | .measure w p => .measure (f w) (mapStraight f p)


theorem mapStraight_eq_relabel {n s e : Nat} (f : Wire → Wire) (eqv : Wire ≃ Wire)
    (p : Straight n s e) (h : ∀ w ∈ ChallengeMigration.straightWires p, f w = eqv w) :
    mapStraight f p = relabelStraight eqv p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [ChallengeMigration.straightWires, templateGateWires, List.mem_append] at h
      have hg : mapGate f g = g.relabel eqv := by
        cases g <;> simp only [mapGate, Gate.relabel, gateWires, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        · rw [h _ (Or.inl rfl)]
        · rw [h _ (Or.inl rfl)]
        · rw [h _ (Or.inl (Or.inl rfl)), h _ (Or.inl (Or.inr rfl))]
        · rw [h _ (Or.inl (Or.inl rfl)), h _ (Or.inl (Or.inr (Or.inl rfl))), h _ (Or.inl (Or.inr (Or.inr rfl)))]
        · rw [h _ (Or.inl rfl)]
      simp only [mapStraight, relabelStraight, relabelTemplateGate, hg, ih (fun w hw => h w (Or.inr hw))]
    | whenBit r v g =>
      simp only [ChallengeMigration.straightWires, templateGateWires, List.mem_append] at h
      have hg : mapGate f g = g.relabel eqv := by
        cases g <;> simp only [mapGate, Gate.relabel, gateWires, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        · rw [h _ (Or.inl rfl)]
        · rw [h _ (Or.inl rfl)]
        · rw [h _ (Or.inl (Or.inl rfl)), h _ (Or.inl (Or.inr rfl))]
        · rw [h _ (Or.inl (Or.inl rfl)), h _ (Or.inl (Or.inr (Or.inl rfl))), h _ (Or.inl (Or.inr (Or.inr rfl)))]
        · rw [h _ (Or.inl rfl)]
      simp only [mapStraight, relabelStraight, relabelTemplateGate, hg, ih (fun w hw => h w (Or.inr hw))]
  | recordGate i v g p ih =>
    simp only [ChallengeMigration.straightWires, List.mem_append] at h
    have hg : mapGate f g = g.relabel eqv := by
      cases g <;> simp only [mapGate, Gate.relabel, gateWires, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      · rw [h _ (Or.inl rfl)]
      · rw [h _ (Or.inl rfl)]
      · rw [h _ (Or.inl (Or.inl rfl)), h _ (Or.inl (Or.inr rfl))]
      · rw [h _ (Or.inl (Or.inl rfl)), h _ (Or.inl (Or.inr (Or.inl rfl))), h _ (Or.inl (Or.inr (Or.inr rfl)))]
      · rw [h _ (Or.inl rfl)]
    simp only [mapStraight, relabelStraight, hg, ih (fun w hw => h w (Or.inr hw))]
  | measure w p ih =>
    simp only [ChallengeMigration.straightWires, List.mem_cons] at h
    simp only [mapStraight, relabelStraight, h w (Or.inl rfl), ih (fun u hu => h u (Or.inr hu))]

theorem mapStraight_slots {n s e : Nat} (f : Wire → Wire) (p : Straight n s e) :
    (mapStraight f p).gateSlots = p.gateSlots := by
  induction p with
  | done => rfl
  | gate g p ih => cases g <;> simp [mapStraight, Straight.gateSlots, ih]
  | recordGate i v g p ih => simp [mapStraight, Straight.gateSlots, ih]
  | measure w p ih => simp [mapStraight, Straight.gateSlots, ih]

theorem mapStraight_removed {n s e : Nat} (cutoff : Nat) (f : Wire → Wire) (p : Straight n s e) :
    removed cutoff (mapStraight f p) = removed cutoff p := by
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g => cases g <;> simp [mapStraight, mapGate, largePhase, removed, ih]
    | whenBit r v g => cases g <;> simp [mapStraight, mapGate, largePhase, removed, ih]
  | recordGate i v g p ih => cases g <;> simp [mapStraight, mapGate, largePhase, removed, ih]
  | measure w p ih => simp [mapStraight, removed, ih]

theorem mapStraight_tCount {n s e : Nat} (f : Wire → Wire) (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((mapStraight f p).instantiate read h).tCount = (p.instantiate read h).tCount := by
  have ht (g : Gate) : tCost (mapGate f g) = tCost g := by cases g <;> rfl
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g with
    | literal g =>
      simp only [mapStraight, Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
        ShorECDLP.tCount, List.map_singleton, List.sum_singleton, ht, ih]
    | whenBit r v g =>
      by_cases hr : read r = v
      · simp only [mapStraight, Straight.instantiate, TemplateGate.instantiate, hr, if_true,
          AdaptiveCircuit.tCount, ShorECDLP.tCount, List.map_singleton, List.sum_singleton, ht, ih]
      · simp only [mapStraight, Straight.instantiate, TemplateGate.instantiate, hr, if_false,
          AdaptiveCircuit.tCount, ShorECDLP.tCount, List.map_nil, List.sum_nil, ih]
  | recordGate i v g p ih =>
    by_cases hr : h i = v
    · simp only [mapStraight, Straight.instantiate, hr, if_true, AdaptiveCircuit.tCount,
        ShorECDLP.tCount, List.map_singleton, List.sum_singleton, ht, ih]
    · simp only [mapStraight, Straight.instantiate, hr, if_false, AdaptiveCircuit.tCount,
        ShorECDLP.tCount, List.map_nil, List.sum_nil, ih]
  | measure w p ih =>
    simp only [mapStraight, Straight.instantiate, AdaptiveCircuit.tCount, ih]

theorem mapStraight_wires {n s e : Nat} (f : Wire → Wire) (p : Straight n s e) :
    ChallengeMigration.straightWires (mapStraight f p) = (ChallengeMigration.straightWires p).map f := by
  have hw (g : Gate) : gateWires (mapGate f g) = (gateWires g).map f := by cases g <;> rfl
  induction p with
  | done => rfl
  | gate g p ih =>
    cases g <;> simp [mapStraight, ChallengeMigration.straightWires, templateGateWires, hw, ih, List.map_append]
  | recordGate i v g p ih =>
    simp [mapStraight, ChallengeMigration.straightWires, hw, ih, List.map_append]
  | measure w p ih =>
    simp [mapStraight, ChallengeMigration.straightWires, ih]

theorem mapStraight_wellFormed {n s e : Nat} (f : Wire → Wire) (p : Straight n s e)
    (hinj : ∀ a ∈ ChallengeMigration.straightWires p, ∀ b ∈ ChallengeMigration.straightWires p, f a = f b → a = b)
    (hp : p.WellFormed) : (mapStraight f p).WellFormed := by
  have hgw (g : Gate) (hg : g.WellFormed) (hi : ∀ a ∈ gateWires g, ∀ b ∈ gateWires g, f a = f b → a = b) :
      (mapGate f g).WellFormed := by
    cases g with
    | X _ | H _ | P _ _ _ => trivial
    | CX a b => exact fun e => hg (hi a (by simp [gateWires]) b (by simp [gateWires]) e)
    | CCX a b t =>
      exact ⟨fun e => hg.1 (hi a (by simp [gateWires]) b (by simp [gateWires]) e),
        fun e => hg.2.1 (hi a (by simp [gateWires]) t (by simp [gateWires]) e),
        fun e => hg.2.2 (hi b (by simp [gateWires]) t (by simp [gateWires]) e)⟩
  induction p with
  | done => trivial
  | gate g p ih =>
    cases g with
    | literal g =>
      exact ⟨hgw g hp.1 (fun a ha b hb => hinj a (by simp [ChallengeMigration.straightWires, templateGateWires, ha])
          b (by simp [ChallengeMigration.straightWires, templateGateWires, hb])),
        ih (fun a ha b hb => hinj a (by simp [ChallengeMigration.straightWires, templateGateWires, ha])
          b (by simp [ChallengeMigration.straightWires, templateGateWires, hb])) hp.2⟩
    | whenBit r v g =>
      exact ⟨hgw g hp.1 (fun a ha b hb => hinj a (by simp [ChallengeMigration.straightWires, templateGateWires, ha])
          b (by simp [ChallengeMigration.straightWires, templateGateWires, hb])),
        ih (fun a ha b hb => hinj a (by simp [ChallengeMigration.straightWires, templateGateWires, ha])
          b (by simp [ChallengeMigration.straightWires, templateGateWires, hb])) hp.2⟩
  | recordGate i v g p ih =>
    exact ⟨hgw g hp.1 (fun a ha b hb => hinj a (by simp [ChallengeMigration.straightWires, ha])
        b (by simp [ChallengeMigration.straightWires, hb])),
      ih (fun a ha b hb => hinj a (by simp [ChallengeMigration.straightWires, ha])
        b (by simp [ChallengeMigration.straightWires, hb])) hp.2⟩
  | measure w p ih =>
    exact ih (fun a ha b hb => hinj a (by simp [ChallengeMigration.straightWires, ha])
      b (by simp [ChallengeMigration.straightWires, hb])) hp

/-- Extend any injection on a finite set `S : Finset Wire` to a bijection `Wire ≃ Wire`. -/
theorem extend_finset_inj (S : Finset Wire) (f : Wire → Wire)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    ∃ e : Wire ≃ Wire, ∀ w ∈ S, e w = f w := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl Wire, fun _ h => by simp at h⟩
  | @insert a s ha ih =>
    obtain ⟨e, he⟩ := ih (fun x hx y hy => hinj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    let b := f a
    have hb : b ∉ s.image f := by
      intro hm
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hm
      exact ha (hinj x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) hfx ▸ hx)
    have hnea : ∀ x ∈ s, e x ≠ b := fun x hx h => hb (Finset.mem_image.mpr ⟨x, hx, (he x hx).symm.trans h⟩)
    refine ⟨e.trans (Equiv.swap (e a) b), fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp [b]
    · have h1 : e w ≠ e a := fun h => ha (e.injective h ▸ hw)
      have h2 : e w ≠ b := hnea w hw
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, he w hw]

theorem relabelState_prep (e : Wire ≃ Wire) (y : Wire) (psi : State) :
    relabelState e (Prep y psi) = Prep (e y) (relabelState e psi) := by
  simpa [Prep, Catalyst.prepare, Gate.relabel] using (Quantum.run_relabel e (Catalyst.prepare y) psi).symm

theorem relabelState_signedKet (e : Wire ≃ Wire) (st : ECDSAAdd.State) :
    relabelState e (Bridge.signedKet st) = Bridge.signedKet ⟨st.phase, relabelBasis e st.basis⟩ := by
  cases hph : st.phase <;> simp [Bridge.signedKet, hph, map_smul, relabelState_ket]

theorem relabelStraight_catLitSim {n s t : Nat} (e : Wire ≃ Wire) (y : Wire)
    (p : Straight n s t) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (P : ECDSAAdd.Program) (V : BasisState → Prop)
    (hsim : CatLitSim y (p.instantiate read h) P V) :
    CatLitSim (e y) ((relabelStraight e p).instantiate read h) (ECDSAAdd.renameProgram e P)
      (fun bs => V (relabelBasis e.symm bs)) := by
  obtain ⟨cs, hal, hmass⟩ := hsim
  refine ⟨cs, ?_, hmass⟩
  rw [relabelStraight_instantiate, AdaptiveCircuit.run_relabel, forall₂_map_left]
  refine List.Forall₂.imp ?_ hal
  intro br c ⟨m, lm, hb⟩
  refine ⟨m, by rw [lm, (ECDSAAdd.renameProgram_counts e P).2], fun st hst => ?_⟩
  change relabelState e (br.kraus (relabelState e.symm (Prep (e y) (Bridge.signedKet st)))) = _
  have h1 : relabelState e.symm (Prep (e y) (Bridge.signedKet st)) =
      Prep y (Bridge.signedKet ⟨st.phase, relabelBasis e.symm st.basis⟩) := by
    rw [relabelState_prep, Equiv.symm_apply_apply, relabelState_signedKet]
  rw [h1, hb ⟨st.phase, relabelBasis e.symm st.basis⟩ hst, map_smul, relabelState_prep, relabelState_signedKet]
  congr 3
  have hpull : ECDSAAdd.pullState e st = ⟨st.phase, relabelBasis e.symm st.basis⟩ := by
    apply ECDSAAdd.State.extensionality
    · rfl
    · funext w; simp [ECDSAAdd.pullState, relabelBasis, Equiv.symm_symm]
  have hren := ECDSAAdd.run_rename e e.injective P m st
  rw [hpull] at hren
  apply ECDSAAdd.State.extensionality
  · exact (congrArg ECDSAAdd.State.phase hren).symm
  · funext w
    have := congrFun (congrArg ECDSAAdd.State.basis hren) (e.symm w)
    simpa [ECDSAAdd.pullState, relabelBasis] using this.symm

theorem mapStraight_catLitSim {n s t : Nat} (f : Wire → Wire) (y : Wire) (S : Finset Wire)
    (p : Straight n s t) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (P : ECDSAAdd.Program) (V : BasisState → Prop)
    (hpS : ∀ w ∈ ChallengeMigration.straightWires p, w ∈ S)
    (hPS : ECDSAAdd.wires P ⊆ S) (hyS : y ∈ S)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hsim : CatLitSim y (p.instantiate read h) P V) :
    CatLitSim (f y) ((mapStraight f p).instantiate read h) (ECDSAAdd.renameProgram f P)
      (fun bs => ∀ bs0 : BasisState, (∀ w ∈ S, bs0 w = bs (f w)) → V bs0) := by
  obtain ⟨e, he⟩ := extend_finset_inj S f hinj
  have hmp : mapStraight f p = relabelStraight e p :=
    mapStraight_eq_relabel f e p (fun w hw => (he w (hpS w hw)).symm)
  have hren : ECDSAAdd.renameProgram f P = ECDSAAdd.renameProgram e P := by
    have hgo (Q : ECDSAAdd.Program) (hQS : ECDSAAdd.wires Q ⊆ S) :
        ECDSAAdd.renameProgram f Q = ECDSAAdd.renameProgram e Q := by
      induction Q with
      | nil => rfl
      | cons i Q ih =>
        have hi : ECDSAAdd.Instr.wires i ⊆ S := Finset.Subset.trans Finset.subset_union_left hQS
        have hQ : ECDSAAdd.wires Q ⊆ S := Finset.Subset.trans Finset.subset_union_right hQS
        change ECDSAAdd.renameInstr f i :: ECDSAAdd.renameProgram f Q =
          ECDSAAdd.renameInstr e i :: ECDSAAdd.renameProgram e Q
        rw [ih hQ]
        congr 1
        cases i with
        | X a =>
          simp only [ECDSAAdd.renameInstr]
          rw [he a (hi (by simp [ECDSAAdd.Instr.wires]))]
        | CX a b =>
          simp only [ECDSAAdd.renameInstr]
          rw [he a (hi (by simp [ECDSAAdd.Instr.wires])), he b (hi (by simp [ECDSAAdd.Instr.wires]))]
        | CCX a b c =>
          simp only [ECDSAAdd.renameInstr]
          rw [he a (hi (by simp [ECDSAAdd.Instr.wires])), he b (hi (by simp [ECDSAAdd.Instr.wires])),
            he c (hi (by simp [ECDSAAdd.Instr.wires]))]
        | measureX a c0 c1 =>
          have hcorr (cs : List ECDSAAdd.Correction) (hcs : ECDSAAdd.correctionWires cs ⊆ S) :
              cs.map (ECDSAAdd.renameCorrection f) = cs.map (ECDSAAdd.renameCorrection e) := by
            induction cs with
            | nil => rfl
            | cons c cs ihc =>
              have hc : (match c with | .Z u => {u} | .CZ u v => {u, v}) ⊆ S := by
                cases c <;> exact Finset.Subset.trans Finset.subset_union_left hcs
              have hrest : ECDSAAdd.correctionWires cs ⊆ S := by
                cases c <;> exact Finset.Subset.trans Finset.subset_union_right hcs
              simp only [List.map_cons, ihc hrest]
              congr 1
              cases c with
              | Z u =>
                simp only [ECDSAAdd.renameCorrection]
                rw [he u (hc (by simp))]
              | CZ u v =>
                simp only [ECDSAAdd.renameCorrection]
                rw [he u (hc (by simp)), he v (hc (by simp))]
          simp only [ECDSAAdd.renameInstr]
          rw [he a (hi (by simp [ECDSAAdd.Instr.wires])),
            hcorr c0 (Finset.Subset.trans (by intro w hw; simp [ECDSAAdd.Instr.wires, hw]) hi),
            hcorr c1 (Finset.Subset.trans (by intro w hw; simp [ECDSAAdd.Instr.wires, hw]) hi)]
    exact hgo P hPS
  rw [hmp, hren, ← he y hyS]
  obtain ⟨cs, hal, hmass⟩ := relabelStraight_catLitSim e y p read h P V hsim
  refine ⟨cs, ?_, hmass⟩
  refine List.Forall₂.imp ?_ hal
  intro br c ⟨m, lm, hb⟩
  exact ⟨m, lm, fun st hst => hb st (hst (relabelBasis e.symm st.basis) (fun w hw => by
    simp [relabelBasis, he w hw]))⟩

end
end ShorECDLP.Entrant.LocalFour
end

section
namespace ShorECDLP.Entrant.LocalFour
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

attribute [local irreducible] Quantum.run Quantum.applyGate Quantum.ket

/-! #### `LocalFour` extensions: `flipSwap`, `fresh_prep_comm`, `Indep`, `CatProg` -/

theorem swapCircuit_removed18 (y₁ y₂ : Wire) :
    ((swapCircuit y₁ y₂).map (fun g => (largePhase 21 g).toNat)).sum = 0 := rfl

def flipSwapCircuit (y w : Wire) : Circuit := [.X w] ++ swapCircuit y w

def unflipSwapCircuit (y w : Wire) : Circuit := swapCircuit w y ++ [.X w]

theorem flipSwapCircuit_wellFormed (y w : Wire) (hne : y ≠ w) : CircuitWellFormed (flipSwapCircuit y w) := by
  rw [flipSwapCircuit, circuitWellFormed_append]
  exact ⟨by simp [CircuitWellFormed, Gate.WellFormed], swapCircuit_wellFormed y w hne⟩

theorem unflipSwapCircuit_wellFormed (y w : Wire) (hne : y ≠ w) : CircuitWellFormed (unflipSwapCircuit y w) := by
  rw [unflipSwapCircuit, circuitWellFormed_append]
  exact ⟨swapCircuit_wellFormed w y hne.symm, by simp [CircuitWellFormed, Gate.WellFormed]⟩

theorem flipSwapCircuit_tCount (y w : Wire) : ShorECDLP.tCount (flipSwapCircuit y w) = 0 := rfl
theorem unflipSwapCircuit_tCount (y w : Wire) : ShorECDLP.tCount (unflipSwapCircuit y w) = 0 := rfl
theorem flipSwapCircuit_length (y w : Wire) : (flipSwapCircuit y w).length = 4 := rfl
theorem unflipSwapCircuit_length (y w : Wire) : (unflipSwapCircuit y w).length = 4 := rfl
theorem flipSwapCircuit_removed18 (y w : Wire) :
    ((flipSwapCircuit y w).map (fun g => (largePhase 21 g).toNat)).sum = 0 := rfl
theorem unflipSwapCircuit_removed18 (y w : Wire) :
    ((unflipSwapCircuit y w).map (fun g => (largePhase 21 g).toNat)).sum = 0 := rfl

theorem flipSwapCircuit_wires (y w : Wire) : circuitWires (flipSwapCircuit y w) ⊆ [y, w] := by
  intro u hu; simp [flipSwapCircuit, swapCircuit, circuitWires, gateWires] at hu ⊢; tauto

theorem unflipSwapCircuit_wires (y w : Wire) : circuitWires (unflipSwapCircuit y w) ⊆ [y, w] := by
  intro u hu; simp [unflipSwapCircuit, swapCircuit, circuitWires, gateWires] at hu ⊢; tauto

theorem flipSwapCircuit_prep_ket (y w : Wire) (hne : y ≠ w) (s : BasisState)
    (hy : s y = false) (hw : s w = true) :
    Quantum.run (flipSwapCircuit y w) (Prep y (ket s)) = Prep w (ket (s[w ↦ false])) := by
  have hyw : y ∉ circuitWires ([.X w] : Circuit) := by simp [circuitWires, gateWires, hne]
  rw [flipSwapCircuit, Quantum.run_append, prep_circuit y _ hyw, Quantum.run_singleton,
    applyGate_X_ket, hw]
  exact swapCircuit_prep_ket y w hne _ (by simp [upd, hne, hy]) (by simp [upd])

theorem unflipSwapCircuit_prep_ket (y w : Wire) (hne : y ≠ w) (s : BasisState)
    (hy : s y = false) (hw : s w = false) :
    Quantum.run (unflipSwapCircuit y w) (Prep w (ket s)) = Prep y (ket (s[w ↦ true])) := by
  have hyw : y ∉ circuitWires ([.X w] : Circuit) := by simp [circuitWires, gateWires, hne]
  rw [unflipSwapCircuit, Quantum.run_append, swapCircuit_prep_ket w y hne.symm s hw hy,
    prep_circuit y _ hyw, Quantum.run_singleton, applyGate_X_ket, hw]
  rfl

private def preBranchExt (outcome : Option Bool) (before : State →ₗ[ℂ] State) (b : InstrumentBranch) :
    InstrumentBranch :=
  ⟨outcome.toList ++ b.history, b.kraus.comp before⟩

private theorem upd_swap_ext (s : BasisState) (a b : Wire) (ha : a ≠ b) (x y : Bool) :
    s[a ↦ x][b ↦ y] = s[b ↦ y][a ↦ x] := by
  funext w; by_cases hwa : w = a <;> by_cases hwb : w = b <;> simp_all [upd]

theorem fresh_prep_comm {n s e : Nat} (y : Wire) (p : Straight n s e) (hy : Fresh y p)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ∀ b ∈ (p.instantiate read h).run, ∀ psi : State, b.kraus (Prep y psi) = Prep y (b.kraus psi) := by
  induction p with
  | done =>
    intro b hb psi
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_singleton] at hb
    subst hb; rfl
  | gate g next ih =>
    intro b hb psi
    cases g with
    | literal g =>
      change b ∈ ((next.instantiate read h).run.map (preBranchExt none (Quantum.run ([g])))) at hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      dsimp only [preBranchExt]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Quantum.run_singleton, Quantum.run_singleton,
        Catalyst.prepare_gate y g hy.1 psi, ih hy.2 h b' hb']
    | whenBit r v g =>
      change b ∈ ((next.instantiate read h).run.map
        (preBranchExt none (Quantum.run (if read r = v then [g] else [])))) at hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      dsimp only [preBranchExt]
      by_cases hr : read r = v
      · simp only [hr, if_true, LinearMap.comp_apply, Quantum.run_singleton]
        rw [Catalyst.prepare_gate y g hy.1 psi, ih hy.2 h b' hb']
      · simp only [hr, if_false, LinearMap.comp_apply, Quantum.run_nil]
        exact ih hy.2 h b' hb' psi
  | recordGate i v g next ih =>
    intro b hb psi
    change b ∈ ((next.instantiate read h).run.map
      (preBranchExt none (Quantum.run (if h i = v then [g] else [])))) at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    dsimp only [preBranchExt]
    by_cases hr : h i = v
    · simp only [hr, if_true, LinearMap.comp_apply, Quantum.run_singleton]
      rw [Catalyst.prepare_gate y g hy.1 psi, ih hy.2 h b' hb']
    · simp only [hr, if_false, LinearMap.comp_apply, Quantum.run_nil]
      exact ih hy.2 h b' hb' psi
  | measure w next ih =>
    intro b hb psi
    change b ∈ ((next.instantiate read (Fin.lastCases (motive := fun _ => Bool) false h)).run.map
        (preBranchExt (some false) (xResetKraus w false)) ++
      (next.instantiate read (Fin.lastCases (motive := fun _ => Bool) true h)).run.map
        (preBranchExt (some true) (xResetKraus w true))) at hb
    rcases List.mem_append.mp hb with hb | hb <;>
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      dsimp only [preBranchExt]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Catalyst.prepare_reset y w hy.1 _ psi,
        ih hy.2 _ b' hb']

theorem applyGate_X_comm_gate (x : Wire) (g : Gate) (hx : x ∉ gateWires g) (psi : State) :
    applyGate g (applyGate (.X x) psi) = applyGate (.X x) (applyGate g psi) := by
  have hket : ∀ s : BasisState, applyGate g (applyGate (.X x) (ket s)) = applyGate (.X x) (applyGate g (ket s)) := by
    intro s
    cases g with
    | X t =>
      have h : x ≠ t := by simpa [gateWires] using hx
      simp only [applyGate_X_ket, upd_other _ _ _ h, upd_other _ _ _ h.symm, upd_swap_ext _ _ _ h]
    | CX c t =>
      have h : x ≠ c ∧ x ≠ t := by simpa [gateWires] using hx
      simp only [applyGate_X_ket, applyGate_CX_ket, upd_other _ _ _ h.2, upd_other _ _ _ h.1.symm,
        upd_other _ _ _ h.2.symm, upd_swap_ext _ _ _ h.2]
    | CCX a b t =>
      have h : x ≠ a ∧ x ≠ b ∧ x ≠ t := by simpa [gateWires] using hx
      simp only [applyGate_X_ket, applyGate_CCX_ket, upd_other _ _ _ h.2.2, upd_other _ _ _ h.1.symm,
        upd_other _ _ _ h.2.1.symm, upd_other _ _ _ h.2.2.symm, upd_swap_ext _ _ _ h.2.2]
    | P dir k t =>
      have h : x ≠ t := by simpa [gateWires] using hx
      simp only [applyGate_X_ket, applyGate_P_ket, map_smul, upd_other _ _ _ h.symm]
    | H t =>
      have h : x ≠ t := by simpa [gateWires] using hx
      simp only [applyGate_X_ket, applyGate_H_ket, map_add, map_smul, upd_other _ _ _ h,
        upd_other _ _ _ h.symm, upd_swap_ext _ _ _ h]
  induction psi using Finsupp.induction with
  | zero => simp only [map_zero]
  | @single_add s c v _ _ ih =>
    have he : Finsupp.single s c = c • ket s := by simp [ket]
    simp only [map_add, he, map_smul, ih, hket]

theorem applyGate_X_comm_reset (x w : Wire) (hne : x ≠ w) (o : Bool) (psi : State) :
    xResetKraus w o (applyGate (.X x) psi) = applyGate (.X x) (xResetKraus w o psi) := by
  have hket : ∀ s : BasisState, xResetKraus w o (applyGate (.X x) (ket s)) =
      applyGate (.X x) (xResetKraus w o (ket s)) := by
    intro s
    simp only [applyGate_X_ket, xResetKraus_ket, map_smul, upd_other _ _ _ hne,
      upd_other _ _ _ hne.symm, upd_swap_ext _ _ _ hne]
  induction psi using Finsupp.induction with
  | zero => simp only [map_zero]
  | @single_add s c v _ _ ih =>
    have he : Finsupp.single s c = c • ket s := by simp [ket]
    simp only [map_add, he, map_smul, ih, hket]

theorem fresh_x_comm {n s e : Nat} (x : Wire) (p : Straight n s e) (hx : Fresh x p)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ∀ b ∈ (p.instantiate read h).run, ∀ psi : State,
      b.kraus (applyGate (.X x) psi) = applyGate (.X x) (b.kraus psi) := by
  induction p with
  | done =>
    intro b hb psi
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_singleton] at hb
    subst hb; rfl
  | gate g next ih =>
    intro b hb psi
    cases g with
    | literal g =>
      change b ∈ ((next.instantiate read h).run.map (preBranchExt none (Quantum.run ([g])))) at hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      dsimp only [preBranchExt]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Quantum.run_singleton, Quantum.run_singleton,
        applyGate_X_comm_gate x g hx.1 psi, ih hx.2 h b' hb']
    | whenBit r v g =>
      change b ∈ ((next.instantiate read h).run.map
        (preBranchExt none (Quantum.run (if read r = v then [g] else [])))) at hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      dsimp only [preBranchExt]
      by_cases hr : read r = v
      · simp only [hr, if_true, LinearMap.comp_apply, Quantum.run_singleton]
        rw [applyGate_X_comm_gate x g hx.1 psi, ih hx.2 h b' hb']
      · simp only [hr, if_false, LinearMap.comp_apply, Quantum.run_nil]
        exact ih hx.2 h b' hb' psi
  | recordGate i v g next ih =>
    intro b hb psi
    change b ∈ ((next.instantiate read h).run.map
      (preBranchExt none (Quantum.run (if h i = v then [g] else [])))) at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    dsimp only [preBranchExt]
    by_cases hr : h i = v
    · simp only [hr, if_true, LinearMap.comp_apply, Quantum.run_singleton]
      rw [applyGate_X_comm_gate x g hx.1 psi, ih hx.2 h b' hb']
    · simp only [hr, if_false, LinearMap.comp_apply, Quantum.run_nil]
      exact ih hx.2 h b' hb' psi
  | measure w next ih =>
    intro b hb psi
    change b ∈ ((next.instantiate read (Fin.lastCases (motive := fun _ => Bool) false h)).run.map
        (preBranchExt (some false) (xResetKraus w false)) ++
      (next.instantiate read (Fin.lastCases (motive := fun _ => Bool) true h)).run.map
        (preBranchExt (some true) (xResetKraus w true))) at hb
    rcases List.mem_append.mp hb with hb | hb <;>
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      dsimp only [preBranchExt]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, applyGate_X_comm_reset x w hx.1 _ psi,
        ih hx.2 _ b' hb']

theorem compileLower_inst_indep {n oldStart oldFinish : Nat} (q y : Wire)
    (p : Straight n oldStart oldFinish) (start : Nat) (records : Fin oldStart → Fin start)
    (read : ConstantBit n → Bool) (h₁ h₂ : Fin start → Bool)
    (hagree : ∀ i : Fin oldStart, h₁ (records i) = h₂ (records i)) :
    (compileLower q y p start records).program.instantiate read h₁ =
      (compileLower q y p start records).program.instantiate read h₂ := by
  have hlit {m e : Nat} (gs : Circuit) (tail : Straight n m e) (a b : Fin m → Bool)
      (ht : tail.instantiate read a = tail.instantiate read b) :
      (AndGadget.literals gs tail).instantiate read a = (AndGadget.literals gs tail).instantiate read b := by
    induction gs with
    | nil => exact ht
    | cons g gs ih =>
      change AdaptiveCircuit.unitary _ ((AndGadget.literals gs tail).instantiate read a) =
        AdaptiveCircuit.unitary _ ((AndGadget.literals gs tail).instantiate read b)
      rw [ih]
  have hwhen {m e : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit) (tail : Straight n m e)
      (a b : Fin m → Bool) (ht : tail.instantiate read a = tail.instantiate read b) :
      (ConditionalCatalyst.whenLiterals r v gs tail).instantiate read a =
        (ConditionalCatalyst.whenLiterals r v gs tail).instantiate read b := by
    induction gs with
    | nil => exact ht
    | cons g gs ih => simp only [ConditionalCatalyst.whenLiterals, Straight.instantiate, ih]
  have hrec {m e : Nat} (idx : Fin m) (v : Bool) (gs : Circuit) (tail : Straight n m e)
      (a b : Fin m → Bool) (ha : a idx = b idx)
      (ht : tail.instantiate read a = tail.instantiate read b) :
      (ConditionalCatalyst.recordLiterals idx v gs tail).instantiate read a =
        (ConditionalCatalyst.recordLiterals idx v gs tail).instantiate read b := by
    induction gs with
    | nil => exact ht
    | cons g gs ih => simp only [ConditionalCatalyst.recordLiterals, Straight.instantiate, ha, ih]
  induction p generalizing start with
  | done => rfl
  | gate g next ih =>
    cases g with
    | literal g =>
      cases g with
      | CCX a b t =>
        have hc : (compileLower q y (.gate (.literal (.CCX a b t)) next) start records).program =
            AndGadget.literals (compileCircuit y (andCompute a b q ++ [.CX q t]))
              (.measure q
                (.recordGate (Fin.last start) true (.H b)
                  (.recordGate (Fin.last start) true (.CX a b)
                    (.recordGate (Fin.last start) true (.H b)
                      (compileLower q y next (start + 1) (fun i => (records i).castSucc)).program)))) := by
          simp only [compileLower, AndGadget.lower, AndGadget.toffoliPrefix]
          rw [compile_literals]; rfl
        rw [hc]
        apply hlit
        simp only [Straight.instantiate, Fin.lastCases_last]
        congr 1 <;> congr 1 <;> congr 1 <;> congr 1
        · exact ih (start + 1) _ _ _ (fun i => by simp [Fin.lastCases_castSucc, hagree i])
        · exact ih (start + 1) _ _ _ (fun i => by simp [Fin.lastCases_castSucc, hagree i])
      | X _ | H _ | CX _ _ | P _ _ _ =>
        simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
        exact hlit _ _ _ _ (ih start records h₁ h₂ hagree)
    | whenBit r v g =>
      simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
      exact hwhen r v _ _ _ _ (ih start records h₁ h₂ hagree)
  | recordGate i v g next ih =>
    simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile]
    exact hrec (records i) v _ _ _ _ (hagree i) (ih start records h₁ h₂ hagree)
  | measure w next ih =>
    simp only [compileLower, AndGadget.lower, ConditionalCatalyst.compile, Straight.instantiate]
    congr 1
    · exact ih (start + 1) _ _ _ (fun i => Fin.lastCases (by simp) (fun j => by simp [hagree j]) i)
    · exact ih (start + 1) _ _ _ (fun i => Fin.lastCases (by simp) (fun j => by simp [hagree j]) i)

/-- History-independent `Straight` program (both `.run` and `.tCount` ignore initial history). -/
def Indep {n s e : Nat} (p : Straight n s e) : Prop :=
  ∀ (read : ConstantBit n → Bool) (h₁ h₂ : Fin s → Bool),
    (p.instantiate read h₁).run = (p.instantiate read h₂).run ∧
    (p.instantiate read h₁).tCount = (p.instantiate read h₂).tCount

theorem indep_append_run {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (hq : Indep q) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((p.append q).instantiate read h).run =
      ((p.instantiate read h).seq (q.instantiate read (fun _ => false))).run :=
  append_run_fixed p q read h (q.instantiate read (fun _ => false))
    (fun h' => (hq read h' (fun _ => false)).1)

theorem indep_append_tCount {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (hq : Indep q) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((p.append q).instantiate read h).tCount =
      (p.instantiate read h).tCount + (q.instantiate read (fun _ => false)).tCount := by
  induction p with
  | done =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount, Nat.zero_add]
    exact (hq read h (fun _ => false)).2
  | gate g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount, ih q hq h, Nat.add_assoc]
  | recordGate i v g p ih =>
    by_cases hv : h i = v <;>
      simp only [Straight.append, Straight.instantiate, hv, if_true, if_false, AdaptiveCircuit.tCount, ih q hq h, Nat.add_assoc]
  | measure w p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount, ih q hq]
    omega

theorem indep_append {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (hp : Indep p) (hq : Indep q) : Indep (p.append q) := by
  intro read h₁ h₂
  constructor
  · rw [indep_append_run p q hq read h₁, indep_append_run p q hq read h₂,
      AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq, (hp read h₁ h₂).1]
  · rw [indep_append_tCount p q hq read h₁, indep_append_tCount p q hq read h₂,
      (hp read h₁ h₂).2]

theorem indep_literalProgram {n s : Nat} (gs : Circuit) : Indep (literalProgram (n := n) (s := s) gs) := by
  intro read h₁ h₂
  have hinst : (literalProgram (n := n) (s := s) gs).instantiate read h₁ =
      (literalProgram (n := n) (s := s) gs).instantiate read h₂ := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      change AdaptiveCircuit.unitary [g] ((literalProgram gs).instantiate read h₁) =
        AdaptiveCircuit.unitary [g] ((literalProgram gs).instantiate read h₂)
      rw [ih]
  rw [hinst]; exact ⟨rfl, rfl⟩

theorem mapStraight_instantiate_run {n s e : Nat} (f : Wire → Wire) (p : Straight n s e)
    (read : ConstantBit n → Bool) (h₁ h₂ : Fin s → Bool)
    (hrun : (p.instantiate read h₁).run = (p.instantiate read h₂).run)
    (hinj : ∀ a ∈ ChallengeMigration.straightWires p, ∀ b ∈ ChallengeMigration.straightWires p, f a = f b → a = b) :
    ((mapStraight f p).instantiate read h₁).run = ((mapStraight f p).instantiate read h₂).run := by
  obtain ⟨eqv, heqv⟩ := extend_finset_inj (ChallengeMigration.straightWires p).toFinset f
    (fun a ha b hb => hinj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb))
  rw [mapStraight_eq_relabel f eqv p (fun w hw => (heqv w (List.mem_toFinset.mpr hw)).symm),
    relabelStraight_instantiate, relabelStraight_instantiate,
    AdaptiveCircuit.run_relabel, AdaptiveCircuit.run_relabel, hrun]

theorem indep_mapStraight {n s e : Nat} (f : Wire → Wire) (p : Straight n s e)
    (hp : Indep p)
    (hinj : ∀ a ∈ ChallengeMigration.straightWires p, ∀ b ∈ ChallengeMigration.straightWires p, f a = f b → a = b) :
    Indep (mapStraight f p) := by
  intro read h₁ h₂
  exact ⟨mapStraight_instantiate_run f p read h₁ h₂ (hp read h₁ h₂).1 hinj,
    by rw [mapStraight_tCount, mapStraight_tCount, (hp read h₁ h₂).2]⟩

/-- Open-ended straight-line program wrapper avoiding intermediate `castFinish` proofs. -/
structure CatProg (n start : Nat) where
  finish : Nat
  prog : Straight n start finish

namespace CatProg

def lit {n start : Nat} (gs : Circuit) : CatProg n start :=
  ⟨start, literalProgram gs⟩

def append {n start : Nat} (a : CatProg n start) (b : CatProg n a.finish) : CatProg n start :=
  ⟨b.finish, a.prog.append b.prog⟩

def map {n start : Nat} (f : Wire → Wire) (a : CatProg n start) : CatProg n start :=
  ⟨a.finish, mapStraight f a.prog⟩

def noT {n start : Nat} (P : ECDSAAdd.Program) : CatProg n start :=
  let Pn := ECDSAAdd.Baselines.normalizeProgram P
  ⟨start + Bridge.tmplMeas (WEX.literalT (n := n) Pn), Bridge.translate (WEX.literalT (n := n) Pn) start⟩

def compileProg {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program) : CatProg n start :=
  let Pn := ECDSAAdd.Baselines.normalizeProgram P
  let r := compileLower q y (Bridge.translate (WEX.literalT (n := n) Pn) 0) start Fin.elim0
  ⟨r.finish, r.program⟩

theorem lit_indep {n start : Nat} (gs : Circuit) : Indep (lit (n := n) (start := start) gs).prog :=
  indep_literalProgram gs

theorem lit_tCount {n start : Nat} (gs : Circuit) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((lit (n := n) (start := start) gs).prog.instantiate read h).tCount = ShorECDLP.tCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change ShorECDLP.tCount [g] + ((lit gs).prog.instantiate read h).tCount = ShorECDLP.tCount (g :: gs)
    rw [ih]; simp [ShorECDLP.tCount]

theorem lit_slots {n start : Nat} (gs : Circuit) : (lit (n := n) (start := start) gs).prog.gateSlots = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change 1 + (lit (n := n) (start := start) gs).prog.gateSlots = gs.length + 1
    rw [ih]; omega

theorem lit_wires {n start : Nat} (gs : Circuit) :
    ChallengeMigration.straightWires (lit (n := n) (start := start) gs).prog = circuitWires gs :=
  literalProgram_support n start gs

theorem lit_wellFormed {n start : Nat} (gs : Circuit) (hw : CircuitWellFormed gs) :
    (lit (n := n) (start := start) gs).prog.WellFormed :=
  literalProgram_wellFormed gs hw

theorem lit_removed {n start : Nat} (cutoff : Nat) (gs : Circuit) :
    removed cutoff (lit (n := n) (start := start) gs).prog = (gs.map (fun g => (largePhase cutoff g).toNat)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (largePhase cutoff g).toNat + removed cutoff (lit (n := n) (start := start) gs).prog = _
    rw [ih]; rfl

theorem lit_run {n start : Nat} (gs : Circuit) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((lit (n := n) (start := start) gs).prog.instantiate read h).run = [⟨[], Quantum.run gs⟩] := by
  induction gs with
  | nil =>
    simp only [lit, literalProgram, gateProgram, List.map_nil, Straight.instantiate, AdaptiveCircuit.run,
      List.cons.injEq, InstrumentBranch.mk.injEq, true_and, and_true]
    apply LinearMap.ext; intro psi; exact (Quantum.run_nil psi).symm
  | cons g gs ih =>
    change ((lit gs).prog.instantiate read h).run.map (preBranchExt none (Quantum.run ([g]))) = _
    rw [ih]
    simp only [List.map_singleton, preBranchExt, Option.toList_none, List.nil_append, List.cons.injEq,
      InstrumentBranch.mk.injEq, true_and, and_true]
    apply LinearMap.ext; intro psi
    simp only [LinearMap.comp_apply, Quantum.run_cons, Quantum.run_singleton, Quantum.run_nil]

theorem noT_indep {n start : Nat} (P : ECDSAAdd.Program) : Indep (noT (n := n) (start := start) P).prog := by
  intro read h₁ h₂
  exact ⟨(WEX.literal_run _ start read h₁).trans (WEX.literal_run _ start read h₂).symm,
    (WEX.literal_program_tCount _ start read h₁).trans (WEX.literal_program_tCount _ start read h₂).symm⟩

theorem noT_tCount {n start : Nat} (P : ECDSAAdd.Program) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((noT (n := n) (start := start) P).prog.instantiate read h).tCount =
      7 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P) :=
  WEX.literal_program_tCount _ start read h

theorem noT_slots {n start : Nat} (P : ECDSAAdd.Program) :
    (noT (n := n) (start := start) P).prog.gateSlots ≤ 3 * ECDSAAdd.Challenge.gateSlots P := by
  rw [noT, Bridge.translate_gateSlots]
  have h := WEX.literal_slot_bound (n := n) (ECDSAAdd.Baselines.normalizeProgram P)
  rwa [ECDSAAdd.Baselines.normalize_slots] at h

theorem noT_wires {n start : Nat} (P : ECDSAAdd.Program) (S : List Wire)
    (hP : ECDSAAdd.wires P ⊆ S.toFinset) :
    ChallengeMigration.straightWires (noT (n := n) (start := start) P).prog ⊆ S := by
  apply WEX.literal_translate_support (n := n) (ECDSAAdd.Baselines.normalizeProgram P) S
  rwa [ECDSAAdd.Baselines.normalize_wires]

theorem noT_wires_mem {n start : Nat} (P : ECDSAAdd.Program) :
    ∀ w ∈ ChallengeMigration.straightWires (noT (n := n) (start := start) P).prog, w ∈ ECDSAAdd.wires P := by
  intro w hw
  have hsub := noT_wires (n := n) (start := start) P (ECDSAAdd.wires P).toList (by simp)
  exact Finset.mem_toList.mp (hsub hw)

theorem noT_wellFormed {n start : Nat} (P : ECDSAAdd.Program) (hp : ECDSAAdd.Arithmetic.GatePhysical P) :
    (noT (n := n) (start := start) P).prog.WellFormed := by
  apply Bridge.translate_wellFormed
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact ECDSAAdd.Baselines.normalize_physical P hp j hj

theorem noT_removed18 {n start : Nat} (P : ECDSAAdd.Program) :
    removed 21 (noT (n := n) (start := start) P).prog = 0 :=
  removed18_zero_of_residue _ (WEXCredit.literal_residue _ _)

theorem noT_finish {n start : Nat} (P : ECDSAAdd.Program) :
    (noT (n := n) (start := start) P).finish = start + ECDSAAdd.measurementCount P := by
  simp only [noT, WEX.literal_meas, ECDSAAdd.Baselines.normalize_measurements]

theorem noT_catLitSim {n start : Nat} (y : Wire) (P : ECDSAAdd.Program)
    (hy : y ∉ ECDSAAdd.wires P) (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    CatLitSim y ((noT (n := n) (start := start) P).prog.instantiate read h) P (fun _ => True) := by
  have hyf : Fresh y (noT (n := n) (start := start) P).prog :=
    fresh_of_not_mem_straightWires y _ (fun hm => hy (noT_wires_mem P y hm))
  have hcomm := fresh_prep_comm y _ hyf read h
  obtain ⟨cs, hal, hmass⟩ := WEX.literal_simulation (ECDSAAdd.Baselines.normalizeProgram P)
  have hrun : ((noT (n := n) (start := start) P).prog.instantiate read h).run =
      (WEX.literalSource (ECDSAAdd.Baselines.normalizeProgram P)).run :=
    WEX.literal_run (n := n) (ECDSAAdd.Baselines.normalizeProgram P) start read h
  rw [← hrun] at hal
  refine ⟨cs, ?_, hmass⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun i h1 h2 => ?_⟩
  obtain ⟨hl, hkr⟩ := hmem.2 i h1 h2
  refine ⟨(((noT P).prog.instantiate read h).run.get ⟨i, h1⟩).history,
    by rw [hl, ECDSAAdd.Baselines.normalize_measurements], fun st _ => ?_⟩
  rw [hcomm _ (List.get_mem _ ⟨i, h1⟩), hkr st, map_smul, ECDSAAdd.Baselines.normalize_run]

theorem compileProg_indep {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program) :
    Indep (compileProg (n := n) (start := start) q y P).prog := by
  intro read h₁ h₂
  have heq := compileLower_inst_indep q y
    (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) 0)
    start Fin.elim0 read h₁ h₂ (fun i => Fin.elim0 i)
  exact ⟨congrArg AdaptiveCircuit.run heq, congrArg AdaptiveCircuit.tCount heq⟩

theorem compileProg_tCount {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((compileProg (n := n) (start := start) q y P).prog.instantiate read h).tCount ≤
      4 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P) := by
  have h1 := compileLower_tCount q y
    (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) 0) start Fin.elim0 read h
  have h2 : ConditionalCatalyst.weight4
      (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) 0) =
      4 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P) := by
    rw [ConditionalCatalyst.weight4_zero _ (WEXCredit.literal_residue _ _), WEXCredit.literal_added]
  exact h1.trans (le_of_eq h2)

theorem compileProg_slots {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program) :
    (compileProg (n := n) (start := start) q y P).prog.gateSlots ≤
      4 * (3 * ECDSAAdd.Challenge.gateSlots P + 18 * ECDSAAdd.toffoliCount P) := by
  have h1 := compileLower_slots q y
    (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) 0) start Fin.elim0
  have h2 : (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) 0).gateSlots ≤
      3 * ECDSAAdd.Challenge.gateSlots P := by
    rw [Bridge.translate_gateSlots]
    have hs := WEX.literal_slot_bound (n := n) (ECDSAAdd.Baselines.normalizeProgram P)
    rwa [ECDSAAdd.Baselines.normalize_slots] at hs
  have h3 : AndGadget.added (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) 0) ≤
      ECDSAAdd.toffoliCount P := by
    rw [WEXCredit.literal_added]
    exact ECDSAAdd.Baselines.normalize_toffoli P
  change (compileLower q y _ start Fin.elim0).program.gateSlots ≤ _
  omega

theorem compileProg_finish {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program) :
    (compileProg (n := n) (start := start) q y P).finish =
      start + ECDSAAdd.measurementCount P + ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P) := by
  have h := compileLower_finish q y
    (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) 0) start Fin.elim0
  have hm : Bridge.tmplMeas (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) = ECDSAAdd.measurementCount P :=
    (WEX.literal_meas _).trans (ECDSAAdd.Baselines.normalize_measurements P)
  have ha : AndGadget.added (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) 0) =
      ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P) := WEXCredit.literal_added _ 0
  change (compileLower q y _ start Fin.elim0).finish = _
  omega

theorem compileProg_wires {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program) (S : List Wire)
    (hP : ECDSAAdd.wires P ⊆ S.toFinset) (hq : q ∈ S) (hy : y ∈ S) :
    ChallengeMigration.straightWires (compileProg (n := n) (start := start) q y P).prog ⊆ S := by
  apply compileLower_straightWires q y _ S _ hq hy start Fin.elim0
  apply WEX.literal_translate_support (n := n) (ECDSAAdd.Baselines.normalizeProgram P) S
  rwa [ECDSAAdd.Baselines.normalize_wires]

theorem compileProg_wellFormed {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program)
    (hq : q ∉ ECDSAAdd.wires P) (hy : y ∉ ECDSAAdd.wires P) (hqy : q ≠ y)
    (hp : ECDSAAdd.Arithmetic.GatePhysical P) :
    (compileProg (n := n) (start := start) q y P).prog.WellFormed := by
  apply compileLower_wellFormed q y _ start Fin.elim0
  · exact fresh_of_not_mem_straightWires q _ (fun hm => hq (noT_wires_mem (start := 0) P q hm))
  · exact fresh_of_not_mem_straightWires y _ (fun hm => hy (noT_wires_mem (start := 0) P y hm))
  · exact hqy
  · exact noT_wellFormed (start := 0) P hp

theorem compileProg_removed18 {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program) :
    removed 21 (compileProg (n := n) (start := start) q y P).prog = 0 := by
  rw [compileProg, compileLower_removed18]
  exact removed18_zero_of_residue _ (WEXCredit.literal_residue _ _)

theorem compileProg_catLitSim {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program)
    (hq : q ∉ ECDSAAdd.wires P) (hy : y ∉ ECDSAAdd.wires P) (hqy : q ≠ y)
    (hp : ECDSAAdd.Arithmetic.GatePhysical P)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    CatLitSim y ((compileProg (n := n) (start := start) q y P).prog.instantiate read h) P
      (fun s => s q = false ∧ s y = false) := by
  apply compileLower_catLitSim q y _ start Fin.elim0 read Fin.elim0 h (fun i => Fin.elim0 i)
    (noT_wellFormed (start := 0) P hp)
    (fresh_of_not_mem_straightWires q _ (fun hm => hq (noT_wires_mem (start := 0) P q hm)))
    (fresh_of_not_mem_straightWires y _ (fun hm => hy (noT_wires_mem (start := 0) P y hm)))
    hqy P _ (fun _ hs => hs)
  obtain ⟨cs, hal, hmass⟩ := WEX.literal_simulation (ECDSAAdd.Baselines.normalizeProgram P)
  rw [← WEX.literal_run (n := n) (ECDSAAdd.Baselines.normalizeProgram P) 0 read Fin.elim0] at hal
  refine ⟨cs, ?_, hmass⟩
  refine List.Forall₂.imp ?_ hal
  intro b c ⟨hl, hkr⟩
  exact ⟨b.history, by rw [hl, ECDSAAdd.Baselines.normalize_measurements],
    fun st _ => by rw [hkr st, ECDSAAdd.Baselines.normalize_run]⟩

end CatProg

theorem catLitSim_weaken {y : Wire} {C : AdaptiveCircuit} {P : ECDSAAdd.Program} {V₁ V₂ : BasisState → Prop}
    (h : CatLitSim y C P V₁) (himp : ∀ s, V₂ s → V₁ s) : CatLitSim y C P V₂ := by
  obtain ⟨cs, hal, hm⟩ := h
  exact ⟨cs, hal.imp (fun b c ⟨m, lm, hb⟩ => ⟨m, lm, fun st hst => hb st (himp _ hst)⟩), hm⟩


theorem catLitSim_append {n start : Nat} {y : Wire}
    (a : CatProg n start) (b : CatProg n a.finish) (hb : Indep b.prog)
    (read : ConstantBit n → Bool) (h : Fin start → Bool)
    (P₁ P₂ : ECDSAAdd.Program) (V₁ V₂ : BasisState → Prop)
    (ha : CatLitSim y (a.prog.instantiate read h) P₁ V₁)
    (hbb : ∀ h', CatLitSim y (b.prog.instantiate read h') P₂ V₂)
    (hstep : ∀ st m, V₁ st.basis → m.length = ECDSAAdd.measurementCount P₁ → V₂ (ECDSAAdd.run P₁ m st).basis) :
    CatLitSim y ((a.append b).prog.instantiate read h) (P₁ ++ P₂) V₁ := by
  have hseq := catLitSim_seq ha (hbb (fun _ => false)) hstep
  obtain ⟨cs, hal, hm⟩ := hseq
  refine ⟨cs, ?_, hm⟩
  rw [CatProg.append, indep_append_run a.prog b.prog hb read h]
  exact hal

theorem catLitSim_lit_unitary {n start : Nat} {y : Wire}
    (gs : Circuit) (P : ECDSAAdd.Program) (V : BasisState → Prop)
    (hm0 : ECDSAAdd.measurementCount P = 0)
    (hket : ∀ st : ECDSAAdd.State, V st.basis →
      Quantum.run gs (Prep y (Bridge.signedKet st)) = Prep y (Bridge.signedKet (ECDSAAdd.run P List.nil st)))
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    CatLitSim y ((CatProg.lit gs).prog.instantiate read h) P V := by
  refine ⟨[1], ?_, by simp⟩
  rw [CatProg.lit_run]
  refine .cons ⟨[], by simp [hm0], fun st hst => ?_⟩ .nil
  simpa only [one_smul] using hket st hst

theorem signedKet_smul_eq (ph : Bool) (bs : BasisState) :
    Bridge.signedKet ⟨ph, bs⟩ = (if ph then (-1 : ℂ) else 1) • ket bs := by
  cases ph <;> simp [Bridge.signedKet]

theorem catLitSim_swap_surround {n start : Nat} {y₁ y₂ : Wire}
    (hne : y₁ ≠ y₂) (body : CatProg n start) (hbi : Indep body.prog)
    (P : ECDSAAdd.Program) (V : BasisState → Prop)
    (read : ConstantBit n → Bool) (h : Fin start → Bool)
    (hsim : ∀ h', CatLitSim y₂ (body.prog.instantiate read h') P V)
    (hclean_in : ∀ s, V s → s y₁ = false ∧ s y₂ = false)
    (hclean_out : ∀ st m, V st.basis → m.length = ECDSAAdd.measurementCount P →
      (ECDSAAdd.run P m st).basis y₁ = false ∧ (ECDSAAdd.run P m st).basis y₂ = false) :
    CatLitSim y₁
      ((((CatProg.lit (swapCircuit y₁ y₂)).append body).append (CatProg.lit (swapCircuit y₂ y₁))).prog.instantiate read h)
      P V := by
  have hrun_eq :
      ((((CatProg.lit (n := n) (start := start) (swapCircuit y₁ y₂)).append body).append
          (CatProg.lit (n := n) (start := body.finish) (swapCircuit y₂ y₁))).prog.instantiate read h).run =
        (((CatProg.lit (n := n) (start := start) (swapCircuit y₁ y₂)).prog.instantiate read h).seq
          ((body.prog.instantiate read (fun _ => false)).seq
            ((CatProg.lit (n := n) (start := body.finish) (swapCircuit y₂ y₁)).prog.instantiate read (fun _ => false)))).run := by
    rw [CatProg.append, indep_append_run _ _ (CatProg.lit_indep _) read h,
      AdaptiveCircuit.run_seq, CatProg.append, indep_append_run _ _ hbi read h,
      AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq]
    simp only [Instrument.seq, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro x _; apply List.flatMap_congr; intro y _; apply List.map_congr_left; intro z _
    rcases x with ⟨xh, xk⟩; rcases y with ⟨yh, yk⟩; rcases z with ⟨zh, zk⟩
    simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]
  obtain ⟨cs, hal, hm⟩ := hsim (fun _ => false)
  refine ⟨cs, ?_, hm⟩
  have hfm : ∀ l : List InstrumentBranch,
      l.flatMap (fun before => [before.seq ⟨[], Quantum.run (swapCircuit y₂ y₁)⟩]) =
        l.map (fun before => before.seq ⟨[], Quantum.run (swapCircuit y₂ y₁)⟩) := fun l => by
    induction l <;> simp [*]
  rw [hrun_eq, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq, CatProg.lit_run, CatProg.lit_run]
  simp only [Instrument.seq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_singleton]
  rw [hfm, List.map_map, List.forall₂_map_left_iff]
  refine hal.imp ?_
  intro br c ⟨m, lm, hbr⟩
  refine ⟨m, lm, fun st hst => ?_⟩
  change Quantum.run (swapCircuit y₂ y₁) (br.kraus (Quantum.run (swapCircuit y₁ y₂) (Prep y₁ (Bridge.signedKet st)))) = _
  have hci := hclean_in st.basis hst
  have hco := hclean_out st m hst lm
  have hsw1 : Quantum.run (swapCircuit y₁ y₂) (Prep y₁ (Bridge.signedKet st)) = Prep y₂ (Bridge.signedKet st) := by
    rw [signedKet_smul_eq, map_smul, map_smul, map_smul, swapCircuit_prep_ket y₁ y₂ hne _ hci.1 hci.2]
  have hsw2 : Quantum.run (swapCircuit y₂ y₁) (Prep y₂ (Bridge.signedKet (ECDSAAdd.run P m st))) =
      Prep y₁ (Bridge.signedKet (ECDSAAdd.run P m st)) := by
    rw [signedKet_smul_eq, map_smul, map_smul, map_smul, swapCircuit_prep_ket y₂ y₁ hne.symm _ hco.2 hco.1]
  rw [hsw1, hbr st hst, map_smul, hsw2]

theorem catLitSim_flipSwap_surround {n start : Nat} {y w : Wire}
    (hne : y ≠ w) (body : CatProg n start) (hbi : Indep body.prog)
    (P : ECDSAAdd.Program) (V : BasisState → Prop)
    (read : ConstantBit n → Bool) (h : Fin start → Bool)
    (hwP : w ∉ ECDSAAdd.wires P)
    (hsim : ∀ h', CatLitSim w (body.prog.instantiate read h') P (fun bs => ∃ bs0, V bs0 ∧ bs = bs0[w ↦ false]))
    (hclean_in : ∀ s, V s → s y = false ∧ s w = true)
    (hclean_out : ∀ st m, V st.basis → m.length = ECDSAAdd.measurementCount P →
      (ECDSAAdd.run P m st).basis y = false) :
    CatLitSim y
      ((((CatProg.lit (flipSwapCircuit y w)).append body).append (CatProg.lit (unflipSwapCircuit y w))).prog.instantiate read h)
      P V := by
  have hrun_eq :
      ((((CatProg.lit (n := n) (start := start) (flipSwapCircuit y w)).append body).append
          (CatProg.lit (n := n) (start := body.finish) (unflipSwapCircuit y w))).prog.instantiate read h).run =
        (((CatProg.lit (n := n) (start := start) (flipSwapCircuit y w)).prog.instantiate read h).seq
          ((body.prog.instantiate read (fun _ => false)).seq
            ((CatProg.lit (n := n) (start := body.finish) (unflipSwapCircuit y w)).prog.instantiate read (fun _ => false)))).run := by
    rw [CatProg.append, indep_append_run _ _ (CatProg.lit_indep _) read h,
      AdaptiveCircuit.run_seq, CatProg.append, indep_append_run _ _ hbi read h,
      AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq]
    simp only [Instrument.seq, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro x _; apply List.flatMap_congr; intro y _; apply List.map_congr_left; intro z _
    rcases x with ⟨xh, xk⟩; rcases y with ⟨yh, yk⟩; rcases z with ⟨zh, zk⟩
    simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]
  obtain ⟨cs, hal, hm⟩ := hsim (fun _ => false)
  refine ⟨cs, ?_, hm⟩
  have hfm : ∀ l : List InstrumentBranch,
      l.flatMap (fun before => [before.seq ⟨[], Quantum.run (unflipSwapCircuit y w)⟩]) =
        l.map (fun before => before.seq ⟨[], Quantum.run (unflipSwapCircuit y w)⟩) := fun l => by
    induction l <;> simp [*]
  rw [hrun_eq, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq, CatProg.lit_run, CatProg.lit_run]
  simp only [Instrument.seq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_singleton]
  rw [hfm, List.map_map, List.forall₂_map_left_iff]
  refine hal.imp ?_
  intro br c ⟨m, lm, hbr⟩
  refine ⟨m, lm, fun st hst => ?_⟩
  change Quantum.run (unflipSwapCircuit y w)
    (br.kraus (Quantum.run (flipSwapCircuit y w) (Prep y (Bridge.signedKet st)))) = _
  have hci := hclean_in st.basis hst
  let st' : ECDSAAdd.State := ⟨st.phase, st.basis[w ↦ false]⟩
  have hsw1 : Quantum.run (flipSwapCircuit y w) (Prep y (Bridge.signedKet st)) = Prep w (Bridge.signedKet st') := by
    rw [signedKet_smul_eq, signedKet_smul_eq, map_smul, map_smul, map_smul, flipSwapCircuit_prep_ket y w hne _ hci.1 hci.2]
  have hag : ∀ u ∈ ECDSAAdd.wires P, st'.basis u = st.basis u := fun u hu => by
    have huw : u ≠ w := fun e => hwP (e ▸ hu)
    simp [st', upd, huw]
  have hinc := ECDSAAdd.Arithmetic.pool_run_agrees P (ECDSAAdd.wires P) (Finset.Subset.refl _) m st' st rfl hag
  have hph : (ECDSAAdd.run P m st').phase = (ECDSAAdd.run P m st).phase := hinc.1
  have hbas : ∀ u, u ≠ w → (ECDSAAdd.run P m st').basis u = (ECDSAAdd.run P m st).basis u := by
    intro u hu
    by_cases hmem : u ∈ ECDSAAdd.wires P
    · exact hinc.2 u hmem
    · rw [ECDSAAdd.run_preserves_outside P m st' u hmem, ECDSAAdd.run_preserves_outside P m st u hmem]
      simp [st', upd, hu]
  have hw0 : (ECDSAAdd.run P m st').basis w = false := by
    rw [ECDSAAdd.run_preserves_outside P m st' w hwP]; simp [st', upd]
  have hw1 : (ECDSAAdd.run P m st).basis w = true := by
    rw [ECDSAAdd.run_preserves_outside P m st w hwP]; exact hci.2
  have hy0 : (ECDSAAdd.run P m st').basis y = false :=
    (hbas y hne).trans (hclean_out st m hst lm)
  have hback : (ECDSAAdd.run P m st').basis[w ↦ true] = (ECDSAAdd.run P m st).basis := by
    funext u; by_cases hu : u = w
    · subst hu; simp [upd, hw1]
    · simp [upd, hu, hbas u hu]
  rw [hsw1, hbr st' ⟨st.basis, hst, rfl⟩, map_smul, signedKet_smul_eq, map_smul, map_smul,
    unflipSwapCircuit_prep_ket y w hne _ hy0 hw0, hback, hph, ← map_smul, ← signedKet_smul_eq]

/-- Drop a fresh wire-bit hypothesis `s x = true` from `CatLitSim` when `x` is untouched by both programs. -/
theorem catLitSim_drop_bit {n s e : Nat} {y x : Wire} (hne : x ≠ y)
    (p : Straight n s e) (P : ECDSAAdd.Program) (V : BasisState → Prop)
    (hxp : Fresh x p) (hxP : x ∉ ECDSAAdd.wires P)
    (hV : ∀ bs, V bs → V (bs[x ↦ true]))
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hsim : CatLitSim y (p.instantiate read h) P (fun bs => V bs ∧ bs x = true)) :
    CatLitSim y (p.instantiate read h) P V := by
  obtain ⟨cs, hal, hm⟩ := hsim
  refine ⟨cs, ?_, hm⟩
  have hcomm := fresh_x_comm x p hxp read h
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun i h1 h2 => ?_⟩
  obtain ⟨m, lm, hbr⟩ := hmem.2 i h1 h2
  refine ⟨m, lm, fun st hst => ?_⟩
  by_cases hx : st.basis x = true
  · exact hbr st ⟨hst, hx⟩
  · have hxf : st.basis x = false := Bool.eq_false_iff.mpr hx
    let st1 : ECDSAAdd.State := ⟨st.phase, st.basis[x ↦ true]⟩
    have hst1 : V st1.basis ∧ st1.basis x = true := ⟨hV st.basis hst, by simp [st1, upd]⟩
    have hxket : applyGate (.X x) (Bridge.signedKet st1) = Bridge.signedKet st := by
      rw [signedKet_smul_eq, signedKet_smul_eq, map_smul, applyGate_X_ket]
      congr 2; funext w; by_cases hw : w = x
      · rw [hw]; simp [st1, upd, hxf]
      · simp [st1, upd, hw]
    have hpx : Prep y (applyGate (.X x) (Bridge.signedKet st1)) = applyGate (.X x) (Prep y (Bridge.signedKet st1)) :=
      (Catalyst.prepare_gate y (.X x) (by simp [gateWires, hne.symm]) _).symm
    have hrun1 : ECDSAAdd.run P m st1 = ⟨(ECDSAAdd.run P m st).phase, (ECDSAAdd.run P m st).basis[x ↦ true]⟩ := by
      have hag : ∀ u ∈ ECDSAAdd.wires P, st1.basis u = st.basis u := fun u hu => by
        have hux : u ≠ x := fun e => hxP (e ▸ hu)
        simp [st1, upd, hux]
      have hinc := ECDSAAdd.Arithmetic.pool_run_agrees P (ECDSAAdd.wires P) (Finset.Subset.refl _) m st1 st rfl hag
      apply ECDSAAdd.State.extensionality
      · exact hinc.1
      · funext u; by_cases hu : u = x
        · rw [hu, ECDSAAdd.run_preserves_outside P m st1 x hxP]; simp [st1, upd]
        · simp only [upd, hu, if_false]
          by_cases hmem : u ∈ ECDSAAdd.wires P
          · exact hinc.2 u hmem
          · rw [ECDSAAdd.run_preserves_outside P m st1 u hmem, ECDSAAdd.run_preserves_outside P m st u hmem]
            simp [st1, upd, hu]
    have hxout : (ECDSAAdd.run P m st).basis x = false := by
      rw [ECDSAAdd.run_preserves_outside P m st x hxP]; exact hxf
    have hxket2 : applyGate (.X x) (Bridge.signedKet (ECDSAAdd.run P m st1)) =
        Bridge.signedKet (ECDSAAdd.run P m st) := by
      rw [hrun1, signedKet_smul_eq, signedKet_smul_eq, map_smul, applyGate_X_ket]
      congr 2; funext w; by_cases hw : w = x
      · rw [hw]; simp [upd, hxout]
      · simp [upd, hw]
    have hbr1 := hbr st1 hst1
    rw [← hxket, hpx, hcomm _ (List.get_mem _ ⟨i, h1⟩), hbr1, map_smul,
      Catalyst.prepare_gate y (.X x) (by simp [gateWires, hne.symm]), hxket2]

/-- Generalize `CatLitSim` across any list of fresh wires untouched by both `p` and `P`. -/
theorem catLitSim_agree_list {n s e : Nat} {y : Wire} (xs : List Wire)
    (hne : ∀ x ∈ xs, x ≠ y)
    (p : Straight n s e) (P : ECDSAAdd.Program) (V V' : BasisState → Prop)
    (hxp : ∀ x ∈ xs, Fresh x p) (hxP : ∀ x ∈ xs, x ∉ ECDSAAdd.wires P)
    (hagree : ∀ bs, V' bs → ∃ bs0, V bs0 ∧ ∀ q, q ∉ xs → bs q = bs0 q)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hsim : CatLitSim y (p.instantiate read h) P V) :
    CatLitSim y (p.instantiate read h) P V' := by
  obtain ⟨cs, hal, hm⟩ := hsim
  refine ⟨cs, ?_, hm⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun i h1 h2 => ?_⟩
  obtain ⟨m, lm, hbr⟩ := hmem.2 i h1 h2
  refine ⟨m, lm, fun st hst' => ?_⟩
  obtain ⟨bs0, hbs0, hag0⟩ := hagree st.basis hst'
  have hstep : ∀ (zs : List Wire),
      (∀ x ∈ zs, x ≠ y) → (∀ x ∈ zs, Fresh x p) → (∀ x ∈ zs, x ∉ ECDSAAdd.wires P) →
      ∀ (s1 : ECDSAAdd.State), (∀ q, q ∉ zs → s1.basis q = bs0 q) →
      ((p.instantiate read h).run.get ⟨i, h1⟩).kraus (Prep y (Bridge.signedKet s1)) =
        (cs.get ⟨i, h2⟩) • Prep y (Bridge.signedKet (ECDSAAdd.run P m s1)) := by
    intro zs
    induction zs with
    | nil =>
      intro _ _ _ s1 hs1
      have heq : s1 = ⟨s1.phase, bs0⟩ := by
        apply ECDSAAdd.State.extensionality
        · rfl
        · funext q; exact hs1 q (by simp)
      rw [heq]; exact hbr ⟨s1.phase, bs0⟩ hbs0
    | cons x rest ih =>
      intro hneZ hxpZ hxPZ s1 hs1
      have hxy : x ≠ y := hneZ x List.mem_cons_self
      have hfx : Fresh x p := hxpZ x List.mem_cons_self
      have hxoutP : x ∉ ECDSAAdd.wires P := hxPZ x List.mem_cons_self
      let s2 : ECDSAAdd.State := ⟨s1.phase, s1.basis[x ↦ bs0 x]⟩
      have hs2_ag : ∀ q, q ∉ rest → s2.basis q = bs0 q := fun q hq => by
        by_cases hqx : q = x
        · subst hqx; simp [s2, upd]
        · simp only [s2, upd, hqx, if_false]; exact hs1 q (by simp [hqx, hq])
      have hbr2 := ih (fun z hz => hneZ z (List.mem_cons_of_mem _ hz))
        (fun z hz => hxpZ z (List.mem_cons_of_mem _ hz))
        (fun z hz => hxPZ z (List.mem_cons_of_mem _ hz)) s2 hs2_ag
      by_cases hsame : s1.basis x = bs0 x
      · have heq : s2 = s1 := by
          apply ECDSAAdd.State.extensionality
          · rfl
          · funext q; by_cases hqx : q = x
            · subst hqx; simp [s2, upd, hsame]
            · simp [s2, upd, hqx]
        rwa [heq] at hbr2
      · have hcomm := fresh_x_comm x p hfx read h
        have hflip : (!bs0 x) = s1.basis x := by
          cases hb : bs0 x <;> cases hs : s1.basis x <;> simp_all
        have hxket : applyGate (.X x) (Bridge.signedKet s2) = Bridge.signedKet s1 := by
          rw [signedKet_smul_eq, signedKet_smul_eq, map_smul, applyGate_X_ket]
          congr 2; funext w; by_cases hw : w = x
          · subst hw; simp [s2, upd, hflip]
          · simp [s2, upd, hw]
        have hpx : Prep y (applyGate (.X x) (Bridge.signedKet s2)) = applyGate (.X x) (Prep y (Bridge.signedKet s2)) :=
          (Catalyst.prepare_gate y (.X x) (by simp [gateWires, hxy.symm]) _).symm
        have hrun2 : ECDSAAdd.run P m s2 = ⟨(ECDSAAdd.run P m s1).phase, (ECDSAAdd.run P m s1).basis[x ↦ bs0 x]⟩ := by
          have hagP : ∀ u ∈ ECDSAAdd.wires P, s2.basis u = s1.basis u := fun u hu => by
            have hux : u ≠ x := fun e => hxoutP (e ▸ hu)
            simp [s2, upd, hux]
          have hinc := ECDSAAdd.Arithmetic.pool_run_agrees P (ECDSAAdd.wires P) (Finset.Subset.refl _) m s2 s1 rfl hagP
          apply ECDSAAdd.State.extensionality
          · exact hinc.1
          · funext u; by_cases hu : u = x
            · rw [hu, ECDSAAdd.run_preserves_outside P m s2 x hxoutP]; simp [s2, upd]
            · simp only [upd, hu, if_false]
              by_cases hmemP : u ∈ ECDSAAdd.wires P
              · exact hinc.2 u hmemP
              · rw [ECDSAAdd.run_preserves_outside P m s2 u hmemP, ECDSAAdd.run_preserves_outside P m s1 u hmemP]
                simp [s2, upd, hu]
        have hxout : (ECDSAAdd.run P m s1).basis x = s1.basis x :=
          ECDSAAdd.run_preserves_outside P m s1 x hxoutP
        have hxket2 : applyGate (.X x) (Bridge.signedKet (ECDSAAdd.run P m s2)) =
            Bridge.signedKet (ECDSAAdd.run P m s1) := by
          rw [hrun2, signedKet_smul_eq, signedKet_smul_eq, map_smul, applyGate_X_ket]
          congr 2; funext w; by_cases hw : w = x
          · subst hw; simp [upd, hflip, hxout]
          · simp [upd, hw]
        rw [← hxket, hpx, hcomm _ (List.get_mem _ ⟨i, h1⟩), hbr2, map_smul,
          Catalyst.prepare_gate y (.X x) (by simp [gateWires, hxy.symm]), hxket2]
  exact hstep xs hne hxp hxP st hag0

end
end ShorECDLP.Entrant.LocalFour
end
