import ShorECDLP.Submission.Entrant.Schedule27
import ShorECDLP.Submission.Entrant.BatchedCompiler

/-!
# Exact Partition-Aware EPR Cost Model for `ECDSAAdd.Program` & Tight `Schedule27` Bounds

Defines the exact partition-aware EPR cost function `progEpr` for `ECDSAAdd.Program`,
proves its exact equality with `compiledEpr` on `CatProg.compileProg` and `compileProgFixed`
whenever `topo.owner q = topo.owner y`, establishes reusable primitive `progEpr` bounds
and pure-`Nat` partition-aware evaluators, and proves tight EPR upper bounds for all
arithmetic subcircuits in `Schedule27`:
`exactRSub`, `lowQXRSub`, `lowQYRSub`, `windowedModAdd`, `lowQCondNegY`, `lowQSquare`,
`pmForward460`, `pmReverse460`, `pmReplayDiv460`, `pmReplayMul460`, `pmDivPhys`, `pmMulPhys`.
-/

namespace ShorECDLP.Entrant.ArithmeticEpr

open Quantum Challenge Distributed Secp256k1
open DistributedCompiler BatchedCompiler
open ShorECDLP.Entrant.AndGadget
open ShorECDLP.Entrant.ConditionalCatalyst
open ShorECDLP.Entrant.LocalFour
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingEndToEnd
open ShorECDLP.Entrant.PMFused
open ShorECDLP.Entrant.PMFusedCells
open ShorECDLP.Entrant.PMFusedDouble
open ShorECDLP.Entrant.PMFusedStep1
open ShorECDLP.Entrant.PMFusedWalk
open ShorECDLP.Entrant.Env460Walk
open ShorECDLP.Entrant.LowQPeripherals
open ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.Schedule27
open ShorECDLP.Paper2607_13816

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Section 1. Exact `progEpr` Model & Equivalence with `compiledEpr` -/

def cxEpr {α : Type} [DecidableEq α] (own : Wire → α) (a b : Wire) : Nat :=
  if own a = own b then 0 else 1

def corrEpr {α : Type} [DecidableEq α] (own : Wire → α) : ECDSAAdd.Correction → Nat
  | .Z _ => 0
  | .CZ a b => cxEpr own a b

def instrEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) : ECDSAAdd.Instr → Nat
  | .X _ => 0
  | .CX a b => cxEpr own a b
  | .CCX a b t =>
      if a = b then cxEpr own a t
      else 4 * (if own a = qOwn then 0 else 1) +
           4 * (if own b = qOwn then 0 else 1) +
           (if qOwn = own t then 0 else 1) +
           cxEpr own a b
  | .measureX _ c₀ c₁ =>
      (c₀.map (corrEpr own)).sum + (c₁.map (corrEpr own)).sum

def progEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) (P : ECDSAAdd.Program) : Nat :=
  (P.map (instrEpr own qOwn)).sum

theorem cxEpr_le_one {α : Type} [DecidableEq α] (own : Wire → α) (a b : Wire) :
    cxEpr own a b ≤ 1 := by
  unfold cxEpr; split_ifs <;> omega

theorem cxEpr_symm {α : Type} [DecidableEq α] (own : Wire → α) (a b : Wire) :
    cxEpr own a b = cxEpr own b a := by
  unfold cxEpr; by_cases h : own a = own b
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

@[simp] theorem cxEpr_self {α : Type} [DecidableEq α] (own : Wire → α) (a : Wire) :
    cxEpr own a a = 0 := by
  simp [cxEpr]

theorem corrEpr_le_one {α : Type} [DecidableEq α] (own : Wire → α) (c : ECDSAAdd.Correction) :
    corrEpr own c ≤ 1 := by
  cases c with
  | Z _ => simp [corrEpr]
  | CZ a b => exact cxEpr_le_one own a b

theorem instrEpr_ccx_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) (a b t : Wire) :
    instrEpr own qOwn (.CCX a b t) ≤ 10 := by
  have h1 := cxEpr_le_one own a t
  have h2 := cxEpr_le_one own a b
  simp only [instrEpr]
  split_ifs <;> omega

private theorem instrEpr_X {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) (a : Wire) :
    instrEpr own qOwn (.X a) = 0 := rfl

private theorem instrEpr_CX {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) (a b : Wire) :
    instrEpr own qOwn (.CX a b) = cxEpr own a b := rfl

private theorem instrEpr_measureX {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (w : Wire) (c₀ c₁ : List ECDSAAdd.Correction) :
    instrEpr own qOwn (.measureX w c₀ c₁) =
      (c₀.map (corrEpr own)).sum + (c₁.map (corrEpr own)).sum := rfl

@[simp] theorem progEpr_nil {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn List.nil = 0 := rfl

@[simp] theorem progEpr_cons {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (i : ECDSAAdd.Instr) (P : ECDSAAdd.Program) :
    progEpr own qOwn (i :: P) = instrEpr own qOwn i + progEpr own qOwn P := rfl

@[simp] theorem progEpr_append {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (P Q : ECDSAAdd.Program) :
    progEpr own qOwn (P ++ Q) = progEpr own qOwn P + progEpr own qOwn Q := by
  simp [progEpr, List.map_append, List.sum_append]

@[simp] theorem progEpr_reverse {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (P : ECDSAAdd.Program) :
    progEpr own qOwn P.reverse = progEpr own qOwn P := by
  simp [progEpr, List.map_reverse, List.sum_reverse]

theorem progEpr_flatMap {α β : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (l : List β) (f : β → ECDSAAdd.Program) :
    progEpr own qOwn (l.flatMap f) = (l.map (fun x => progEpr own qOwn (f x))).sum := by
  induction l with
  | nil => simp [progEpr]
  | cons a as ih => simp [List.flatMap_cons, progEpr_append, ih]

private theorem corrEpr_rename {α : Type} [DecidableEq α] (own : Wire → α)
    (f : Wire → Wire) (c : ECDSAAdd.Correction) :
    corrEpr own (ECDSAAdd.renameCorrection f c) = corrEpr (own ∘ f) c := by
  cases c <;> rfl

theorem progEpr_rename_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (f : Wire → Wire) (P : ECDSAAdd.Program) :
    progEpr own qOwn (ECDSAAdd.renameProgram f P) ≤ progEpr (own ∘ f) qOwn P := by
  induction P with
  | nil => simp [ECDSAAdd.renameProgram]
  | cons i ps ih =>
    simp only [ECDSAAdd.renameProgram, List.map_cons, progEpr_cons] at ih ⊢
    have hi : instrEpr own qOwn (ECDSAAdd.renameInstr f i) ≤ instrEpr (own ∘ f) qOwn i := by
      cases i with
      | X a => simp [ECDSAAdd.renameInstr, instrEpr]
      | CX a b => simp [ECDSAAdd.renameInstr, instrEpr, cxEpr]
      | CCX a b t =>
        simp only [ECDSAAdd.renameInstr, instrEpr, Function.comp_apply]
        by_cases hab : a = b
        · subst hab; simp [cxEpr]
        · rw [if_neg hab]
          by_cases hfab : f a = f b
          · simp only [if_pos hfab, hfab, cxEpr]
            by_cases hft : own (f b) = own (f t)
            · simp only [if_pos hft, ↓reduceIte]; omega
            · simp only [if_neg hft, ↓reduceIte]
              by_cases hfq : own (f b) = qOwn
              · have hqt : qOwn ≠ own (f t) := by rw [← hfq]; exact hft
                simp only [if_pos hfq, if_neg hqt, ↓reduceIte]; omega
              · simp only [if_neg hfq, ↓reduceIte]; omega
          · simp only [if_neg hfab, cxEpr]; exact le_rfl
      | measureX w c₀ c₁ =>
        simp only [ECDSAAdd.renameInstr, instrEpr, List.map_map, Function.comp_def, corrEpr_rename]
        exact le_rfl
    omega

theorem progEpr_le_slots_add_nine_toffoli {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (P : ECDSAAdd.Program) :
    progEpr own qOwn P ≤ ECDSAAdd.Challenge.gateSlots P + 9 * ECDSAAdd.toffoliCount P := by
  have hcorrs (cs : List ECDSAAdd.Correction) : (cs.map (corrEpr own)).sum ≤ cs.length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc := corrEpr_le_one own c
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  induction P with
  | nil => simp [progEpr, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.toffoliCount]
  | cons i ps ih =>
    simp only [progEpr_cons, ECDSAAdd.Challenge.gateSlots, List.map_cons, List.sum_cons,
      ECDSAAdd.toffoliCount] at ih ⊢
    cases i with
    | X _ => simp only [instrEpr, ECDSAAdd.Challenge.instructionSlots, ECDSAAdd.toffoliCount]; omega
    | CX a b =>
      have h := cxEpr_le_one own a b
      simp only [instrEpr, ECDSAAdd.Challenge.instructionSlots, ECDSAAdd.toffoliCount]; omega
    | CCX a b t =>
      have h := instrEpr_ccx_le own qOwn a b t
      simp only [ECDSAAdd.Challenge.instructionSlots, ECDSAAdd.toffoliCount]; omega
    | measureX _ c₀ c₁ =>
      have h0 := hcorrs c₀
      have h1 := hcorrs c₁
      simp only [instrEpr, ECDSAAdd.Challenge.instructionSlots, ECDSAAdd.toffoliCount]; omega

/-! ### Exact Equivalence `compiledEpr (CatProg.compileProg q y P) = progEpr topo.owner (topo.owner q) P` -/

private theorem compiledEpr_castStraight_eq {n s e₁ e₂ : Nat} (topo : DistTopology)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    compiledEpr topo (castStraight h p) = compiledEpr topo p := by
  subst h; rfl

private theorem compiledEpr_literals_eq {n s e : Nat} (topo : DistTopology)
    (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (AndGadget.literals gs next) =
      (gs.map (gateEprCost topo)).sum + compiledEpr topo next := by
  induction gs with
  | nil => simp [AndGadget.literals]
  | cons g gs ih =>
    simp only [AndGadget.literals, List.foldr_cons, compiledEpr, templateSlotGate,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiledEpr_recordLiterals_eq {n s e : Nat} (topo : DistTopology)
    (i : Fin s) (v : Bool) (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.recordLiterals i v gs next) =
      (gs.map (gateEprCost topo)).sum + compiledEpr topo next := by
  induction gs with
  | nil => simp [ConditionalCatalyst.recordLiterals]
  | cons g gs ih =>
    simp only [ConditionalCatalyst.recordLiterals, List.foldr_cons, compiledEpr,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiledEpr_cc_literals_eq {n s e : Nat} (topo : DistTopology)
    (y : Wire) (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.compile y (AndGadget.literals gs next)) =
      (gs.map (fun g => ((ConditionalCatalyst.replacement y g).map (gateEprCost topo)).sum)).sum +
        compiledEpr topo (ConditionalCatalyst.compile y next) := by
  induction gs with
  | nil => simp [AndGadget.literals]
  | cons g gs ih =>
    unfold AndGadget.literals at ih ⊢
    simp only [List.foldr_cons, ConditionalCatalyst.compile, List.map_cons, List.sum_cons]
    rw [compiledEpr_literals_eq, ih]; omega

private theorem kick_epr_same_owner (topo : DistTopology) {q y : Wire}
    (hqy : topo.owner q = topo.owner y) :
    ((Catalyst.kick q y).map (gateEprCost topo)).sum = 0 := by
  simp [Catalyst.kick, controlledZ, gateEprCost, hqy]

theorem compiledEpr_cc_toffoliPrefix_same_qy_eq {n s e : Nat} (topo : DistTopology)
    (a b t q y : Wire) (hqy : topo.owner q = topo.owner y) (next : Straight n (s + 1) e) :
    compiledEpr topo (ConditionalCatalyst.compile y (AndGadget.toffoliPrefix a b t q next)) =
      4 * (if topo.owner a = topo.owner q then 0 else 1) +
      4 * (if topo.owner b = topo.owner q then 0 else 1) +
      (if topo.owner q = topo.owner t then 0 else 1) +
      cxEpr topo.owner a b +
      compiledEpr topo (ConditionalCatalyst.compile y next) := by
  unfold AndGadget.toffoliPrefix
  rw [compiledEpr_cc_literals_eq]
  have h0 : ∀ w, ((ConditionalCatalyst.replacement y (.H w)).map (gateEprCost topo)).sum = 0 := fun _ => rfl
  have h1 : ∀ w, ((ConditionalCatalyst.replacement y (.P .forward 3 w)).map (gateEprCost topo)).sum = 0 := fun _ => rfl
  have h2 : ∀ w, ((ConditionalCatalyst.replacement y (.P .inverse 3 w)).map (gateEprCost topo)).sum = 0 := fun _ => rfl
  have h3 : ((ConditionalCatalyst.replacement y (.P .forward 2 q)).map (gateEprCost topo)).sum = 0 := by
    simpa [ConditionalCatalyst.replacement] using kick_epr_same_owner topo hqy
  have hcx : ∀ u v, ((ConditionalCatalyst.replacement y (.CX u v)).map (gateEprCost topo)).sum =
      cxEpr topo.owner u v := fun u v => by
    simp [ConditionalCatalyst.replacement, gateEprCost, cxEpr]
  simp only [AndGadget.andCompute, AndGadget.parityPhase, AndGadget.xorPhase,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, h1, h2, h3, hcx, ConditionalCatalyst.compile, compiledEpr_recordLiterals_eq,
    compiledEpr, ConditionalCatalyst.replacement, kick_epr_same_owner topo hqy,
    gateEprCost, cxEpr, Nat.add_zero, Nat.zero_add]
  omega

private theorem compiledEpr_compileLower_recordGates_corrs_eq {n oldStart oldFinish : Nat}
    (topo : DistTopology) (q y : Wire) (r : Fin oldStart) (v : Bool)
    (cs : List ECDSAAdd.Correction) (next : Straight n oldStart oldFinish)
    (start : Nat) (recs : Fin oldStart → Fin start) :
    compiledEpr topo (compileLower q y (Bridge.recordGates r v (Bridge.corrsCircuit cs) next) start recs).program =
      (cs.map (corrEpr topo.owner)).sum + compiledEpr topo (compileLower q y next start recs).program := by
  have hgate : ∀ (gs : Circuit),
      (∀ g ∈ gs, ∀ d w, g ≠ .P d 2 w) →
      compiledEpr topo (compileLower q y (Bridge.recordGates r v gs next) start recs).program =
        (gs.map (gateEprCost topo)).sum + compiledEpr topo (compileLower q y next start recs).program := by
    intro gs hgs
    induction gs with
    | nil => simp [Bridge.recordGates]
    | cons g gs ih =>
      have hne := hgs g List.mem_cons_self
      have hrep : ((ConditionalCatalyst.replacement y g).map (gateEprCost topo)).sum = gateEprCost topo g := by
        cases g with
        | X _ | H _ | CX _ _ | CCX _ _ _ => simp [ConditionalCatalyst.replacement]
        | P dir k w =>
          match k with
          | 2 => exact absurd rfl (hne dir w)
          | 0 | 1 | _ + 3 => simp [ConditionalCatalyst.replacement, gateEprCost]
      unfold compileLower
      simp only [Bridge.recordGates, AndGadget.lower, ConditionalCatalyst.compile,
        compiledEpr_recordLiterals_eq, hrep, List.map_cons, List.sum_cons]
      have hih := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      unfold compileLower at hih; dsimp only at hih
      omega
  have hcorrs_sum : ((Bridge.corrsCircuit cs).map (gateEprCost topo)).sum =
      (cs.map (corrEpr topo.owner)).sum := by
    induction cs with
    | nil => simp [Bridge.corrsCircuit]
    | cons c cs ih =>
      simp only [Bridge.corrsCircuit, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]
      congr 1
      cases c with
      | Z a => simp [Bridge.corrCircuit, pauliZ, gateEprCost, corrEpr]
      | CZ a b =>
        simp only [Bridge.corrCircuit, corrEpr]
        by_cases hab : a = b
        · subst hab; simp [pauliZ, gateEprCost, cxEpr]
        · rw [if_neg hab]
          simp [controlledZ, gateEprCost, cxEpr]
  have hnoP2 : ∀ g ∈ Bridge.corrsCircuit cs, ∀ d w, g ≠ .P d 2 w := by
    intro g hg d w
    obtain ⟨c, _, hgc⟩ := List.mem_flatMap.mp hg
    cases c with
    | Z a =>
      simp only [Bridge.corrCircuit, pauliZ, List.mem_cons, List.not_mem_nil, or_false] at hgc
      rcases hgc with rfl | rfl | rfl <;> intro h <;> cases h
    | CZ a b =>
      simp only [Bridge.corrCircuit] at hgc
      split_ifs at hgc
      · simp only [pauliZ, List.mem_cons, List.not_mem_nil, or_false] at hgc
        rcases hgc with rfl | rfl | rfl <;> intro h <;> cases h
      · simp only [controlledZ, List.mem_cons, List.not_mem_nil, or_false] at hgc
        rcases hgc with rfl | rfl | rfl <;> intro h <;> cases h
  rw [hgate (Bridge.corrsCircuit cs) hnoP2, hcorrs_sum]

private theorem compiledEpr_compileLower_castFinish_eq {n oldStart e₁ e₂ : Nat}
    (topo : DistTopology) (q y : Wire) (h : e₁ = e₂) (p : Straight n oldStart e₁)
    (start : Nat) (recs : Fin oldStart → Fin start) :
    compiledEpr topo (ConditionalCatalyst.compile y (AndGadget.lower q (NaiveChallenge.castFinish h p) start recs).program) =
      compiledEpr topo (ConditionalCatalyst.compile y (AndGadget.lower q p start recs).program) := by
  subst h; rfl

theorem compiledEpr_compileLower_translate_eq {n : Nat} (topo : DistTopology)
    (q y : Wire) (hqy : topo.owner q = topo.owner y) (P : ECDSAAdd.Program) :
    ∀ (k start : Nat) (recs : Fin k → Fin start),
      compiledEpr topo (compileLower q y
        (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram P)) k) start recs).program =
        progEpr topo.owner (topo.owner q) P := by
  induction P with
  | nil =>
    intro k start recs
    change compiledEpr topo (ConditionalCatalyst.compile y (AndGadget.lower q
      (NaiveChallenge.castFinish rfl (.done : Straight n k k)) start recs).program) = 0
    rw [compiledEpr_compileLower_castFinish_eq]
    rfl
  | cons instr rest ih =>
    intro k start recs
    cases instr with
    | X a =>
      have hstep : WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram (.X a :: rest)) =
          .lit (.X a) :: WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest) := rfl
      rw [hstep, Bridge.translate]
      simp only [Bridge.TInstr.step, Bridge.TInstr.meas,
        compileLower, AndGadget.lower, ConditionalCatalyst.compile, compiledEpr_literals_eq,
        ConditionalCatalyst.replacement, gateEprCost, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, progEpr_cons, instrEpr_X]
      rw [compiledEpr_compileLower_castFinish_eq]
      exact ih k start recs
    | CX a b =>
      have hstep : WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram (.CX a b :: rest)) =
          .lit (.CX a b) :: WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest) := rfl
      rw [hstep, Bridge.translate]
      simp only [Bridge.TInstr.step, Bridge.TInstr.meas,
        compileLower, AndGadget.lower, ConditionalCatalyst.compile, compiledEpr_literals_eq,
        ConditionalCatalyst.replacement, gateEprCost, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, progEpr_cons, instrEpr_CX, cxEpr]
      rw [compiledEpr_compileLower_castFinish_eq]
      exact congrArg (_ + ·) (ih k start recs)
    | CCX a b t =>
      simp only [progEpr_cons, instrEpr]
      by_cases hab : a = b
      · have hstep : WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram (.CCX a b t :: rest)) =
            .lit (.CX a t) :: WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest) := by
          simp [WEX.literalT, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, hab]
        rw [hstep, Bridge.translate, if_pos hab]
        simp only [Bridge.TInstr.step, Bridge.TInstr.meas, compileLower, AndGadget.lower,
          ConditionalCatalyst.compile, compiledEpr_literals_eq, ConditionalCatalyst.replacement,
          gateEprCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, cxEpr]
        rw [compiledEpr_compileLower_castFinish_eq]
        exact congrArg (_ + ·) (ih k start recs)
      · have hstep : WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram (.CCX a b t :: rest)) =
            .lit (.CCX a b t) :: WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest) := by
          simp [WEX.literalT, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, hab]
        rw [hstep, Bridge.translate, if_neg hab]
        simp only [Bridge.TInstr.step, Bridge.TInstr.meas, compileLower, AndGadget.lower]
        rw [compiledEpr_cc_toffoliPrefix_same_qy_eq topo a b t q y hqy]
        rw [compiledEpr_compileLower_castFinish_eq]
        exact congrArg (_ + ·) (ih k (start + 1) (fun i => (recs i).castSucc))
    | measureX w c₀ c₁ =>
      have hstep : WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram (.measureX w c₀ c₁ :: rest)) =
          .lit (ECDSAAdd.Baselines.normalizeInstr (.measureX w c₀ c₁)) ::
            WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest) := rfl
      rw [hstep, Bridge.translate]
      have hnormC (cs : List ECDSAAdd.Correction) :
          ((cs.map ECDSAAdd.Baselines.normalizeCorrection).map (corrEpr topo.owner)).sum =
            (cs.map (corrEpr topo.owner)).sum := by
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          simp only [List.map_cons, List.sum_cons, ihc]
          congr 1
          cases c with
          | Z _ => rfl
          | CZ a b =>
            simp only [ECDSAAdd.Baselines.normalizeCorrection, corrEpr]
            by_cases hab : a = b
            · subst hab; simp [corrEpr, cxEpr]
            · simp [hab, corrEpr]
      simp only [ECDSAAdd.Baselines.normalizeInstr, Bridge.TInstr.step, Bridge.TInstr.meas,
        compileLower, AndGadget.lower, ConditionalCatalyst.compile, compiledEpr,
        progEpr_cons, instrEpr_measureX]
      set recs' : Fin (k + 1) → Fin (start + 1) :=
        Fin.lastCases (Fin.last start) (fun i => (recs i).castSucc)
      have h1 := compiledEpr_compileLower_recordGates_corrs_eq topo q y (Fin.last k) false
        (c₀.map ECDSAAdd.Baselines.normalizeCorrection)
        (Bridge.recordGates (Fin.last k) true (Bridge.corrsCircuit (c₁.map ECDSAAdd.Baselines.normalizeCorrection))
          (NaiveChallenge.castFinish
            (Bridge.translate_end (.lit (.measureX w (c₀.map ECDSAAdd.Baselines.normalizeCorrection)
              (c₁.map ECDSAAdd.Baselines.normalizeCorrection)))
              (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest)) k)
            (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest)) (k + 1))))
        (start + 1) recs'
      have h2 := compiledEpr_compileLower_recordGates_corrs_eq topo q y (Fin.last k) true
        (c₁.map ECDSAAdd.Baselines.normalizeCorrection)
        (NaiveChallenge.castFinish
          (Bridge.translate_end (.lit (.measureX w (c₀.map ECDSAAdd.Baselines.normalizeCorrection)
            (c₁.map ECDSAAdd.Baselines.normalizeCorrection)))
            (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest)) k)
          (Bridge.translate (WEX.literalT (n := n) (ECDSAAdd.Baselines.normalizeProgram rest)) (k + 1)))
        (start + 1) recs'
      have hih := ih (k + 1) (start + 1) recs'
      unfold compileLower at h1 h2 hih; dsimp only at h1 h2 hih
      rw [h1, h2, compiledEpr_compileLower_castFinish_eq, hnormC c₀, hnormC c₁, hih]
      omega

theorem compiledEpr_compileProg_eq {n s : Nat} (topo : DistTopology) (q y : Wire)
    (hqy : topo.owner q = topo.owner y) (P : ECDSAAdd.Program) :
    compiledEpr topo (CatProg.compileProg (n := n) (start := s) q y P).prog =
      progEpr topo.owner (topo.owner q) P :=
  compiledEpr_compileLower_translate_eq topo q y hqy P 0 s Fin.elim0

theorem compiledEpr_compileProgFixed_eq {n : Nat} (topo : DistTopology)
    (P : ECDSAAdd.Program) (s : Nat) (hqy : topo.owner qWire = topo.owner yWire) :
    compiledEpr topo (compileProgFixed (n := n) P s) =
      progEpr topo.owner (topo.owner qWire) P := by
  unfold compileProgFixed
  rw [compiledEpr_castStraight_eq]
  exact compiledEpr_compileProg_eq topo qWire yWire hqy P

/-! ## Section 2. Core `ECDSAAdd` Primitive `progEpr` Lemmas & Pure-`Nat` Evaluators -/

def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => (if k % 2 = 1 then 1 else 0) + popcount n (k / 2)

theorem popcount_le (n k : Nat) : popcount n k ≤ n := by
  induction n generalizing k with
  | zero => simp [popcount]
  | succ n ih =>
    have h := ih (k / 2)
    simp only [popcount]; split_ifs <;> omega

def listZipEpr {α : Type} [DecidableEq α] (own : Wire → α) : List Wire → List Wire → Nat
  | a :: as, b :: bs => cxEpr own a b + listZipEpr own as bs
  | _, _ => 0

theorem listZipEpr_le_left {α : Type} [DecidableEq α] (own : Wire → α) (xs ys : List Wire) :
    listZipEpr own xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp [listZipEpr]
  | cons a as ih =>
    cases ys with
    | nil => simp [listZipEpr]
    | cons b bs =>
      have h1 := cxEpr_le_one own a b
      have h2 := ih bs
      simp only [listZipEpr, List.length_cons]; omega

theorem listZipEpr_le_right {α : Type} [DecidableEq α] (own : Wire → α) (xs ys : List Wire) :
    listZipEpr own xs ys ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp [listZipEpr]
  | cons a as ih =>
    cases ys with
    | nil => simp [listZipEpr]
    | cons b bs =>
      have h1 := cxEpr_le_one own a b
      have h2 := ih bs
      simp only [listZipEpr, List.length_cons]; omega

/-- Partition-aware upper bound for `instrEpr own qOwn (.CCX c a b)` independent of `c`. -/
def ccxUnknownCtrlEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) (a b : Wire) : Nat :=
  5 + 4 * (if own a = qOwn then 0 else 1) + (if qOwn = own b then 0 else 1)

theorem instrEpr_ccx_le_unknownCtrl {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c a b : Wire) :
    instrEpr own qOwn (.CCX c a b) ≤ ccxUnknownCtrlEpr own qOwn a b := by
  simp only [instrEpr, ccxUnknownCtrlEpr]
  by_cases hca : c = a
  · rw [if_pos hca]
    have h := cxEpr_le_one own c b; omega
  · rw [if_neg hca]
    have h1 : 4 * (if own c = qOwn then 0 else 1) ≤ 4 := by split_ifs <;> omega
    have h2 : cxEpr own c a ≤ 1 := cxEpr_le_one own c a
    omega

def ccxUnknownCtrlZipEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    List Wire → List Wire → Nat
  | a :: as, b :: bs => ccxUnknownCtrlEpr own qOwn a b + ccxUnknownCtrlZipEpr own qOwn as bs
  | _, _ => 0

theorem ccxUnknownCtrlZipEpr_le_left {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs ys : List Wire) :
    ccxUnknownCtrlZipEpr own qOwn xs ys ≤ 10 * xs.length := by
  induction xs generalizing ys with
  | nil => simp [ccxUnknownCtrlZipEpr]
  | cons a as ih =>
    cases ys with
    | nil => simp [ccxUnknownCtrlZipEpr]
    | cons b bs =>
      have h1 : ccxUnknownCtrlEpr own qOwn a b ≤ 10 := by
        unfold ccxUnknownCtrlEpr; split_ifs <;> omega
      have h2 := ih bs
      simp only [ccxUnknownCtrlZipEpr, List.length_cons]; omega

theorem progEpr_notRegister {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (r : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.notRegister r) = 0 := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [ECDSAAdd.Arithmetic.notRegister, List.map_cons, progEpr_cons, instrEpr_X] at ih ⊢
    omega

theorem progEpr_xorWhenFalse {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (ys : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.xorWhenFalse c ys) ≤ ys.length := by
  induction ys with
  | nil => simp [ECDSAAdd.Arithmetic.xorWhenFalse]
  | cons y ys ih =>
    have h := cxEpr_le_one own c y
    simp only [ECDSAAdd.Arithmetic.xorWhenFalse, progEpr_append, progEpr_cons, progEpr_nil,
      instrEpr_X, instrEpr_CX, List.length_cons]; omega

theorem progEpr_signComplement {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (q : Wire) (xs : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.signComplement q xs) ≤ xs.length := by
  induction xs with
  | nil => simp [ECDSAAdd.Arithmetic.signComplement]
  | cons x xs ih =>
    have h := cxEpr_le_one own q x
    simp only [ECDSAAdd.Arithmetic.signComplement, List.map_cons, progEpr_cons,
      instrEpr_CX, List.length_cons] at ih ⊢
    omega

theorem progEpr_ctrlNotReg {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (ctrl : Wire) (r : List Wire) :
    progEpr own qOwn (ctrlNotReg ctrl r) ≤ r.length := by
  induction r with
  | nil => simp [ctrlNotReg]
  | cons w ws ih =>
    have h := cxEpr_le_one own ctrl w
    simp only [ctrlNotReg, progEpr_append, progEpr_cons, progEpr_nil, instrEpr,
      List.length_cons]; omega

theorem progEpr_maskedConstant_le_popcount {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (r : List Wire) (k : Nat) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.maskedConstant c r k) ≤ popcount r.length k := by
  induction r generalizing k with
  | nil => simp [ECDSAAdd.Arithmetic.maskedConstant, popcount]
  | cons w ws ih =>
    have h1 := cxEpr_le_one own c w
    have h2 := ih (k / 2)
    simp only [ECDSAAdd.Arithmetic.maskedConstant, progEpr_append, List.length_cons, popcount]
    by_cases hk : k % 2 = 1
    · simp only [hk, ↓reduceIte, progEpr_cons, progEpr_nil, instrEpr]; omega
    · simp only [hk, ↓reduceIte, progEpr_nil, Nat.zero_add]; omega

theorem progEpr_maskedConstant {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (r : List Wire) (k : Nat) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.maskedConstant c r k) ≤ r.length :=
  (progEpr_maskedConstant_le_popcount own qOwn c r k).trans (popcount_le r.length k)

theorem progEpr_copyRegister_none_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (src dst : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.copyRegister none src dst) = listZipEpr own src dst := by
  induction src generalizing dst with
  | nil => simp [ECDSAAdd.Arithmetic.copyRegister, listZipEpr]
  | cons a as ih =>
    cases dst with
    | nil => simp [ECDSAAdd.Arithmetic.copyRegister, listZipEpr]
    | cons b bs =>
      simp [ECDSAAdd.Arithmetic.copyRegister, ECDSAAdd.Arithmetic.copyGate, instrEpr,
        listZipEpr, ih]

theorem progEpr_copyRegister_none {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (src dst : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.copyRegister none src dst) ≤ src.length := by
  rw [progEpr_copyRegister_none_eq]; exact listZipEpr_le_left own src dst

theorem progEpr_copyRegister_some_le_zip {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (src dst : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.copyRegister (some c) src dst) ≤
      ccxUnknownCtrlZipEpr own qOwn src dst := by
  induction src generalizing dst with
  | nil => simp [ECDSAAdd.Arithmetic.copyRegister, ccxUnknownCtrlZipEpr]
  | cons a as ih =>
    cases dst with
    | nil => simp [ECDSAAdd.Arithmetic.copyRegister, ccxUnknownCtrlZipEpr]
    | cons b bs =>
      have h1 := instrEpr_ccx_le_unknownCtrl own qOwn c a b
      have h2 := ih bs
      simp only [ECDSAAdd.Arithmetic.copyRegister, ECDSAAdd.Arithmetic.copyGate,
        progEpr_append, progEpr_cons, progEpr_nil, ccxUnknownCtrlZipEpr]; omega

theorem progEpr_copyRegister_some {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (src dst : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.copyRegister (some c) src dst) ≤ 10 * src.length :=
  (progEpr_copyRegister_some_le_zip own qOwn c src dst).trans
    (ccxUnknownCtrlZipEpr_le_left own qOwn src dst)

theorem progEpr_eraseMask {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (src dst : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.eraseMask c src dst) ≤ src.length := by
  induction src generalizing dst with
  | nil => simp [ECDSAAdd.Arithmetic.eraseMask]
  | cons a as ih =>
    cases dst with
    | nil => simp [ECDSAAdd.Arithmetic.eraseMask]
    | cons b bs =>
      have h1 := cxEpr_le_one own c a
      have h2 := ih bs
      simp only [ECDSAAdd.Arithmetic.eraseMask, progEpr_cons, instrEpr, corrEpr,
        List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, List.length_cons]; omega

theorem progEpr_swapBits {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) (a b : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.swapBits a b) = 3 * cxEpr own a b := by
  simp only [ECDSAAdd.Arithmetic.swapBits, progEpr_cons, progEpr_nil, instrEpr,
    cxEpr_symm own b a]; omega

def rotateEpr {α : Type} [DecidableEq α] (own : Wire → α) : List Wire → Nat
  | a :: b :: bs => 3 * cxEpr own a b + rotateEpr own (b :: bs)
  | _ => 0

theorem progEpr_rotateRight_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (r : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.rotateRight r) = rotateEpr own r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b bs =>
      simp only [ECDSAAdd.Arithmetic.rotateRight, progEpr_append, progEpr_swapBits,
        rotateEpr, ih]

theorem progEpr_rotateLeft_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (r : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.rotateLeft r) = rotateEpr own r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b bs =>
      simp only [ECDSAAdd.Arithmetic.rotateLeft, progEpr_append, progEpr_swapBits,
        rotateEpr, ih]; omega

theorem rotateEpr_le {α : Type} [DecidableEq α] (own : Wire → α) (r : List Wire) :
    rotateEpr own r ≤ 3 * (r.length - 1) := by
  induction r with
  | nil => simp [rotateEpr]
  | cons a r ih =>
    cases r with
    | nil => simp [rotateEpr]
    | cons b bs =>
      have h1 := cxEpr_le_one own a b
      simp only [rotateEpr, List.length_cons] at ih ⊢; omega

def majorityEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b cin carry : Wire) : Nat :=
  2 * cxEpr own a b + 2 * cxEpr own a cin + cxEpr own a carry +
    instrEpr own qOwn (.CCX b cin carry)

theorem progEpr_majority_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b cin carry : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.majority a b cin carry) =
      majorityEpr own qOwn a b cin carry := by
  simp only [ECDSAAdd.Arithmetic.majority, majorityEpr, progEpr_cons, progEpr_nil, instrEpr]
  omega

theorem progEpr_majority {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b cin carry : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.majority a b cin carry) ≤ 15 := by
  rw [progEpr_majority_eq]
  unfold majorityEpr
  have h1 := cxEpr_le_one own a b
  have h2 := cxEpr_le_one own a cin
  have h3 := cxEpr_le_one own a carry
  have h4 := instrEpr_ccx_le own qOwn b cin carry
  omega

theorem progEpr_borrowMajority {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (x y cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.borrowMajority x y cin target) ≤ 15 := by
  simp only [ECDSAAdd.Arithmetic.borrowMajority, progEpr_append, progEpr_cons, progEpr_nil,
    instrEpr, Nat.zero_add, Nat.add_zero]
  exact progEpr_majority own qOwn x y cin target

def eraseCarryEpr {α : Type} [DecidableEq α] (own : Wire → α) (a b cin : Wire) : Nat :=
  cxEpr own a b + cxEpr own a cin + cxEpr own b cin

theorem progEpr_eraseCarry_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b cin carry : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.eraseCarry a b cin carry) =
      eraseCarryEpr own a b cin := by
  simp only [ECDSAAdd.Arithmetic.eraseCarry, eraseCarryEpr, progEpr_cons, progEpr_nil,
    instrEpr, corrEpr, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
  omega

theorem progEpr_eraseCarry {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b cin carry : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.eraseCarry a b cin carry) ≤ 3 := by
  rw [progEpr_eraseCarry_eq]; unfold eraseCarryEpr
  have h1 := cxEpr_le_one own a b
  have h2 := cxEpr_le_one own a cin
  have h3 := cxEpr_le_one own b cin
  omega

theorem progEpr_eraseBorrow {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (x y cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.eraseBorrow x y cin target) ≤ 3 := by
  simp only [ECDSAAdd.Arithmetic.eraseBorrow, progEpr_append, progEpr_cons, progEpr_nil,
    instrEpr, Nat.zero_add, Nat.add_zero]
  exact progEpr_eraseCarry own qOwn x y cin target

def addInPlaceEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    List Wire → List Wire → List Wire → Wire → Nat
  | a :: (a' :: as), b :: (b' :: bs), c :: cs, cin =>
      majorityEpr own qOwn a b cin c +
        addInPlaceEpr own qOwn (a' :: as) (b' :: bs) cs c +
        eraseCarryEpr own a b cin + cxEpr own a b + cxEpr own cin b
  | [a], [b], _, cin => cxEpr own a b + cxEpr own cin b
  | _, _, _, _ => 0

theorem progEpr_addInPlace_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs ys carry : List Wire) (cin : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.addInPlace xs ys carry cin) =
      addInPlaceEpr own qOwn xs ys carry cin := by
  induction xs generalizing ys carry cin with
  | nil => simp [ECDSAAdd.Arithmetic.addInPlace, addInPlaceEpr]
  | cons a as ih =>
    cases as with
    | nil =>
      cases ys with
      | nil => simp [ECDSAAdd.Arithmetic.addInPlace, addInPlaceEpr]
      | cons b bs =>
        cases bs with
        | nil => simp [ECDSAAdd.Arithmetic.addInPlace, addInPlaceEpr, instrEpr]
        | cons _ _ => simp [ECDSAAdd.Arithmetic.addInPlace, addInPlaceEpr]
    | cons a' as' =>
      cases ys with
      | nil => simp [ECDSAAdd.Arithmetic.addInPlace, addInPlaceEpr]
      | cons b bs =>
        cases bs with
        | nil => simp [ECDSAAdd.Arithmetic.addInPlace, addInPlaceEpr]
        | cons b' bs' =>
          cases carry with
          | nil => simp [ECDSAAdd.Arithmetic.addInPlace, addInPlaceEpr]
          | cons c cs =>
            simp only [ECDSAAdd.Arithmetic.addInPlace, addInPlaceEpr, progEpr_append,
              progEpr_majority_eq, progEpr_eraseCarry_eq, ih, progEpr_cons, progEpr_nil, instrEpr]
            omega

theorem progEpr_addInPlace {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs ys carry : List Wire) (cin : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.addInPlace xs ys carry cin) ≤
      20 * (xs.length - 1) + 2 := by
  induction xs generalizing ys carry cin with
  | nil => simp [ECDSAAdd.Arithmetic.addInPlace]
  | cons a as ih =>
    cases as with
    | nil =>
      cases ys with
      | nil => simp [ECDSAAdd.Arithmetic.addInPlace]
      | cons b bs =>
        cases bs with
        | nil =>
          have h1 := cxEpr_le_one own a b
          have h2 := cxEpr_le_one own cin b
          simp only [ECDSAAdd.Arithmetic.addInPlace, progEpr_cons, progEpr_nil, instrEpr,
            List.length_singleton]; omega
        | cons _ _ => simp [ECDSAAdd.Arithmetic.addInPlace]
    | cons a' as' =>
      cases ys with
      | nil => simp [ECDSAAdd.Arithmetic.addInPlace]
      | cons b bs =>
        cases bs with
        | nil => simp [ECDSAAdd.Arithmetic.addInPlace]
        | cons b' bs' =>
          cases carry with
          | nil => simp [ECDSAAdd.Arithmetic.addInPlace]
          | cons c cs =>
            have hm := progEpr_majority own qOwn a b cin c
            have he := progEpr_eraseCarry own qOwn a b cin c
            have h1 := cxEpr_le_one own a b
            have h2 := cxEpr_le_one own cin b
            have hrec := ih (b' :: bs') cs c
            simp only [ECDSAAdd.Arithmetic.addInPlace, progEpr_append, progEpr_cons,
              progEpr_nil, instrEpr, List.length_cons] at hrec ⊢
            omega

theorem progEpr_receiverAdd {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs ys carry : List Wire) (cin : Wire) (hxy : xs.length = ys.length) :
    progEpr own qOwn (ECDSAAdd.Frontier.W.ReverseCarry.receiverAdd xs ys carry cin) ≤
      20 * (xs.length - 2) + 6 := by
  induction xs generalizing ys carry cin with
  | nil => simp [ECDSAAdd.Frontier.W.ReverseCarry.receiverAdd]
  | cons a as ih =>
    cases as with
    | nil =>
      cases ys with
      | nil => simp at hxy
      | cons b bs =>
        cases bs with
        | nil =>
          have h1 := cxEpr_le_one own a b
          have h2 := cxEpr_le_one own cin b
          simp only [ECDSAAdd.Frontier.W.ReverseCarry.receiverAdd, progEpr_cons, progEpr_nil,
            instrEpr, List.length_singleton]; omega
        | cons _ _ => simp at hxy
    | cons a' as' =>
      cases ys with
      | nil => simp at hxy
      | cons b bs =>
        cases bs with
        | nil => simp at hxy
        | cons b' bs' =>
          cases carry with
          | nil => simp [ECDSAAdd.Frontier.W.ReverseCarry.receiverAdd]
          | cons c cs =>
            simp only [ECDSAAdd.Frontier.W.ReverseCarry.receiverAdd]
            by_cases hlast : as' = [] ∧ bs' = []
            · rw [if_pos hlast]
              have he := progEpr_eraseCarry own qOwn a b cin b'
              have h1 := cxEpr_le_one own a' b'
              have h2 := cxEpr_le_one own a b
              have h3 := cxEpr_le_one own cin b
              simp only [progEpr_append, progEpr_cons, progEpr_nil, instrEpr]; omega
            · rw [if_neg hlast]
              cases as' with
              | nil =>
                cases bs' with
                | nil => exact absurd ⟨rfl, rfl⟩ hlast
                | cons _ _ => simp at hxy
              | cons a'' as'' =>
                have hm := progEpr_majority own qOwn a b cin c
                have he := progEpr_eraseCarry own qOwn a b cin c
                have h1 := cxEpr_le_one own a b
                have h2 := cxEpr_le_one own cin b
                have hrec := ih (b' :: bs') cs c (by simpa using hxy)
                simp only [progEpr_append, progEpr_cons, progEpr_nil, instrEpr,
                  List.length_cons] at hrec ⊢
                omega

def compareChainEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (control : Option Wire) : List Wire → List Wire → List Wire → Wire → Wire → Nat
  | a :: as, b :: bs, c :: cs, cin, target =>
      majorityEpr own qOwn a b cin c +
        compareChainEpr own qOwn control as bs cs c target +
        eraseCarryEpr own a b cin
  | [], [], [], cin, target =>
      match control with
      | none => cxEpr own cin target
      | some c => cxEpr own c target + instrEpr own qOwn (.CCX c cin target)
  | _, _, _, _, _ => 0

def compareLtEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (control : Option Wire) (x y carry : List Wire) (cin target : Wire) : Nat :=
  compareChainEpr own qOwn control x y carry cin target

theorem progEpr_compareChain_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (control : Option Wire) (x y carry : List Wire) (cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.compareChain control x y carry cin target) =
      compareChainEpr own qOwn control x y carry cin target := by
  induction x generalizing y carry cin with
  | nil =>
    cases y with
    | cons _ _ => simp [ECDSAAdd.Arithmetic.compareChain, compareChainEpr]
    | nil =>
      cases carry with
      | cons _ _ => simp [ECDSAAdd.Arithmetic.compareChain, compareChainEpr]
      | nil =>
        cases control with
        | none => simp [ECDSAAdd.Arithmetic.compareChain, ECDSAAdd.Arithmetic.flipBelow,
            compareChainEpr, instrEpr]
        | some c => simp [ECDSAAdd.Arithmetic.compareChain, ECDSAAdd.Arithmetic.flipBelow,
            compareChainEpr, instrEpr]
  | cons a as ih =>
    cases y with
    | nil => simp [ECDSAAdd.Arithmetic.compareChain, compareChainEpr]
    | cons b bs =>
      cases carry with
      | nil => simp [ECDSAAdd.Arithmetic.compareChain, compareChainEpr]
      | cons c cs =>
        simp only [ECDSAAdd.Arithmetic.compareChain, compareChainEpr, progEpr_append,
          progEpr_majority_eq, progEpr_eraseCarry_eq, ih]

theorem progEpr_compareLt_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (control : Option Wire) (x y carry : List Wire) (cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.compareLt control x y carry cin target) =
      compareLtEpr own qOwn control x y carry cin target := by
  simp [ECDSAAdd.Arithmetic.compareLt, compareLtEpr, progEpr_notRegister, progEpr_compareChain_eq]

theorem progEpr_compareLt {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (control : Option Wire) (x y carry : List Wire) (cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.compareLt control x y carry cin target) ≤
      18 * x.length + (if control.isSome then 11 else 1) := by
  rw [progEpr_compareLt_eq]; unfold compareLtEpr
  induction x generalizing y carry cin with
  | nil =>
    cases y with
    | cons _ _ => simp [compareChainEpr]
    | nil =>
      cases carry with
      | cons _ _ => simp [compareChainEpr]
      | nil =>
        cases control with
        | none =>
          have h := cxEpr_le_one own cin target
          simp only [compareChainEpr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            List.length_nil]; omega
        | some c =>
          have h1 := cxEpr_le_one own c target
          have h2 := instrEpr_ccx_le own qOwn c cin target
          simp only [compareChainEpr, Option.isSome_some, ↓reduceIte, List.length_nil]; omega
  | cons a as ih =>
    cases y with
    | nil => simp [compareChainEpr]
    | cons b bs =>
      cases carry with
      | nil => simp [compareChainEpr]
      | cons c cs =>
        have hm : majorityEpr own qOwn a b cin c ≤ 15 := by
          rw [← progEpr_majority_eq]; exact progEpr_majority own qOwn a b cin c
        have he : eraseCarryEpr own a b cin ≤ 3 := by
          rw [← progEpr_eraseCarry_eq (carry := c)]; exact progEpr_eraseCarry own qOwn a b cin c
        have hrec := ih bs cs c
        simp only [compareChainEpr, List.length_cons] at hrec ⊢
        omega

theorem progEpr_compareLt_none {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (x y carry : List Wire) (cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.compareLt none x y carry cin target) ≤
      18 * x.length + 1 := by
  simpa using progEpr_compareLt own qOwn none x y carry cin target

theorem progEpr_swapRegisters_le_zip {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (a b : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.swapRegisters c a b) ≤
      2 * listZipEpr own b a + ccxUnknownCtrlZipEpr own qOwn a b := by
  have h1 := progEpr_copyRegister_none_eq own qOwn b a
  have h2 := progEpr_copyRegister_some_le_zip own qOwn c a b
  simp only [ECDSAAdd.Arithmetic.swapRegisters, progEpr_append, h1]; omega

theorem progEpr_swapRegisters {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (a b : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.swapRegisters c a b) ≤
      2 * listZipEpr own b a + 10 * a.length := by
  have h1 := progEpr_swapRegisters_le_zip own qOwn c a b
  have h2 := ccxUnknownCtrlZipEpr_le_left own qOwn a b
  omega

theorem progEpr_swapRegisters_blind {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (a b : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.swapRegisters c a b) ≤ 12 * a.length := by
  have h1 := progEpr_swapRegisters own qOwn c a b
  have h2 := listZipEpr_le_right own b a
  omega

def mappedBitCost (b : ECDSAAdd.Arithmetic.MappedBit) : Nat :=
  match b.wire with
  | none => if b.flip then 14 else 12
  | some _ => 20

def mappedLastCost (b : ECDSAAdd.Arithmetic.MappedBit) : Nat :=
  match b.wire with
  | none => 1
  | some _ => 2

def mappedAddBound : List ECDSAAdd.Arithmetic.MappedBit → Nat
  | [] => 0
  | [b] => mappedLastCost b
  | b :: b' :: bs => mappedBitCost b + mappedAddBound (b' :: bs)

private theorem progEpr_mappedBit_step {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (b : ECDSAAdd.Arithmetic.MappedBit) (y cin c : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedMajority b y cin c) +
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedEraseCarry b y cin c) +
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedSum b y cin) ≤ mappedBitCost b := by
  rcases b with ⟨w, fl⟩
  cases w with
  | none =>
    cases fl with
    | false =>
      have h1 := instrEpr_ccx_le own qOwn y cin c
      have h2 := cxEpr_le_one own y cin
      have h3 := cxEpr_le_one own cin y
      simp only [ECDSAAdd.Arithmetic.mappedMajority, ECDSAAdd.Arithmetic.mappedEraseCarry,
        ECDSAAdd.Arithmetic.mappedSum, mappedBitCost, Bool.false_eq_true, ↓reduceIte,
        progEpr_append, progEpr_cons, progEpr_nil, instrEpr_X, instrEpr_CX, instrEpr_measureX,
        corrEpr, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
      omega
    | true =>
      have h1 := cxEpr_le_one own y c
      have h2 := cxEpr_le_one own cin c
      have h3 := instrEpr_ccx_le own qOwn y cin c
      have h4 := cxEpr_le_one own y cin
      have h5 := cxEpr_le_one own cin y
      simp only [ECDSAAdd.Arithmetic.mappedMajority, ECDSAAdd.Arithmetic.mappedEraseCarry,
        ECDSAAdd.Arithmetic.mappedSum, mappedBitCost, ↓reduceIte,
        progEpr_append, progEpr_cons, progEpr_nil, instrEpr_X, instrEpr_CX, instrEpr_measureX,
        corrEpr, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
      omega
  | some a =>
    have h1 := cxEpr_le_one own a y
    have h2 := cxEpr_le_one own cin y
    cases fl with
    | false =>
      have hm := progEpr_majority own qOwn a y cin c
      have he := progEpr_eraseCarry own qOwn a y cin c
      simp only [ECDSAAdd.Arithmetic.mappedMajority, ECDSAAdd.Arithmetic.mappedEraseCarry,
        ECDSAAdd.Arithmetic.mappedSum, mappedBitCost, Bool.false_eq_true, ↓reduceIte,
        progEpr_append, progEpr_cons, progEpr_nil, instrEpr]
      omega
    | true =>
      have hm := progEpr_borrowMajority own qOwn a y cin c
      have he := progEpr_eraseBorrow own qOwn a y cin c
      simp only [ECDSAAdd.Arithmetic.mappedMajority, ECDSAAdd.Arithmetic.mappedEraseCarry,
        ECDSAAdd.Arithmetic.mappedSum, mappedBitCost, ↓reduceIte,
        progEpr_append, progEpr_cons, progEpr_nil, instrEpr]
      omega

private theorem progEpr_mappedSum_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (b : ECDSAAdd.Arithmetic.MappedBit) (y cin : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedSum b y cin) ≤ mappedLastCost b := by
  rcases b with ⟨w, fl⟩
  have h2 := cxEpr_le_one own cin y
  cases w with
  | none =>
    cases fl <;> simp only [ECDSAAdd.Arithmetic.mappedSum, mappedLastCost, Bool.false_eq_true,
      ↓reduceIte, progEpr_append, progEpr_cons, progEpr_nil, instrEpr] <;> omega
  | some a =>
    have h1 := cxEpr_le_one own a y
    cases fl <;> simp only [ECDSAAdd.Arithmetic.mappedSum, mappedLastCost, Bool.false_eq_true,
      ↓reduceIte, progEpr_append, progEpr_cons, progEpr_nil, instrEpr] <;> omega

theorem progEpr_mappedAdd_le_bound {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (bits : List ECDSAAdd.Arithmetic.MappedBit) (ys carry : List Wire) (cin : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedAdd bits ys carry cin) ≤ mappedAddBound bits := by
  induction bits generalizing ys carry cin with
  | nil => simp [ECDSAAdd.Arithmetic.mappedAdd, mappedAddBound]
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases ys with
      | nil => simp [ECDSAAdd.Arithmetic.mappedAdd, mappedAddBound]
      | cons y ys' =>
        cases ys' with
        | nil =>
          simpa [ECDSAAdd.Arithmetic.mappedAdd, mappedAddBound] using progEpr_mappedSum_le own qOwn b y cin
        | cons _ _ => simp [ECDSAAdd.Arithmetic.mappedAdd, mappedAddBound]
    | cons b' bs' =>
      cases ys with
      | nil => simp [ECDSAAdd.Arithmetic.mappedAdd, mappedAddBound]
      | cons y ys' =>
        cases ys' with
        | nil => simp [ECDSAAdd.Arithmetic.mappedAdd, mappedAddBound]
        | cons y' ys'' =>
          cases carry with
          | nil => simp [ECDSAAdd.Arithmetic.mappedAdd, mappedAddBound]
          | cons c cs =>
            have hstep := progEpr_mappedBit_step own qOwn b y cin c
            have hrec := ih (y' :: ys'') cs c
            simp only [ECDSAAdd.Arithmetic.mappedAdd, mappedAddBound, progEpr_append] at hrec ⊢
            omega

private theorem mappedAddBound_le_general (bits : List ECDSAAdd.Arithmetic.MappedBit) :
    mappedAddBound bits ≤ 20 * (bits.length - 1) + 2 := by
  induction bits with
  | nil => simp [mappedAddBound]
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hl : mappedLastCost b ≤ 2 := by
        rcases b with ⟨w, fl⟩; cases w <;> simp [mappedLastCost]
      simp only [mappedAddBound, List.length_singleton]; omega
    | cons b' bs' =>
      have hb : mappedBitCost b ≤ 20 := by
        rcases b with ⟨w, fl⟩; cases w <;> cases fl <;> simp [mappedBitCost]
      simp only [mappedAddBound, List.length_cons] at ih ⊢; omega

theorem progEpr_mappedAdd {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (bits : List ECDSAAdd.Arithmetic.MappedBit) (ys carry : List Wire) (cin : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedAdd bits ys carry cin) ≤
      20 * (bits.length - 1) + 2 :=
  (progEpr_mappedAdd_le_bound own qOwn bits ys carry cin).trans (mappedAddBound_le_general bits)

private theorem mappedAddBound_constant_none (n k : Nat) :
    mappedAddBound (ECDSAAdd.Arithmetic.mappedConstant none n k) ≤
      12 * (n - 1) + 2 * popcount n k + 1 := by
  induction n generalizing k with
  | zero => simp [ECDSAAdd.Arithmetic.mappedConstant, mappedAddBound, popcount]
  | succ n ih =>
    cases n with
    | zero =>
      simp only [ECDSAAdd.Arithmetic.mappedConstant, mappedAddBound, ECDSAAdd.Arithmetic.mappedConstantBit,
        Option.isNone_none, popcount]
      split_ifs <;> simp [mappedLastCost]
    | succ m =>
      have hrec := ih (k / 2)
      simp only [ECDSAAdd.Arithmetic.mappedConstant, mappedAddBound, ECDSAAdd.Arithmetic.mappedConstantBit,
        Option.isNone_none, popcount] at hrec ⊢
      by_cases hk : k % 2 = 1
      · simp only [hk, decide_true, ↓reduceIte, mappedBitCost]; omega
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, mappedBitCost]; omega

private theorem mappedAddBound_constant_some (c : Wire) (n k : Nat) :
    mappedAddBound (ECDSAAdd.Arithmetic.mappedConstant (some c) n k) ≤
      12 * (n - 1) + 8 * popcount n k + 2 := by
  induction n generalizing k with
  | zero => simp [ECDSAAdd.Arithmetic.mappedConstant, mappedAddBound, popcount]
  | succ n ih =>
    cases n with
    | zero =>
      simp only [ECDSAAdd.Arithmetic.mappedConstant, mappedAddBound, ECDSAAdd.Arithmetic.mappedConstantBit,
        Option.isNone_some, popcount]
      split_ifs <;> simp [mappedLastCost]
    | succ m =>
      have hrec := ih (k / 2)
      simp only [ECDSAAdd.Arithmetic.mappedConstant, mappedAddBound, ECDSAAdd.Arithmetic.mappedConstantBit,
        Option.isNone_some, popcount] at hrec ⊢
      by_cases hk : k % 2 = 1
      · simp only [hk, decide_true, ↓reduceIte, mappedBitCost]; omega
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, mappedBitCost]; omega

theorem progEpr_mappedConstAdd_none {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (ys carry : List Wire) (cin : Wire) (k : Nat) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedConstAdd none ys carry cin k) ≤
      12 * (ys.length - 1) + 2 * popcount ys.length k + 1 :=
  (progEpr_mappedAdd_le_bound own qOwn _ ys carry cin).trans
    (mappedAddBound_constant_none ys.length k)

theorem progEpr_mappedConstAdd_some {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (ys carry : List Wire) (cin : Wire) (k : Nat) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedConstAdd (some c) ys carry cin k) ≤
      12 * (ys.length - 1) + 8 * popcount ys.length k + 2 :=
  (progEpr_mappedAdd_le_bound own qOwn _ ys carry cin).trans
    (mappedAddBound_constant_some c ys.length k)

theorem progEpr_mappedConstAdd {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Option Wire) (ys carry : List Wire) (cin : Wire) (k : Nat) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedConstAdd c ys carry cin k) ≤
      20 * (ys.length - 1) + 2 := by
  have h := progEpr_mappedAdd own qOwn (ECDSAAdd.Arithmetic.mappedConstant c ys.length k) ys carry cin
  rw [ECDSAAdd.Arithmetic.mappedConstant_length] at h
  exact h

theorem progEpr_eraseLtChain {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (x y carry : List Wire) (cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.eraseLtChain x y carry cin target) ≤
      18 * (y.length - 1) + 3 := by
  induction y generalizing x carry cin with
  | nil => simp [ECDSAAdd.Arithmetic.eraseLtChain]
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases x with
      | nil => simp [ECDSAAdd.Arithmetic.eraseLtChain]
      | cons a as =>
        cases as with
        | nil =>
          simpa [ECDSAAdd.Arithmetic.eraseLtChain] using progEpr_eraseBorrow own qOwn a b cin target
        | cons _ _ => simp [ECDSAAdd.Arithmetic.eraseLtChain]
    | cons b' bs' =>
      cases x with
      | nil => simp [ECDSAAdd.Arithmetic.eraseLtChain]
      | cons a as =>
        cases as with
        | nil => simp [ECDSAAdd.Arithmetic.eraseLtChain]
        | cons a' as' =>
          cases carry with
          | nil => simp [ECDSAAdd.Arithmetic.eraseLtChain]
          | cons c cs =>
            have hm := progEpr_borrowMajority own qOwn a b cin c
            have he := progEpr_eraseBorrow own qOwn a b cin c
            have hrec := ih (a' :: as') cs c
            simp only [ECDSAAdd.Arithmetic.eraseLtChain, progEpr_append, List.length_cons] at hrec ⊢
            omega

private theorem progEpr_constantBorrow {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (bit : Bool) (x cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.constantBorrow bit x cin target) ≤ 12 := by
  have h1 := cxEpr_le_one own x target
  have h2 := cxEpr_le_one own cin target
  have h3 := instrEpr_ccx_le own qOwn x cin target
  cases bit <;>
    simp only [ECDSAAdd.Arithmetic.constantBorrow, ECDSAAdd.Arithmetic.mappedMajority,
      Bool.false_eq_true, ↓reduceIte, progEpr_append, progEpr_cons, progEpr_nil,
      instrEpr_X, instrEpr_CX] <;>
    omega

private theorem progEpr_constantBorrowErase {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (bit : Bool) (x cin target : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.constantBorrowErase bit x cin target) ≤ 1 := by
  have h1 := cxEpr_le_one own x cin
  cases bit <;>
    simp only [ECDSAAdd.Arithmetic.constantBorrowErase, ECDSAAdd.Arithmetic.mappedEraseCarry,
      Bool.false_eq_true, ↓reduceIte, progEpr_append, progEpr_cons, progEpr_nil, instrEpr, corrEpr,
      List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] <;>
    omega

theorem progEpr_compareConstantLt {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs carry : List Wire) (cin target : Wire) (k : Nat) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.compareConstantLt xs carry cin target k) ≤
      13 * (xs.length - 1) + 12 := by
  induction xs generalizing carry cin k with
  | nil => simp [ECDSAAdd.Arithmetic.compareConstantLt]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simpa [ECDSAAdd.Arithmetic.compareConstantLt] using
        progEpr_constantBorrow own qOwn (decide (k % 2 = 1)) x cin target
    | cons x' xs' =>
      cases carry with
      | nil => simp [ECDSAAdd.Arithmetic.compareConstantLt]
      | cons c cs =>
        have hb := progEpr_constantBorrow own qOwn (decide (k % 2 = 1)) x cin c
        have he := progEpr_constantBorrowErase own qOwn (decide (k % 2 = 1)) x cin c
        have hrec := ih cs c (k / 2)
        simp only [ECDSAAdd.Arithmetic.compareConstantLt, progEpr_append, List.length_cons] at hrec ⊢
        omega

theorem progEpr_compareConstantGe {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs carry : List Wire) (cin target : Wire) (k : Nat) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.compareConstantGe xs carry cin target k) ≤
      13 * (xs.length - 1) + 12 := by
  have h := progEpr_compareConstantLt own qOwn xs carry cin target k
  simp only [ECDSAAdd.Arithmetic.compareConstantGe, progEpr_append, progEpr_cons, progEpr_nil,
    instrEpr, Nat.add_zero]
  exact h

theorem progEpr_cuccaroAdd {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b : List Wire) (cin : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.cuccaroAdd a b cin) ≤ 24 * (a.length - 1) + 2 := by
  induction a generalizing b cin with
  | nil =>
    cases b <;> simp [ECDSAAdd.Arithmetic.cuccaroAdd]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => simp [ECDSAAdd.Arithmetic.cuccaroAdd]
      | cons y ys =>
        cases ys with
        | nil =>
          have h1 := cxEpr_le_one own x y
          have h2 := cxEpr_le_one own cin y
          simp only [ECDSAAdd.Arithmetic.cuccaroAdd, progEpr_cons, progEpr_nil, instrEpr,
            List.length_singleton]; omega
        | cons _ _ => simp [ECDSAAdd.Arithmetic.cuccaroAdd]
    | cons x' xs' =>
      cases b with
      | nil => simp [ECDSAAdd.Arithmetic.cuccaroAdd]
      | cons y ys =>
        cases ys with
        | nil => simp [ECDSAAdd.Arithmetic.cuccaroAdd]
        | cons y' ys' =>
          have hm : progEpr own qOwn (ECDSAAdd.Arithmetic.cuccaroMaj x y cin) ≤ 12 := by
            have h1 := cxEpr_le_one own x y
            have h2 := cxEpr_le_one own x cin
            have h3 := instrEpr_ccx_le own qOwn y cin x
            simp only [ECDSAAdd.Arithmetic.cuccaroMaj, progEpr_cons, progEpr_nil, instrEpr_CX]; omega
          have hu : progEpr own qOwn (ECDSAAdd.Arithmetic.cuccaroUma x y cin) ≤ 12 := by
            have h1 := instrEpr_ccx_le own qOwn y cin x
            have h2 := cxEpr_le_one own x cin
            have h3 := cxEpr_le_one own cin y
            simp only [ECDSAAdd.Arithmetic.cuccaroUma, progEpr_cons, progEpr_nil, instrEpr_CX]; omega
          have hrec := ih (y' :: ys') x
          simp only [ECDSAAdd.Arithmetic.cuccaroAdd, progEpr_append, List.length_cons] at hrec ⊢
          omega

/-! ## Section 3. Tight Bounds on All `Schedule27` Arithmetic Subcircuits -/

private theorem popcount_256_cNat : popcount 256 cNat = 7 := by decide
private theorem popcount_257_cNat : popcount 257 cNat = 7 := by decide
private theorem popcount_66_cNat : popcount 66 cNat = 7 := by decide

private theorem sqC_eq_cNat : ECDSAAdd.Arithmetic.SquareReduction.c = cNat := by
  norm_num [ECDSAAdd.Arithmetic.SquareReduction.c, cNat]

/-! ### 3.1 `exactRSub`, `lowQXRSub`, `lowQYRSub` (`≤ 12,900`) -/

theorem progEpr_exactRSub_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (L : ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout) (hw : L.Widths 256) :
    progEpr own qOwn (exactRSub L cNat) ≤ 12900 := by
  have hsum := progEpr_mappedAdd own qOwn
    (ECDSAAdd.Arithmetic.mappedRead L.src false ++ [{ wire := none, flip := false }])
    L.extended L.carry L.cin
  simp only [List.length_append, List.length_singleton, ECDSAAdd.Arithmetic.mappedRead_length,
    hw.src] at hsum
  have hcorr := progEpr_mappedConstAdd_some own qOwn L.high L.out
    (L.carry.take (L.out.length - 1)) L.cin cNat
  rw [hw.out, popcount_256_cNat] at hcorr
  have her := progEpr_eraseLtChain own qOwn L.src L.out
    (L.carry.take (L.out.length - 1)) L.cin L.high
  rw [hw.out] at her
  simp only [exactRSub, ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout.sum, progEpr_append,
    progEpr_notRegister, progEpr_cons, progEpr_nil, instrEpr_X, hw.out, Nat.zero_add, Nat.add_zero]
  omega

theorem progEpr_lowQXRSub_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn lowQXRSub ≤ 12900 := by
  rw [lowQXRSub, sqC_eq_cNat]
  exact progEpr_exactRSub_le own qOwn xRSubLayout xRSubLayout_widths

theorem progEpr_lowQYRSub_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn lowQYRSub ≤ 12900 := by
  rw [lowQYRSub, sqC_eq_cNat]
  exact progEpr_exactRSub_le own qOwn yRSubLayout yRSubLayout_widths

/-! ### 3.2 `windowedModAdd` (`≤ 7,100`) -/

theorem progEpr_windowedModAdd_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (tmp y carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    progEpr own qOwn (windowedModAdd ybFK ybFW tmp y carry cout cin zpad) ≤ 7100 := by
  have hfk : ybFK = 34 := rfl
  have hfw : ybFW = 66 := rfl
  rw [hfk, hfw]
  have h1 := progEpr_addInPlace own qOwn (tmp ++ [zpad]) (y ++ [cout]) carry cin
  simp only [List.length_append, List.length_singleton, htmp] at h1
  have hm := progEpr_maskedConstant_le_popcount own qOwn cout ((carry.drop 66).take 66) cNat
  have hm_len : ((carry.drop 66).take 66).length = 66 := by simp [hcar]
  rw [hm_len, popcount_66_cNat] at hm
  have h2 := progEpr_addInPlace own qOwn ((carry.drop 66).take 66) (y.take 66) (carry.take 65) cin
  rw [hm_len] at h2
  have h3 := progEpr_compareLt_none own qOwn (y.drop (256 - 34)) (tmp.drop (256 - 34))
    (carry.take 34) cin cout
  simp only [List.length_drop, hy] at h3
  simp only [windowedModAdd, ECDSAAdd.Arithmetic.maskedAddConst, progEpr_append,
    show (66 : Nat) - 1 = 65 from rfl]
  omega

/-! ### 3.3 `lowQCondNegY` (`≤ 5,400`) -/

theorem progEpr_lowQCondNegY_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (ctrl : Wire) :
    progEpr own qOwn (lowQCondNegY ctrl) ≤ 5400 := by
  have h1 := progEpr_maskedConstant own qOwn ctrl negYLayout1355.word
    (2 ^ negYLayout1355.word.length - 1)
  have h2 := progEpr_mappedConstAdd own qOwn (some ctrl) negYLayout1355.word
    negYLayout1355.carries negYLayout1355.cin (ECDSAAdd.p + 1)
  have hw : negYLayout1355.word.length = 256 := pointY_len
  rw [hw] at h1 h2
  simp only [lowQCondNegY, ECDSAAdd.Arithmetic.CompactRecoveryNegateLayout.reflection,
    ECDSAAdd.Arithmetic.CompactRecoveryNegateLayout.complement,
    ECDSAAdd.Arithmetic.CompactRecoveryNegateLayout.add, progEpr_append, hw]
  omega

/-! ### 3.4 `lowQSquare` (`≤ 1,950,000`) -/

private theorem progEpr_signedSquareRow_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (xs dst pad carry : List Wire) (hp : 1 ≤ pad.length) (hd : dst.length = xs.length + 1) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.signedSquareRow c xs dst pad carry) ≤
      22 * xs.length + 3 := by
  have h1 := progEpr_xorWhenFalse own qOwn c (dst.take xs.length)
  have h2 := progEpr_addInPlace own qOwn (xs ++ pad.take 1) dst (carry.take xs.length) c
  have h3 := progEpr_xorWhenFalse own qOwn c dst
  simp only [List.length_take, List.length_append, hd] at h1 h2 h3
  have hpad : min 1 pad.length = 1 := Nat.min_eq_left hp
  rw [hpad] at h2
  simp only [ECDSAAdd.Arithmetic.signedSquareRow, progEpr_append]
  omega

private theorem progEpr_signedSquareRowClear_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (c : Wire) (xs dst pad carry : List Wire) (hp : 1 ≤ pad.length) (hd : dst.length = xs.length + 1) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.signedSquareRowClear c xs dst pad carry) ≤
      22 * xs.length + 3 := by
  have h1 := progEpr_xorWhenFalse own qOwn c dst
  have h2 := progEpr_addInPlace own qOwn (xs ++ pad.take 1) dst (carry.take xs.length) c
  have h3 := progEpr_xorWhenFalse own qOwn c (dst.take xs.length)
  simp only [List.length_take, List.length_append, hd] at h1 h2 h3
  have hpad : min 1 pad.length = 1 := Nat.min_eq_left hp
  rw [hpad] at h2
  simp only [ECDSAAdd.Arithmetic.signedSquareRowClear, progEpr_append, progEpr_notRegister]
  omega

private theorem progEpr_signedSquareRows_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs dst pad carry : List Wire) (hp : 1 ≤ pad.length) (hd : dst.length = 2 * xs.length) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.signedSquareRows xs dst pad carry) ≤
      11 * xs.length * (xs.length - 1) + 3 * (xs.length - 1) := by
  induction xs generalizing dst with
  | nil => simp [ECDSAAdd.Arithmetic.signedSquareRows]
  | cons c tail ih =>
    cases tail with
    | nil => simp [ECDSAAdd.Arithmetic.signedSquareRows]
    | cons d rest =>
      have hsub_len : ((dst.drop 1).take ((d :: rest).length + 1)).length = (d :: rest).length + 1 := by
        simp [hd]; omega
      have hrow := progEpr_signedSquareRow_le own qOwn c (d :: rest)
        ((dst.drop 1).take ((d :: rest).length + 1)) pad carry hp hsub_len
      have hrec := ih (dst.drop 2) (by simp [hd]; omega)
      simp only [ECDSAAdd.Arithmetic.signedSquareRows, progEpr_append, List.length_cons,
        Nat.add_sub_cancel] at hrow hrec ⊢
      set k := rest.length + 1
      have hstep : 11 * k * rest.length + 22 * k = 11 * (k + 1) * k := by
        dsimp only [k]; ring
      omega

private theorem progEpr_signedSquareRowsClear_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs dst pad carry : List Wire) (hp : 1 ≤ pad.length) (hd : dst.length = 2 * xs.length) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.signedSquareRowsClear xs dst pad carry) ≤
      11 * xs.length * (xs.length - 1) + 3 * (xs.length - 1) := by
  induction xs generalizing dst with
  | nil => simp [ECDSAAdd.Arithmetic.signedSquareRowsClear]
  | cons c tail ih =>
    cases tail with
    | nil => simp [ECDSAAdd.Arithmetic.signedSquareRowsClear]
    | cons d rest =>
      have hsub_len : ((dst.drop 1).take ((d :: rest).length + 1)).length = (d :: rest).length + 1 := by
        simp [hd]; omega
      have hrow := progEpr_signedSquareRowClear_le own qOwn c (d :: rest)
        ((dst.drop 1).take ((d :: rest).length + 1)) pad carry hp hsub_len
      have hrec := ih (dst.drop 2) (by simp [hd]; omega)
      simp only [ECDSAAdd.Arithmetic.signedSquareRowsClear, progEpr_append, List.length_cons,
        Nat.add_sub_cancel] at hrow hrec ⊢
      set k := rest.length + 1
      have hstep : 11 * k * rest.length + 22 * k = 11 * (k + 1) * k := by
        dsimp only [k]; ring
      omega

private theorem progEpr_signedSquareTop_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs dst : List Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.signedSquareTop xs dst) ≤ 1 := by
  induction xs generalizing dst with
  | nil => simp [ECDSAAdd.Arithmetic.signedSquareTop]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases dst with
      | nil => simp [ECDSAAdd.Arithmetic.signedSquareTop]
      | cons _ dst' =>
        cases dst' with
        | nil => simp [ECDSAAdd.Arithmetic.signedSquareTop]
        | cons z _ =>
          have h := cxEpr_le_one own x z
          simp only [ECDSAAdd.Arithmetic.signedSquareTop, progEpr_cons, progEpr_nil, instrEpr]; omega
    | cons x' xs' =>
      cases dst with
      | nil => simp [ECDSAAdd.Arithmetic.signedSquareTop]
      | cons _ dst' =>
        cases dst' with
        | nil => simp [ECDSAAdd.Arithmetic.signedSquareTop]
        | cons _ dst'' => exact ih dst''

private theorem progEpr_mappedSignedSquare_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (xs dst pad carry : List Wire) (cin : Wire)
    (hx : 1 ≤ xs.length) (hp : 1 ≤ pad.length) (hd : dst.length = 2 * xs.length) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedSignedSquare xs dst pad carry cin) ≤
      11 * xs.length * (xs.length - 1) + 3 * (xs.length - 1) + 40 * xs.length - 17 ∧
    progEpr own qOwn (ECDSAAdd.Arithmetic.mappedSignedSquareClear xs dst pad carry cin) ≤
      11 * xs.length * (xs.length - 1) + 3 * (xs.length - 1) + 40 * xs.length - 17 := by
  have hr1 := progEpr_signedSquareRows_le own qOwn xs dst pad carry hp hd
  have hr2 := progEpr_signedSquareRowsClear_le own qOwn xs dst pad carry hp hd
  have htop := progEpr_signedSquareTop_le own qOwn xs dst
  have hd_add := progEpr_mappedAdd own qOwn (ECDSAAdd.Arithmetic.mappedDiagonal xs) dst (carry.take (dst.length - 1)) cin
  rw [ECDSAAdd.Arithmetic.mappedDiagonal_length xs (by omega)] at hd_add
  constructor
  · simp only [ECDSAAdd.Arithmetic.mappedSignedSquare, ECDSAAdd.Arithmetic.mappedDiagSub,
      ECDSAAdd.Arithmetic.mappedSub, progEpr_append, progEpr_notRegister]
    omega
  · simp only [ECDSAAdd.Arithmetic.mappedSignedSquareClear, ECDSAAdd.Arithmetic.mappedDiagAdd,
      progEpr_append]
    omega

private theorem progEpr_measuredCore_program_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (L : ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout) (hw : L.Widths 256) :
    progEpr own qOwn (L.program ECDSAAdd.Arithmetic.SquareReduction.c ECDSAAdd.Arithmetic.SquareReduction.p) ≤ 16175 := by
  have hsum := progEpr_mappedAdd own qOwn
    (ECDSAAdd.Arithmetic.mappedRead L.src false ++ [{ wire := none, flip := false }])
    L.extended L.carry L.cin
  simp only [List.length_append, List.length_singleton, ECDSAAdd.Arithmetic.mappedRead_length,
    hw.src] at hsum
  have hge := progEpr_compareConstantGe own qOwn L.out (L.carry.take (L.out.length - 1))
    L.cin L.flag ECDSAAdd.Arithmetic.SquareReduction.p
  rw [hw.out] at hge
  have hcorr := progEpr_mappedConstAdd_some own qOwn L.flag L.extended L.carry L.cin
    ECDSAAdd.Arithmetic.SquareReduction.c
  have hext : L.extended.length = 257 := by simp [ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout.extended, hw.out]
  rw [hext, sqC_eq_cNat, popcount_257_cNat] at hcorr
  have her := progEpr_eraseLtChain own qOwn L.out L.src (L.carry.take (256 - 1)) L.cin L.flag
  rw [hw.src] at her
  have hcx1 := cxEpr_le_one own L.high L.flag
  have hcx2 := cxEpr_le_one own L.flag L.high
  simp only [ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout.program,
    ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout.sum, progEpr_append, progEpr_cons,
    progEpr_nil, instrEpr_CX, hw.out, sqC_eq_cNat]
  omega

private theorem progEpr_sqLayout_reflectOutput_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn sqLayout.reflectOutput ≤ 3573 := by
  have h := progEpr_mappedConstAdd_none own qOwn sqLayout.core.out sqLayout.shortCarry
    sqLayout.core.cin ECDSAAdd.Arithmetic.SquareReduction.p
  have hout : sqLayout.core.out.length = 256 := pointX_len
  have hpc : popcount 256 ECDSAAdd.Arithmetic.SquareReduction.p ≤ 256 := popcount_le 256 _
  rw [hout] at h
  simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.reflectOutput,
    progEpr_append, progEpr_notRegister]
  omega

private theorem progEpr_sqLayout_measuredFold_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (f : ECDSAAdd.Arithmetic.MeasuredSquareFold) (hsrc : f.src.length ≤ 256) :
    progEpr own qOwn (sqLayout.measuredFold f) ≤
      16687 + (if f.canonical then 0 else 14874) := by
  have hcore_w : sqLayout.measuredCore.Widths 256 :=
    ⟨sqLayout_widths.core.work, sqLayout_widths.core.out, by
      simp [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredCore,
        ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.foldCarry,
        sqLayout.foldPad_length sqLayout_widths]⟩
  have hcore := progEpr_measuredCore_program_le own qOwn sqLayout.measuredCore hcore_w
  have hcp := progEpr_copyRegister_none own qOwn f.src (sqLayout.foldDestination f)
  have hnorm : progEpr own qOwn sqLayout.normalizeSource ≤ 6445 := by
    have h1 := progEpr_compareConstantGe own qOwn sqLayout.core.work sqLayout.shortCarry
      sqLayout.core.cin sqLayout.core.normFlag ECDSAAdd.Arithmetic.SquareReduction.p
    have h2 := progEpr_mappedConstAdd_some own qOwn sqLayout.core.normFlag sqLayout.core.work
      sqLayout.shortCarry sqLayout.core.cin ECDSAAdd.Arithmetic.SquareReduction.c
    rw [sqLayout_widths.core.work] at h1 h2
    rw [sqC_eq_cNat, popcount_256_cNat] at h2
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.normalizeSource, progEpr_append,
      sqC_eq_cNat]
    omega
  have hrest : progEpr own qOwn sqLayout.restoreSource ≤ 8429 := by
    have h1 := progEpr_mappedConstAdd own qOwn (some sqLayout.core.normFlag) sqLayout.core.work
      sqLayout.shortCarry sqLayout.core.cin ECDSAAdd.Arithmetic.SquareReduction.p
    have h2 := progEpr_compareConstantGe own qOwn sqLayout.core.work sqLayout.shortCarry
      sqLayout.core.cin sqLayout.core.normFlag ECDSAAdd.Arithmetic.SquareReduction.p
    rw [sqLayout_widths.core.work] at h1 h2
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.restoreSource, progEpr_append]
    omega
  simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredFold, progEpr_append]
  cases f.canonical <;> simp only [Bool.false_eq_true, ↓reduceIte, progEpr_nil] <;> omega

private def foldItemsBound : Bool → List (Bool × Bool) → Nat
  | _, [] => 0
  | orient, (neg, canon) :: rest =>
      (if orient = neg then 0 else 3573) +
      (16687 + (if canon then 0 else 14874)) +
      foldItemsBound neg rest

private theorem progEpr_sqLayout_measuredFolds_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (orient : Bool) (fs : List ECDSAAdd.Arithmetic.MeasuredSquareFold)
    (hlen : ∀ f ∈ fs, f.src.length ≤ 256) :
    progEpr own qOwn (sqLayout.measuredFolds orient fs) ≤
      foldItemsBound orient (fs.map fun f => (f.negative, f.canonical)) := by
  induction fs generalizing orient with
  | nil => simp [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredFolds, foldItemsBound]
  | cons f fs ih =>
    have hf := progEpr_sqLayout_measuredFold_le own qOwn f (hlen f List.mem_cons_self)
    have href := progEpr_sqLayout_reflectOutput_le own qOwn
    have hrec := ih f.negative (fun g hg => hlen g (List.mem_cons_of_mem _ hg))
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredFolds, List.map_cons,
      foldItemsBound, progEpr_append] at hrec ⊢
    by_cases he : orient = f.negative
    · simp only [he, ↓reduceIte, progEpr_nil]; omega
    · simp only [he, ↓reduceIte]; omega

private theorem progEpr_sqLayout_withMeasuredSquare_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (control : Wire) (src dst : List Wire) (body : ECDSAAdd.Program)
    (hsrc_lo : 1 ≤ src.length) (hsrc_hi : src.length ≤ 129) (hdst : dst.length = 2 * src.length) :
    progEpr own qOwn (sqLayout.withMeasuredSquare control src dst body) ≤
      22 * src.length + 2 * (11 * src.length * (src.length - 1) + 3 * (src.length - 1) + 40 * src.length - 17) +
      progEpr own qOwn body := by
  have hcp := progEpr_copyRegister_some own qOwn control src (sqLayout.inputBank.take src.length)
  have her := progEpr_eraseMask own qOwn control src (sqLayout.inputBank.take src.length)
  have hin_len : (sqLayout.inputBank.take src.length).length = src.length := by
    simp [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.inputBank, sqLayout_widths.core.work]; omega
  have hpad_len : 1 ≤ sqLayout.leafPad.length := by
    simp [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.leafPad,
      sqLayout.foldPad_length sqLayout_widths]
  have hsq := progEpr_mappedSignedSquare_le own qOwn (sqLayout.inputBank.take src.length) dst
    sqLayout.leafPad sqLayout.leafCarry sqLayout.core.cin (by omega) hpad_len (by rw [hin_len]; exact hdst)
  rw [hin_len] at hsq
  simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.withMeasuredSquare, progEpr_append]
  omega

theorem progEpr_lowQSquare_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn lowQSquare ≤ 1950000 := by
  have hneg := progEpr_lowQXRSub_le own qOwn
  have hprod : sqLayout.core.product.length = 258 := sqLayout_widths.core.product
  have hrot128 : sqLayout.rotated128.length = 256 := by
    simp [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.rotated128, hprod]
  have hrotFull (j : Nat) (hj : j ≤ 256) :
      (ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.rotateFull
        (sqLayout.core.product.take 256) j).length = 256 := by
    simp [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.rotateFull, hprod]
  have hA_len : ∀ f ∈ sqLayout.measuredAItems, f.src.length ≤ 256 := by
    intro f hf
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredAItems,
      ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.nafMinusOneItems,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hprod, hrot128]
  have hB_len : ∀ f ∈ sqLayout.measuredBItems, f.src.length ≤ 256 := by
    intro f hf
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredBItems,
      ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.nafMinusOneItems,
      ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.shiftedProductItems,
      ↓reduceIte, show (4 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 0 by decide,
      show (10 : Nat) ≠ 0 by decide, show (32 : Nat) ≠ 0 by decide,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hprod, hrot128, hrotFull]
  have hC_len : ∀ f ∈ sqLayout.measuredCItems, f.src.length ≤ 256 := by
    intro f hf
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredCItems,
      ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.nafMinusOneItems,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hprod, hrot128]
  have hA_folds := progEpr_sqLayout_measuredFolds_le own qOwn false sqLayout.measuredAItems hA_len
  have hB_folds := progEpr_sqLayout_measuredFolds_le own qOwn false sqLayout.measuredBItems hB_len
  have hC_folds := progEpr_sqLayout_measuredFolds_le own qOwn true sqLayout.measuredCItems hC_len
  have hA_val : foldItemsBound false (sqLayout.measuredAItems.map fun f => (f.negative, f.canonical)) = 114414 := by
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredAItems,
      ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.nafMinusOneItems,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    decide
  have hB_val : foldItemsBound false (sqLayout.measuredBItems.map fun f => (f.negative, f.canonical)) = 539807 := by
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredBItems,
      ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.nafMinusOneItems,
      ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.shiftedProductItems,
      ↓reduceIte, show (4 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 0 by decide,
      show (10 : Nat) ≠ 0 by decide, show (32 : Nat) ≠ 0 by decide,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    decide
  have hC_val : foldItemsBound true (sqLayout.measuredCItems.map fun f => (f.negative, f.canonical)) = 107268 := by
    simp only [ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredCItems,
      ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.nafMinusOneItems,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    decide
  rw [hA_val] at hA_folds
  rw [hB_val] at hB_folds
  rw [hC_val] at hC_folds
  have hlow := sqLayout.core.low_length sqLayout_widths.core
  have hhi := sqLayout.core.high_length sqLayout_widths.core
  have hsum := sqLayout.core.sum_length sqLayout_widths.core
  have hbrA := progEpr_sqLayout_withMeasuredSquare_le own qOwn sqCtrl sqLayout.core.low
    (sqLayout.core.product.take 256) (sqLayout.measuredFolds false sqLayout.measuredAItems)
    (by omega) (by omega) (by simp [hprod, hlow])
  have hbrB := progEpr_sqLayout_withMeasuredSquare_le own qOwn sqCtrl sqLayout.core.high
    (sqLayout.core.product.take 256) (sqLayout.measuredFolds false sqLayout.measuredBItems)
    (by omega) (by omega) (by simp [hprod, hhi])
  have hbrC := progEpr_sqLayout_withMeasuredSquare_le own qOwn sqCtrl sqLayout.core.sum
    sqLayout.core.product (sqLayout.measuredFolds true sqLayout.measuredCItems)
    (by omega) (by omega) (by simp [hprod, hsum])
  rw [hlow] at hbrA; rw [hhi] at hbrB; rw [hsum] at hbrC
  have hprep : progEpr own qOwn sqLayout.core.prepareSum ≤ 3074 := by
    have h := progEpr_cuccaroAdd own qOwn (sqLayout.core.low ++ [sqLayout.core.pad.getD 0 0])
      sqLayout.core.sum sqLayout.core.cin
    simp only [List.length_append, List.length_singleton, hlow] at h
    exact h
  have hclr : progEpr own qOwn sqLayout.core.clearSum ≤ 3074 := by
    rw [ECDSAAdd.Arithmetic.CuccaroStreamedSquareLayout.clearSum, progEpr_reverse]; exact hprep
  have href := progEpr_sqLayout_reflectOutput_le own qOwn
  simp only [lowQSquare, lowQNegX, ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredProgram,
    ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredBranchA,
    ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredBranchB,
    ECDSAAdd.Arithmetic.CuccaroStreamedSquareWideLayout.measuredBranchC,
    progEpr_append, progEpr_cons, progEpr_nil, instrEpr]
  omega

/-! ### 3.5 `pmForward460` & `pmReverse460` (`≤ 2,450,000` each) -/

private theorem progEpr_skywalkSignToggle_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b t : Wire) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.skywalkSignToggle a b t) ≤ 2 := by
  have h1 := cxEpr_le_one own a t
  have h2 := cxEpr_le_one own b t
  simp only [ECDSAAdd.Arithmetic.skywalkSignToggle, progEpr_cons, progEpr_nil, instrEpr]; omega

private theorem progEpr_narrowSignedRecord_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (L : ECDSAAdd.Arithmetic.NarrowSignedRecordLayout) (n : Nat) (hn : 1 ≤ n) (hle : n ≤ L.x.length)
    (hy : L.y.length = L.x.length) :
    progEpr own qOwn (ECDSAAdd.Arithmetic.narrowSignedRecord L n) ≤
      21 * n + L.x.length - 14 := by
  have ht := progEpr_skywalkSignToggle_le own qOwn L.sx L.sy L.q
  have hs1 := progEpr_signComplement own qOwn L.q (L.x.take n)
  have ha := progEpr_addInPlace own qOwn (L.x.take n) (L.y.take n) (L.carry.take (n - 1)) L.q
  have hs2 := progEpr_signComplement own qOwn L.q (L.y.drop n)
  simp only [List.length_take, List.length_drop, hy, Nat.min_eq_left hle] at hs1 ha hs2
  simp only [ECDSAAdd.Arithmetic.narrowSignedRecord, ECDSAAdd.Arithmetic.signedRecord,
    ECDSAAdd.Arithmetic.signedAdd, progEpr_append]
  omega

private theorem progEpr_narrowReceiver_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (L : ECDSAAdd.Arithmetic.NarrowSignedRecordLayout) (n : Nat) (hn : 2 ≤ n) (hle : n ≤ L.x.length)
    (hy : L.y.length = L.x.length) :
    progEpr own qOwn (ECDSAAdd.Frontier.W.ReverseCarry.narrowReceiver L n) ≤
      21 * n + L.x.length - 30 := by
  have ht := progEpr_skywalkSignToggle_le own qOwn L.sx L.sy L.q
  have hs1 := progEpr_signComplement own qOwn L.q (L.x.take n)
  have hr := progEpr_receiverAdd own qOwn (L.x.take n) (L.y.take n) (L.carry.take (n - 1)) L.q
    (by simp [hy])
  have hs2 := progEpr_signComplement own qOwn L.q (L.y.drop n)
  simp only [List.length_take, List.length_drop, hy, Nat.min_eq_left hle] at hs1 hr hs2
  simp only [ECDSAAdd.Frontier.W.ReverseCarry.narrowReceiver,
    ECDSAAdd.Frontier.W.ReverseCarry.receiverUnrecord,
    ECDSAAdd.Frontier.W.ReverseCarry.receiverSub, progEpr_append, progEpr_notRegister]
  omega

private theorem progEpr_signRepair_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b g t : Wire) :
    progEpr own qOwn (ECDSAAdd.Frontier.W.signRepair a b g t) ≤ 6 := by
  have h1 := cxEpr_le_one own a b
  have h2 := cxEpr_le_one own g b
  have h3 := cxEpr_le_one own b a
  have h4 := cxEpr_le_one own t b
  have h5 := cxEpr_le_one own t a
  simp only [ECDSAAdd.Frontier.W.signRepair, progEpr_cons, progEpr_nil, instrEpr, corrEpr,
    List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
  omega

def envTickFEprBound (E : EnvWidths) (i : Nat) : Nat :=
  15 * E.preW i + 19 * E.postW i - 23

def envTickREprBound (E : EnvWidths) (i : Nat) : Nat :=
  15 * E.preW i + 19 * E.postW i - 39

theorem progEpr_envTickF_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S)
    (hn : (ECDSAAdd.Arithmetic.skywalkPoolWires w).Nodup) :
    progEpr own qOwn (envTickF E w i) ≤ envTickFEprBound E i := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E w i hi hn
  have hviews := envTickLayout_views E w i hi
  have hlenH : (envTickLayout E w i).half.length = E.preW i := by
    rw [hviews.2.2.2.2, ECDSAAdd.Arithmetic.wireBlock_length]
  have hlenB : (envTickLayout E w i).b.length = E.preW i := by
    rw [hviews.2.2.2.1, ECDSAAdd.Arithmetic.wireBlock_length]
  have hlenAh : (envTickLayout E w i).ah.length = E.preW i - 1 := by
    rw [hviews.1, ECDSAAdd.Arithmetic.wireBlock_length]
  have hlenAmid : (envTickLayout E w i).aMid.length = E.preW i - 2 := by
    simp [envTickLayout, ECDSAAdd.Arithmetic.wireBlock_length]
  have hrec_views := ECDSAAdd.Arithmetic.narrowSkywalkRecord_views (envTickLayout E w i) hv
    (E.postW i) (by omega) (by omega)
  have hnr := progEpr_narrowSignedRecord_le own qOwn
    (ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout (envTickLayout E w i) (E.postW i))
    (E.postW i) (by omega) (by rw [hrec_views.1, hlenH]; omega)
    (by rw [hrec_views.1, hrec_views.2.1, hlenH, hlenB])
  rw [hrec_views.1, hlenH] at hnr
  have hclA : progEpr own qOwn (ECDSAAdd.Arithmetic.compactSkywalkSignRelease (envTickARelease E w i)) ≤
      E.preW i - E.postW i := by
    have h := progEpr_signComplement own qOwn (envTickARelease E w i).sign (envTickARelease E w i).released
    simpa [ECDSAAdd.Arithmetic.compactSkywalkSignRelease, envTickARelease,
      ECDSAAdd.Arithmetic.compactSkywalkSignWord, List.length_drop, hlenH] using h
  have hclB : progEpr own qOwn (ECDSAAdd.Arithmetic.compactSkywalkSignRelease (envTickBRelease E w i)) ≤
      E.preW i - E.postW i := by
    have h := progEpr_signComplement own qOwn (envTickBRelease E w i).sign (envTickBRelease E w i).released
    simpa [ECDSAAdd.Arithmetic.compactSkywalkSignRelease, envTickBRelease,
      ECDSAAdd.Arithmetic.compactSkywalkSignWord, List.length_drop, hlenB] using h
  have hcl : progEpr own qOwn (envTickCleanup E w i) ≤ 2 * (E.preW i - E.postW i) := by
    simp only [envTickCleanup, progEpr_append]; omega
  have hhalf : progEpr own qOwn (ECDSAAdd.Arithmetic.skywalkSignedHalf (envTickLayout E w i).aSign
      (envTickLayout E w i).ext) ≤ 1 := by
    have h := cxEpr_le_one own (envTickLayout E w i).aSign (envTickLayout E w i).ext
    simp only [ECDSAAdd.Arithmetic.skywalkSignedHalf, progEpr_cons, progEpr_nil, instrEpr]; omega
  have hprev : cxEpr own (envTickLayout E w i).previous (envTickLayout E w i).a0 ≤ 1 :=
    cxEpr_le_one own _ _
  have hab0 : cxEpr own (envTickLayout E w i).a0 (envTickLayout E w i).b0 ≤ 1 :=
    cxEpr_le_one own _ _
  unfold envTickF envTickFEprBound
  by_cases hdrop : E.postW i < E.preW i
  · rw [if_pos hdrop]
    have hsw := progEpr_swapRegisters_blind own qOwn (envTickLayout E w i).a0
      (envTickLayout E w i).aMid (envTickLayout E w i).bMid
    rw [hlenAmid] at hsw
    have hrep := progEpr_signRepair_le own qOwn (envTickLayout E w i).aSign (envTickLayout E w i).bSign
      (envTickLayout E w i).previous ((envTickLayout E w i).bMid.getD ((envTickLayout E w i).bMid.length - 1) 0)
    simp only [ECDSAAdd.Frontier.W.repairedRoute, ECDSAAdd.Frontier.W.repairedSwap,
      progEpr_append, progEpr_cons, progEpr_nil, instrEpr]
    omega
  · rw [if_neg hdrop]
    have hsw := progEpr_swapRegisters_blind own qOwn (envTickLayout E w i).a0
      (envTickLayout E w i).ah (envTickLayout E w i).bh
    rw [hlenAh] at hsw
    simp only [ECDSAAdd.Arithmetic.narrowSkywalkTick, ECDSAAdd.Arithmetic.skywalkRoute,
      progEpr_append, progEpr_cons, progEpr_nil, instrEpr]
    omega

theorem progEpr_envTickR_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (E : EnvWidths) (w : Nat → Wire) (i : Nat) (hi : i < E.S)
    (hn : (ECDSAAdd.Arithmetic.skywalkPoolWires w).Nodup) :
    progEpr own qOwn (envTickR E w i) ≤ envTickREprBound E i := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E w i hi hn
  have hviews := envTickLayout_views E w i hi
  have hlenH : (envTickLayout E w i).half.length = E.preW i := by
    rw [hviews.2.2.2.2, ECDSAAdd.Arithmetic.wireBlock_length]
  have hlenB : (envTickLayout E w i).b.length = E.preW i := by
    rw [hviews.2.2.2.1, ECDSAAdd.Arithmetic.wireBlock_length]
  have hlenAh : (envTickLayout E w i).ah.length = E.preW i - 1 := by
    rw [hviews.1, ECDSAAdd.Arithmetic.wireBlock_length]
  have hrec_views := ECDSAAdd.Arithmetic.narrowSkywalkRecord_views (envTickLayout E w i) hv
    (E.postW i) (by omega) (by omega)
  have hnr := progEpr_narrowReceiver_le own qOwn
    (ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout (envTickLayout E w i) (E.postW i))
    (E.postW i) (by omega) (by rw [hrec_views.1, hlenH]; omega)
    (by rw [hrec_views.1, hrec_views.2.1, hlenH, hlenB])
  rw [hrec_views.1, hlenH] at hnr
  have hexA : progEpr own qOwn (ECDSAAdd.Arithmetic.compactSkywalkSignExpand (envTickARelease E w i)) ≤
      E.preW i - E.postW i := by
    have h := progEpr_signComplement own qOwn (envTickARelease E w i).sign (envTickARelease E w i).released
    simpa [ECDSAAdd.Arithmetic.compactSkywalkSignExpand, envTickARelease,
      ECDSAAdd.Arithmetic.compactSkywalkSignWord, List.length_drop, hlenH] using h
  have hexB : progEpr own qOwn (ECDSAAdd.Arithmetic.compactSkywalkSignExpand (envTickBRelease E w i)) ≤
      E.preW i - E.postW i := by
    have h := progEpr_signComplement own qOwn (envTickBRelease E w i).sign (envTickBRelease E w i).released
    simpa [ECDSAAdd.Arithmetic.compactSkywalkSignExpand, envTickBRelease,
      ECDSAAdd.Arithmetic.compactSkywalkSignWord, List.length_drop, hlenB] using h
  have hex : progEpr own qOwn (envTickExpand E w i) ≤ 2 * (E.preW i - E.postW i) := by
    simp only [envTickExpand, progEpr_append]; omega
  have hsw := progEpr_swapRegisters_blind own qOwn (envTickLayout E w i).a0
    (envTickLayout E w i).ah (envTickLayout E w i).bh
  rw [hlenAh] at hsw
  have hhalf : progEpr own qOwn (ECDSAAdd.Arithmetic.skywalkSignedHalf (envTickLayout E w i).aSign
      (envTickLayout E w i).ext) ≤ 1 := by
    have h := cxEpr_le_one own (envTickLayout E w i).aSign (envTickLayout E w i).ext
    simp only [ECDSAAdd.Arithmetic.skywalkSignedHalf, progEpr_cons, progEpr_nil, instrEpr]; omega
  have hprev : cxEpr own (envTickLayout E w i).previous (envTickLayout E w i).a0 ≤ 1 :=
    cxEpr_le_one own _ _
  have hab0 : cxEpr own (envTickLayout E w i).a0 (envTickLayout E w i).b0 ≤ 1 :=
    cxEpr_le_one own _ _
  simp only [envTickR, ECDSAAdd.Frontier.W.ReverseCarry.receiverUntick, envTickREprBound,
    progEpr_append, progEpr_cons, progEpr_nil, instrEpr]
  omega

private theorem progEpr_envForwardOB5_seg_le {α : Type} [DecidableEq α]
    (E : EnvWidths) (i n : Nat) (h1 : 1 ≤ i) (hb : i + n ≤ E.S) :
    ∀ (own : Wire → α) (qOwn : α),
      progEpr own qOwn (envForwardOB5 E i n) ≤
        envSumRange (envTickFEprBound E) i n + 223 * envPackCount i n := by
  induction n generalizing i with
  | zero =>
    intro own qOwn
    simp [envForwardOB5, envSumRange, envPackCount]
  | succ n ih =>
    intro own qOwn
    have hren := progEpr_rename_le own qOwn (ECDSAAdd.Frontier.OB5.sig i)
      (envTickF E ECDSAAdd.Arithmetic.MappedCompressed.base i ++
        ECDSAAdd.Frontier.History5.packAfter ECDSAAdd.Arithmetic.MappedCompressed.base i)
    have ht := progEpr_envTickF_le (own ∘ ECDSAAdd.Frontier.OB5.sig i) qOwn E
      ECDSAAdd.Arithmetic.MappedCompressed.base i (by omega)
      ECDSAAdd.Arithmetic.MappedCompressed.base_pool_nodup
    have hpk : progEpr (own ∘ ECDSAAdd.Frontier.OB5.sig i) qOwn
        (ECDSAAdd.Frontier.History5.packAfter ECDSAAdd.Arithmetic.MappedCompressed.base i) ≤
        223 * (if ECDSAAdd.Frontier.History5.packDue i then 1 else 0) := by
      cases hdue : ECDSAAdd.Frontier.History5.packDue i
      · simp [ECDSAAdd.Frontier.History5.packAfter, hdue]
      · simp only [ECDSAAdd.Frontier.History5.packAfter, hdue, ↓reduceIte, Nat.mul_one]
        have h1 := progEpr_le_slots_add_nine_toffoli (own ∘ ECDSAAdd.Frontier.OB5.sig i) qOwn
          (ECDSAAdd.Frontier.History5.encode ECDSAAdd.Arithmetic.MappedCompressed.base (i - 5))
        have h2 := ECDSAAdd.Frontier.History5.codec_slots ECDSAAdd.Arithmetic.MappedCompressed.base (i - 5)
        have h3 := ECDSAAdd.Frontier.History5.encode_counts ECDSAAdd.Arithmetic.MappedCompressed.base (i - 5)
        omega
    have hrec := ih (i + 1) (by omega) (by omega) own qOwn
    rw [envForwardOB5, progEpr_append]
    simp only [progEpr_append] at hren
    simp only [envSumRange, envPackCount]
    cases hd : ECDSAAdd.Frontier.History5.packDue i <;> simp [hd] at hpk ⊢ <;> omega

private theorem progEpr_envReverseOB5_seg_le {α : Type} [DecidableEq α]
    (E : EnvWidths) (i n : Nat) (h1 : 1 ≤ i) (hb : i + n ≤ E.S) :
    ∀ (own : Wire → α) (qOwn : α),
      progEpr own qOwn (envReverseOB5 E i n) ≤
        envSumRange (envTickREprBound E) i n + 239 * envPackCount i n := by
  induction n generalizing i with
  | zero =>
    intro own qOwn
    simp [envReverseOB5, envSumRange, envPackCount]
  | succ n ih =>
    intro own qOwn
    have hren := progEpr_rename_le own qOwn (ECDSAAdd.Frontier.OB5.sig i)
      (ECDSAAdd.Frontier.History5.decodeBefore ECDSAAdd.Arithmetic.MappedCompressed.base i ++
        envTickR E ECDSAAdd.Arithmetic.MappedCompressed.base i)
    have ht := progEpr_envTickR_le (own ∘ ECDSAAdd.Frontier.OB5.sig i) qOwn E
      ECDSAAdd.Arithmetic.MappedCompressed.base i (by omega)
      ECDSAAdd.Arithmetic.MappedCompressed.base_pool_nodup
    have hpk : progEpr (own ∘ ECDSAAdd.Frontier.OB5.sig i) qOwn
        (ECDSAAdd.Frontier.History5.decodeBefore ECDSAAdd.Arithmetic.MappedCompressed.base i) ≤
        239 * (if ECDSAAdd.Frontier.History5.packDue i then 1 else 0) := by
      cases hdue : ECDSAAdd.Frontier.History5.packDue i
      · simp [ECDSAAdd.Frontier.History5.decodeBefore, hdue]
      · simp only [ECDSAAdd.Frontier.History5.decodeBefore, hdue, ↓reduceIte, Nat.mul_one]
        have h1 := progEpr_le_slots_add_nine_toffoli (own ∘ ECDSAAdd.Frontier.OB5.sig i) qOwn
          (ECDSAAdd.Frontier.History5.decode ECDSAAdd.Arithmetic.MappedCompressed.base (i - 5))
        have h2 := ECDSAAdd.Frontier.History5.codec_slots ECDSAAdd.Arithmetic.MappedCompressed.base (i - 5)
        have h3 := ECDSAAdd.Frontier.History5.decode_counts ECDSAAdd.Arithmetic.MappedCompressed.base (i - 5)
        omega
    have hrec := ih (i + 1) (by omega) (by omega) own qOwn
    rw [envReverseOB5, progEpr_append]
    simp only [progEpr_append] at hren
    simp only [envSumRange, envPackCount]
    cases hd : ECDSAAdd.Frontier.History5.packDue i <;> simp [hd] at hpk ⊢ <;> omega

private theorem env460_eprSums_exact :
    envSumRange (envTickFEprBound env460.toWidths) 1 454 = 2344498 ∧
    envSumRange (envTickREprBound env460.toWidths) 1 454 = 2337234 := by
  decide +kernel

theorem progEpr_pmForward460_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn pmForward460 ≤ 2380000 := by
  have hS : env460.toWidths.S = 455 := env460_S.1
  have h0 := progEpr_envForwardOB5_seg_le env460.toWidths 1 67 (by omega) (by rw [hS]; omega) own qOwn
  have h1 := progEpr_envForwardOB5_seg_le env460.toWidths 68 62 (by omega) (by rw [hS]; omega) (own ∘ sig2A) qOwn
  have h2 := progEpr_envForwardOB5_seg_le env460.toWidths 130 70 (by omega) (by rw [hS]; omega) (own ∘ sig2B) qOwn
  have h3 := progEpr_envForwardOB5_seg_le env460.toWidths 200 255 (by omega) (by rw [hS]) (own ∘ sig2C) qOwn
  have hr1 := progEpr_rename_le own qOwn swap1796
    (ECDSAAdd.Arithmetic.NativeFirstDirect.forward ECDSAAdd.Arithmetic.MappedCompressed.base)
  have hr2 := progEpr_rename_le own qOwn sig2A (envForwardOB5 env460.toWidths 68 62)
  have hr3 := progEpr_rename_le own qOwn sig2B (envForwardOB5 env460.toWidths 130 70)
  have hr4 := progEpr_rename_le own qOwn sig2C (envForwardOB5 env460.toWidths 200 255 ++ envClear env460 ++ envPackLast env460)
  have hnf_epr := progEpr_le_slots_add_nine_toffoli (own ∘ swap1796) qOwn
    (ECDSAAdd.Arithmetic.NativeFirstDirect.forward ECDSAAdd.Arithmetic.MappedCompressed.base)
  have hnf_sl := (ECDSAAdd.Baselines.nativeFirst_gateSlots_le ECDSAAdd.Arithmetic.MappedCompressed.base).1
  have hnf_c := (ECDSAAdd.Arithmetic.NativeFirstDirect.forward_counts ECDSAAdd.Arithmetic.MappedCompressed.base).1
  have hcl_epr := progEpr_le_slots_add_nine_toffoli (own ∘ sig2C) qOwn (envClear env460)
  have hcl_c := envClear_counts env460
  have hpk_epr := progEpr_le_slots_add_nine_toffoli (own ∘ sig2C) qOwn (envPackLast env460)
  have hpk_c := envPackDecodeLast_props env460
  have hsumF : envSumRange (envTickFEprBound env460.toWidths) 1 67 +
      envSumRange (envTickFEprBound env460.toWidths) 68 62 +
      envSumRange (envTickFEprBound env460.toWidths) 130 70 +
      envSumRange (envTickFEprBound env460.toWidths) 200 255 = 2344498 := by
    rw [← envSumRange_split _ 1 67 62, ← envSumRange_split _ 1 129 70, ← envSumRange_split _ 1 199 255]
    exact env460_eprSums_exact.1
  have hpack : envPackCount 1 67 + envPackCount 68 62 + envPackCount 130 70 + envPackCount 200 255 = 90 := by
    rw [← envPackCount_split 1 67 62, ← envPackCount_split 1 129 70, ← envPackCount_split 1 199 255]
    exact env460_counts_exact.2.2.2.2
  rw [pmForward460]
  simp only [progEpr_append] at hr4 ⊢
  omega

theorem progEpr_pmReverse460_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn pmReverse460 ≤ 2380000 := by
  have hS : env460.toWidths.S = 455 := env460_S.1
  have h0 := progEpr_envReverseOB5_seg_le env460.toWidths 1 67 (by omega) (by rw [hS]; omega) own qOwn
  have h1 := progEpr_envReverseOB5_seg_le env460.toWidths 68 62 (by omega) (by rw [hS]; omega) (own ∘ sig2A) qOwn
  have h2 := progEpr_envReverseOB5_seg_le env460.toWidths 130 70 (by omega) (by rw [hS]; omega) (own ∘ sig2B) qOwn
  have h3 := progEpr_envReverseOB5_seg_le env460.toWidths 200 255 (by omega) (by rw [hS]) (own ∘ sig2C) qOwn
  have hr1 := progEpr_rename_le own qOwn swap1796
    (ECDSAAdd.Arithmetic.NativeFirstKnown.inverse ECDSAAdd.Arithmetic.MappedCompressed.base)
  have hr2 := progEpr_rename_le own qOwn sig2A (envReverseOB5 env460.toWidths 68 62)
  have hr3 := progEpr_rename_le own qOwn sig2B (envReverseOB5 env460.toWidths 130 70)
  have hr4 := progEpr_rename_le own qOwn sig2C (envDecodeLast env460 ++ envClear env460 ++ envReverseOB5 env460.toWidths 200 255)
  have hni_epr := progEpr_le_slots_add_nine_toffoli (own ∘ swap1796) qOwn
    (ECDSAAdd.Arithmetic.NativeFirstKnown.inverse ECDSAAdd.Arithmetic.MappedCompressed.base)
  have hni_sl := (ECDSAAdd.Baselines.nativeFirst_gateSlots_le ECDSAAdd.Arithmetic.MappedCompressed.base).2
  have hni_c := (ECDSAAdd.Arithmetic.NativeFirstKnown.inverse_counts ECDSAAdd.Arithmetic.MappedCompressed.base).1
  have hcl_epr := progEpr_le_slots_add_nine_toffoli (own ∘ sig2C) qOwn (envClear env460)
  have hcl_c := envClear_counts env460
  have hdec_epr := progEpr_le_slots_add_nine_toffoli (own ∘ sig2C) qOwn (envDecodeLast env460)
  have hdec_c := envPackDecodeLast_props env460
  have hsumR : envSumRange (envTickREprBound env460.toWidths) 1 67 +
      envSumRange (envTickREprBound env460.toWidths) 68 62 +
      envSumRange (envTickREprBound env460.toWidths) 130 70 +
      envSumRange (envTickREprBound env460.toWidths) 200 255 = 2337234 := by
    rw [← envSumRange_split _ 1 67 62, ← envSumRange_split _ 1 129 70, ← envSumRange_split _ 1 199 255]
    exact env460_eprSums_exact.2
  have hpack : envPackCount 1 67 + envPackCount 68 62 + envPackCount 130 70 + envPackCount 200 255 = 90 := by
    rw [← envPackCount_split 1 67 62, ← envPackCount_split 1 129 70, ← envPackCount_split 1 199 255]
    exact env460_counts_exact.2.2.2.2
  rw [pmReverse460]
  simp only [progEpr_append] at hr4 ⊢
  omega

/-! ### 3.6 Partition-Aware `pmReplayDiv460`, `pmReplayMul460`, `pmDivPhys`, `pmMulPhys` -/

def wChunkedAdd3Epr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (src tgt carry : List Wire) (zpad cin0 bc0 bc1 ov : Wire) (ck : Nat) : Nat :=
  let s0 := src.take 86
  let s1 := (src.drop 86).take 85
  let s2 := src.drop 171
  let t0 := tgt.take 86
  let t1 := (tgt.drop 86).take 85
  let t2 := tgt.drop 171
  addInPlaceEpr own qOwn (s0 ++ [zpad]) (t0 ++ [bc0]) carry cin0 +
  addInPlaceEpr own qOwn (s1 ++ [zpad]) (t1 ++ [bc1]) (carry.take 85) bc0 +
  compareLtEpr own qOwn none (t0.drop (86 - ck)) (s0.drop (86 - ck)) (carry.take ck) cin0 bc0 +
  addInPlaceEpr own qOwn (s2 ++ [zpad]) (t2 ++ [ov]) (carry.take 85) bc1 +
  compareLtEpr own qOwn none (t1.drop (85 - ck)) (s1.drop (85 - ck)) (carry.take ck) cin0 bc1

theorem progEpr_wChunkedAdd3_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (src tgt carry : List Wire) (zpad cin0 bc0 bc1 ov : Wire) (ck : Nat) :
    progEpr own qOwn (wChunkedAdd3 src tgt carry zpad cin0 bc0 bc1 ov ck) =
      wChunkedAdd3Epr own qOwn src tgt carry zpad cin0 bc0 bc1 ov ck := by
  simp only [wChunkedAdd3, wChunkedAdd3Epr, progEpr_append,
    progEpr_addInPlace_eq, progEpr_compareLt_eq]

def xorOptEpr {α : Type} [DecidableEq α] (own : Wire → α) (extra : Option Wire) (op : Wire) : Nat :=
  match extra with
  | none => 0
  | some e => cxEpr own e op

def pmFoldStepEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (op : Wire) (extra : Option Wire) (b cin c : Wire) : Nat :=
  2 * xorOptEpr own extra op + majorityEpr own qOwn op b cin c

def pmFoldEraseEpr {α : Type} [DecidableEq α] (own : Wire → α)
    (op : Wire) (extra : Option Wire) (b cin : Wire) : Nat :=
  2 * xorOptEpr own extra op + eraseCarryEpr own op b cin

def pmFoldSumEpr {α : Type} [DecidableEq α] (own : Wire → α)
    (op : Wire) (extra : Option Wire) (b cin : Wire) : Nat :=
  cxEpr own op b + cxEpr own cin b + xorOptEpr own extra b

def pmFoldChainEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (plusF plus2F minusF : Wire) : List Wire → List Wire → Wire → Nat → Nat
  | [b], _, cin, i =>
      let op := if cNat.testBit i then plusF else minusF
      let extra := if cNat.testBit (i - 1) then some plus2F else none
      pmFoldSumEpr own op extra b cin
  | b :: b' :: bs, c :: cs, cin, i =>
      let op := if cNat.testBit i then plusF else minusF
      let extra := if cNat.testBit (i - 1) then some plus2F else none
      pmFoldStepEpr own qOwn op extra b cin c +
      pmFoldChainEpr own qOwn plusF plus2F minusF (b' :: bs) cs c (i + 1) +
      pmFoldEraseEpr own op extra b cin +
      pmFoldSumEpr own op extra b cin
  | _, _, _, _ => 0

def pmFoldSelectedEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (acc carry : List Wire) (plusF plus2F minusF firstCarry : Wire) : Nat :=
  match acc with
  | [] => 0
  | b0 :: bs =>
      cxEpr own plusF b0 + cxEpr own minusF b0 +
      pmFoldChainEpr own qOwn plusF plus2F minusF bs carry firstCarry 1

private theorem progEpr_xorOpt_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (extra : Option Wire) (op : Wire) :
    progEpr own qOwn (xorOpt extra op) = xorOptEpr own extra op := by
  cases extra <;> simp [xorOpt, xorOptEpr, instrEpr]

private theorem progEpr_pmFoldStep_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (op : Wire) (extra : Option Wire) (b cin c : Wire) :
    progEpr own qOwn (pmFoldStep op extra b cin c) = pmFoldStepEpr own qOwn op extra b cin c := by
  simp only [pmFoldStep, pmFoldStepEpr, progEpr_append, progEpr_xorOpt_eq, progEpr_majority_eq]; omega

private theorem progEpr_pmFoldErase_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (op : Wire) (extra : Option Wire) (b cin c : Wire) :
    progEpr own qOwn (pmFoldErase op extra b cin c) = pmFoldEraseEpr own op extra b cin := by
  simp only [pmFoldErase, pmFoldEraseEpr, progEpr_append, progEpr_xorOpt_eq, progEpr_eraseCarry_eq]; omega

private theorem progEpr_pmFoldSum_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (op : Wire) (extra : Option Wire) (b cin : Wire) :
    progEpr own qOwn (pmFoldSum op extra b cin) = pmFoldSumEpr own op extra b cin := by
  cases extra <;> (simp [pmFoldSum, pmFoldSumEpr, xorOptEpr, instrEpr]; try omega)

private theorem progEpr_pmFoldChain_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (plusF plus2F minusF : Wire) (bs carry : List Wire) (cin : Wire) (i : Nat) :
    progEpr own qOwn (pmFoldChain plusF plus2F minusF bs carry cin i) =
      pmFoldChainEpr own qOwn plusF plus2F minusF bs carry cin i := by
  induction bs generalizing carry cin i with
  | nil => simp [pmFoldChain, pmFoldChainEpr]
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [pmFoldChain, pmFoldChainEpr, progEpr_pmFoldSum_eq]
    | cons b' bs' =>
      cases carry with
      | nil => simp [pmFoldChain, pmFoldChainEpr]
      | cons c cs =>
        simp only [pmFoldChain, pmFoldChainEpr, progEpr_append,
          progEpr_pmFoldStep_eq, progEpr_pmFoldErase_eq, progEpr_pmFoldSum_eq, ih]

theorem progEpr_pmFoldSelected_eq {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (acc carry : List Wire) (plusF plus2F minusF firstCarry : Wire) :
    progEpr own qOwn (pmFoldSelected acc carry plusF plus2F minusF firstCarry) =
      pmFoldSelectedEpr own qOwn acc carry plusF plus2F minusF firstCarry := by
  cases acc with
  | nil => simp [pmFoldSelected, pmFoldSelectedEpr]
  | cons b0 bs =>
    simp only [pmFoldSelected, pmFoldSelectedEpr, progEpr_append, progEpr_cons, progEpr_nil,
      instrEpr, progEpr_pmFoldChain_eq]
    omega

/-- Pure-`Nat` partition-aware bound for one regular `pmDivTick` (`t ≥ 2`). -/
def pmDivFixedTickEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) : Nat :=
  wChunkedAdd3Epr own qOwn pmYReg pmRReg pmCarry pmSc1 pmSc2 pmSc3 pmSc4 pmSc0 35 +
  pmFoldSelectedEpr own qOwn (pmRReg.take 69) (pmCarry.take 67) pmSc1 pmSc5 pmSc4 pmSc2 +
  compareLtEpr own qOwn none (pmRReg.drop 221) (pmYReg.drop 221) (pmCarry.take 35) pmSc2 pmSc0 +
  rotateEpr own (pmRReg ++ [pmSc1]) +
  2 * listZipEpr own pmYReg pmRReg +
  ccxUnknownCtrlZipEpr own qOwn pmRReg pmYReg +
  560

/-- Pure-`Nat` partition-aware bound for one regular `pmMulTick` (`t ≥ 2`). -/
def pmMulFixedTickEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) : Nat :=
  wChunkedAdd3Epr own qOwn pmYReg pmRReg pmCarry pmSc2 pmSc3 pmSc4 pmSc5 pmSc0 35 +
  pmFoldSelectedEpr own qOwn (pmRReg.take 69) (pmCarry.take 67) pmSc0 pmSc4 pmSc3 pmSc5 +
  compareLtEpr own qOwn none (pmRReg.drop 221) (pmYReg.drop 221) (pmCarry.take 35) pmSc2 pmSc0 +
  rotateEpr own (pmRReg ++ [pmSc1]) +
  2 * listZipEpr own pmYReg pmRReg +
  ccxUnknownCtrlZipEpr own qOwn pmRReg pmYReg +
  575

/-- Unified pure-`Nat` partition-aware per-tick evaluator for both `pmReplayDiv460` and `pmReplayMul460`. -/
def pmReplayFixedTickEpr {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) : Nat :=
  max (pmDivFixedTickEpr own qOwn) (pmMulFixedTickEpr own qOwn)

private theorem progEpr_pmAndCompute_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b t : Wire) :
    progEpr own qOwn (PMFusedCells.andCompute a b t) ≤ 10 := by
  have h := instrEpr_ccx_le own qOwn a b t
  simp only [PMFusedCells.andCompute, progEpr_cons, progEpr_nil]; omega

private theorem progEpr_pmAndUncompute_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (a b t : Wire) :
    progEpr own qOwn (PMFusedCells.andUncompute a b t) ≤ 1 := by
  have h := cxEpr_le_one own a b
  simp only [PMFusedCells.andUncompute, progEpr_cons, progEpr_nil, instrEpr, corrEpr,
    List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]; omega

private theorem progEpr_pmDivTick_ge2_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (t : Nat) (ht : 2 ≤ t) (gW sW : Wire) :
    progEpr own qOwn (pmDivTick 35 35 69 pmYReg t gW sW) ≤ pmReplayFixedTickEpr own qOwn := by
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  have hnot := progEpr_ctrlNotReg own qOwn gW pmRReg
  rw [pmRReg_len] at hnot
  have hsw := progEpr_swapRegisters_le_zip own qOwn sW pmRReg pmYReg
  have hc1 := progEpr_pmAndCompute_le own qOwn gW pmSc1 pmSc2
  have hc2 := progEpr_pmAndCompute_le own qOwn pmSc0 pmSc2 pmSc4
  have hc3 := progEpr_pmAndCompute_le own qOwn pmSc0 pmSc3 pmSc5
  have hu1 := progEpr_pmAndUncompute_le own qOwn pmSc0 pmSc3 pmSc5
  have hu2 := progEpr_pmAndUncompute_le own qOwn pmSc0 pmSc2 pmSc4
  have hu3 := progEpr_pmAndUncompute_le own qOwn gW pmSc1 pmSc2
  have hcx : ∀ u v, cxEpr own u v ≤ 1 := cxEpr_le_one own
  have hmid :
      progEpr own qOwn ([ECDSAAdd.Instr.CX (pmRReg.headD 0) pmSc1, ECDSAAdd.Instr.X gW]) ≤ 1 ∧
      progEpr own qOwn ([ECDSAAdd.Instr.X gW, ECDSAAdd.Instr.CX pmSc1 pmSc3,
        ECDSAAdd.Instr.CX pmSc2 pmSc3, ECDSAAdd.Instr.X pmSc0]) ≤ 2 ∧
      progEpr own qOwn ([ECDSAAdd.Instr.CX pmSc2 pmSc3, ECDSAAdd.Instr.CX pmSc1 pmSc3,
        ECDSAAdd.Instr.CX gW pmSc1, ECDSAAdd.Instr.CX pmSc4 pmSc1]) ≤ 4 ∧
      progEpr own qOwn ([ECDSAAdd.Instr.CX pmSc4 pmSc1, ECDSAAdd.Instr.CX gW pmSc1,
        ECDSAAdd.Instr.CX pmSc1 pmSc3, ECDSAAdd.Instr.CX pmSc2 pmSc3]) ≤ 4 ∧
      progEpr own qOwn ([ECDSAAdd.Instr.X pmSc0, ECDSAAdd.Instr.CX pmSc1 pmSc3,
        ECDSAAdd.Instr.CX pmSc2 pmSc3, ECDSAAdd.Instr.X gW]) ≤ 2 ∧
      progEpr own qOwn ([ECDSAAdd.Instr.X gW, ECDSAAdd.Instr.CX pmSc0 pmSc1,
        ECDSAAdd.Instr.CX gW pmSc1]) ≤ 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx (pmRReg.headD 0) pmSc1; omega
    · simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc1 pmSc3; have := hcx pmSc2 pmSc3; omega
    · simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc2 pmSc3; have := hcx pmSc1 pmSc3; have := hcx gW pmSc1; have := hcx pmSc4 pmSc1; omega
    · simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc4 pmSc1; have := hcx gW pmSc1; have := hcx pmSc1 pmSc3; have := hcx pmSc2 pmSc3; omega
    · simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc1 pmSc3; have := hcx pmSc2 pmSc3; omega
    · simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc0 pmSc1; have := hcx gW pmSc1; omega
  have hdiv : progEpr own qOwn (pmDivTick 35 35 69 pmYReg t gW sW) ≤ pmDivFixedTickEpr own qOwn := by
    rw [pmDivTick, if_neg ht0, if_neg ht1, pmAddHalve]
    simp only [progEpr_append, progEpr_wChunkedAdd3_eq, progEpr_pmFoldSelected_eq,
      progEpr_compareLt_eq, progEpr_rotateRight_eq, pmDivFixedTickEpr,
      show (69 : Nat) - 2 = 67 from rfl, show (256 : Nat) - 35 = 221 from rfl]
    have hx1 : progEpr own qOwn ([ECDSAAdd.Instr.X gW]) = 0 := rfl
    have hx2 : progEpr own qOwn ([ECDSAAdd.Instr.X pmSc0]) = 0 := rfl
    rw [hx1, hx2]
    omega
  exact hdiv.trans (Nat.le_max_left _ _)

private theorem progEpr_pmMulTick_ge2_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (t : Nat) (ht : 2 ≤ t) (gW sW : Wire) :
    progEpr own qOwn (pmMulTick 35 35 69 pmYReg t gW sW) ≤ pmReplayFixedTickEpr own qOwn := by
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  have hnot := progEpr_ctrlNotReg own qOwn gW pmRReg
  rw [pmRReg_len] at hnot
  have hsw := progEpr_swapRegisters_le_zip own qOwn sW pmRReg pmYReg
  let tmpBit := pmCarry.getLastD 0
  have hc1 := progEpr_pmAndCompute_le own qOwn pmSc1 tmpBit pmSc2
  have hc2 := progEpr_pmAndCompute_le own qOwn pmSc2 gW pmSc3
  have hc3 := progEpr_pmAndCompute_le own qOwn (pmRReg.headD 0) tmpBit pmSc5
  have hu1 := progEpr_pmAndUncompute_le own qOwn (pmRReg.headD 0) tmpBit pmSc5
  have hu2 := progEpr_pmAndUncompute_le own qOwn pmSc2 gW pmSc3
  have hu3 := progEpr_pmAndUncompute_le own qOwn pmSc1 tmpBit pmSc2
  have hcx : ∀ u v, cxEpr own u v ≤ 1 := cxEpr_le_one own
  have hm1 : progEpr own qOwn ([ECDSAAdd.Instr.CX gW tmpBit, ECDSAAdd.Instr.CX pmSc0 tmpBit]) ≤ 2 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx gW tmpBit; have := hcx pmSc0 tmpBit; omega
  have hm2 : progEpr own qOwn ([ECDSAAdd.Instr.CX pmSc0 tmpBit, ECDSAAdd.Instr.CX gW tmpBit]) ≤ 2 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc0 tmpBit; have := hcx gW tmpBit; omega
  have hm3 : progEpr own qOwn ([ECDSAAdd.Instr.CX pmSc2 pmSc4, ECDSAAdd.Instr.CX pmSc3 pmSc4]) ≤ 2 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc2 pmSc4; have := hcx pmSc3 pmSc4; omega
  have hm4 : progEpr own qOwn ([ECDSAAdd.Instr.CX pmSc1 tmpBit, ECDSAAdd.Instr.CX pmSc0 tmpBit]) ≤ 2 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc1 tmpBit; have := hcx pmSc0 tmpBit; omega
  have hm5 : progEpr own qOwn ([ECDSAAdd.Instr.CX pmSc0 tmpBit, ECDSAAdd.Instr.CX pmSc1 tmpBit]) ≤ 2 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc0 tmpBit; have := hcx pmSc1 tmpBit; omega
  have hm6 : progEpr own qOwn ([ECDSAAdd.Instr.CX pmSc1 pmSc0, ECDSAAdd.Instr.CX pmSc3 pmSc0]) ≤ 2 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]; have := hcx pmSc1 pmSc0; have := hcx pmSc3 pmSc0; omega
  have hm7 : progEpr own qOwn ([ECDSAAdd.Instr.CX pmSc3 pmSc0, ECDSAAdd.Instr.CX pmSc1 pmSc0,
      ECDSAAdd.Instr.CX pmSc1 tmpBit, ECDSAAdd.Instr.CX pmSc0 tmpBit,
      ECDSAAdd.Instr.CX tmpBit (pmRReg.headD 0)]) ≤ 5 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]
    have := hcx pmSc3 pmSc0; have := hcx pmSc1 pmSc0; have := hcx pmSc1 tmpBit
    have := hcx pmSc0 tmpBit; have := hcx tmpBit (pmRReg.headD 0); omega
  have hm8 : progEpr own qOwn ([ECDSAAdd.Instr.CX tmpBit (pmRReg.headD 0), ECDSAAdd.Instr.CX pmSc1 tmpBit,
      ECDSAAdd.Instr.CX pmSc0 tmpBit, ECDSAAdd.Instr.CX pmSc3 pmSc4,
      ECDSAAdd.Instr.CX pmSc2 pmSc4]) ≤ 5 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]
    have := hcx tmpBit (pmRReg.headD 0); have := hcx pmSc1 tmpBit; have := hcx pmSc0 tmpBit
    have := hcx pmSc3 pmSc4; have := hcx pmSc2 pmSc4; omega
  have hm9 : progEpr own qOwn ([ECDSAAdd.Instr.CX (pmRReg.headD 0) pmSc1, ECDSAAdd.Instr.CX gW pmSc1,
      ECDSAAdd.Instr.CX (pmYReg.headD 0) pmSc1, ECDSAAdd.Instr.CX pmSc0 pmSc1]) ≤ 4 := by
    simp only [progEpr_cons, progEpr_nil, instrEpr]
    have := hcx (pmRReg.headD 0) pmSc1; have := hcx gW pmSc1
    have := hcx (pmYReg.headD 0) pmSc1; have := hcx pmSc0 pmSc1; omega
  have hmul : progEpr own qOwn (pmMulTick 35 35 69 pmYReg t gW sW) ≤ pmMulFixedTickEpr own qOwn := by
    rw [pmMulTick, if_neg ht0, if_neg ht1, pmDoubleAdd]
    simp only [progEpr_append, progEpr_wChunkedAdd3_eq, progEpr_pmFoldSelected_eq,
      progEpr_compareLt_eq, progEpr_rotateLeft_eq, pmMulFixedTickEpr,
      show (69 : Nat) - 2 = 67 from rfl, show (256 : Nat) - 35 = 221 from rfl]
    dsimp only [tmpBit] at hc1 hc3 hu1 hu3 hm1 hm2 hm4 hm5 hm7 hm8
    omega
  exact hmul.trans (Nat.le_max_right _ _)

private theorem progEpr_pmStep1Div_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (g1 s1 : Wire) :
    progEpr own qOwn (pmStep1Div g1 s1 pmYReg pmRReg pmCarry pmSc0 pmSc1) ≤ 7800 := by
  have hcp := progEpr_copyRegister_none own qOwn pmYReg pmRReg
  have hnot := progEpr_ctrlNotReg own qOwn g1 pmRReg
  have hm1 := progEpr_mappedConstAdd own qOwn (some g1) (pmRReg.take 86) (pmCarry.take 85) pmSc1 (2 ^ 86 - (cNat - 1))
  have hm2 := progEpr_mappedConstAdd own qOwn (some pmSc0) (pmRReg.take 86) (pmCarry.take 85) pmSc1 (2 ^ 86 - cNat)
  have hrot := (progEpr_rotateRight_eq own qOwn (pmRReg ++ [pmSc0])).le.trans (rotateEpr_le own _)
  have hsw := progEpr_swapRegisters_blind own qOwn s1 pmRReg pmYReg
  have hcx := cxEpr_le_one own (pmRReg.headD 0) pmSc0
  simp only [pmYReg_len, pmRReg_len, List.length_take, List.length_append, List.length_singleton,
    Nat.min_eq_left (by decide : 86 ≤ 256)] at hcp hnot hm1 hm2 hrot hsw
  rw [pmStep1Div]
  simp only [progEpr_append, progEpr_cons, progEpr_nil, instrEpr]
  omega

private theorem progEpr_pmStep1Mul_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α)
    (g1 s1 : Wire) :
    progEpr own qOwn (pmStep1Mul g1 s1 pmYReg pmRReg pmCarry pmSc0 pmSc1) ≤ 7800 := by
  have hcp := progEpr_copyRegister_none own qOwn pmYReg pmRReg
  have hnot := progEpr_ctrlNotReg own qOwn g1 pmRReg
  have hm1 := progEpr_mappedConstAdd own qOwn (some pmSc0) (pmRReg.take 86) (pmCarry.take 85) pmSc1 cNat
  have hm2 := progEpr_mappedConstAdd own qOwn (some g1) (pmRReg.take 86) (pmCarry.take 85) pmSc1 (cNat - 1)
  have hrot := (progEpr_rotateLeft_eq own qOwn (pmRReg ++ [pmSc0])).le.trans (rotateEpr_le own _)
  have hsw := progEpr_swapRegisters_blind own qOwn s1 pmRReg pmYReg
  have hcx := cxEpr_le_one own (pmRReg.headD 0) pmSc0
  simp only [pmYReg_len, pmRReg_len, List.length_take, List.length_append, List.length_singleton,
    Nat.min_eq_left (by decide : 86 ≤ 256)] at hcp hnot hm1 hm2 hrot hsw
  rw [pmStep1Mul]
  simp only [progEpr_append, progEpr_cons, progEpr_nil, instrEpr]
  omega

private theorem range_map_sum_split0 (n : Nat) (f : Nat → Nat) (B0 B : Nat) (hn : 1 ≤ n)
    (h0 : f 0 ≤ B0) (hpos : ∀ g, 1 ≤ g → g < n → f g ≤ B) :
    ((List.range n).map f).sum ≤ B0 + (n - 1) * B := by
  have haux : ∀ (m : Nat), (∀ k, k < m → f (k + 1) ≤ B) →
      ((List.range' 1 m).map f).sum ≤ m * B := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range'_concat, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hrec := ih (fun k hk => hm k (by omega))
      have hlast := hm m (by omega)
      rw [show 1 + 1 * m = m + 1 by omega, Nat.succ_mul]
      omega
  have hr : List.range n = 0 :: List.range' 1 (n - 1) := by
    rw [List.range_eq_range', show n = (n - 1) + 1 by omega, List.range'_succ]
    simp
  rw [hr, List.map_cons, List.sum_cons]
  have hrest := haux (n - 1) (fun k hk => hpos (k + 1) (by omega) (by omega))
  omega

theorem progEpr_pmReplayDiv460_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn (pmReplayDiv460 35 35 69 pmYReg) ≤
      453 * pmReplayFixedTickEpr own qOwn + 51000 := by
  have hcodec (g : Nat) :
      progEpr own qOwn (ECDSAAdd.Frontier.MeasuredCodec5.decodeAt (groupMap g)) +
      progEpr own qOwn (ECDSAAdd.Frontier.MeasuredCodec5.encodeAt (groupMap g)) ≤ 462 := by
    have h1 := progEpr_le_slots_add_nine_toffoli own qOwn (ECDSAAdd.Frontier.MeasuredCodec5.decodeAt (groupMap g))
    have h2 := progEpr_le_slots_add_nine_toffoli own qOwn (ECDSAAdd.Frontier.MeasuredCodec5.encodeAt (groupMap g))
    have hs := ECDSAAdd.Frontier.MeasuredCodec5.slotsAt (groupMap g)
    have hc := ECDSAAdd.Frontier.MeasuredCodec5.countsAt (groupMap g)
    omega
  have hgrp0 : progEpr own qOwn (pmDivGroup 35 35 69 pmYReg 0) ≤
      462 + 7800 + 3 * pmReplayFixedTickEpr own qOwn := by
    have hc := hcodec 0
    have ht0 : progEpr own qOwn (pmDivTick 35 35 69 pmYReg 0 (groupMap 0 0) (groupMap 0 1)) = 0 := by
      simp [pmDivTick]
    have ht1 : progEpr own qOwn (pmDivTick 35 35 69 pmYReg 1 (groupMap 0 2) (groupMap 0 3)) ≤ 7800 := by
      simpa [pmDivTick] using progEpr_pmStep1Div_le own qOwn (groupMap 0 2) (groupMap 0 3)
    have ht2 := progEpr_pmDivTick_ge2_le own qOwn 2 (by decide) (groupMap 0 4) (groupMap 0 5)
    have ht3 := progEpr_pmDivTick_ge2_le own qOwn 3 (by decide) (groupMap 0 6) (groupMap 0 7)
    have ht4 := progEpr_pmDivTick_ge2_le own qOwn 4 (by decide) (groupMap 0 8) (groupMap 0 9)
    rw [pmDivGroup]; simp only [progEpr_append, Nat.mul_zero, Nat.zero_add]; omega
  have hgrp_pos (g : Nat) (hg : 1 ≤ g) : progEpr own qOwn (pmDivGroup 35 35 69 pmYReg g) ≤
      462 + 5 * pmReplayFixedTickEpr own qOwn := by
    have hc := hcodec g
    have ht0 := progEpr_pmDivTick_ge2_le own qOwn (5 * g + 0) (by omega) (groupMap g 0) (groupMap g 1)
    have ht1 := progEpr_pmDivTick_ge2_le own qOwn (5 * g + 1) (by omega) (groupMap g 2) (groupMap g 3)
    have ht2 := progEpr_pmDivTick_ge2_le own qOwn (5 * g + 2) (by omega) (groupMap g 4) (groupMap g 5)
    have ht3 := progEpr_pmDivTick_ge2_le own qOwn (5 * g + 3) (by omega) (groupMap g 6) (groupMap g 7)
    have ht4 := progEpr_pmDivTick_ge2_le own qOwn (5 * g + 4) (by omega) (groupMap g 8) (groupMap g 9)
    rw [pmDivGroup]; simp only [progEpr_append]; omega
  have hsum := range_map_sum_split0 91 (fun g => progEpr own qOwn (pmDivGroup 35 35 69 pmYReg g))
    (462 + 7800 + 3 * pmReplayFixedTickEpr own qOwn)
    (462 + 5 * pmReplayFixedTickEpr own qOwn) (by decide) hgrp0 (fun g hg _ => hgrp_pos g hg)
  have hcp := progEpr_copyRegister_none own qOwn pmYReg pmRReg
  rw [pmYReg_len] at hcp
  rw [pmReplayDiv460, progEpr_append, progEpr_flatMap]
  omega

theorem progEpr_pmReplayMul460_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn (pmReplayMul460 35 35 69 pmYReg) ≤
      453 * pmReplayFixedTickEpr own qOwn + 51000 := by
  have hcodec (g : Nat) :
      progEpr own qOwn (ECDSAAdd.Frontier.MeasuredCodec5.decodeAt (groupMap g)) +
      progEpr own qOwn (ECDSAAdd.Frontier.MeasuredCodec5.encodeAt (groupMap g)) ≤ 462 := by
    have h1 := progEpr_le_slots_add_nine_toffoli own qOwn (ECDSAAdd.Frontier.MeasuredCodec5.decodeAt (groupMap g))
    have h2 := progEpr_le_slots_add_nine_toffoli own qOwn (ECDSAAdd.Frontier.MeasuredCodec5.encodeAt (groupMap g))
    have hs := ECDSAAdd.Frontier.MeasuredCodec5.slotsAt (groupMap g)
    have hc := ECDSAAdd.Frontier.MeasuredCodec5.countsAt (groupMap g)
    omega
  have hgrp0 : progEpr own qOwn (pmMulGroup 35 35 69 pmYReg 0) ≤
      462 + 7800 + 3 * pmReplayFixedTickEpr own qOwn := by
    have hc := hcodec 0
    have ht0 : progEpr own qOwn (pmMulTick 35 35 69 pmYReg 0 (groupMap 0 0) (groupMap 0 1)) = 0 := by
      simp [pmMulTick]
    have ht1 : progEpr own qOwn (pmMulTick 35 35 69 pmYReg 1 (groupMap 0 2) (groupMap 0 3)) ≤ 7800 := by
      simpa [pmMulTick] using progEpr_pmStep1Mul_le own qOwn (groupMap 0 2) (groupMap 0 3)
    have ht2 := progEpr_pmMulTick_ge2_le own qOwn 2 (by decide) (groupMap 0 4) (groupMap 0 5)
    have ht3 := progEpr_pmMulTick_ge2_le own qOwn 3 (by decide) (groupMap 0 6) (groupMap 0 7)
    have ht4 := progEpr_pmMulTick_ge2_le own qOwn 4 (by decide) (groupMap 0 8) (groupMap 0 9)
    rw [pmMulGroup]; simp only [progEpr_append, Nat.mul_zero, Nat.zero_add]; omega
  have hgrp_pos (g : Nat) (hg : 1 ≤ g) : progEpr own qOwn (pmMulGroup 35 35 69 pmYReg g) ≤
      462 + 5 * pmReplayFixedTickEpr own qOwn := by
    have hc := hcodec g
    have ht0 := progEpr_pmMulTick_ge2_le own qOwn (5 * g + 0) (by omega) (groupMap g 0) (groupMap g 1)
    have ht1 := progEpr_pmMulTick_ge2_le own qOwn (5 * g + 1) (by omega) (groupMap g 2) (groupMap g 3)
    have ht2 := progEpr_pmMulTick_ge2_le own qOwn (5 * g + 2) (by omega) (groupMap g 4) (groupMap g 5)
    have ht3 := progEpr_pmMulTick_ge2_le own qOwn (5 * g + 3) (by omega) (groupMap g 6) (groupMap g 7)
    have ht4 := progEpr_pmMulTick_ge2_le own qOwn (5 * g + 4) (by omega) (groupMap g 8) (groupMap g 9)
    rw [pmMulGroup]; simp only [progEpr_append]; omega
  have hsum := range_map_sum_split0 91 (fun g => progEpr own qOwn (pmMulGroup 35 35 69 pmYReg g))
    (462 + 7800 + 3 * pmReplayFixedTickEpr own qOwn)
    (462 + 5 * pmReplayFixedTickEpr own qOwn) (by decide) hgrp0 (fun g hg _ => hgrp_pos g hg)
  have hcp := progEpr_copyRegister_none own qOwn pmYReg pmRReg
  rw [pmYReg_len] at hcp
  rw [pmReplayMul460, progEpr_append, progEpr_flatMap, List.map_reverse, List.sum_reverse]
  omega

theorem progEpr_pmDivPhys_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn pmDivPhys ≤ 4840000 + 453 * pmReplayFixedTickEpr (own ∘ pmToPhys) qOwn := by
  have hol_c := pmOddLift_counts pmXReg pmYReg pmCarry255 pmIsEven pmCin pmXReg_len pmYReg_len
    (by simp [pmCarry255])
  have hol_s := pmOddLift_slots pmXReg pmYReg pmCarry255 pmIsEven pmCin pmXReg_len pmYReg_len
  have hpre := progEpr_le_slots_add_nine_toffoli (own ∘ pmToPhys) qOwn
    (pmOddLiftPre pmXReg pmYReg pmCarry255 pmIsEven pmCin)
  have hpost := progEpr_le_slots_add_nine_toffoli (own ∘ pmToPhys) qOwn
    (pmOddLiftPost pmXReg pmCarry255 pmIsEven pmCin)
  have hfwd := progEpr_pmForward460_le (own ∘ pmToPhys) qOwn
  have hrev := progEpr_pmReverse460_le (own ∘ pmToPhys) qOwn
  have hrep := progEpr_pmReplayDiv460_le (own ∘ pmToPhys) qOwn
  have hren := progEpr_rename_le own qOwn pmToPhys (pmDiv460 pmCK pmFK pmFW pmYReg pmIsEven)
  rw [pmDivPhys]
  refine hren.trans ?_
  have hck : pmCK = 35 := rfl
  have hfk : pmFK = 35 := rfl
  have hfw : pmFW = 69 := rfl
  rw [hck, hfk, hfw, pmDiv460]
  simp only [progEpr_append]
  omega

theorem progEpr_pmMulPhys_le {α : Type} [DecidableEq α] (own : Wire → α) (qOwn : α) :
    progEpr own qOwn pmMulPhys ≤ 4840000 + 453 * pmReplayFixedTickEpr (own ∘ pmToPhys) qOwn := by
  have hol_c := pmOddLift_counts pmXReg pmYReg pmCarry255 pmIsEven pmCin pmXReg_len pmYReg_len
    (by simp [pmCarry255])
  have hol_s := pmOddLift_slots pmXReg pmYReg pmCarry255 pmIsEven pmCin pmXReg_len pmYReg_len
  have hpre := progEpr_le_slots_add_nine_toffoli (own ∘ pmToPhys) qOwn
    (pmOddLiftPre pmXReg pmYReg pmCarry255 pmIsEven pmCin)
  have hpost := progEpr_le_slots_add_nine_toffoli (own ∘ pmToPhys) qOwn
    (pmOddLiftPost pmXReg pmCarry255 pmIsEven pmCin)
  have hfwd := progEpr_pmForward460_le (own ∘ pmToPhys) qOwn
  have hrev := progEpr_pmReverse460_le (own ∘ pmToPhys) qOwn
  have hrep := progEpr_pmReplayMul460_le (own ∘ pmToPhys) qOwn
  have hren := progEpr_rename_le own qOwn pmToPhys (pmMul460 pmCK pmFK pmFW pmYReg pmIsEven)
  rw [pmMulPhys]
  refine hren.trans ?_
  have hck : pmCK = 35 := rfl
  have hfk : pmFK = 35 := rfl
  have hfw : pmFW = 69 := rfl
  rw [hck, hfk, hfw, pmMul460]
  simp only [progEpr_append]
  omega

end ShorECDLP.Entrant.ArithmeticEpr
