import ShorECDLP.Submission.Entrant.DistributedCompiler

/-!
# Shared-Control Cat-State Batched Distributed Compiler

Extends `DistributedCompiler` with a formally verified **shared-control cat-state
batching pass** (`compileBatched`):

- **Consecutive `CX ctrl t` bursts** (literal, constant-table `whenBit`, or classical
  `recordGate`, as in QROM `portLeaf` and `clCXWord`) share ONE cat-entangled copy of
  `ctrl` per distinct remote QPU (`≤ numQpus - 1` EPR pairs for the entire burst).
- **Consecutive 4-gate `mixedCX` bursts** (`tg₁ (CX ctrl s); recordGate (CX s t);
  tg₂ (CX ctrl s); recordGate (CX s t)` with `templateSameCond tg₁ tg₂`, as in
  `MeasuredClear.recordLeaf`) share ONE cat-entangled copy of `ctrl` per distinct
  remote QPU and execute all 4 gates locally on each target QPU using `(comm0 q, comm1 q)`
  (`≤ numQpus - 1` EPR pairs for millions of `mixedCX` blocks!).
- **Zero T-model overhead** (`tCount` unchanged), **exact Born-mass preservation**
  (`≥ 99/100`), **exact `batchedMeas = (e - s) + 2 * batchedEpr`**, and
  **`gateSlots ≤ orig + 6 * batchedEpr`**.
-/

namespace ShorECDLP.Entrant.BatchedCompiler

open Quantum Challenge Distributed Secp256k1
open ShorECDLP.Entrant.DistributedCompiler

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. Structural Burst Recognizer & Batched EPR Metric -/

/-- Total number of instructions in a `Straight` program (for well-founded recursion). -/
def straightSize {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate _ next => 1 + straightSize next
  | .recordGate _ _ _ next => 1 + straightSize next
  | .measure _ next => 1 + straightSize next

@[simp] theorem straightSize_done {n s : Nat} : straightSize (@Straight.done n s) = 0 := rfl
@[simp] theorem straightSize_gate {n s e : Nat} (g : TemplateGate n) (p : Straight n s e) :
    straightSize (.gate g p) = 1 + straightSize p := rfl
@[simp] theorem straightSize_recordGate {n s e : Nat} (i : Fin s) (v : Bool) (g : Gate) (p : Straight n s e) :
    straightSize (.recordGate i v g p) = 1 + straightSize p := rfl
@[simp] theorem straightSize_measure {n s e : Nat} (w : Wire) (p : Straight n (s + 1) e) :
    straightSize (.measure w p) = 1 + straightSize p := rfl

/-- Whether two `TemplateGate`s have the exact same activation condition (both literal,
or both `whenBit` with the same `ref` and `value`). -/
def templateSameCond {n : Nat} : TemplateGate n → TemplateGate n → Bool
  | .literal _, .literal _ => true
  | .whenBit r₁ v₁ _, .whenBit r₂ v₂ _ => decide (r₁ = r₂ ∧ v₁ = v₂)
  | _, _ => false

theorem templateSameCond_active {n cur : Nat} (tg₁ tg₂ : TemplateGate n)
    (h : templateSameCond tg₁ tg₂ = true) (read : ConstantBit n → Bool) (hist : Fin cur → Bool) :
    (SlotOp.template tg₁).active read hist = (SlotOp.template tg₂).active read hist := by
  cases tg₁ <;> cases tg₂ <;> simp only [templateSameCond, Bool.false_eq_true] at h
  · rfl
  · simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

/-- Replace the underlying primitive gate of a `TemplateGate`, preserving its condition. -/
def templateReplaceGate {n : Nat} (tg : TemplateGate n) (g' : Gate) : TemplateGate n :=
  match tg with
  | .literal _ => .literal g'
  | .whenBit r v _ => .whenBit r v g'

theorem templateReplaceGate_slotGate {n : Nat} (tg : TemplateGate n) (g' : Gate) :
    templateSlotGate (templateReplaceGate tg g') = g' := by
  cases tg <;> rfl

theorem templateReplaceGate_active {n cur : Nat} (tg : TemplateGate n) (g' : Gate)
    (read : ConstantBit n → Bool) (hist : Fin cur → Bool) :
    (SlotOp.template (templateReplaceGate tg g')).active read hist =
      (SlotOp.template tg).active read hist := by
  cases tg <;> rfl

/-- One unit of a shared-control burst on control wire `ctrl`. -/
inductive BurstItem (n s : Nat) where
  | cx (op : SlotOp n s) (ctrl target : Wire)
  | mixed (tg₁ tg₂ : TemplateGate n) (rec : Fin s) (val : Bool) (ctrl scratch target : Wire)

/-- Target wire of a `BurstItem`. -/
def BurstItem.target {n s : Nat} : BurstItem n s → Wire
  | .cx _ _ t => t
  | .mixed _ _ _ _ _ _ t => t

/-- Number of original instructions / gate slots consumed by one `BurstItem`. -/
def BurstItem.instrCount {n s : Nat} : BurstItem n s → Nat
  | .cx _ _ _ => 1
  | .mixed _ _ _ _ _ _ _ => 4

/-- Total original gate slots of a list of `BurstItem`s. -/
def burstGateSlots {n s : Nat} : List (BurstItem n s) → Nat
  | [] => 0
  | it :: rest => it.instrCount + burstGateSlots rest

/-- Validity invariant of a single `BurstItem` under `(topo, ctrl)`. -/
def BurstItemValid (topo : DistTopology) (ctrl : Wire) {n s : Nat} : BurstItem n s → Prop
  | .cx op c t =>
      c = ctrl ∧ op.rawGate = .CX ctrl t ∧ ctrl ≠ t ∧
      ctrl < topo.dataLimit ∧ t < topo.dataLimit
  | .mixed tg₁ tg₂ _ _ c sc t =>
      c = ctrl ∧ templateSlotGate tg₁ = .CX ctrl sc ∧ templateSlotGate tg₂ = .CX ctrl sc ∧
      templateSameCond tg₁ tg₂ = true ∧
      ctrl ≠ sc ∧ sc ≠ t ∧ ctrl ≠ t ∧
      ctrl < topo.dataLimit ∧ sc < topo.dataLimit ∧ t < topo.dataLimit ∧
      topo.owner sc = topo.owner ctrl

/-- Named fields extracted from `isMixedStep = true`. -/
structure MixedStepProps (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (tg₁ : TemplateGate n) (i₁ : Fin s) (v₁ : Bool) (s₁ t₁ : Wire)
    (tg₂ : TemplateGate n) (i₂ : Fin s) (v₂ : Bool) (s₂ t₂ : Wire) : Prop where
  tg1_eq : templateSlotGate tg₁ = .CX ctrl s₁
  tg2_eq : templateSlotGate tg₂ = .CX ctrl s₁
  s2_eq : s₂ = s₁
  t2_eq : t₂ = t₁
  i_eq : i₁ = i₂
  v_eq : v₁ = v₂
  ctrl_ne_s : ctrl ≠ s₁
  s_ne_t : s₁ ≠ t₁
  ctrl_ne_t : ctrl ≠ t₁
  ctrl_lt : ctrl < topo.dataLimit
  s_lt : s₁ < topo.dataLimit
  t_lt : t₁ < topo.dataLimit
  owner_s : topo.owner s₁ = topo.owner ctrl
  sameCond : templateSameCond tg₁ tg₂ = true

/-- Check if four consecutive instructions form a `mixedCX` step controlled by `ctrl`
whose local scratch `s₁` shares QPU with `ctrl`. -/
def isMixedStep (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (tg₁ : TemplateGate n) (i₁ : Fin s) (v₁ : Bool) (s₁ t₁ : Wire)
    (tg₂ : TemplateGate n) (i₂ : Fin s) (v₂ : Bool) (s₂ t₂ : Wire) : Bool :=
  match templateSlotGate tg₁, templateSlotGate tg₂ with
  | .CX c₁ sc₁, .CX c₂ sc₂ =>
      decide (c₁ = ctrl ∧ c₂ = ctrl ∧ sc₁ = s₁ ∧ sc₂ = s₁ ∧ s₂ = s₁ ∧ t₂ = t₁ ∧
        i₁ = i₂ ∧ v₁ = v₂ ∧
        ctrl ≠ s₁ ∧ s₁ ≠ t₁ ∧ ctrl ≠ t₁ ∧
        ctrl < topo.dataLimit ∧ s₁ < topo.dataLimit ∧ t₁ < topo.dataLimit ∧
        topo.owner s₁ = topo.owner ctrl) &&
      templateSameCond tg₁ tg₂
  | _, _ => false

theorem isMixedStep_props {topo : DistTopology} {ctrl : Wire} {n s : Nat}
    {tg₁ : TemplateGate n} {i₁ : Fin s} {v₁ : Bool} {s₁ t₁ : Wire}
    {tg₂ : TemplateGate n} {i₂ : Fin s} {v₂ : Bool} {s₂ t₂ : Wire}
    (h : isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = true) :
    MixedStepProps topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ := by
  unfold isMixedStep at h
  split at h
  · rename_i c₁ sc₁ c₂ sc₂ h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl, rfl, rfl, hs2, ht2, hi, hv, hcs, hst, hct, hc, hs, ht, ho⟩, hsc⟩
    exact ⟨h1, h2, hs2, ht2, hi, hv, hcs, hst, hct, hc, hs, ht, ho, hsc⟩
  · cases h

theorem isMixedStep_of_props {topo : DistTopology} {ctrl : Wire} {n s : Nat}
    {tg₁ : TemplateGate n} {i₁ : Fin s} {v₁ : Bool} {s₁ t₁ : Wire}
    {tg₂ : TemplateGate n} {i₂ : Fin s} {v₂ : Bool} {s₂ t₂ : Wire}
    (h : MixedStepProps topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂) :
    isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = true := by
  simp only [isMixedStep, h.tg1_eq, h.tg2_eq, h.sameCond, Bool.and_true, decide_eq_true_eq]
  exact ⟨trivial, trivial, trivial, trivial, h.s2_eq, h.t2_eq, h.i_eq, h.v_eq, h.ctrl_ne_s,
    h.s_ne_t, h.ctrl_ne_t, h.ctrl_lt, h.s_lt, h.t_lt, h.owner_s⟩

/-- Check if a single primitive gate is `CX ctrl t` with valid data wires. -/
def isCxStep (topo : DistTopology) (ctrl : Wire) (g : Gate) : Option Wire :=
  match g with
  | .CX c t =>
      if c = ctrl ∧ c ≠ t ∧ c < topo.dataLimit ∧ t < topo.dataLimit then some t else none
  | _ => none

theorem isCxStep_some {topo : DistTopology} {ctrl : Wire} {g : Gate} {t : Wire}
    (h : isCxStep topo ctrl g = some t) :
    g = .CX ctrl t ∧ ctrl ≠ t ∧ ctrl < topo.dataLimit ∧ t < topo.dataLimit := by
  cases g <;> simp [isCxStep] at h
  rcases h with ⟨⟨rfl, h1, h2, h3⟩, rfl⟩
  exact ⟨rfl, h1, h2, h3⟩

/-- Greedily split the maximal prefix of `p` consisting of `mixedCX` and `CX` steps
sharing control wire `ctrl`. -/
def splitBurst {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (p : Straight n s e) : List (BurstItem n s) × Straight n s e :=
  match p with
  | .gate tg₁ (.recordGate i₁ v₁ (.CX s₁ t₁)
        (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest))) =>
      if isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ then
        let r := splitBurst topo ctrl rest
        (.mixed tg₁ tg₂ i₁ v₁ ctrl s₁ t₁ :: r.1, r.2)
      else
        match isCxStep topo ctrl (templateSlotGate tg₁) with
        | some t =>
            let r := splitBurst topo ctrl
              (.recordGate i₁ v₁ (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest)))
            (.cx (.template tg₁) ctrl t :: r.1, r.2)
        | none => ([], .gate tg₁ (.recordGate i₁ v₁ (.CX s₁ t₁)
              (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest))))
  | .gate tg next =>
      match isCxStep topo ctrl (templateSlotGate tg) with
      | some t =>
          let r := splitBurst topo ctrl next
          (.cx (.template tg) ctrl t :: r.1, r.2)
      | none => ([], .gate tg next)
  | .recordGate i v g next =>
      match isCxStep topo ctrl g with
      | some t =>
          let r := splitBurst topo ctrl next
          (.cx (.record i v g) ctrl t :: r.1, r.2)
      | none => ([], .recordGate i v g next)
  | .done => ([], .done)
  | .measure w next => ([], .measure w next)
termination_by straightSize p
decreasing_by
  · simp; omega
  · simp
  · simp
  · simp

/-- Reconstruct a `Straight` program from a `BurstItem` list and tail. -/
def reconstructBurst {n s e : Nat} : List (BurstItem n s) → Straight n s e → Straight n s e
  | [], tail => tail
  | .cx (.template tg) _ _ :: rest, tail => .gate tg (reconstructBurst rest tail)
  | .cx (.record i v g) _ _ :: rest, tail => .recordGate i v g (reconstructBurst rest tail)
  | .mixed tg₁ tg₂ i v _ sc t :: rest, tail =>
      .gate tg₁ (.recordGate i v (.CX sc t)
        (.gate tg₂ (.recordGate i v (.CX sc t) (reconstructBurst rest tail))))

theorem reconstructBurst_append {n s e : Nat} (items : List (BurstItem n s))
    (tail : Straight n s e) :
    reconstructBurst items tail = (reconstructBurst items .done).append tail := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | cx op _ _ => cases op <;> simp [reconstructBurst, Straight.append, ih]
    | mixed tg₁ tg₂ i v _ sc t => simp [reconstructBurst, Straight.append, ih]

/-- Unified one-step case split on `splitBurst` avoiding 6-way pattern boilerplate! -/
private theorem splitBurst_unfold_gate {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (tg₁ : TemplateGate n) (next : Straight n s e) :
    (∃ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ rest,
      next = .recordGate i₁ v₁ (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest)) ∧
      isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = true ∧
      splitBurst topo ctrl (.gate tg₁ next) =
        (.mixed tg₁ tg₂ i₁ v₁ ctrl s₁ t₁ :: (splitBurst topo ctrl rest).1,
         (splitBurst topo ctrl rest).2)) ∨
    (splitBurst topo ctrl (.gate tg₁ next) =
      match isCxStep topo ctrl (templateSlotGate tg₁) with
      | some t => (.cx (.template tg₁) ctrl t :: (splitBurst topo ctrl next).1,
                   (splitBurst topo ctrl next).2)
      | none => ([], .gate tg₁ next)) := by
  cases next with
  | recordGate i₁ v₁ g₁ next₁ =>
    cases g₁ with
    | CX s₁ t₁ =>
      cases next₁ with
      | gate tg₂ next₂ =>
        cases next₂ with
        | recordGate i₂ v₂ g₂ next₃ =>
          cases g₂ with
          | CX s₂ t₂ =>
            by_cases hm : isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = true
            · left
              exact ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, next₃, rfl, hm,
                by rw [splitBurst]; simp [hm]⟩
            · right
              rw [splitBurst]; simp [Bool.eq_false_iff.mpr hm]
          | _ => right; simp only [splitBurst]
        | _ => right; simp only [splitBurst]
      | _ => right; simp only [splitBurst]
    | _ => right; simp only [splitBurst]
  | _ => right; simp only [splitBurst]

theorem reconstructBurst_splitBurst {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (p : Straight n s e) :
    reconstructBurst (splitBurst topo ctrl p).1 (splitBurst topo ctrl p).2 = p := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e with
  | _ m ih =>
    subst hn
    cases p with
    | done => rw [splitBurst]; rfl
    | measure _ _ => rw [splitBurst]; rfl
    | recordGate i v g next =>
      rw [splitBurst]
      cases hcx : isCxStep topo ctrl g with
      | none => rfl
      | some t =>
        simp only [reconstructBurst]
        rw [ih _ (by simp) next rfl]
    | gate tg₁ next =>
      rcases splitBurst_unfold_gate topo ctrl tg₁ next with
        ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, rfl, hm, hsp⟩ | hsp
      · rw [hsp]
        have hp := isMixedStep_props hm
        rcases hp.s2_eq, hp.t2_eq, hp.i_eq, hp.v_eq with ⟨rfl, rfl, rfl, rfl⟩
        simp only [reconstructBurst]
        rw [ih _ (by simp; omega) rest rfl]
      · rw [hsp]
        cases hcx : isCxStep topo ctrl (templateSlotGate tg₁) with
        | none => rfl
        | some t =>
          simp only [reconstructBurst]
          rw [ih _ (by simp) next rfl]

theorem splitBurst_valid {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (p : Straight n s e) :
    ∀ it ∈ (splitBurst topo ctrl p).1, BurstItemValid topo ctrl it := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e with
  | _ m ih =>
    subst hn
    cases p with
    | done => rw [splitBurst]; intro _ h; cases h
    | measure _ _ => rw [splitBurst]; intro _ h; cases h
    | recordGate i v g next =>
      rw [splitBurst]
      cases hcx : isCxStep topo ctrl g with
      | none => intro _ h; cases h
      | some t =>
        intro it hit
        rcases List.mem_cons.mp hit with rfl | hrest
        · rcases isCxStep_some hcx with ⟨hg, h1, h2, h3⟩
          exact ⟨rfl, hg, h1, h2, h3⟩
        · exact ih _ (by simp) next rfl it hrest
    | gate tg₁ next =>
      rcases splitBurst_unfold_gate topo ctrl tg₁ next with
        ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, rfl, hm, hsp⟩ | hsp
      · rw [hsp]
        intro it hit
        rcases List.mem_cons.mp hit with rfl | hrest
        · have hp := isMixedStep_props hm
          exact ⟨rfl, hp.tg1_eq, hp.tg2_eq, hp.sameCond, hp.ctrl_ne_s, hp.s_ne_t,
            hp.ctrl_ne_t, hp.ctrl_lt, hp.s_lt, hp.t_lt, hp.owner_s⟩
        · exact ih _ (by simp; omega) rest rfl it hrest
      · rw [hsp]
        cases hcx : isCxStep topo ctrl (templateSlotGate tg₁) with
        | none => intro _ h; cases h
        | some t =>
          intro it hit
          rcases List.mem_cons.mp hit with rfl | hrest
          · rcases isCxStep_some hcx with ⟨hg, h1, h2, h3⟩
            exact ⟨rfl, hg, h1, h2, h3⟩
          · exact ih _ (by simp) next rfl it hrest

theorem splitBurst_size_eq {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (p : Straight n s e) :
    burstGateSlots (splitBurst topo ctrl p).1 + straightSize (splitBurst topo ctrl p).2 =
      straightSize p := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e with
  | _ m ih =>
    subst hn
    cases p with
    | done => rw [splitBurst]; simp [burstGateSlots]
    | measure _ _ => rw [splitBurst]; simp [burstGateSlots]
    | recordGate i v g next =>
      rw [splitBurst]
      cases hcx : isCxStep topo ctrl g with
      | none => simp [burstGateSlots]
      | some t =>
        have hrec := ih _ (by simp) next rfl
        simp only [burstGateSlots, BurstItem.instrCount, straightSize] at hrec ⊢; omega
    | gate tg₁ next =>
      rcases splitBurst_unfold_gate topo ctrl tg₁ next with
        ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, rfl, hm, hsp⟩ | hsp
      · rw [hsp]
        have hrec := ih _ (by simp; omega) rest rfl
        simp only [burstGateSlots, BurstItem.instrCount, straightSize] at hrec ⊢; omega
      · rw [hsp]
        cases hcx : isCxStep topo ctrl (templateSlotGate tg₁) with
        | none => simp [burstGateSlots]
        | some t =>
          have hrec := ih _ (by simp) next rfl
          simp only [burstGateSlots, BurstItem.instrCount, straightSize] at hrec ⊢; omega

theorem splitBurst_gateSlots_eq {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (p : Straight n s e) :
    burstGateSlots (splitBurst topo ctrl p).1 + (splitBurst topo ctrl p).2.gateSlots =
      p.gateSlots := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e with
  | _ m ih =>
    subst hn
    cases p with
    | done => rw [splitBurst]; simp [burstGateSlots, Straight.gateSlots]
    | measure _ _ => rw [splitBurst]; simp [burstGateSlots]
    | recordGate i v g next =>
      rw [splitBurst]
      cases hcx : isCxStep topo ctrl g with
      | none => simp [burstGateSlots]
      | some t =>
        have hrec := ih _ (by simp) next rfl
        simp only [burstGateSlots, BurstItem.instrCount, Straight.gateSlots] at hrec ⊢; omega
    | gate tg₁ next =>
      rcases splitBurst_unfold_gate topo ctrl tg₁ next with
        ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, rfl, hm, hsp⟩ | hsp
      · rw [hsp]
        have hrec := ih _ (by simp; omega) rest rfl
        simp only [burstGateSlots, BurstItem.instrCount, Straight.gateSlots] at hrec ⊢; omega
      · rw [hsp]
        cases hcx : isCxStep topo ctrl (templateSlotGate tg₁) with
        | none => simp [burstGateSlots]
        | some t =>
          have hrec := ih _ (by simp) next rfl
          simp only [burstGateSlots, BurstItem.instrCount, Straight.gateSlots] at hrec ⊢; omega

/-- Remote QPU targeted by a `BurstItem`, or `none` if local to `topo.owner ctrl`. -/
def burstItemRemoteQpu (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (it : BurstItem n s) : Option (Fin topo.numQpus) :=
  if topo.owner it.target ≠ topo.owner ctrl then some (topo.owner it.target) else none

/-- Deduplicated list of remote QPUs touched by `items`. -/
def burstQpus (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (items : List (BurstItem n s)) : List (Fin topo.numQpus) :=
  (items.filterMap (burstItemRemoteQpu topo ctrl)).dedup

theorem burstQpus_nodup (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (items : List (BurstItem n s)) : (burstQpus topo ctrl items).Nodup :=
  List.nodup_dedup _

theorem mem_burstQpus_iff (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (items : List (BurstItem n s)) (q : Fin topo.numQpus) :
    q ∈ burstQpus topo ctrl items ↔
      ∃ it ∈ items, topo.owner it.target = q ∧ q ≠ topo.owner ctrl := by
  simp only [burstQpus, List.mem_dedup, List.mem_filterMap, burstItemRemoteQpu]
  constructor
  · rintro ⟨it, hit, hq⟩
    split_ifs at hq with hne
    · cases hq; exact ⟨it, hit, rfl, hne⟩
  · rintro ⟨it, hit, hq, hne⟩
    refine ⟨it, hit, ?_⟩
    rw [hq, if_pos hne]

theorem burstQpus_ne_owner (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (items : List (BurstItem n s)) {q : Fin topo.numQpus}
    (hq : q ∈ burstQpus topo ctrl items) : q ≠ topo.owner ctrl := by
  rcases (mem_burstQpus_iff topo ctrl items q).mp hq with ⟨_, _, _, hne⟩
  exact hne

/-- Every shared-control burst uses at most `topo.numQpus - 1` EPR pairs,
regardless of how many targets or `mixedCX` blocks are in the burst! -/
theorem burstQpus_length_le (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (items : List (BurstItem n s)) :
    (burstQpus topo ctrl items).length ≤ topo.numQpus - 1 := by
  classical
  have hsub : (burstQpus topo ctrl items).toFinset ⊆ Finset.univ.erase (topo.owner ctrl) := by
    intro q hq
    rw [List.mem_toFinset] at hq
    exact Finset.mem_erase.mpr ⟨burstQpus_ne_owner topo ctrl items hq, Finset.mem_univ q⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (burstQpus_nodup topo ctrl items),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hcard
  exact hcard

theorem burstQpus_append_le (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (a b : List (BurstItem n s)) :
    (burstQpus topo ctrl (a ++ b)).length ≤
      (burstQpus topo ctrl a).length + (burstQpus topo ctrl b).length := by
  classical
  have hsub : (burstQpus topo ctrl (a ++ b)).toFinset ⊆
      (burstQpus topo ctrl a).toFinset ∪ (burstQpus topo ctrl b).toFinset := by
    intro q hq
    rw [List.mem_toFinset, mem_burstQpus_iff] at hq
    rcases hq with ⟨it, hit, ho, hne⟩
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
        mem_burstQpus_iff, mem_burstQpus_iff]
    rcases List.mem_append.mp hit with h | h
    · exact Or.inl ⟨it, h, ho, hne⟩
    · exact Or.inr ⟨it, h, ho, hne⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup (burstQpus_nodup topo ctrl (a ++ b)),
      List.toFinset_card_of_nodup (burstQpus_nodup topo ctrl a),
      List.toFinset_card_of_nodup (burstQpus_nodup topo ctrl b)] at hc
  exact hc

theorem burstQpus_cons_le_add_one (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (it : BurstItem n s) (rest : List (BurstItem n s)) :
    (burstQpus topo ctrl (it :: rest)).length ≤ 1 + (burstQpus topo ctrl rest).length := by
  have h := burstQpus_append_le topo ctrl ([it]) rest
  simp only [List.singleton_append] at h
  have h1 : (burstQpus topo ctrl ([it])).length ≤ 1 := by
    simp only [burstQpus, List.filterMap_cons, List.filterMap_nil]
    cases burstItemRemoteQpu topo ctrl it <;> simp
  omega

theorem burstQpus_cons_ge (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (it : BurstItem n s) (rest : List (BurstItem n s)) :
    (burstQpus topo ctrl rest).length ≤ (burstQpus topo ctrl (it :: rest)).length := by
  classical
  have hsub : (burstQpus topo ctrl rest).toFinset ⊆ (burstQpus topo ctrl (it :: rest)).toFinset := by
    intro q hq
    rw [List.mem_toFinset, mem_burstQpus_iff] at hq ⊢
    rcases hq with ⟨x, hx, ho, hne⟩
    exact ⟨x, List.mem_cons_of_mem _ hx, ho, hne⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (burstQpus_nodup topo ctrl rest),
      List.toFinset_card_of_nodup (burstQpus_nodup topo ctrl (it :: rest))] at hc
  exact hc

theorem burstQpus_cons_local (topo : DistTopology) (ctrl : Wire) {n s : Nat}
    (it : BurstItem n s) (rest : List (BurstItem n s))
    (hloc : topo.owner it.target = topo.owner ctrl) :
    burstQpus topo ctrl (it :: rest) = burstQpus topo ctrl rest := by
  simp only [burstQpus, List.filterMap_cons, burstItemRemoteQpu, hloc, ne_eq, not_true_eq_false,
    ↓reduceIte]

/-- Detect a remote `mixedCX` step at the head of `p`. -/
def headRemoteMixedCtrl (topo : DistTopology) {n s e : Nat} : Straight n s e → Option Wire
  | .gate tg₁ (.recordGate i₁ v₁ (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) _))) =>
      match templateSlotGate tg₁ with
      | .CX ctrl _ =>
          if isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ &&
             decide (topo.owner t₁ ≠ topo.owner ctrl) then
            some ctrl
          else none
      | _ => none
  | _ => none

/-- Detect a remote single `CX` step at the head of `p`. -/
def headRemoteCxCtrl (topo : DistTopology) {n s e : Nat} : Straight n s e → Option Wire
  | .gate tg _ =>
      match templateSlotGate tg with
      | .CX ctrl t =>
          if ctrl ≠ t ∧ ctrl < topo.dataLimit ∧ t < topo.dataLimit ∧
             topo.owner t ≠ topo.owner ctrl then some ctrl else none
      | _ => none
  | .recordGate _ _ (.CX ctrl t) _ =>
      if ctrl ≠ t ∧ ctrl < topo.dataLimit ∧ t < topo.dataLimit ∧
         topo.owner t ≠ topo.owner ctrl then some ctrl else none
  | _ => none

/-- Control wire of a remote burst starting at the head of `p`, if any. -/
def burstStart (topo : DistTopology) {n s e : Nat} (p : Straight n s e) : Option Wire :=
  match headRemoteMixedCtrl topo p with
  | some ctrl => some ctrl
  | none => headRemoteCxCtrl topo p

private theorem headRemoteMixedCtrl_some {n s e : Nat} {topo : DistTopology}
    {p : Straight n s e} {ctrl : Wire} (hm : headRemoteMixedCtrl topo p = some ctrl) :
    ∃ tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ rest,
      p = .gate tg₁ (.recordGate i₁ v₁ (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest))) ∧
      isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = true ∧
      topo.owner t₁ ≠ topo.owner ctrl := by
  cases p with
  | gate tg₁ next =>
    cases next with
    | recordGate i₁ v₁ g₁ next₁ =>
      cases g₁ with
      | CX s₁ t₁ =>
        cases next₁ with
        | gate tg₂ next₂ =>
          cases next₂ with
          | recordGate i₂ v₂ g₂ next₃ =>
            cases g₂ with
            | CX s₂ t₂ =>
              simp only [headRemoteMixedCtrl] at hm
              cases htg : templateSlotGate tg₁ <;> rw [htg] at hm <;> try cases hm
              rename_i c sc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
              split_ifs at hm with hc
              · cases hm
                exact ⟨tg₁, i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, next₃, rfl, hc.1, hc.2⟩
            | _ => simp [headRemoteMixedCtrl] at hm
          | _ => simp [headRemoteMixedCtrl] at hm
        | _ => simp [headRemoteMixedCtrl] at hm
      | _ => simp [headRemoteMixedCtrl] at hm
    | _ => simp [headRemoteMixedCtrl] at hm
  | _ => simp [headRemoteMixedCtrl] at hm

theorem burstStart_lt {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (ctrl : Wire) (hb : burstStart topo p = some ctrl) :
    ctrl < topo.dataLimit := by
  unfold burstStart at hb
  cases hm : headRemoteMixedCtrl topo p with
  | some c =>
    rw [hm] at hb; cases hb
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hms, _⟩ := headRemoteMixedCtrl_some hm
    exact (isMixedStep_props hms).ctrl_lt
  | none =>
    rw [hm] at hb
    cases p with
    | gate tg _ =>
      simp only [headRemoteCxCtrl] at hb
      cases htg : templateSlotGate tg <;> rw [htg] at hb <;> try cases hb
      dsimp only at hb; split_ifs at hb with hc; cases hb; exact hc.2.1
    | recordGate _ _ g _ =>
      cases g <;> simp only [headRemoteCxCtrl] at hb <;> try cases hb
      split_ifs at hb with hc; cases hb; exact hc.2.1
    | _ => simp [headRemoteCxCtrl] at hb

theorem splitBurst_size_lt_of_burstStart {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (ctrl : Wire) (hb : burstStart topo p = some ctrl) :
    straightSize (splitBurst topo ctrl p).2 < straightSize p := by
  have hsz := splitBurst_size_eq topo ctrl p
  suffices hpos : 0 < burstGateSlots (splitBurst topo ctrl p).1 by omega
  unfold burstStart at hb
  cases hm : headRemoteMixedCtrl topo p with
  | some c =>
    rw [hm] at hb; cases hb
    obtain ⟨tg₁, i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, rfl, hms, _⟩ :=
      headRemoteMixedCtrl_some hm
    rw [splitBurst]; simp [hms, burstGateSlots, BurstItem.instrCount]
  | none =>
    rw [hm] at hb
    cases p with
    | done => simp [headRemoteCxCtrl] at hb
    | measure _ _ => simp [headRemoteCxCtrl] at hb
    | recordGate i v g next =>
      cases g <;> simp only [headRemoteCxCtrl] at hb <;> try cases hb
      rename_i c t
      split_ifs at hb with hcond; cases hb
      have hcx : isCxStep topo ctrl (.CX ctrl t) = some t := by
        simp [isCxStep, hcond.1, hcond.2.1, hcond.2.2.1]
      rw [splitBurst]; simp [hcx, burstGateSlots, BurstItem.instrCount]
    | gate tg₁ next =>
      simp only [headRemoteCxCtrl] at hb
      cases htg : templateSlotGate tg₁ <;> rw [htg] at hb <;> try cases hb
      rename_i c t
      dsimp only at hb; split_ifs at hb with hcond; cases hb
      have hcx : isCxStep topo ctrl (templateSlotGate tg₁) = some t := by
        simp [isCxStep, htg, hcond.1, hcond.2.1, hcond.2.2.1]
      rcases splitBurst_unfold_gate topo ctrl tg₁ next with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsp⟩ | hsp
      · rw [hsp]; simp [burstGateSlots, BurstItem.instrCount]
      · rw [hsp, hcx]; simp [burstGateSlots, BurstItem.instrCount]

/-- Total EPR pairs emitted by `compileBatched topo p`. -/
def batchedEpr {n s e : Nat} (topo : DistTopology) (p : Straight n s e) : Nat :=
  match hb : burstStart topo p with
  | some ctrl =>
      let r := splitBurst topo ctrl p
      (burstQpus topo ctrl r.1).length + batchedEpr topo r.2
  | none =>
      match p with
      | .done => 0
      | .gate tg next => gateEprCost topo (templateSlotGate tg) + batchedEpr topo next
      | .recordGate _ _ g next => gateEprCost topo g + batchedEpr topo next
      | .measure _ next => batchedEpr topo next
termination_by straightSize p
decreasing_by
  all_goals
    first
    | exact splitBurst_size_lt_of_burstStart topo p ctrl hb
    | simp [straightSize]

/-- Total measurements emitted by `compileBatched topo p`. -/
def batchedMeas {n s e : Nat} (topo : DistTopology) (p : Straight n s e) : Nat :=
  match hb : burstStart topo p with
  | some ctrl =>
      let r := splitBurst topo ctrl p
      2 * (burstQpus topo ctrl r.1).length + batchedMeas topo r.2
  | none =>
      match p with
      | .done => 0
      | .gate tg next => gateExtraMeas topo (templateSlotGate tg) + batchedMeas topo next
      | .recordGate _ _ g next => gateExtraMeas topo g + batchedMeas topo next
      | .measure _ next => 1 + batchedMeas topo next
termination_by straightSize p
decreasing_by
  all_goals
    first
    | exact splitBurst_size_lt_of_burstStart topo p ctrl hb
    | simp [straightSize]

theorem batchedEpr_some {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (ctrl : Wire) (hb : burstStart topo p = some ctrl) :
    batchedEpr topo p =
      (burstQpus topo ctrl (splitBurst topo ctrl p).1).length +
      batchedEpr topo (splitBurst topo ctrl p).2 := by
  rw [batchedEpr]; split <;> simp_all

theorem batchedEpr_done {n s : Nat} (topo : DistTopology) :
    batchedEpr topo (@Straight.done n s) = 0 := by
  rw [batchedEpr]; split
  · rename_i _ hb; simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl] at hb
  · rfl

theorem batchedEpr_none_gate {n s e : Nat} (topo : DistTopology) (tg : TemplateGate n)
    (next : Straight n s e) (hb : burstStart topo (.gate tg next) = none) :
    batchedEpr topo (.gate tg next) = gateEprCost topo (templateSlotGate tg) + batchedEpr topo next := by
  rw [batchedEpr]; split
  · rename_i _ h; rw [hb] at h; cases h
  · rfl

theorem batchedEpr_none_recordGate {n s e : Nat} (topo : DistTopology) (i : Fin s) (v : Bool)
    (g : Gate) (next : Straight n s e) (hb : burstStart topo (.recordGate i v g next) = none) :
    batchedEpr topo (.recordGate i v g next) = gateEprCost topo g + batchedEpr topo next := by
  rw [batchedEpr]; split
  · rename_i _ h; rw [hb] at h; cases h
  · rfl

theorem batchedEpr_measure {n s e : Nat} (topo : DistTopology) (w : Wire)
    (next : Straight n (s + 1) e) :
    batchedEpr topo (.measure w next) = batchedEpr topo next := by
  rw [batchedEpr]; split
  · rename_i _ hb; simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl] at hb
  · rfl

theorem batchedMeas_some {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (ctrl : Wire) (hb : burstStart topo p = some ctrl) :
    batchedMeas topo p =
      2 * (burstQpus topo ctrl (splitBurst topo ctrl p).1).length +
      batchedMeas topo (splitBurst topo ctrl p).2 := by
  rw [batchedMeas]; split <;> simp_all

theorem batchedMeas_done {n s : Nat} (topo : DistTopology) :
    batchedMeas topo (@Straight.done n s) = 0 := by
  rw [batchedMeas]; split
  · rename_i _ hb; simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl] at hb
  · rfl

theorem batchedMeas_none_gate {n s e : Nat} (topo : DistTopology) (tg : TemplateGate n)
    (next : Straight n s e) (hb : burstStart topo (.gate tg next) = none) :
    batchedMeas topo (.gate tg next) = gateExtraMeas topo (templateSlotGate tg) + batchedMeas topo next := by
  rw [batchedMeas]; split
  · rename_i _ h; rw [hb] at h; cases h
  · rfl

theorem batchedMeas_none_recordGate {n s e : Nat} (topo : DistTopology) (i : Fin s) (v : Bool)
    (g : Gate) (next : Straight n s e) (hb : burstStart topo (.recordGate i v g next) = none) :
    batchedMeas topo (.recordGate i v g next) = gateExtraMeas topo g + batchedMeas topo next := by
  rw [batchedMeas]; split
  · rename_i _ h; rw [hb] at h; cases h
  · rfl

theorem batchedMeas_measure {n s e : Nat} (topo : DistTopology) (w : Wire)
    (next : Straight n (s + 1) e) :
    batchedMeas topo (.measure w next) = 1 + batchedMeas topo next := by
  rw [batchedMeas]; split
  · rename_i _ hb; simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl] at hb
  · rfl

theorem splitBurst_mixed {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (tg₁ : TemplateGate n) (i₁ : Fin s) (v₁ : Bool) (s₁ t₁ : Wire)
    (tg₂ : TemplateGate n) (i₂ : Fin s) (v₂ : Bool) (s₂ t₂ : Wire)
    (rest : Straight n s e)
    (hm : isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = true) :
    splitBurst topo ctrl (.gate tg₁ (.recordGate i₁ v₁ (.CX s₁ t₁)
      (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest)))) =
      (.mixed tg₁ tg₂ i₁ v₁ ctrl s₁ t₁ :: (splitBurst topo ctrl rest).1,
       (splitBurst topo ctrl rest).2) := by
  rw [splitBurst]; simp [hm]

theorem splitBurst_recordGate {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (i : Fin s) (v : Bool) (g : Gate) (next : Straight n s e) :
    splitBurst topo ctrl (.recordGate i v g next) =
      match isCxStep topo ctrl g with
      | some t => (.cx (.record i v g) ctrl t :: (splitBurst topo ctrl next).1,
                   (splitBurst topo ctrl next).2)
      | none => ([], .recordGate i v g next) := by
  rw [splitBurst]

theorem batchedMeas_eq {n s e : Nat} (topo : DistTopology) (p : Straight n s e) :
    batchedMeas topo p = (e - s) + 2 * batchedEpr topo p := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e with
  | _ m ih =>
    subst hn
    cases hb : burstStart topo p with
    | some ctrl =>
      rw [batchedMeas_some topo p ctrl hb, batchedEpr_some topo p ctrl hb]
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hrec := ih _ hlt (splitBurst topo ctrl p).2 rfl
      omega
    | none =>
      cases p with
      | done => simp [batchedMeas_done, batchedEpr_done]
      | gate tg next =>
        rw [batchedMeas_none_gate topo tg next hb, batchedEpr_none_gate topo tg next hb]
        have hrec := ih _ (by simp) next rfl
        simp only [gateExtraMeas] at hrec ⊢; omega
      | recordGate i v g next =>
        rw [batchedMeas_none_recordGate topo i v g next hb, batchedEpr_none_recordGate topo i v g next hb]
        have hrec := ih _ (by simp) next rfl
        simp only [gateExtraMeas] at hrec ⊢; omega
      | measure w next =>
        rw [batchedMeas_measure, batchedEpr_measure]
        have hrec := ih _ (by simp) next rfl
        have hmono := next.cursor_mono
        omega

/-! ## Section 2. Batched EPR Algebra & Burst Upper Bounds -/

private theorem headRemoteMixedCtrl_none_of_cx_ne {n s e : Nat} {topo : DistTopology}
    {ctrl : Wire} {tg₁ : TemplateGate n} {next : Straight n s e}
    (htg : templateSlotGate tg₁ = .CX ctrl t)
    (hnm : ∀ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ rest,
      next = .recordGate i₁ v₁ (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest)) →
      isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = false) :
    headRemoteMixedCtrl topo (.gate tg₁ next) = none := by
  cases hm : headRemoteMixedCtrl topo (.gate tg₁ next) with
  | none => rfl
  | some c =>
    obtain ⟨tg₁', i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, heq, hms, _⟩ :=
      headRemoteMixedCtrl_some hm
    cases heq
    have hp := isMixedStep_props hms
    have h1 := hp.tg1_eq
    have hc : c = ctrl := by rw [htg] at h1; exact (Gate.CX.inj h1).1.symm
    subst hc
    rw [hnm i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ rest rfl] at hms
    cases hms

/-- Crucial invariant: splitting a `ctrl`-burst off any `p` never changes the batched EPR cost! -/
theorem batchedEpr_splitBurst_eq {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (p : Straight n s e) :
    (burstQpus topo ctrl (splitBurst topo ctrl p).1).length +
      batchedEpr topo (splitBurst topo ctrl p).2 = batchedEpr topo p := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e with
  | _ m ih =>
    subst hn
    cases p with
    | done => rw [splitBurst]; simp [burstQpus]
    | measure _ _ => rw [splitBurst]; simp [burstQpus]
    | recordGate i v g next =>
      rw [splitBurst_recordGate]
      cases hcx : isCxStep topo ctrl g with
      | none => simp [burstQpus]
      | some t =>
        rcases isCxStep_some hcx with ⟨rfl, hne, hc, ht⟩
        by_cases hrem : topo.owner t ≠ topo.owner ctrl
        · have hbs : burstStart topo (.recordGate i v (.CX ctrl t) next) = some ctrl := by
            simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl, hne, hc, ht, hrem]
          rw [batchedEpr_some topo _ ctrl hbs, splitBurst_recordGate]; simp [hcx]
        · push_neg at hrem
          have hbs : burstStart topo (.recordGate i v (.CX ctrl t) next) = none := by
            simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl, hrem]
          rw [batchedEpr_none_recordGate topo i v (.CX ctrl t) next hbs]
          simp only [gateEprCost, hrem, ↓reduceIte, Nat.zero_add]
          rw [burstQpus_cons_local topo ctrl (.cx (.record i v (.CX ctrl t)) ctrl t) _ hrem]
          exact ih _ (by simp) next rfl
    | gate tg₁ next =>
      rcases splitBurst_unfold_gate topo ctrl tg₁ next with
        ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, rfl, hm, hsp⟩ | hsp
      · have hp := isMixedStep_props hm
        rcases hp.s2_eq.symm, hp.t2_eq.symm, hp.i_eq, hp.v_eq with ⟨rfl, rfl, rfl, rfl⟩
        by_cases hrem : topo.owner t₁ ≠ topo.owner ctrl
        · have hbs : burstStart topo (.gate tg₁ (.recordGate i₁ v₁ (.CX s₁ t₁)
              (.gate tg₂ (.recordGate i₁ v₁ (.CX s₁ t₁) rest)))) = some ctrl := by
            simp [burstStart, headRemoteMixedCtrl, hp.tg1_eq, hm, hrem]
          rw [batchedEpr_some topo _ ctrl hbs]
        · push_neg at hrem
          have hrem_s : topo.owner t₁ = topo.owner s₁ := by rw [hrem, hp.owner_s]
          have hbs1 : burstStart topo (.gate tg₁ (.recordGate i₁ v₁ (.CX s₁ t₁)
              (.gate tg₂ (.recordGate i₁ v₁ (.CX s₁ t₁) rest)))) = none := by
            simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl, hp.tg1_eq, hp.owner_s, hrem]
          have hbs2 : burstStart topo (.recordGate i₁ v₁ (.CX s₁ t₁)
              (.gate tg₂ (.recordGate i₁ v₁ (.CX s₁ t₁) rest))) = none := by
            simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl, hrem_s]
          have hbs3 : burstStart topo (.gate tg₂ (.recordGate i₁ v₁ (.CX s₁ t₁) rest)) = none := by
            have hnm3 : headRemoteMixedCtrl topo (.gate tg₂ (.recordGate i₁ v₁ (.CX s₁ t₁) rest)) = none := by
              cases hm3 : headRemoteMixedCtrl topo (.gate tg₂ (.recordGate i₁ v₁ (.CX s₁ t₁) rest)) with
              | none => rfl
              | some c' =>
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq3, hms3, hrem3⟩ := headRemoteMixedCtrl_some hm3
                cases heq3
                have h1 := (isMixedStep_props hms3).tg1_eq
                have hc' : c' = ctrl := by rw [hp.tg2_eq] at h1; exact (Gate.CX.inj h1).1.symm
                subst hc'; exact absurd hrem hrem3
            simp [burstStart, hnm3, headRemoteCxCtrl, hp.tg2_eq, hp.owner_s]
          have hbs4 : burstStart topo (.recordGate i₁ v₁ (.CX s₁ t₁) rest) = none := by
            simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl, hrem_s]
          rw [batchedEpr_none_gate topo _ _ hbs1, batchedEpr_none_recordGate topo _ _ _ _ hbs2,
              batchedEpr_none_gate topo _ _ hbs3, batchedEpr_none_recordGate topo _ _ _ _ hbs4]
          simp only [gateEprCost, hp.tg1_eq, hp.tg2_eq, hp.owner_s, hrem_s, ↓reduceIte, Nat.zero_add]
          rw [hsp]
          rw [burstQpus_cons_local topo ctrl (.mixed tg₁ tg₂ i₁ v₁ ctrl s₁ t₁) _ hrem]
          exact ih _ (by simp; omega) rest rfl
      · rw [hsp]
        cases hcx : isCxStep topo ctrl (templateSlotGate tg₁) with
        | none => simp [burstQpus]
        | some t =>
          rcases isCxStep_some hcx with ⟨htg, hne, hc, ht⟩
          have hnm : headRemoteMixedCtrl topo (.gate tg₁ next) = none := by
            cases hm : headRemoteMixedCtrl topo (.gate tg₁ next) with
            | none => rfl
            | some c =>
              obtain ⟨_, i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, heq, hms, _⟩ :=
                headRemoteMixedCtrl_some hm
              cases heq
              have h1 := (isMixedStep_props hms).tg1_eq
              have hc' : c = ctrl := by rw [htg] at h1; exact (Gate.CX.inj h1).1.symm
              subst c
              have hsp_m := splitBurst_mixed topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ rest hms
              rw [hsp_m, hcx] at hsp
              have hhd := congrArg (fun x => x.1.head?) hsp
              simp at hhd
          by_cases hrem : topo.owner t ≠ topo.owner ctrl
          · have hbs : burstStart topo (.gate tg₁ next) = some ctrl := by
              simp [burstStart, hnm, headRemoteCxCtrl, htg, hne, hc, ht, hrem]
            rw [batchedEpr_some topo _ ctrl hbs, hsp]; simp [hcx]
          · push_neg at hrem
            have hbs : burstStart topo (.gate tg₁ next) = none := by
              simp [burstStart, hnm, headRemoteCxCtrl, htg, hrem]
            rw [batchedEpr_none_gate topo _ _ hbs]
            simp only [gateEprCost, htg, hrem, ↓reduceIte, Nat.zero_add]
            rw [burstQpus_cons_local topo ctrl (.cx (.template tg₁) ctrl t) _ hrem]
            exact ih _ (by simp) next rfl

/-- Prepending a single remote `recordGate (CX c t)` never decreases `batchedEpr`. -/
theorem batchedEpr_le_recordGate_remoteCx {n s e : Nat} (topo : DistTopology)
    (i : Fin s) (v : Bool) (c t : Wire)
    (hct : c ≠ t) (hc : c < topo.dataLimit) (ht : t < topo.dataLimit)
    (hrem : topo.owner t ≠ topo.owner c) (r : Straight n s e) :
    batchedEpr topo r ≤ batchedEpr topo (.recordGate i v (.CX c t) r) := by
  have hbs : burstStart topo (.recordGate i v (.CX c t) r) = some c := by
    simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl, hct, hc, ht, hrem]
  have hcx : isCxStep topo c (.CX c t) = some t := by
    simp [isCxStep, hct, hc, ht]
  rw [batchedEpr_some topo _ c hbs, splitBurst_recordGate]
  simp only [hcx]
  have hge := burstQpus_cons_ge topo c (.cx (.record i v (.CX c t)) c t) (splitBurst topo c r).1
  have heq := batchedEpr_splitBurst_eq topo c r
  omega

/-- A program starts with a non-`CX` barrier (`.done`, `.measure`, or non-`CX` gate),
so no burst from a preceding program can ever cross into it. -/
def StartsBarrier {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .measure _ _ => True
  | .gate tg _ => match templateSlotGate tg with | .CX _ _ => False | _ => True
  | .recordGate _ _ g _ => match g with | .CX _ _ => False | _ => True

/-- A program ends with a non-`CX` barrier (or is empty), so no burst inside it can
ever cross into a following program. -/
def EndsBarrier {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .measure _ .done => True
  | .gate tg .done => match templateSlotGate tg with | .CX _ _ => False | _ => True
  | .recordGate _ _ g .done => match g with | .CX _ _ => False | _ => True
  | .gate _ next => EndsBarrier next
  | .recordGate _ _ _ next => EndsBarrier next
  | .measure _ next => EndsBarrier next

theorem splitBurst_startsBarrier {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (q : Straight n s e) (hq : StartsBarrier q) :
    splitBurst topo ctrl q = ([], q) := by
  cases q with
  | done => rw [splitBurst]
  | measure _ _ => rw [splitBurst]
  | recordGate i v g next =>
    cases g <;> simp [StartsBarrier] at hq
    all_goals (rw [splitBurst]; simp [isCxStep])
  | gate tg next =>
    cases htg : templateSlotGate tg <;> simp [StartsBarrier, htg] at hq
    all_goals
      rcases splitBurst_unfold_gate topo ctrl tg next with
        ⟨_, _, _, _, _, _, _, _, _, _, _, hms, _⟩ | hsp
      · have h1 := (isMixedStep_props hms).tg1_eq; rw [htg] at h1; cases h1
      · rw [hsp]; simp [isCxStep, htg]

theorem splitBurst_append_of_startsBarrier {n a b c : Nat} (topo : DistTopology) (ctrl : Wire)
    (p : Straight n a b) (q : Straight n b c) (hq : StartsBarrier q) :
    splitBurst topo ctrl (p.append q) =
      ((splitBurst topo ctrl p).1, (splitBurst topo ctrl p).2.append q) := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing a b with
  | _ m ih =>
    subst hn
    cases p with
    | done =>
      simp only [Straight.append]
      rw [splitBurst_startsBarrier topo ctrl q hq, splitBurst]; rfl
    | measure w next =>
      simp only [Straight.append]; rw [splitBurst, splitBurst]; rfl
    | recordGate i v g next =>
      simp only [Straight.append]
      rw [splitBurst, splitBurst]
      cases hcx : isCxStep topo ctrl g with
      | none => rfl
      | some t =>
        have hrec := ih _ (by simp) next q hq rfl
        simp [hrec]
    | gate tg₁ next =>
      -- Check if `next` is a 3-gate mixedCX prefix (cannot cross into `q` since `StartsBarrier q`!)
      have hsame_mixed :
          (∃ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ rest,
            next.append q = .recordGate i₁ v₁ (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest)) ∧
            isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = true) ↔
          (∃ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ rest,
            next = .recordGate i₁ v₁ (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest)) ∧
            isMixedStep topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ = true) := by
        constructor
        · rintro ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, heq, hms⟩
          have hp := isMixedStep_props hms
          cases next with
          | done =>
            simp only [Straight.append] at heq; rw [heq] at hq; exact absurd hq (by simp [StartsBarrier])
          | gate _ _ => simp [Straight.append] at heq
          | measure _ _ => simp [Straight.append] at heq
          | recordGate j₁ w₁ g₁ n₁ =>
            simp only [Straight.append, Straight.recordGate.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl, heq1⟩
            cases n₁ with
            | done =>
              simp only [Straight.append] at heq1; rw [heq1] at hq
              simp [StartsBarrier, hp.tg2_eq] at hq
            | recordGate _ _ _ _ => simp [Straight.append] at heq1
            | measure _ _ => simp [Straight.append] at heq1
            | gate tg₂' n₂ =>
              simp only [Straight.append, Straight.gate.injEq] at heq1
              rcases heq1 with ⟨rfl, heq2⟩
              cases n₂ with
              | done =>
                simp only [Straight.append] at heq2; rw [heq2] at hq
                simp [StartsBarrier] at hq
              | gate _ _ => simp [Straight.append] at heq2
              | measure _ _ => simp [Straight.append] at heq2
              | recordGate j₂ w₂ g₂ n₃ =>
                simp only [Straight.append, Straight.recordGate.injEq] at heq2
                rcases heq2 with ⟨rfl, rfl, rfl, _⟩
                exact ⟨j₁, w₁, s₁, t₁, tg₂', j₂, w₂, s₂, t₂, n₃, rfl, hms⟩
        · rintro ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, rfl, hms⟩
          exact ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest.append q, rfl, hms⟩
      simp only [Straight.append]
      rcases splitBurst_unfold_gate topo ctrl tg₁ (next.append q) with
        ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, heq, hms, hsp1⟩ | hsp1
      · obtain ⟨i₁', v₁', s₁', t₁', tg₂', i₂', v₂', s₂', t₂', rest', rfl, hms'⟩ :=
          hsame_mixed.mp ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, heq, hms⟩
        simp only [Straight.append, Straight.recordGate.injEq, Straight.gate.injEq] at heq
        rcases heq with ⟨rfl, rfl, hcx1, rfl, rfl, rfl, hcx2, rfl⟩
        cases hcx1; cases hcx2
        rw [hsp1]
        have hsp2 := splitBurst_mixed topo ctrl tg₁ i₁' v₁' s₁ t₁ tg₂' i₂' v₂' s₂ t₂ rest' hms'
        rw [hsp2]
        have hrec := ih _ (by simp; omega) rest' q hq rfl
        simp [hrec]
      · rcases splitBurst_unfold_gate topo ctrl tg₁ next with
          ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, rfl, hms, hsp2⟩ | hsp2
        · have hsp1_m := splitBurst_mixed topo ctrl tg₁ i₁ v₁ s₁ t₁ tg₂ i₂ v₂ s₂ t₂ (rest.append q) hms
          simp only [Straight.append] at hsp1
          rw [hsp1_m] at hsp1
          cases hcx : isCxStep topo ctrl (templateSlotGate tg₁) <;> rw [hcx] at hsp1
          · exact absurd (congrArg Prod.fst hsp1) (by simp)
          · have h1 := congrArg (fun x => x.1.head?) hsp1; simp at h1
        · rw [hsp1, hsp2]
          cases hcx : isCxStep topo ctrl (templateSlotGate tg₁) with
          | none => rfl
          | some t =>
            have hrec := ih _ (by simp) next q hq rfl
            simp [hrec]

theorem burstStart_append_of_startsBarrier {n a b c : Nat} (topo : DistTopology)
    (p : Straight n a b) (q : Straight n b c) (hq : StartsBarrier q) :
    (∀ hne : straightSize p ≠ 0, burstStart topo (p.append q) = burstStart topo p) := by
  intro hne
  cases p with
  | done => exact absurd rfl hne
  | measure _ _ => simp [Straight.append, burstStart, headRemoteMixedCtrl, headRemoteCxCtrl]
  | recordGate _ _ g _ => cases g <;> simp [Straight.append, burstStart, headRemoteMixedCtrl, headRemoteCxCtrl]
  | gate tg₁ next =>
    have hcx : headRemoteCxCtrl topo ((Straight.gate tg₁ next).append q) =
        headRemoteCxCtrl topo (.gate tg₁ next) := rfl
    have hmx : headRemoteMixedCtrl topo ((Straight.gate tg₁ next).append q) =
        headRemoteMixedCtrl topo (.gate tg₁ next) := by
      cases hm1 : headRemoteMixedCtrl topo ((Straight.gate tg₁ next).append q) with
      | some ctrl =>
        obtain ⟨tg₁', i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, heq, hms, hrem⟩ :=
          headRemoteMixedCtrl_some hm1
        simp only [Straight.append, Straight.gate.injEq] at heq
        rcases heq with ⟨rfl, heq0⟩
        have hpr := isMixedStep_props hms
        cases next with
        | done => simp only [Straight.append] at heq0; rw [heq0] at hq; simp [StartsBarrier] at hq
        | gate _ _ => simp [Straight.append] at heq0
        | measure _ _ => simp [Straight.append] at heq0
        | recordGate j₁ w₁ g₁ n₁ =>
          simp only [Straight.append, Straight.recordGate.injEq] at heq0
          rcases heq0 with ⟨rfl, rfl, rfl, heq1⟩
          cases n₁ with
          | done => simp only [Straight.append] at heq1; rw [heq1] at hq; simp [StartsBarrier, hpr.tg2_eq] at hq
          | recordGate _ _ _ _ => simp [Straight.append] at heq1
          | measure _ _ => simp [Straight.append] at heq1
          | gate tg₂' n₂ =>
            simp only [Straight.append, Straight.gate.injEq] at heq1
            rcases heq1 with ⟨rfl, heq2⟩
            cases n₂ with
            | done => simp only [Straight.append] at heq2; rw [heq2] at hq; simp [StartsBarrier] at hq
            | gate _ _ => simp [Straight.append] at heq2
            | measure _ _ => simp [Straight.append] at heq2
            | recordGate j₂ w₂ g₂ n₃ =>
              simp only [Straight.append, Straight.recordGate.injEq] at heq2
              rcases heq2 with ⟨rfl, rfl, rfl, _⟩
              symm; simp [headRemoteMixedCtrl, hpr.tg1_eq, hms, hrem]
      | none =>
        cases hm2 : headRemoteMixedCtrl topo (.gate tg₁ next) with
        | none => rfl
        | some ctrl =>
          obtain ⟨tg₁', i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, rest, heq, hms, hrem⟩ :=
            headRemoteMixedCtrl_some hm2
          cases heq
          have hpr := isMixedStep_props hms
          have hm1' : headRemoteMixedCtrl topo ((Straight.gate tg₁ (.recordGate i₁ v₁ (.CX s₁ t₁)
              (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) rest)))).append q) = some ctrl := by
            simp [Straight.append, headRemoteMixedCtrl, hpr.tg1_eq, hms, hrem]
          rw [hm1'] at hm1; cases hm1
    simp [burstStart, hmx, hcx]

/-- Exact additivity of `batchedEpr` whenever `q` starts with a non-`CX` barrier! -/
theorem batchedEpr_append_of_startsBarrier {n a b c : Nat} (topo : DistTopology)
    (p : Straight n a b) (q : Straight n b c) (hq : StartsBarrier q) :
    batchedEpr topo (p.append q) = batchedEpr topo p + batchedEpr topo q := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing a b with
  | _ m ih =>
    subst hn
    cases p with
    | done => simp [Straight.append, batchedEpr_done]
    | measure w next =>
      simp only [Straight.append]
      rw [batchedEpr_measure, batchedEpr_measure]
      exact ih _ (by simp) next q hq rfl
    | recordGate i v g next =>
      have hbeq := burstStart_append_of_startsBarrier topo (.recordGate i v g next) q hq (by simp)
      cases hbp : burstStart topo (.recordGate i v g next) with
      | none =>
        rw [hbp] at hbeq
        simp only [Straight.append] at hbeq ⊢
        rw [batchedEpr_none_recordGate topo _ _ _ _ hbeq, batchedEpr_none_recordGate topo _ _ _ _ hbp]
        have hrec := ih _ (by simp) next q hq rfl; omega
      | some ctrl =>
        rw [hbp] at hbeq
        rw [batchedEpr_some topo _ ctrl hbeq, batchedEpr_some topo _ ctrl hbp,
            splitBurst_append_of_startsBarrier topo ctrl _ q hq]
        dsimp only
        have hlt := splitBurst_size_lt_of_burstStart topo (.recordGate i v g next) ctrl hbp
        have hrec := ih _ hlt (splitBurst topo ctrl (.recordGate i v g next)).2 q hq rfl
        omega
    | gate tg next =>
      have hbeq := burstStart_append_of_startsBarrier topo (.gate tg next) q hq (by simp)
      cases hbp : burstStart topo (.gate tg next) with
      | none =>
        rw [hbp] at hbeq
        simp only [Straight.append] at hbeq ⊢
        rw [batchedEpr_none_gate topo _ _ hbeq, batchedEpr_none_gate topo _ _ hbp]
        have hrec := ih _ (by simp) next q hq rfl; omega
      | some ctrl =>
        rw [hbp] at hbeq
        rw [batchedEpr_some topo _ ctrl hbeq, batchedEpr_some topo _ ctrl hbp,
            splitBurst_append_of_startsBarrier topo ctrl _ q hq]
        dsimp only
        have hlt := splitBurst_size_lt_of_burstStart topo (.gate tg next) ctrl hbp
        have hrec := ih _ hlt (splitBurst topo ctrl (.gate tg next)).2 q hq rfl
        omega

private theorem straight_append_assoc {n a b c d : Nat}
    (p : Straight n a b) (q : Straight n b c) (r : Straight n c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | done => rfl
  | gate tg next ih => simp [Straight.append, ih]
  | recordGate i v g next ih => simp [Straight.append, ih]
  | measure w next ih => simp [Straight.append, ih]

private theorem endsBarrier_split {n a b : Nat} (p : Straight n a b) (hp : EndsBarrier p) :
    (∃ h : a = b, p = h ▸ Straight.done) ∨
    ∃ (m : Nat) (p₁ : Straight n a m) (p₂ : Straight n m b),
      p = p₁.append p₂ ∧ StartsBarrier p₂ ∧
      (∀ {c} (q : Straight n b c), StartsBarrier (p₂.append q) ∧
        ∀ topo, batchedEpr topo (p₂.append q) = batchedEpr topo p₂ + batchedEpr topo q) := by
  induction p with
  | done => left; exact ⟨rfl, rfl⟩
  | measure w next ih =>
    cases next with
    | done =>
      right
      refine ⟨_, .done, .measure w .done, rfl, trivial, fun q => ⟨trivial, fun topo => ?_⟩⟩
      simp only [Straight.append]
      rw [batchedEpr_measure, batchedEpr_measure, batchedEpr_done, Nat.zero_add]
    | gate tg' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .measure w p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩
    | recordGate i' v' g' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .measure w p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩
    | measure w' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .measure w p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩
  | @gate sg _ tg next ih =>
    cases next with
    | done =>
      right
      have hncx : ∀ c t, templateSlotGate tg ≠ .CX c t := by
        intro c t h; simp [EndsBarrier, h] at hp
      have hsb_any : ∀ {c} (q : Straight n sg c), StartsBarrier (.gate tg q) := by
        intro c q; cases h : templateSlotGate tg with
        | CX a b => exact absurd h (hncx a b)
        | _ => simp [StartsBarrier, h]
      refine ⟨sg, .done, .gate tg .done, rfl, hsb_any .done, fun q => ⟨hsb_any q, fun topo => ?_⟩⟩
      simp only [Straight.append]
      have hbs_any : ∀ {c} (r : Straight n sg c), burstStart topo (.gate tg r) = none := by
        intro c r
        have hmx : headRemoteMixedCtrl topo (.gate tg r) = none := by
          cases hm : headRemoteMixedCtrl topo (.gate tg r) with
          | none => rfl
          | some ctrl =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, heq, hms, _⟩ := headRemoteMixedCtrl_some hm
            cases heq; exact absurd (isMixedStep_props hms).tg1_eq (hncx _ _)
        have hcx : headRemoteCxCtrl topo (.gate tg r) = none := by
          unfold headRemoteCxCtrl
          cases h : templateSlotGate tg with
          | CX c t => exact absurd h (hncx c t)
          | X _ => simp [h]
          | H _ => simp [h]
          | P _ _ _ => simp [h]
          | CCX _ _ _ => simp [h]
        simp [burstStart, hmx, hcx]
      rw [batchedEpr_none_gate topo tg q (hbs_any q),
          batchedEpr_none_gate topo tg .done (hbs_any .done), batchedEpr_done, Nat.add_zero]
    | gate tg' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .gate tg p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩
    | recordGate i' v' g' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .gate tg p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩
    | measure w' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .gate tg p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩
  | @recordGate sr _ i v g next ih =>
    cases next with
    | done =>
      right
      have hncx : ∀ c t, g ≠ .CX c t := by
        intro c t h; simp [EndsBarrier, h] at hp
      have hsb_any : ∀ {c} (q : Straight n sr c), StartsBarrier (.recordGate i v g q) := by
        intro c q; cases g with
        | CX a b => exact absurd rfl (hncx a b)
        | _ => simp [StartsBarrier]
      refine ⟨sr, .done, .recordGate i v g .done, rfl, hsb_any .done, fun q => ⟨hsb_any q, fun topo => ?_⟩⟩
      simp only [Straight.append]
      have hbs_any : ∀ {c} (r : Straight n sr c), burstStart topo (.recordGate i v g r) = none := by
        intro c r
        cases g with
        | CX c t => exact absurd rfl (hncx c t)
        | _ => simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl]
      rw [batchedEpr_none_recordGate topo i v g q (hbs_any q),
          batchedEpr_none_recordGate topo i v g .done (hbs_any .done), batchedEpr_done, Nat.add_zero]
    | gate tg' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .recordGate i v g p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩
    | recordGate i' v' g' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .recordGate i v g p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩
    | measure w' next' =>
      rcases ih (by simpa [EndsBarrier] using hp) with ⟨h, hdone⟩ | ⟨m, p₁, p₂, heq, hsb, hq⟩
      · cases h; cases hdone
      · right; exact ⟨m, .recordGate i v g p₁, p₂, by simp [Straight.append, heq], hsb, hq⟩

/-- Exact additivity of `batchedEpr` whenever `p` ends with a non-`CX` barrier! -/
theorem batchedEpr_append_of_endsBarrier {n a b c : Nat} (topo : DistTopology)
    (p : Straight n a b) (q : Straight n b c) (hp : EndsBarrier p) :
    batchedEpr topo (p.append q) = batchedEpr topo p + batchedEpr topo q := by
  rcases endsBarrier_split p hp with ⟨rfl, rfl⟩ | ⟨m, p₁, p₂, rfl, hsb, hq⟩
  · simp [Straight.append, batchedEpr_done]
  · rw [straight_append_assoc,
        batchedEpr_append_of_startsBarrier topo p₁ (p₂.append q) (hq q).1,
        (hq q).2 topo,
        batchedEpr_append_of_startsBarrier topo p₁ p₂ hsb,
        Nat.add_assoc]

/-- Batched compilation NEVER uses more EPR pairs than unbatched `compiledEpr`! -/
theorem batchedEpr_le_compiledEpr {n s e : Nat} (topo : DistTopology) (p : Straight n s e) :
    batchedEpr topo p ≤ compiledEpr topo p := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e with
  | _ m ih =>
    subst hn
    cases hb : burstStart topo p with
    | none =>
      cases p with
      | done => simp [batchedEpr_done, compiledEpr]
      | measure _ next => rw [batchedEpr_measure]; exact ih _ (by simp) next rfl
      | gate tg next =>
        rw [batchedEpr_none_gate topo tg next hb]
        have hrec := ih _ (by simp) next rfl
        simp only [compiledEpr]; omega
      | recordGate i v g next =>
        rw [batchedEpr_none_recordGate topo i v g next hb]
        have hrec := ih _ (by simp) next rfl
        simp only [compiledEpr]; omega
    | some ctrl =>
      rw [batchedEpr_some topo p ctrl hb]
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have htail := ih _ hlt (splitBurst topo ctrl p).2 rfl
      have hre := reconstructBurst_splitBurst topo ctrl p
      have hval := splitBurst_valid topo ctrl p
      have hcomp_split : compiledEpr topo p =
          compiledEpr topo (reconstructBurst (splitBurst topo ctrl p).1 .done) +
          compiledEpr topo (splitBurst topo ctrl p).2 := by
        conv_lhs => rw [← hre, reconstructBurst_append, compiledEpr_append]
      have hitems_le : (burstQpus topo ctrl (splitBurst topo ctrl p).1).length ≤
          compiledEpr topo (reconstructBurst (splitBurst topo ctrl p).1 .done) := by
        have hgen : ∀ (its : List (BurstItem n s)), (∀ it ∈ its, BurstItemValid topo ctrl it) →
            (burstQpus topo ctrl its).length ≤ compiledEpr topo (reconstructBurst its .done) := by
          intro its hv
          induction its with
          | nil => simp [burstQpus, reconstructBurst, compiledEpr]
          | cons it rs ihrs =>
            have hvt := hv it List.mem_cons_self
            have hih := ihrs (fun x hx => hv x (List.mem_cons_of_mem _ hx))
            by_cases hloc : topo.owner it.target = topo.owner ctrl
            · rw [burstQpus_cons_local topo ctrl it rs hloc]
              cases it with
              | cx op c t =>
                cases op <;> simp only [reconstructBurst, compiledEpr] <;> omega
              | mixed tg₁ tg₂ i v c sc t =>
                simp only [reconstructBurst, compiledEpr]; omega
            · have hcons := burstQpus_cons_le_add_one topo ctrl it rs
              cases it with
              | cx op c t =>
                rcases hvt with ⟨hceq, hraw, _, _, _⟩
                subst c
                have hne : topo.owner ctrl ≠ topo.owner t := Ne.symm hloc
                cases op with
                | template tg =>
                  simp only [SlotOp.rawGate] at hraw
                  simp only [reconstructBurst, compiledEpr, hraw, gateEprCost, hne, ↓reduceIte]; omega
                | record i v g =>
                  simp only [SlotOp.rawGate] at hraw
                  subst g
                  simp only [reconstructBurst, compiledEpr, gateEprCost, hne, ↓reduceIte]; omega
              | mixed tg₁ tg₂ i v c sc t =>
                rcases hvt with ⟨hceq, h1, h2, _, _, _, _, _, _, _, hown⟩
                subst c
                have hne : topo.owner sc ≠ topo.owner t := by rw [hown]; exact Ne.symm hloc
                simp only [reconstructBurst, compiledEpr, h1, h2, gateEprCost, hne, ↓reduceIte]; omega
        exact hgen _ hval
      omega

theorem batchedEpr_le_two_mul_gateSlots {n s e : Nat} (topo : DistTopology) (p : Straight n s e) :
    batchedEpr topo p ≤ 2 * p.gateSlots :=
  (batchedEpr_le_compiledEpr topo p).trans (compiledEpr_le_two_mul_gateSlots topo p)

theorem batchedEpr_eq_zero_of_onQpu {n s e : Nat} (topo : DistTopology)
    (q : Fin topo.numQpus) (p : Straight n s e) (h : StraightOnQpu topo q p) :
    batchedEpr topo p = 0 :=
  Nat.eq_zero_of_le_zero ((batchedEpr_le_compiledEpr topo p).trans
    (compiledEpr_eq_zero_of_onQpu topo q p h).le)

/-- Killer burst bound: ANY program consisting solely of valid `BurstItem`s on control `ctrl`
(e.g., `portLeaf`, `recordLeaf`, `clCXWord`) uses AT MOST `topo.numQpus - 1` EPR pairs! -/
theorem batchedEpr_reconstructBurst_done_le {n s : Nat} (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it) :
    batchedEpr topo (reconstructBurst items .done) ≤ topo.numQpus - 1 := by
  have hsp : splitBurst topo ctrl (reconstructBurst items .done) = (items, .done) := by
    induction items with
    | nil => rw [reconstructBurst, splitBurst]
    | cons it rest ih =>
      have hvt := hvalid it List.mem_cons_self
      have hih := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
      cases it with
      | mixed tg₁ tg₂ i v c sc t =>
        rcases hvt with ⟨hceq, h1, h2, hscnd, hne1, hne2, hne3, hc, hsc, ht, hown⟩
        subst c
        have hm : isMixedStep topo ctrl tg₁ i v sc t tg₂ i v sc t = true :=
          isMixedStep_of_props ⟨h1, h2, rfl, rfl, rfl, rfl, hne1, hne2, hne3, hc, hsc, ht, hown, hscnd⟩
        simp only [reconstructBurst]
        rw [splitBurst_mixed topo ctrl tg₁ i v sc t tg₂ i v sc t _ hm, hih]
      | cx op c t =>
        rcases hvt with ⟨hceq, hraw, hne, hc, ht⟩
        subst c
        have hcx : isCxStep topo ctrl op.rawGate = some t := by simp [isCxStep, hraw, hne, hc, ht]
        cases op with
        | record i v g =>
          simp only [reconstructBurst]
          rw [splitBurst_recordGate]; simp [SlotOp.rawGate] at hcx; simp [hcx, hih]
        | template tg =>
          simp only [reconstructBurst]
          rcases splitBurst_unfold_gate topo ctrl tg (reconstructBurst rest .done) with
            ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, r3, heq, hms, _⟩ | hsp'
          · have hne_s := (isMixedStep_props hms).ctrl_ne_s
            cases rest with
            | nil => simp [reconstructBurst] at heq
            | cons it₂ rest₂ =>
              have hv2 := hvalid it₂ (List.mem_cons_of_mem _ List.mem_cons_self)
              cases it₂ with
              | mixed _ _ _ _ _ _ _ => simp [reconstructBurst] at heq
              | cx op₂ c₂ t₂' =>
                rcases hv2 with ⟨hc2eq, hraw2, _, _, _⟩
                subst c₂
                cases op₂ with
                | template _ => simp [reconstructBurst] at heq
                | record _ _ g' =>
                  simp only [reconstructBurst, Straight.recordGate.injEq] at heq
                  rcases heq with ⟨_, _, hg', _⟩
                  simp only [SlotOp.rawGate] at hraw2
                  rw [hraw2] at hg'; cases hg'; exact (hne_s rfl).elim
          · rw [hsp']; simp [SlotOp.rawGate] at hcx; simp [hcx, hih]
  have heq := batchedEpr_splitBurst_eq topo ctrl (reconstructBurst items .done)
  rw [hsp, batchedEpr_done, Nat.add_zero] at heq
  rw [← heq]
  exact burstQpus_length_le topo ctrl items

/-- Generic burst bound after a template-gate map `f` (such as `reindexStraight` or `specialize`). -/
theorem batchedEpr_reconstructBurst_map_done_le {n m s : Nat} (topo : DistTopology) (ctrl : Wire)
    (f : TemplateGate n → TemplateGate m)
    (hslot : ∀ tg, templateSlotGate (f tg) = templateSlotGate tg)
    (hsame : ∀ tg₁ tg₂, templateSameCond tg₁ tg₂ = true → templateSameCond (f tg₁) (f tg₂) = true)
    (mapS : ∀ {s' e' : Nat}, Straight n s' e' → Straight m s' e')
    (hdone : ∀ {s'}, mapS (@Straight.done n s') = .done)
    (hgate : ∀ {s' e'} tg (p : Straight n s' e'), mapS (.gate tg p) = .gate (f tg) (mapS p))
    (hrec : ∀ {s' e'} i v g (p : Straight n s' e'), mapS (.recordGate i v g p) = .recordGate i v g (mapS p))
    (items : List (BurstItem n s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it) :
    batchedEpr topo (mapS (reconstructBurst items .done)) ≤ topo.numQpus - 1 := by
  let mapItem : BurstItem n s → BurstItem m s
    | .cx (.template tg) c t => .cx (.template (f tg)) c t
    | .cx (.record i v g) c t => .cx (.record i v g) c t
    | .mixed tg₁ tg₂ i v c sc t => .mixed (f tg₁) (f tg₂) i v c sc t
  have hmap_re : ∀ (its : List (BurstItem n s)),
      mapS (reconstructBurst its .done) = reconstructBurst (its.map mapItem) .done := by
    intro its
    induction its with
    | nil => exact hdone
    | cons it rs ihs =>
      cases it with
      | cx op c t => cases op <;> simp [reconstructBurst, mapItem, hgate, hrec, ihs]
      | mixed tg₁ tg₂ i v c sc t => simp [reconstructBurst, mapItem, hgate, hrec, ihs]
  rw [hmap_re items]
  apply batchedEpr_reconstructBurst_done_le topo ctrl (items.map mapItem)
  intro it hit
  obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
  have hv0 := hvalid it₀ hit₀
  cases it₀ with
  | cx op c t =>
    rcases hv0 with ⟨rfl, hraw, h1, h2, h3⟩
    cases op with
    | template tg => exact ⟨rfl, by simpa [SlotOp.rawGate, hslot] using hraw, h1, h2, h3⟩
    | record i v g => exact ⟨rfl, hraw, h1, h2, h3⟩
  | mixed tg₁ tg₂ i v c sc t =>
    rcases hv0 with ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨rfl, by rw [hslot, h1], by rw [hslot, h2], hsame _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- A local `CX` gate followed by a continuation that does not start with `.recordGate` adds `0` EPR. -/
theorem batchedEpr_local_gate_cx {n s e : Nat} (topo : DistTopology) (tg : TemplateGate n)
    (a b : Wire) (hslot : templateSlotGate tg = .CX a b) (hloc : topo.owner a = topo.owner b)
    (tail : Straight n s e) (hnotrec : ∀ i v g r, tail ≠ .recordGate i v g r) :
    batchedEpr topo (.gate tg tail) = batchedEpr topo tail := by
  have hmx : headRemoteMixedCtrl topo (.gate tg tail) = none := by
    cases hm : headRemoteMixedCtrl topo (.gate tg tail) with
    | none => rfl
    | some ctrl =>
      obtain ⟨_, i, v, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, r3, heq, _, _⟩ := headRemoteMixedCtrl_some hm
      cases heq
      exact absurd rfl (hnotrec i v (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) r3)))
  have hcx : headRemoteCxCtrl topo (.gate tg tail) = none := by
    simp [headRemoteCxCtrl, hslot, hloc]
  have hbs : burstStart topo (.gate tg tail) = none := by simp [burstStart, hmx, hcx]
  rw [batchedEpr_none_gate topo tg tail hbs, hslot]
  simp [gateEprCost, hloc]

/-- `splitBurst topo ctrl` stops immediately at any `StartsBarrier` continuation. -/
theorem splitBurst_eq_nil_of_startsBarrier {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (tail : Straight n s e) (hsb : StartsBarrier tail) :
    splitBurst topo ctrl tail = ([], tail) := by
  cases tail with
  | done => rw [splitBurst]
  | measure _ _ => rw [splitBurst]
  | recordGate i v g next =>
    rw [splitBurst_recordGate]
    cases g with
    | CX a b => simp [StartsBarrier] at hsb
    | _ => simp [isCxStep]
  | gate tg next =>
    have hncx : ∀ a b, templateSlotGate tg ≠ .CX a b := by
      intro a b h; simp [StartsBarrier, h] at hsb
    rcases splitBurst_unfold_gate topo ctrl tg next with
      ⟨_, _, _, _, _, _, _, _, _, _, _, hms, _⟩ | hsp'
    · exact absurd (isMixedStep_props hms).tg1_eq (hncx _ _)
    · rw [hsp']
      cases h : templateSlotGate tg with
      | CX a b => exact absurd h (hncx a b)
      | _ => simp [isCxStep]

/-- `splitBurst topo ctrl` stops immediately at `.gate tg next` when `templateSlotGate tg = .CX a b`
    with `a ≠ ctrl`. -/
theorem splitBurst_eq_nil_of_gate_cx_ne {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (tg : TemplateGate n) (a b : Wire) (hslot : templateSlotGate tg = .CX a b) (hne : a ≠ ctrl)
    (next : Straight n s e) :
    splitBurst topo ctrl (.gate tg next) = ([], .gate tg next) := by
  rcases splitBurst_unfold_gate topo ctrl tg next with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hms, _⟩ | hsp'
  · have h1 := (isMixedStep_props hms).tg1_eq
    rw [hslot] at h1; cases h1; exact absurd rfl hne
  · rw [hsp']; simp [isCxStep, hslot, hne]

/-- Prepending a pure valid burst on `ctrl` before a continuation `tail` where `splitBurst topo ctrl`
    stops immediately (and `tail` does not start with `.recordGate`) adds at most `topo.numQpus - 1` EPR! -/
theorem batchedEpr_reconstructBurst_le_of_stop {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (tail : Straight n s e) (hstop : splitBurst topo ctrl tail = ([], tail))
    (hnotrec : ∀ i v g r, tail ≠ .recordGate i v g r) :
    batchedEpr topo (reconstructBurst items tail) ≤ (topo.numQpus - 1) + batchedEpr topo tail := by
  have hsp : splitBurst topo ctrl (reconstructBurst items tail) = (items, tail) := by
    induction items with
    | nil => simpa [reconstructBurst] using hstop
    | cons it rest ih =>
      have hvt := hvalid it List.mem_cons_self
      have hih := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
      cases it with
      | mixed tg₁ tg₂ i v c sc t =>
        rcases hvt with ⟨hceq, h1, h2, hscnd, hne1, hne2, hne3, hc, hsc, ht, hown⟩
        subst c
        have hm : isMixedStep topo ctrl tg₁ i v sc t tg₂ i v sc t = true :=
          isMixedStep_of_props ⟨h1, h2, rfl, rfl, rfl, rfl, hne1, hne2, hne3, hc, hsc, ht, hown, hscnd⟩
        simp only [reconstructBurst]
        rw [splitBurst_mixed topo ctrl tg₁ i v sc t tg₂ i v sc t _ hm, hih]
      | cx op c t =>
        rcases hvt with ⟨hceq, hraw, hne, hc, ht⟩
        subst c
        have hcx : isCxStep topo ctrl op.rawGate = some t := by simp [isCxStep, hraw, hne, hc, ht]
        cases op with
        | record i v g =>
          simp only [reconstructBurst]
          rw [splitBurst_recordGate]; simp [SlotOp.rawGate] at hcx; simp [hcx, hih]
        | template tg =>
          simp only [reconstructBurst]
          rcases splitBurst_unfold_gate topo ctrl tg (reconstructBurst rest tail) with
            ⟨i₁, v₁, s₁, t₁, tg₂, i₂, v₂, s₂, t₂, r3, heq, hms, _⟩ | hsp'
          · have hne_s := (isMixedStep_props hms).ctrl_ne_s
            cases rest with
            | nil =>
              simp only [reconstructBurst] at heq
              exact absurd heq (hnotrec i₁ v₁ (.CX s₁ t₁) (.gate tg₂ (.recordGate i₂ v₂ (.CX s₂ t₂) r3)))
            | cons it₂ rest₂ =>
              have hv2 := hvalid it₂ (List.mem_cons_of_mem _ List.mem_cons_self)
              cases it₂ with
              | mixed _ _ _ _ _ _ _ => simp [reconstructBurst] at heq
              | cx op₂ c₂ t₂' =>
                rcases hv2 with ⟨hc2eq, hraw2, _, _, _⟩
                subst c₂
                cases op₂ with
                | template _ => simp [reconstructBurst] at heq
                | record _ _ g' =>
                  simp only [reconstructBurst, Straight.recordGate.injEq] at heq
                  rcases heq with ⟨_, _, hg', _⟩
                  simp only [SlotOp.rawGate] at hraw2
                  rw [hraw2] at hg'; cases hg'; exact (hne_s rfl).elim
          · rw [hsp']; simp [SlotOp.rawGate] at hcx; simp [hcx, hih]
  have heq := batchedEpr_splitBurst_eq topo ctrl (reconstructBurst items tail)
  rw [hsp] at heq
  rw [← heq]
  exact Nat.add_le_add_right (burstQpus_length_le topo ctrl items) _

/-! ## Section 3. Shared-Control Cat-Entangler Emission & Batched Compiler -/

/-- Open cat-copies of `ctrl` onto `topo.comm0 q` for each `q ∈ qs`
(`1` EPR, `3` local Clifford gates, `1` measurement per `q`). -/
def catOpenList {n cur e : Nat} (topo : DistTopology) (ctrl : Wire) :
    (qs : List (Fin topo.numQpus)) →
    DistributedStraight n (cur + qs.length) e →
    DistributedStraight n cur e
  | [], next => castStart (Nat.add_zero cur) next
  | q :: qs', next =>
      let a₁ := topo.comm0 (topo.owner ctrl)
      let a₂ := topo.comm0 q
      .epr a₁ a₂
        (.gate (.literal (.CX ctrl a₁))
          (.gate (.literal (.H a₁))
            (.measure a₁
              (.recordGate (Fin.last cur) true (.X a₂)
                (catOpenList topo ctrl qs'
                  (castStart (by simp only [List.length_cons]; omega) next))))))

/-- Close cat-copies on `topo.comm0 q` for each `q ∈ qs` back into `ctrl`
(`0` EPR, `3` local Clifford gates, `1` measurement per `q`). -/
def catCloseList {n cur e : Nat} (topo : DistTopology) (ctrl : Wire) :
    (qs : List (Fin topo.numQpus)) →
    DistributedStraight n (cur + qs.length) e →
    DistributedStraight n cur e
  | [], next => castStart (Nat.add_zero cur) next
  | q :: qs', next =>
      let a₂ := topo.comm0 q
      .measure a₂
        (.gate (.literal (.H ctrl))
          (.recordGate (Fin.last cur) true (.X ctrl)
            (.gate (.literal (.H ctrl))
              (catCloseList topo ctrl qs'
                (castStart (by simp only [List.length_cons]; omega) next)))))

/-- Remap a `SlotOp` using `idxMap : Fin s → Fin cur`. -/
def remapSlotOp {n s cur : Nat} (idxMap : Fin s → Fin cur) : SlotOp n s → SlotOp n cur
  | .template tg => .template tg
  | .record i v g => .record (idxMap i) v g

/-- Emit local gates for a burst of `BurstItem`s under open cat-copies on `topo.comm0 q`. -/
def emitBurstItems {n s cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (idxMap : Fin s → Fin cur) :
    List (BurstItem n s) → DistributedStraight n cur e → DistributedStraight n cur e
  | [], next => next
  | .cx op _ t :: rest, next =>
      let op' := remapSlotOp idxMap op
      let cont := emitBurstItems topo ctrl idxMap rest next
      if topo.owner t = topo.owner ctrl then
        op'.emit cont
      else
        (op'.mapGate (fun _ => .CX (topo.comm0 (topo.owner t)) t)).emit cont
  | .mixed tg₁ tg₂ i v _ sc t :: rest, next =>
      let cont := emitBurstItems topo ctrl idxMap rest next
      if topo.owner t = topo.owner ctrl then
        .gate tg₁ (.recordGate (idxMap i) v (.CX sc t)
          (.gate tg₂ (.recordGate (idxMap i) v (.CX sc t) cont)))
      else
        let q := topo.owner t
        let c' := topo.comm0 q
        let s' := topo.comm1 q
        .gate (templateReplaceGate tg₁ (.CX c' s'))
          (.recordGate (idxMap i) v (.CX s' t)
            (.gate (templateReplaceGate tg₂ (.CX c' s'))
              (.recordGate (idxMap i) v (.CX s' t) cont)))

/-- Compile a single-QPU `Straight` program into a strictly placed `DistributedStraight`
using shared-control cat-state batching for `CX` and `mixedCX` bursts! -/
def compileBatched {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) :
    DistributedStraight n cur (cur + batchedMeas topo p) :=
  match hb : burstStart topo p with
  | some ctrl =>
      let r := splitBurst topo ctrl p
      let qs := burstQpus topo ctrl r.1
      let bodyCont := compileBatched topo r.2 (cur + 2 * qs.length)
        (shiftIdxMap (2 * qs.length) idxMap)
      let wrapped :=
        catOpenList topo ctrl qs
          (emitBurstItems topo ctrl (shiftIdxMap qs.length idxMap) r.1
            (catCloseList topo ctrl qs
              (castStart (by omega) bodyCont)))
      wrapped.castFinish (by dsimp only [r, qs]; rw [batchedMeas_some topo p ctrl hb]; omega)
  | none =>
      match p with
      | .done =>
          DistributedStraight.done.castFinish (by rw [batchedMeas_done]; omega)
      | .gate tg next =>
          let op : SlotOp n cur := .template tg
          let extra := gateExtraMeas topo (templateSlotGate tg)
          let rest := compileBatched topo next (cur + extra) (shiftIdxMap extra idxMap)
          (compileSlot topo op rest).castFinish (by
            dsimp only [extra]; rw [batchedMeas_none_gate topo tg next hb]; omega)
      | .recordGate i v g next =>
          let op : SlotOp n cur := .record (idxMap i) v g
          let extra := gateExtraMeas topo g
          let rest := compileBatched topo next (cur + extra) (shiftIdxMap extra idxMap)
          (compileSlot topo op rest).castFinish (by
            dsimp only [extra]; rw [batchedMeas_none_recordGate topo i v g next hb]; omega)
      | .measure w next =>
          let rest := compileBatched topo next (cur + 1) (extendIdxMap idxMap)
          (DistributedStraight.measure w rest).castFinish (by
            rw [batchedMeas_measure]; omega)
termination_by straightSize p
decreasing_by
  all_goals
    first
    | exact splitBurst_size_lt_of_burstStart topo p ctrl hb
    | simp [straightSize]

/-- Final mapping from original measurement indices `Fin e` to compiled indices `Fin (cur + batchedMeas)`. -/
def batchedIdxMap {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) : Fin e → Fin (cur + batchedMeas topo p) :=
  match hb : burstStart topo p with
  | some ctrl =>
      let r := splitBurst topo ctrl p
      let qs := burstQpus topo ctrl r.1
      let f := batchedIdxMap topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap)
      fun i => ⟨(f i).val, by dsimp only [r, qs]; rw [batchedMeas_some topo p ctrl hb]; have := (f i).isLt; dsimp only [r, qs] at this; omega⟩
  | none =>
      match p with
      | .done =>
          fun i => ⟨(idxMap i).val, by rw [batchedMeas_done]; have := (idxMap i).isLt; omega⟩
      | .gate tg next =>
          let extra := gateExtraMeas topo (templateSlotGate tg)
          let f := batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap)
          fun i => ⟨(f i).val, by dsimp only [extra]; rw [batchedMeas_none_gate topo tg next hb]; have := (f i).isLt; dsimp only [extra] at this; omega⟩
      | .recordGate _ _ g next =>
          let extra := gateExtraMeas topo g
          let f := batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap)
          fun i => ⟨(f i).val, by dsimp only [extra]; rw [batchedMeas_none_recordGate topo _ _ g next hb]; have := (f i).isLt; dsimp only [extra] at this; omega⟩
      | .measure _ next =>
          let f := batchedIdxMap topo next (cur + 1) (extendIdxMap idxMap)
          fun i => ⟨(f i).val, by rw [batchedMeas_measure]; have := (f i).isLt; omega⟩
termination_by straightSize p
decreasing_by
  all_goals
    first
    | exact splitBurst_size_lt_of_burstStart topo p ctrl hb
    | simp [straightSize]

/-- Project a compiled measurement history back to the original measurement stream. -/
def projectBatchedHistory {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (hist : List Bool) : List Bool :=
  match hb : burstStart topo p with
  | some ctrl =>
      let r := splitBurst topo ctrl p
      let qs := burstQpus topo ctrl r.1
      projectBatchedHistory topo r.2 (hist.drop (2 * qs.length))
  | none =>
      match p with
      | .done => []
      | .gate tg next =>
          projectBatchedHistory topo next (hist.drop (gateExtraMeas topo (templateSlotGate tg)))
      | .recordGate _ _ g next =>
          projectBatchedHistory topo next (hist.drop (gateExtraMeas topo g))
      | .measure _ next =>
          match hist with
          | [] => []
          | b :: bs => b :: projectBatchedHistory topo next bs
termination_by straightSize p
decreasing_by
  all_goals
    first
    | exact splitBurst_size_lt_of_burstStart topo p ctrl hb
    | simp [straightSize]

/-- Compile a `StraightEntry` into a `DistributedEntry` using `compileBatched`. -/
def compileBatchedEntry (topo : DistTopology) (e : StraightEntry) : DistributedEntry where
  qpus := topo.layout
  topology := .allToAll
  commPorts := topo.commPorts
  coefficients := e.coefficients
  finalCursor := batchedMeas topo e.program
  program := (compileBatched topo e.program 0 Fin.elim0).castFinish (Nat.zero_add _)

/-- Remap a `DecodeLayout` to read from the batched compiled measurement stream. -/
def remapBatchedLayout (topo : DistTopology) (e : StraightEntry) (layout : DecodeLayout) : DecodeLayout :=
  let idxMap := batchedIdxMap topo e.program 0 Fin.elim0
  let remap : Nat → Nat := fun i =>
    if h : i < e.finalCursor then (idxMap ⟨i, h⟩).val else batchedMeas topo e.program
  { kind := layout.kind
    params := layout.params
    trials := layout.trials.map fun t =>
      { left := t.left.map remap
        right := t.right.map remap }
    trials_le := by simpa using layout.trials_le }

/-! ## Section 4. Static Resource, Placement, and Zero-T-Overhead Theorems -/

private theorem catOpenList_gateSlots {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e) :
    (catOpenList topo ctrl qs next).gateSlots = 3 * qs.length + next.gateSlots := by
  induction qs generalizing cur with
  | nil => simp [catOpenList]
  | cons q qs' ih =>
    simp only [catOpenList, DistributedStraight.gateSlots, List.length_cons]
    rw [ih (cur := cur + 1)]
    simp only [castStart_gateSlots]
    omega

private theorem catCloseList_gateSlots {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e) :
    (catCloseList topo ctrl qs next).gateSlots = 3 * qs.length + next.gateSlots := by
  induction qs generalizing cur with
  | nil => simp [catCloseList]
  | cons q qs' ih =>
    simp only [catCloseList, DistributedStraight.gateSlots, List.length_cons]
    rw [ih (cur := cur + 1)]
    simp only [castStart_gateSlots]
    omega

private theorem emitBurstItems_gateSlots {n s cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (idxMap : Fin s → Fin cur) (items : List (BurstItem n s))
    (next : DistributedStraight n cur e) :
    (emitBurstItems topo ctrl idxMap items next).gateSlots =
      burstGateSlots items + next.gateSlots := by
  induction items with
  | nil => simp [emitBurstItems, burstGateSlots]
  | cons it rest ih =>
    cases it with
    | cx op c t =>
      simp only [emitBurstItems, burstGateSlots, BurstItem.instrCount]
      split_ifs <;> simp [SlotOp.emit_gateSlots, ih, Nat.add_assoc]
    | mixed tg₁ tg₂ i v c sc t =>
      simp only [emitBurstItems, burstGateSlots, BurstItem.instrCount]
      split_ifs <;> simp [DistributedStraight.gateSlots, ih] <;> omega

private theorem catOpenList_eprSlots {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e) :
    (catOpenList topo ctrl qs next).eprSlots = qs.length + next.eprSlots := by
  induction qs generalizing cur with
  | nil => simp [catOpenList]
  | cons q qs' ih =>
    simp only [catOpenList, DistributedStraight.eprSlots, List.length_cons]
    rw [ih (cur := cur + 1)]
    simp only [castStart_eprSlots]
    omega

private theorem catCloseList_eprSlots {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e) :
    (catCloseList topo ctrl qs next).eprSlots = next.eprSlots := by
  induction qs generalizing cur with
  | nil => simp [catCloseList]
  | cons q qs' ih =>
    simp only [catCloseList, DistributedStraight.eprSlots]
    rw [ih (cur := cur + 1)]
    simp only [castStart_eprSlots]

private theorem emitBurstItems_eprSlots {n s cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (idxMap : Fin s → Fin cur) (items : List (BurstItem n s))
    (next : DistributedStraight n cur e) :
    (emitBurstItems topo ctrl idxMap items next).eprSlots = next.eprSlots := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | cx op c t =>
      simp only [emitBurstItems]; split_ifs <;> simp [SlotOp.emit_eprSlots, ih]
    | mixed tg₁ tg₂ i v c sc t =>
      simp only [emitBurstItems]; split_ifs <;> simp [DistributedStraight.eprSlots, ih]

theorem compileBatched_gateSlots {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) :
    (compileBatched topo p cur idxMap).gateSlots = p.gateSlots + 6 * batchedEpr topo p := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur with
  | _ m ih =>
    subst hn
    rw [compileBatched]
    split
    · rename_i ctrl hb
      simp only [DistributedStraight.gateSlots_castFinish, catOpenList_gateSlots,
        emitBurstItems_gateSlots, catCloseList_gateSlots, castStart_gateSlots]
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hrec := ih _ hlt (splitBurst topo ctrl p).2 (cur + 2 * (burstQpus topo ctrl (splitBurst topo ctrl p).1).length)
        (shiftIdxMap _ idxMap) rfl
      have hsl := splitBurst_gateSlots_eq topo ctrl p
      rw [hrec, batchedEpr_some topo p ctrl hb]
      omega
    · rename_i hb
      cases p with
      | done => simp [DistributedStraight.gateSlots_castFinish, DistributedStraight.gateSlots,
          batchedEpr_done, Straight.gateSlots]
      | gate tg next =>
        simp only [DistributedStraight.gateSlots_castFinish, compileSlot_gateSlots, SlotOp.rawGate]
        have hrec := ih _ (by simp) next (cur + gateExtraMeas topo (templateSlotGate tg))
          (shiftIdxMap (gateExtraMeas topo (templateSlotGate tg)) idxMap) rfl
        rw [hrec, batchedEpr_none_gate topo tg next hb]
        simp only [Straight.gateSlots]; omega
      | recordGate i v g next =>
        simp only [DistributedStraight.gateSlots_castFinish, compileSlot_gateSlots, SlotOp.rawGate]
        have hrec := ih _ (by simp) next (cur + gateExtraMeas topo g)
          (shiftIdxMap (gateExtraMeas topo g) idxMap) rfl
        rw [hrec, batchedEpr_none_recordGate topo i v g next hb]
        simp only [Straight.gateSlots]; omega
      | measure w next =>
        simp only [DistributedStraight.gateSlots_castFinish, DistributedStraight.gateSlots]
        have hrec := ih _ (by simp) next (cur + 1) (extendIdxMap idxMap) rfl
        rw [hrec, batchedEpr_measure]
        simp only [Straight.gateSlots]

theorem compileBatched_eprSlots {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) :
    (compileBatched topo p cur idxMap).eprSlots = batchedEpr topo p := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur with
  | _ m ih =>
    subst hn
    rw [compileBatched]
    split
    · rename_i ctrl hb
      simp only [DistributedStraight.eprSlots_castFinish, catOpenList_eprSlots,
        emitBurstItems_eprSlots, catCloseList_eprSlots, castStart_eprSlots]
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hrec := ih _ hlt (splitBurst topo ctrl p).2
        (cur + 2 * (burstQpus topo ctrl (splitBurst topo ctrl p).1).length)
        (shiftIdxMap _ idxMap) rfl
      rw [hrec, batchedEpr_some topo p ctrl hb]
    · rename_i hb
      cases p with
      | done => simp [DistributedStraight.eprSlots_castFinish, DistributedStraight.eprSlots, batchedEpr_done]
      | gate tg next =>
        simp only [DistributedStraight.eprSlots_castFinish, compileSlot_eprSlots, SlotOp.rawGate]
        have hrec := ih _ (by simp) next (cur + gateExtraMeas topo (templateSlotGate tg))
          (shiftIdxMap (gateExtraMeas topo (templateSlotGate tg)) idxMap) rfl
        rw [hrec, batchedEpr_none_gate topo tg next hb]
      | recordGate i v g next =>
        simp only [DistributedStraight.eprSlots_castFinish, compileSlot_eprSlots, SlotOp.rawGate]
        have hrec := ih _ (by simp) next (cur + gateExtraMeas topo g)
          (shiftIdxMap (gateExtraMeas topo g) idxMap) rfl
        rw [hrec, batchedEpr_none_recordGate topo i v g next hb]
      | measure w next =>
        simp only [DistributedStraight.eprSlots_castFinish, DistributedStraight.eprSlots]
        have hrec := ih _ (by simp) next (cur + 1) (extendIdxMap idxMap) rfl
        rw [hrec, batchedEpr_measure]

private theorem catOpenList_placed {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (hctrl : ctrl < topo.dataLimit) (qs : List (Fin topo.numQpus))
    (hqs : ∀ q ∈ qs, q ≠ topo.owner ctrl)
    (next : DistributedStraight n (cur + qs.length) e)
    (hnext : next.Placed topo.layout) :
    (catOpenList topo ctrl qs next).Placed topo.layout := by
  induction qs generalizing cur with
  | nil => simpa [catOpenList] using hnext
  | cons q qs' ih =>
    have hq : q ≠ topo.owner ctrl := hqs q List.mem_cons_self
    have hqs' : ∀ q' ∈ qs', q' ≠ topo.owner ctrl := fun q' h => hqs q' (List.mem_cons_of_mem _ h)
    have hca1 : ctrl ≠ topo.comm0 (topo.owner ctrl) :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le hctrl (topo.comm0_ge _))
    simp only [catOpenList, DistributedStraight.Placed, TemplateGate.WellFormed, Gate.WellFormed]
    refine ⟨placed_epr_pair topo hq.symm (topo.mem_qpuWires_comm0 _) (topo.mem_qpuWires_comm0 _),
      hca1, ⟨topo.qpuWires (topo.owner ctrl), topo.mem_layout_qpuWires _, ?_⟩,
      trivial, ⟨topo.qpuWires (topo.owner ctrl), topo.mem_layout_qpuWires _, ?_⟩,
      topo.mem_layout_flatten_of_mem_qpu _ (topo.mem_qpuWires_comm0 _),
      trivial, ⟨topo.qpuWires q, topo.mem_layout_qpuWires _, ?_⟩,
      ih hqs' _ ((castStart_placed _ _).mpr hnext)⟩
    · intro w hw; simp only [templateSlotGate, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact topo.mem_qpuWires_data hctrl
      · exact topo.mem_qpuWires_comm0 _
    · intro w hw; simp only [templateSlotGate, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; exact topo.mem_qpuWires_comm0 _
    · intro w hw; simp only [templateSlotGate, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; exact topo.mem_qpuWires_comm0 _

private theorem catCloseList_placed {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (hctrl : ctrl < topo.dataLimit) (qs : List (Fin topo.numQpus))
    (next : DistributedStraight n (cur + qs.length) e)
    (hnext : next.Placed topo.layout) :
    (catCloseList topo ctrl qs next).Placed topo.layout := by
  induction qs generalizing cur with
  | nil => simpa [catCloseList] using hnext
  | cons q qs' ih =>
    simp only [catCloseList, DistributedStraight.Placed, TemplateGate.WellFormed, Gate.WellFormed]
    have hloc (g : Gate) (hw : gateWires g = [ctrl]) :
        ∃ ws ∈ topo.layout, ∀ w ∈ gateWires g, w ∈ ws := by
      refine ⟨topo.qpuWires (topo.owner ctrl), topo.mem_layout_qpuWires _, ?_⟩
      intro w hm; rw [hw] at hm; simp at hm; subst hm
      exact topo.mem_qpuWires_data hctrl
    refine ⟨topo.mem_layout_flatten_of_mem_qpu q (topo.mem_qpuWires_comm0 q),
      trivial, hloc (.H ctrl) rfl, trivial, hloc (.X ctrl) rfl, trivial, hloc (.H ctrl) rfl,
      ih _ ((castStart_placed _ _).mpr hnext)⟩

private theorem emitBurstItems_placed {n s cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (idxMap : Fin s → Fin cur) (items : List (BurstItem n s))
    (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (next : DistributedStraight n cur e) (hnext : next.Placed topo.layout) :
    (emitBurstItems topo ctrl idxMap items next).Placed topo.layout := by
  induction items with
  | nil => exact hnext
  | cons it rest ih =>
    have hvt := hvalid it List.mem_cons_self
    have hih := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
    cases it with
    | cx op c t =>
      rcases hvt with ⟨hceq, hraw, hne, hc, ht⟩
      subst c
      have hraw' : (remapSlotOp idxMap op).rawGate = .CX ctrl t := by
        cases op <;> exact hraw
      simp only [emitBurstItems]
      split_ifs with hown
      · apply SlotOp.emit_placed _ _ (by rw [hraw']; exact hne) _ hih
        rw [hraw']
        refine ⟨topo.qpuWires (topo.owner ctrl), topo.mem_layout_qpuWires _, ?_⟩
        intro w hw; simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact topo.mem_qpuWires_data hc
        · rw [← hown]; exact topo.mem_qpuWires_data ht
      · have hne' : topo.comm0 (topo.owner t) ≠ t :=
          Nat.ne_of_gt (Nat.lt_of_lt_of_le ht (topo.comm0_ge _))
        apply SlotOp.emit_placed _ _ (by rw [SlotOp.rawGate_mapGate]; exact hne') _ hih
        rw [SlotOp.rawGate_mapGate]
        refine ⟨topo.qpuWires (topo.owner t), topo.mem_layout_qpuWires _, ?_⟩
        intro w hw; simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact topo.mem_qpuWires_comm0 _
        · exact topo.mem_qpuWires_data ht
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨hceq, h1, h2, _, hne1, hne2, _, hc, hsc, ht, hown_sc⟩
      subst c
      simp only [emitBurstItems]
      split_ifs with hown
      · simp only [DistributedStraight.Placed, h1, h2]
        have htg_wf (tg : TemplateGate n) (hcx : templateSlotGate tg = .CX ctrl sc) : tg.WellFormed := by
          cases tg with
          | literal g => simp [templateSlotGate] at hcx; subst g; exact hne1
          | whenBit _ _ g => simp [templateSlotGate] at hcx; subst g; exact hne1
        have hgp (a b : Wire) (ha : a < topo.dataLimit) (hb : b < topo.dataLimit)
            (hoa : topo.owner a = topo.owner ctrl) (hob : topo.owner b = topo.owner ctrl) :
            ∃ ws ∈ topo.layout, ∀ w ∈ gateWires (.CX a b), w ∈ ws := by
          refine ⟨topo.qpuWires (topo.owner ctrl), topo.mem_layout_qpuWires _, ?_⟩
          intro w hw; simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · rw [← hoa]; exact topo.mem_qpuWires_data ha
          · rw [← hob]; exact topo.mem_qpuWires_data hb
        exact ⟨htg_wf tg₁ h1, hgp ctrl sc hc hsc rfl hown_sc,
               hne2, hgp sc t hsc ht hown_sc hown,
               htg_wf tg₂ h2, hgp ctrl sc hc hsc rfl hown_sc,
               hne2, hgp sc t hsc ht hown_sc hown, hih⟩
      · simp only [DistributedStraight.Placed, templateReplaceGate_slotGate]
        set q := topo.owner t
        have hne_c : topo.comm0 q ≠ topo.comm1 q := topo.comm0_ne_comm1 q q
        have hne_s : topo.comm1 q ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht (topo.comm1_ge q))
        have hrep_wf (tg : TemplateGate n) : (templateReplaceGate tg (.CX (topo.comm0 q) (topo.comm1 q))).WellFormed := by
          cases tg <;> exact hne_c
        have hg1 : ∃ ws ∈ topo.layout, ∀ w ∈ gateWires (.CX (topo.comm0 q) (topo.comm1 q)), w ∈ ws := by
          refine ⟨topo.qpuWires q, topo.mem_layout_qpuWires q, ?_⟩
          intro w hw; simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact topo.mem_qpuWires_comm0 q
          · exact topo.mem_qpuWires_comm1 q
        have hg2 : ∃ ws ∈ topo.layout, ∀ w ∈ gateWires (.CX (topo.comm1 q) t), w ∈ ws := by
          refine ⟨topo.qpuWires q, topo.mem_layout_qpuWires q, ?_⟩
          intro w hw; simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact topo.mem_qpuWires_comm1 q
          · exact topo.mem_qpuWires_data ht
        exact ⟨hrep_wf tg₁, hg1, hne_s, hg2, hrep_wf tg₂, hg1, hne_s, hg2, hih⟩

private theorem wellFormed_reconstructBurst {n s e : Nat}
    (items : List (BurstItem n s)) (tail : Straight n s e)
    (hwf : (reconstructBurst items tail).WellFormed) : tail.WellFormed := by
  induction items with
  | nil => exact hwf
  | cons it rest ih =>
    cases it with
    | cx op _ _ => cases op <;> exact ih hwf.2
    | mixed _ _ _ _ _ _ _ => exact ih hwf.2.2.2.2

private theorem straightUnder_reconstructBurst {limit n s e : Nat}
    (items : List (BurstItem n s)) (tail : Straight n s e)
    (hu : StraightUnder limit (reconstructBurst items tail)) : StraightUnder limit tail := by
  induction items with
  | nil => exact hu
  | cons it rest ih =>
    cases it with
    | cx op _ _ =>
      cases op with
      | template tg => simp only [reconstructBurst, StraightUnder] at hu; exact ih hu.2
      | record i v g => simp only [reconstructBurst, StraightUnder] at hu; exact ih hu.2
    | mixed _ _ _ _ _ _ _ =>
      simp only [reconstructBurst, StraightUnder] at hu; exact ih hu.2.2.2.2

theorem compileBatched_placed {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur)
    (hwf : p.WellFormed) (hunder : StraightUnder topo.dataLimit p) :
    (compileBatched topo p cur idxMap).Placed topo.layout := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur with
  | _ m ih =>
    subst hn
    rw [compileBatched]
    split
    · rename_i ctrl hb
      simp only [DistributedStraight.placed_castFinish]
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hre := reconstructBurst_splitBurst topo ctrl p
      have hval := splitBurst_valid topo ctrl p
      have hctrl := burstStart_lt topo p ctrl hb
      have hwf_tail : (splitBurst topo ctrl p).2.WellFormed :=
        wellFormed_reconstructBurst _ _ (by rw [hre]; exact hwf)
      have hu_tail : StraightUnder topo.dataLimit (splitBurst topo ctrl p).2 :=
        straightUnder_reconstructBurst _ _ (by rw [hre]; exact hunder)
      have htail := ih _ hlt (splitBurst topo ctrl p).2
        (cur + 2 * (burstQpus topo ctrl (splitBurst topo ctrl p).1).length)
        (shiftIdxMap _ idxMap) hwf_tail hu_tail rfl
      refine catOpenList_placed topo ctrl hctrl _ (fun q hq => burstQpus_ne_owner topo ctrl _ hq) _ ?_
      refine emitBurstItems_placed topo ctrl _ _ hval _ ?_
      exact catCloseList_placed topo ctrl hctrl _ _ ((castStart_placed _ _).mpr htail)
    · rename_i hb
      cases p with
      | done => simp [DistributedStraight.placed_castFinish, DistributedStraight.Placed]
      | gate tg next =>
        simp only [StraightUnder] at hunder
        simp only [DistributedStraight.placed_castFinish]
        have hwf_raw : (SlotOp.template (cur := cur) tg).rawGate.WellFormed := by cases tg <;> exact hwf.1
        exact compileSlot_placed topo (.template tg) hwf_raw hunder.1 _
          (ih _ (by simp) next _ _ hwf.2 hunder.2 rfl)
      | recordGate i v g next =>
        simp only [StraightUnder] at hunder
        simp only [DistributedStraight.placed_castFinish]
        exact compileSlot_placed topo (.record (idxMap i) v g) hwf.1 hunder.1 _
          (ih _ (by simp) next _ _ hwf.2 hunder.2 rfl)
      | measure w next =>
        simp only [StraightUnder] at hunder
        simp only [DistributedStraight.placed_castFinish, DistributedStraight.Placed]
        exact ⟨topo.mem_layout_flatten_of_mem_qpu _ (topo.mem_qpuWires_data hunder.1),
          ih _ (by simp) next _ _ hwf hunder.2 rfl⟩

private theorem catOpenList_tCount_le {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e)
    (read : ConstantBit n → Bool) (h : Fin cur → Bool) (bound : Nat)
    (hnext : ∀ h' : Fin (cur + qs.length) → Bool,
      (∀ i : Fin cur, h' ⟨i.val, by omega⟩ = h i) → (next.instantiate read h').tCount ≤ bound) :
    ((catOpenList topo ctrl qs next).instantiate read h).tCount ≤ bound := by
  induction qs generalizing cur with
  | nil =>
    simp only [catOpenList, castStart_instantiate]
    exact hnext (fun i => h ⟨i.val, by simpa using i.isLt⟩) (fun i => rfl)
  | cons q qs' ih =>
    simp only [catOpenList]
    rw [tCount_ds_epr, tCount_ds_gate_lit_zero _ rfl, tCount_ds_gate_lit_zero _ rfl, tCount_ds_measure]
    refine max_le ?_ ?_
    · rw [tCount_ds_recordGate_zero _ _ _ rfl]
      apply ih (cur := cur + 1) _ (Fin.lastCases false h)
      intro h' hh'
      rw [castStart_instantiate]
      apply hnext
      intro i
      have h1 := hh' i.castSucc
      simpa [Fin.lastCases_castSucc] using h1
    · rw [tCount_ds_recordGate_zero _ _ _ rfl]
      apply ih (cur := cur + 1) _ (Fin.lastCases true h)
      intro h' hh'
      rw [castStart_instantiate]
      apply hnext
      intro i
      have h1 := hh' i.castSucc
      simpa [Fin.lastCases_castSucc] using h1

private theorem catCloseList_tCount_le {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e)
    (read : ConstantBit n → Bool) (h : Fin cur → Bool) (bound : Nat)
    (hnext : ∀ h' : Fin (cur + qs.length) → Bool,
      (∀ i : Fin cur, h' ⟨i.val, by omega⟩ = h i) → (next.instantiate read h').tCount ≤ bound) :
    ((catCloseList topo ctrl qs next).instantiate read h).tCount ≤ bound := by
  induction qs generalizing cur with
  | nil =>
    simp only [catCloseList, castStart_instantiate]
    exact hnext (fun i => h ⟨i.val, by simpa using i.isLt⟩) (fun i => rfl)
  | cons q qs' ih =>
    simp only [catCloseList]
    rw [tCount_ds_measure]
    refine max_le ?_ ?_
    · rw [tCount_ds_gate_lit_zero _ rfl, tCount_ds_recordGate_zero _ _ _ rfl,
          tCount_ds_gate_lit_zero _ rfl]
      apply ih (cur := cur + 1) _ (Fin.lastCases false h)
      intro h' hh'
      rw [castStart_instantiate]
      apply hnext
      intro i
      have h1 := hh' i.castSucc
      simpa [Fin.lastCases_castSucc] using h1
    · rw [tCount_ds_gate_lit_zero _ rfl, tCount_ds_recordGate_zero _ _ _ rfl,
          tCount_ds_gate_lit_zero _ rfl]
      apply ih (cur := cur + 1) _ (Fin.lastCases true h)
      intro h' hh'
      rw [castStart_instantiate]
      apply hnext
      intro i
      have h1 := hh' i.castSucc
      simpa [Fin.lastCases_castSucc] using h1

private theorem emitBurstItems_tCount_eq {n s cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (idxMap : Fin s → Fin cur) (items : List (BurstItem n s))
    (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (next : DistributedStraight n cur e) (read : ConstantBit n → Bool) (h : Fin cur → Bool) :
    ((emitBurstItems topo ctrl idxMap items next).instantiate read h).tCount =
      (next.instantiate read h).tCount := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    have hvt := hvalid it List.mem_cons_self
    have hih := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
    cases it with
    | cx op c t =>
      rcases hvt with ⟨hceq, hraw, _, _, _⟩; subst c
      have hraw' : (remapSlotOp idxMap op).rawGate = .CX ctrl t := by cases op <;> exact hraw
      simp only [emitBurstItems]
      split_ifs
      · rw [SlotOp.emit_tCount, hraw']; simp [tCost, hih]
      · rw [SlotOp.emit_tCount, SlotOp.rawGate_mapGate]; simp [tCost, hih]
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨hceq, h1, h2, _, _, _, _, _, _, _, _⟩; subst c
      simp only [emitBurstItems]
      have hgate0 (tg : TemplateGate n) (hcx : ∃ a b, templateSlotGate tg = .CX a b)
          (nxt : DistributedStraight n cur e) :
          ((DistributedStraight.gate tg nxt).instantiate read h).tCount = (nxt.instantiate read h).tCount := by
        have h := SlotOp.emit_tCount (SlotOp.template tg) nxt read h
        rcases hcx with ⟨a, b, hab⟩
        simpa [SlotOp.emit, SlotOp.rawGate, hab, tCost] using h
      split_ifs
      · rw [hgate0 _ ⟨ctrl, sc, h1⟩, tCount_ds_recordGate_zero _ _ _ rfl,
            hgate0 _ ⟨ctrl, sc, h2⟩, tCount_ds_recordGate_zero _ _ _ rfl, hih]
      · rw [hgate0 _ ⟨_, _, templateReplaceGate_slotGate _ _⟩, tCount_ds_recordGate_zero _ _ _ rfl,
            hgate0 _ ⟨_, _, templateReplaceGate_slotGate _ _⟩, tCount_ds_recordGate_zero _ _ _ rfl, hih]

private theorem origBurst_tCount_eq {n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (tail : Straight n s e) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((reconstructBurst items tail).instantiate read h).tCount = (tail.instantiate read h).tCount := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    have hvt := hvalid it List.mem_cons_self
    have hih := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
    have ht_gate (tg : TemplateGate n) (a b : Wire) (hcx : templateSlotGate tg = .CX a b)
        (nxt : Straight n s e) :
        ((Straight.gate tg nxt).instantiate read h).tCount = (nxt.instantiate read h).tCount := by
      cases tg with
      | literal g =>
        simp only [templateSlotGate] at hcx; subst g
        simp [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount, tCount, tCost]
      | whenBit r v g =>
        simp only [templateSlotGate] at hcx; subst g
        simp only [Straight.instantiate, TemplateGate.instantiate]
        split_ifs <;> simp [AdaptiveCircuit.tCount, tCount, tCost]
    have ht_rec (i : Fin s) (v : Bool) (a b : Wire) (nxt : Straight n s e) :
        ((Straight.recordGate i v (.CX a b) nxt).instantiate read h).tCount = (nxt.instantiate read h).tCount := by
      simp only [Straight.instantiate]
      split_ifs <;> simp [AdaptiveCircuit.tCount, tCount, tCost]
    cases it with
    | cx op c t =>
      rcases hvt with ⟨hceq, hraw, _, _, _⟩; subst c
      cases op with
      | template tg => simp only [reconstructBurst]; rw [ht_gate tg ctrl t hraw, hih]
      | record i v g => simp only [SlotOp.rawGate] at hraw; subst g; simp only [reconstructBurst]; rw [ht_rec, hih]
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨hceq, h1, h2, _, _, _, _, _, _, _, _⟩; subst c
      simp only [reconstructBurst]
      rw [ht_gate tg₁ ctrl sc h1, ht_rec, ht_gate tg₂ ctrl sc h2, ht_rec, hih]

theorem compileBatched_tCount_le {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) (read : ConstantBit n → Bool)
    (hOrig : Fin s → Bool) (hComp : Fin cur → Bool)
    (hagree : ∀ i : Fin s, hComp (idxMap i) = hOrig i) :
    ((compileBatched topo p cur idxMap).instantiate read hComp).tCount ≤
      (p.instantiate read hOrig).tCount := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur with
  | _ m ih =>
    subst hn
    rw [compileBatched]
    split
    · rename_i ctrl hb
      simp only [DistributedStraight.instantiate_castFinish]
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hre := reconstructBurst_splitBurst topo ctrl p
      have hval := splitBurst_valid topo ctrl p
      have horig_eq : (p.instantiate read hOrig).tCount =
          ((splitBurst topo ctrl p).2.instantiate read hOrig).tCount := by
        conv_lhs => rw [← hre]
        exact origBurst_tCount_eq topo ctrl _ hval _ read hOrig
      rw [horig_eq]
      apply catOpenList_tCount_le
      intro h1 hh1
      rw [emitBurstItems_tCount_eq topo ctrl _ _ hval]
      apply catCloseList_tCount_le
      intro h2 hh2
      rw [castStart_instantiate]
      apply ih _ hlt (splitBurst topo ctrl p).2 _ _ hOrig _ _ rfl
      intro i
      have h2i := hh2 ⟨(idxMap i).val, by omega⟩
      have h1i := hh1 (idxMap i)
      simpa [shiftIdxMap, hagree i] using h2i.trans h1i
    · rename_i hb
      cases p with
      | done => simp [DistributedStraight.instantiate_castFinish, Straight.instantiate,
          DistributedStraight.instantiate, AdaptiveCircuit.tCount, DistributedCircuit.tCount]
      | gate tg next =>
        simp only [DistributedStraight.instantiate_castFinish]
        have hstep : ((Straight.gate tg next).instantiate read hOrig).tCount =
            (if (SlotOp.template tg).active read hComp then tCost (templateSlotGate tg) else 0) +
              (next.instantiate read hOrig).tCount := by
          cases tg with
          | literal g => simp [Straight.instantiate, TemplateGate.instantiate, templateSlotGate, AdaptiveCircuit.tCount, SlotOp.active, tCount]
          | whenBit r v g =>
            simp only [Straight.instantiate, TemplateGate.instantiate, templateSlotGate, SlotOp.active]
            by_cases hrv : read r = v <;> simp [hrv, AdaptiveCircuit.tCount, tCount]
        rw [hstep]
        exact compileSlot_tCount_le topo (.template tg) _ read hComp
          (next.instantiate read hOrig).tCount (fun h' hh' =>
            ih _ (by simp) next _ (shiftIdxMap _ idxMap) hOrig h'
              (fun i => by simpa [shiftIdxMap, hagree i] using hh' (idxMap i)) rfl)
      | recordGate i v g next =>
        simp only [DistributedStraight.instantiate_castFinish]
        have hstep : ((Straight.recordGate i v g next).instantiate read hOrig).tCount =
            (if (SlotOp.record (idxMap i) v g).active read hComp then tCost g else 0) +
              (next.instantiate read hOrig).tCount := by
          simp only [Straight.instantiate, SlotOp.active, hagree i]
          by_cases hiv : hOrig i = v <;> simp [hiv, AdaptiveCircuit.tCount, tCount]
        rw [hstep]
        exact compileSlot_tCount_le topo (.record (idxMap i) v g) _ read hComp
          (next.instantiate read hOrig).tCount (fun h' hh' =>
            ih _ (by simp) next _ (shiftIdxMap _ idxMap) hOrig h'
              (fun j => by simpa [shiftIdxMap, hagree j] using hh' (idxMap j)) rfl)
      | measure w next =>
        simp only [DistributedStraight.instantiate_castFinish]
        rw [tCount_ds_measure]
        simp only [Straight.instantiate, AdaptiveCircuit.tCount]
        refine max_le ?_ ?_
        · apply le_max_of_le_left
          apply ih _ (by simp) next _ (extendIdxMap idxMap) (Fin.lastCases false hOrig)
            (Fin.lastCases false hComp) _ rfl
          intro j; refine Fin.lastCases ?_ ?_ j
          · simp [extendIdxMap]
          · intro j'; simp [extendIdxMap, hagree j']
        · apply le_max_of_le_right
          apply ih _ (by simp) next _ (extendIdxMap idxMap) (Fin.lastCases true hOrig)
            (Fin.lastCases true hComp) _ rfl
          intro j; refine Fin.lastCases ?_ ?_ j
          · simp [extendIdxMap]
          · intro j'; simp [extendIdxMap, hagree j']

/-! ## Section 5. Exact Quantum Born-Mass Preservation & Master Certificate Theorem -/

/-- Set `topo.comm0 q` to `s ctrl` for every `q ∈ qs` on basis state `s`. -/
def catCopyBasis (topo : DistTopology) (ctrl : Wire) (qs : List (Fin topo.numQpus))
    (s : BasisState) : BasisState :=
  qs.foldr (fun q acc => acc[topo.comm0 q ↦ s ctrl]) s

private theorem catCopyBasis_nil (topo : DistTopology) (ctrl : Wire) (s : BasisState) :
    catCopyBasis topo ctrl ([]) s = s := rfl

private theorem catCopyBasis_cons (topo : DistTopology) (ctrl : Wire) (q : Fin topo.numQpus)
    (qs : List (Fin topo.numQpus)) (s : BasisState) :
    catCopyBasis topo ctrl (q :: qs) s = (catCopyBasis topo ctrl qs s)[topo.comm0 q ↦ s ctrl] := rfl

private theorem catCopyBasis_data (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (s : BasisState) {w : Wire} (hw : w < topo.dataLimit) :
    catCopyBasis topo ctrl qs s w = s w := by
  induction qs with
  | nil => rfl
  | cons q qs' ih =>
    have hne : w ≠ topo.comm0 q := Nat.ne_of_lt (Nat.lt_of_lt_of_le hw (topo.comm0_ge q))
    simp [catCopyBasis_cons, upd, hne, ih]

private theorem catCopyBasis_comm0_mem (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (s : BasisState) {q : Fin topo.numQpus} (hq : q ∈ qs) :
    catCopyBasis topo ctrl qs s (topo.comm0 q) = s ctrl := by
  induction qs with
  | nil => cases hq
  | cons q' qs' ih =>
    rcases List.mem_cons.mp hq with rfl | hmem
    · simp [catCopyBasis_cons]
    · by_cases heq : q = q'
      · subst heq; simp [catCopyBasis_cons]
      · have hne : topo.comm0 q ≠ topo.comm0 q' := fun h => heq (topo.comm0_inj h)
        simp [catCopyBasis_cons, upd, hne, ih hmem]

private theorem catCopyBasis_comm0_not_mem (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (s : BasisState) {q : Fin topo.numQpus} (hq : q ∉ qs) :
    catCopyBasis topo ctrl qs s (topo.comm0 q) = s (topo.comm0 q) := by
  induction qs with
  | nil => rfl
  | cons q' qs' ih =>
    have hne' : q ≠ q' := fun h => hq (h ▸ List.mem_cons_self)
    have hne : topo.comm0 q ≠ topo.comm0 q' := fun h => hne' (topo.comm0_inj h)
    have hnot : q ∉ qs' := fun h => hq (List.mem_cons_of_mem _ h)
    simp [catCopyBasis_cons, upd, hne, ih hnot]

private theorem catCopyBasis_comm1 (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (s : BasisState) (q : Fin topo.numQpus) :
    catCopyBasis topo ctrl qs s (topo.comm1 q) = s (topo.comm1 q) := by
  induction qs with
  | nil => rfl
  | cons q' qs' ih =>
    have hne : topo.comm1 q ≠ topo.comm0 q' := (topo.comm0_ne_comm1 q' q).symm
    simp [catCopyBasis_cons, upd, hne, ih]

private theorem catCopyBasis_upd_data (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (s : BasisState) {t : Wire} (ht : t < topo.dataLimit)
    (hne : t ≠ ctrl) (b : Bool) :
    (catCopyBasis topo ctrl qs s)[t ↦ b] = catCopyBasis topo ctrl qs (s[t ↦ b]) := by
  induction qs with
  | nil => rfl
  | cons q qs' ih =>
    have ht_ne : t ≠ topo.comm0 q := Nat.ne_of_lt (Nat.lt_of_lt_of_le ht (topo.comm0_ge q))
    have hsc : (s[t ↦ b]) ctrl = s ctrl := by simp [upd, hne.symm]
    rw [catCopyBasis_cons, catCopyBasis_cons, hsc, ← ih]
    funext w; by_cases h1 : w = t <;> by_cases h2 : w = topo.comm0 q <;> simp [upd, h1, h2, ht_ne, ht_ne.symm]

/-- CNOT commutator identity: `[CX a b, CX b c, CX a b, CX b c] = CX a c` on ALL basis states! -/
private theorem mixedCX_circuit_ket (a b c : Wire) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (s : BasisState) :
    Quantum.run [.CX a b, .CX b c, .CX a b, .CX b c] (ket s) =
      ket (s[c ↦ s c ^^ s a]) := by
  have hstep : ∀ g gs φ, Quantum.run (g :: gs) φ = Quantum.run gs (applyGate g φ) := by
    intro g gs φ; rw [Quantum.run, LinearMap.comp_apply]
  rw [hstep, applyGate_CX_ket, hstep, applyGate_CX_ket, hstep, applyGate_CX_ket,
      hstep, applyGate_CX_ket, Quantum.run, LinearMap.id_apply]
  congr 1; funext w
  by_cases hw_c : w = c
  · subst hw_c
    simp only [upd, hac, hbc, hab, hac.symm, hbc.symm, hab.symm, ↓reduceIte]
    cases ha : s a <;> cases hb : s b <;> cases hw : s w <;> simp [ha, hb, hw]
  · by_cases hw_b : w = b
    · subst hw_b
      simp only [upd, hw_c, hab, hab.symm, hac, hac.symm, ↓reduceIte]
      cases ha : s a <;> cases hw : s w <;> simp [ha, hw]
    · simp only [upd, hw_c, hw_b, ↓reduceIte]

/-- Unitary circuit corresponding to the original burst items. -/
private def burstOrigCircuit {n s : Nat} (items : List (BurstItem n s))
    (read : ConstantBit n → Bool) (h : Fin s → Bool) : Circuit :=
  match items with
  | [] => []
  | .cx op _ _ :: rest =>
      (if op.active read h then [op.rawGate] else []) ++ burstOrigCircuit rest read h
  | .mixed tg₁ tg₂ i v _ sc t :: rest =>
      (if (SlotOp.template tg₁).active read h then [templateSlotGate tg₁] else []) ++
      (if h i = v then [.CX sc t] else []) ++
      (if (SlotOp.template tg₂).active read h then [templateSlotGate tg₂] else []) ++
      (if h i = v then [.CX sc t] else []) ++
      burstOrigCircuit rest read h

/-- Unitary circuit corresponding to the compiled local burst items. -/
private def burstCompCircuit {n s : Nat} (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n s)) (read : ConstantBit n → Bool) (h : Fin s → Bool) : Circuit :=
  match items with
  | [] => []
  | .cx op _ t :: rest =>
      let g' := if topo.owner t = topo.owner ctrl then op.rawGate
                else .CX (topo.comm0 (topo.owner t)) t
      (if op.active read h then [g'] else []) ++ burstCompCircuit topo ctrl rest read h
  | .mixed tg₁ tg₂ i v _ sc t :: rest =>
      let part :=
        if topo.owner t = topo.owner ctrl then
          (if (SlotOp.template tg₁).active read h then [templateSlotGate tg₁] else []) ++
          (if h i = v then [.CX sc t] else []) ++
          (if (SlotOp.template tg₂).active read h then [templateSlotGate tg₂] else []) ++
          (if h i = v then [.CX sc t] else [])
        else
          let q := topo.owner t
          let c' := topo.comm0 q
          let s' := topo.comm1 q
          (if (SlotOp.template tg₁).active read h then [.CX c' s'] else []) ++
          (if h i = v then [.CX s' t] else []) ++
          (if (SlotOp.template tg₂).active read h then [.CX c' s'] else []) ++
          (if h i = v then [.CX s' t] else [])
      part ++ burstCompCircuit topo ctrl rest read h

/-- Exact ket-level correspondence between `burstOrigCircuit` and `burstCompCircuit` on `catCopyBasis`! -/
private theorem burstCircuit_ket {n s : Nat} (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (qs : List (Fin topo.numQpus)) (hqs : ∀ it ∈ items, topo.owner it.target ≠ topo.owner ctrl → topo.owner it.target ∈ qs)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ∀ st : BasisState,
      ∃ st' : BasisState,
        Quantum.run (burstOrigCircuit items read h) (ket st) = ket st' ∧
        Quantum.run (burstCompCircuit topo ctrl items read h) (ket (catCopyBasis topo ctrl qs st)) =
          ket (catCopyBasis topo ctrl qs st') ∧
        st' ctrl = st ctrl ∧
        (∀ w, topo.dataLimit ≤ w → st' w = st w) := by
  induction items with
  | nil =>
    intro st; exact ⟨st, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons it rest ih =>
    intro st
    have hvt := hvalid it List.mem_cons_self
    have hvr : ∀ x ∈ rest, BurstItemValid topo ctrl x := fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    have hqr : ∀ x ∈ rest, topo.owner x.target ≠ topo.owner ctrl → topo.owner x.target ∈ qs :=
      fun x hx => hqs x (List.mem_cons_of_mem _ hx)
    have hstep_single :
        ∃ st₁ : BasisState,
          Quantum.run (burstOrigCircuit ([it]) read h) (ket st) = ket st₁ ∧
          Quantum.run (burstCompCircuit topo ctrl ([it]) read h) (ket (catCopyBasis topo ctrl qs st)) =
            ket (catCopyBasis topo ctrl qs st₁) ∧
          st₁ ctrl = st ctrl ∧
          (∀ w, topo.dataLimit ≤ w → st₁ w = st w) := by
      cases it with
      | cx op c t =>
        rcases hvt with ⟨hceq, hraw, hne, hc, ht⟩; subst c
        simp only [burstOrigCircuit, burstCompCircuit, List.append_nil]
        by_cases hact : op.active read h = true
        · simp only [hact, ↓reduceIte, hraw]
          refine ⟨st[t ↦ st t ^^ st ctrl], ?_, ?_, ?_, ?_⟩
          · rw [Quantum.run, LinearMap.comp_apply, Quantum.run, LinearMap.id_apply, applyGate_CX_ket]
          · split_ifs with hown
            · rw [Quantum.run, LinearMap.comp_apply, Quantum.run, LinearMap.id_apply, applyGate_CX_ket]
              rw [catCopyBasis_data topo ctrl qs st ht, catCopyBasis_data topo ctrl qs st hc]
              rw [catCopyBasis_upd_data topo ctrl qs st ht hne.symm]
            · have hqmem : topo.owner t ∈ qs := hqs (.cx op ctrl t) List.mem_cons_self hown
              rw [Quantum.run, LinearMap.comp_apply, Quantum.run, LinearMap.id_apply, applyGate_CX_ket]
              rw [catCopyBasis_data topo ctrl qs st ht, catCopyBasis_comm0_mem topo ctrl qs st hqmem]
              rw [catCopyBasis_upd_data topo ctrl qs st ht hne.symm]
          · simp [upd, hne]
          · intro w hw; have hwne : w ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hw); simp [upd, hwne]
        · simp only [Bool.eq_false_iff.mpr hact, Bool.false_eq_true, ↓reduceIte]
          exact ⟨st, rfl, rfl, rfl, fun _ _ => rfl⟩
      | mixed tg₁ tg₂ i v c sc t =>
        rcases hvt with ⟨hceq, h1, h2, hscnd, hne1, hne2, hne3, hc, hsc, ht, hown_sc⟩; subst c
        have hact_eq := templateSameCond_active (cur := s) tg₁ tg₂ hscnd read h
        simp only [burstOrigCircuit, burstCompCircuit, List.append_nil, h1, h2, ← hact_eq]
        have hcancel : ∀ (a b : Wire), a ≠ b → ∀ (x : BasisState),
            Quantum.run [.CX a b, .CX a b] (ket x) = ket x := by
          intro a b hab x
          rw [Quantum.run, LinearMap.comp_apply, applyGate_CX_ket, Quantum.run,
              LinearMap.comp_apply, applyGate_CX_ket, Quantum.run, LinearMap.id_apply]
          congr 1; funext w
          by_cases hwb : w = b
          · subst hwb
            simp only [upd, hab, ↓reduceIte]; cases ha : x a <;> cases hw : x w <;> simp [ha, hw]
          · simp [upd, hwb]
        cases ha : (SlotOp.template tg₁).active read h <;> cases hb : (h i == v)
        · -- both false
          have hbf : ¬ (h i = v) := by simpa using hb
          simp only [Bool.false_eq_true, ↓reduceIte, hbf, List.append_nil, List.nil_append]
          split_ifs <;> exact ⟨st, rfl, rfl, rfl, fun _ _ => rfl⟩
        · -- a = false, b = true: `[CX sc t, CX sc t] = id`
          have hbt : h i = v := by simpa using hb
          simp only [Bool.false_eq_true, ↓reduceIte, hbt, List.nil_append, List.append_nil, List.cons_append]
          refine ⟨st, hcancel sc t hne2 st, ?_, rfl, fun _ _ => rfl⟩
          split_ifs
          · exact hcancel sc t hne2 _
          · exact hcancel (topo.comm1 (topo.owner t)) t (Nat.ne_of_gt (Nat.lt_of_lt_of_le ht (topo.comm1_ge _))) _
        · -- a = true, b = false: `[CX ctrl sc, CX ctrl sc] = id`
          have hbf : ¬ (h i = v) := by simpa using hb
          simp only [↓reduceIte, hbf, List.append_nil, List.nil_append, List.cons_append]
          refine ⟨st, hcancel ctrl sc hne1 st, ?_, rfl, fun _ _ => rfl⟩
          split_ifs
          · exact hcancel ctrl sc hne1 _
          · exact hcancel (topo.comm0 (topo.owner t)) (topo.comm1 (topo.owner t)) (topo.comm0_ne_comm1 _ _) _
        · -- both true: `[CX ctrl sc, CX sc t, CX ctrl sc, CX sc t] = CX ctrl t`!
          have hbt : h i = v := by simpa using hb
          simp only [↓reduceIte, hbt, List.cons_append, List.nil_append]
          refine ⟨st[t ↦ st t ^^ st ctrl], mixedCX_circuit_ket ctrl sc t hne1 hne2 hne3 st, ?_, ?_, ?_⟩
          · split_ifs with hown
            · rw [mixedCX_circuit_ket ctrl sc t hne1 hne2 hne3]
              rw [catCopyBasis_data topo ctrl qs st ht, catCopyBasis_data topo ctrl qs st hc]
              rw [catCopyBasis_upd_data topo ctrl qs st ht hne3.symm]
            · have hqmem : topo.owner t ∈ qs :=
                hqs (.mixed tg₁ tg₂ i v ctrl sc t) List.mem_cons_self hown
              have hne_c : topo.comm0 (topo.owner t) ≠ topo.comm1 (topo.owner t) :=
                topo.comm0_ne_comm1 _ _
              have hne_s : topo.comm1 (topo.owner t) ≠ t :=
                Nat.ne_of_gt (Nat.lt_of_lt_of_le ht (topo.comm1_ge _))
              have hne_ct : topo.comm0 (topo.owner t) ≠ t :=
                Nat.ne_of_gt (Nat.lt_of_lt_of_le ht (topo.comm0_ge _))
              rw [mixedCX_circuit_ket _ _ t hne_c hne_s hne_ct]
              rw [catCopyBasis_data topo ctrl qs st ht, catCopyBasis_comm0_mem topo ctrl qs st hqmem]
              rw [catCopyBasis_upd_data topo ctrl qs st ht hne3.symm]
          · simp [upd, hne3]
          · intro w hw; have hwne : w ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hw); simp [upd, hwne]
    obtain ⟨st₁, ho₁, hc₁, hctrl₁, hcom₁⟩ := hstep_single
    obtain ⟨st₂, ho₂, hc₂, hctrl₂, hcom₂⟩ := ih hvr hqr st₁
    have horig_split : burstOrigCircuit (it :: rest) read h =
        burstOrigCircuit ([it]) read h ++ burstOrigCircuit rest read h := by
      cases it <;> simp [burstOrigCircuit, List.append_assoc]
    have hcomp_split : burstCompCircuit topo ctrl (it :: rest) read h =
        burstCompCircuit topo ctrl ([it]) read h ++ burstCompCircuit topo ctrl rest read h := by
      cases it <;> simp [burstCompCircuit, List.append_assoc]
    refine ⟨st₂, ?_, ?_, hctrl₂.trans hctrl₁, fun w hw => (hcom₂ w hw).trans (hcom₁ w hw)⟩
    · rw [horig_split, Quantum.run_append_map, LinearMap.comp_apply, ho₁, ho₂]
    · rw [hcomp_split, Quantum.run_append_map, LinearMap.comp_apply, hc₁, hc₂]

/-- `emitBurstItems` transforms Born-mass by applying `burstCompCircuit`. -/
private theorem bornMass_emitBurstItems {n s cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (idxMap : Fin s → Fin cur) (items : List (BurstItem n s))
    (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (next : DistributedStraight n cur e) (read : ConstantBit n → Bool)
    (hOrig : Fin s → Bool) (hComp : Fin cur → Bool)
    (hagree : ∀ i : Fin s, hComp (idxMap i) = hOrig i)
    (P : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      (((emitBurstItems topo ctrl idxMap items next).instantiate read hComp).run.filter
        (fun br => P br.history)) ψ =
    Instrument.bornMass
      ((next.instantiate read hComp).run.filter (fun br => P br.history))
      (Quantum.run (burstCompCircuit topo ctrl items read hOrig) ψ) := by
  induction items generalizing ψ with
  | nil => rfl
  | cons it rest ih =>
    have hvt := hvalid it List.mem_cons_self
    have hvr : ∀ x ∈ rest, BurstItemValid topo ctrl x := fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    cases it with
    | cx op c t =>
      rcases hvt with ⟨hceq, hraw, _, _, _⟩; subst c
      have hact : (remapSlotOp idxMap op).active read hComp = op.active read hOrig := by
        cases op with
        | template tg => cases tg <;> rfl
        | record i v g => simp [remapSlotOp, SlotOp.active, hagree i]
      have hraw' : (remapSlotOp idxMap op).rawGate = op.rawGate := by cases op <;> rfl
      simp only [emitBurstItems, burstCompCircuit]
      rw [Quantum.run_append_map, LinearMap.comp_apply]
      by_cases hown : topo.owner t = topo.owner ctrl
      · simp only [hown, ↓reduceIte]
        rw [bornMass_ds_slotOp, ih hvr, hact, hraw']
      · simp only [hown, ↓reduceIte]
        rw [bornMass_ds_slotOp, ih hvr, SlotOp.active_mapGate, SlotOp.rawGate_mapGate, hact]
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨hceq, h1, h2, _, _, _, _, _, _, _, _⟩; subst c
      simp only [emitBurstItems, burstCompCircuit]
      rw [Quantum.run_append_map, LinearMap.comp_apply]
      have hbm_tg (tg : TemplateGate n) (nxt : DistributedStraight n cur e) (φ : State) :
          Instrument.bornMass
            (((DistributedStraight.gate tg nxt).instantiate read hComp).run.filter (fun br => P br.history)) φ =
          Instrument.bornMass
            ((nxt.instantiate read hComp).run.filter (fun br => P br.history))
            (Quantum.run (if (SlotOp.template tg).active read hOrig then [templateSlotGate tg] else []) φ) := by
        have hteq : (SlotOp.template tg).active read hComp = (SlotOp.template tg).active read hOrig := by
          cases tg <;> rfl
        have h0 := bornMass_ds_slotOp (SlotOp.template tg) nxt read hComp P φ
        simpa [SlotOp.emit, SlotOp.rawGate, hteq] using h0
      by_cases hown : topo.owner t = topo.owner ctrl
      · simp only [hown, ↓reduceIte]
        rw [hbm_tg tg₁, bornMass_ds_recordGate, hbm_tg tg₂, bornMass_ds_recordGate, ih hvr, hagree i]
        simp only [Quantum.run_append_map, LinearMap.comp_apply]
      · simp only [hown, ↓reduceIte]
        rw [hbm_tg (templateReplaceGate tg₁ _), bornMass_ds_recordGate,
            hbm_tg (templateReplaceGate tg₂ _), bornMass_ds_recordGate, ih hvr, hagree i]
        simp only [templateReplaceGate_active, templateReplaceGate_slotGate,
          Quantum.run_append_map, LinearMap.comp_apply]

/-- Running the original `reconstructBurst items tail` applies `burstOrigCircuit items` then `tail`. -/
private theorem bornMass_reconstructBurst {n s e : Nat} (items : List (BurstItem n s))
    (tail : Straight n s e) (read : ConstantBit n → Bool) (hOrig : Fin s → Bool)
    (P : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      (((reconstructBurst items tail).instantiate read hOrig).run.filter (fun br => P br.history)) ψ =
    Instrument.bornMass
      ((tail.instantiate read hOrig).run.filter (fun br => P br.history))
      (Quantum.run (burstOrigCircuit items read hOrig) ψ) := by
  induction items generalizing ψ with
  | nil => rfl
  | cons it rest ih =>
    have hgate (tg : TemplateGate n) (nxt : Straight n s e) (φ : State) :
        Instrument.bornMass
          (((Straight.gate tg nxt).instantiate read hOrig).run.filter (fun br => P br.history)) φ =
        Instrument.bornMass
          ((nxt.instantiate read hOrig).run.filter (fun br => P br.history))
          (Quantum.run (if (SlotOp.template tg).active read hOrig then [templateSlotGate tg] else []) φ) := by
      cases tg with
      | literal g =>
        simp only [Straight.instantiate, AdaptiveCircuit.run, SlotOp.active, ↓reduceIte, templateSlotGate]
        exact bornMass_filter_map_comp _ _ _ _
      | whenBit r v g =>
        simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.run, SlotOp.active, templateSlotGate]
        by_cases hrv : read r = v
        · simp only [hrv, ↓reduceIte]; exact bornMass_filter_map_comp _ _ _ _
        · simp only [hrv, ↓reduceIte]; exact bornMass_filter_map_comp _ _ _ _
    have hrec (i : Fin s) (v : Bool) (g : Gate) (nxt : Straight n s e) (φ : State) :
        Instrument.bornMass
          (((Straight.recordGate i v g nxt).instantiate read hOrig).run.filter (fun br => P br.history)) φ =
        Instrument.bornMass
          ((nxt.instantiate read hOrig).run.filter (fun br => P br.history))
          (Quantum.run (if hOrig i = v then [g] else []) φ) := by
      simp only [Straight.instantiate, AdaptiveCircuit.run]
      split_ifs <;> exact bornMass_filter_map_comp _ _ _ _
    cases it with
    | cx op c t =>
      cases op with
      | template tg =>
        simp only [reconstructBurst, burstOrigCircuit]
        rw [hgate, ih, Quantum.run_append_map, LinearMap.comp_apply]; rfl
      | record i v g =>
        simp only [reconstructBurst, burstOrigCircuit]
        rw [hrec, ih, Quantum.run_append_map, LinearMap.comp_apply]
        simp only [SlotOp.active, SlotOp.rawGate, decide_eq_true_eq]
    | mixed tg₁ tg₂ i v c sc t =>
      simp only [reconstructBurst, burstOrigCircuit]
      rw [hgate, hrec, hgate, hrec, ih]
      simp only [Quantum.run_append_map, LinearMap.comp_apply]

/-- Composed Kraus map of opening `qs` cat-copies with measurement bits `bs`. -/
private def catOpenKrausList (topo : DistTopology) (ctrl : Wire) :
    List (Fin topo.numQpus) → List Bool → State →ₗ[ℂ] State
  | [], _ => LinearMap.id
  | _, [] => LinearMap.id
  | q :: qs', b :: bs' =>
      (catOpenKrausList topo ctrl qs' bs').comp
        (catEntangleKraus (topo.comm0 (topo.owner ctrl)) (topo.comm0 q) ctrl b)

/-- Composed Kraus map of closing `qs` cat-copies with measurement bits `bs`. -/
private def catCloseKrausList (topo : DistTopology) (ctrl : Wire) :
    List (Fin topo.numQpus) → List Bool → State →ₗ[ℂ] State
  | [], _ => LinearMap.id
  | _, [] => LinearMap.id
  | q :: qs', b :: bs' =>
      (catCloseKrausList topo ctrl qs' bs').comp
        (catDisentangleKraus (topo.comm0 q) ctrl b)

private theorem catOpenKrausList_ket (topo : DistTopology) (ctrl : Wire) (hctrl : ctrl < topo.dataLimit)
    (qs : List (Fin topo.numQpus)) (hnodup : qs.Nodup) (hne : ∀ q ∈ qs, q ≠ topo.owner ctrl)
    (bs : List Bool) (hlen : bs.length = qs.length)
    (s : BasisState) (hs : ∀ w, topo.dataLimit ≤ w → s w = false) :
    catOpenKrausList topo ctrl qs bs (ket s) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length) • ket (catCopyBasis topo ctrl qs s) := by
  -- Prove for general starting basis state clean on `comm0 (owner ctrl)` and all `comm0 q` (`q ∈ qs`)!
  suffices hgen : ∀ (qs : List (Fin topo.numQpus)) (bs : List Bool),
      qs.Nodup → (∀ q ∈ qs, q ≠ topo.owner ctrl) → bs.length = qs.length →
      ∀ (s₀ : BasisState),
        s₀ (topo.comm0 (topo.owner ctrl)) = false →
        (∀ q ∈ qs, s₀ (topo.comm0 q) = false) →
        catOpenKrausList topo ctrl qs bs (ket s₀) =
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length) • ket (catCopyBasis topo ctrl qs s₀) by
    exact hgen qs bs hnodup hne hlen s (hs _ (topo.comm0_ge _)) (fun q _ => hs _ (topo.comm0_ge q))
  intro qs'
  induction qs' with
  | nil =>
    intro bs' _ _ hbl s₀ _ _
    cases bs' with
    | nil => simp [catOpenKrausList, catCopyBasis_nil, one_smul]
    | cons _ _ => simp at hbl
  | cons q rest ih =>
    intro bs' hnd hne' hbl s₀ hs_p hs_qs
    cases bs' with
    | nil => simp at hbl
    | cons b bs_r =>
      have hnd' := List.nodup_cons.mp hnd
      have hq_ne : q ≠ topo.owner ctrl := hne' q List.mem_cons_self
      have ha12 : topo.comm0 (topo.owner ctrl) ≠ topo.comm0 q := fun h => hq_ne.symm (topo.comm0_inj h)
      have hca1 : ctrl ≠ topo.comm0 (topo.owner ctrl) :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le hctrl (topo.comm0_ge _))
      have hca2 : ctrl ≠ topo.comm0 q :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le hctrl (topo.comm0_ge q))
      simp only [catOpenKrausList, LinearMap.comp_apply, List.length_cons]
      rw [catEntangleKraus_ket _ _ _ b ha12 hca1 hca2 s₀ hs_p (hs_qs q List.mem_cons_self), map_smul]
      have hs1_p : (s₀[topo.comm0 q ↦ s₀ ctrl]) (topo.comm0 (topo.owner ctrl)) = false := by
        simp [upd, ha12, hs_p]
      have hs1_r : ∀ q' ∈ rest, (s₀[topo.comm0 q ↦ s₀ ctrl]) (topo.comm0 q') = false := by
        intro q' hq'
        have hqq' : q' ≠ q := fun h => hnd'.1 (h ▸ hq')
        have hne_c : topo.comm0 q' ≠ topo.comm0 q := fun h => hqq' (topo.comm0_inj h)
        simp [upd, hne_c, hs_qs q' (List.mem_cons_of_mem _ hq')]
      rw [ih bs_r hnd'.2 (fun q' h => hne' q' (List.mem_cons_of_mem _ h)) (by simp at hbl; omega)
          (s₀[topo.comm0 q ↦ s₀ ctrl]) hs1_p hs1_r]
      rw [smul_smul, pow_succ']
      congr 2
      -- Show `catCopyBasis topo ctrl rest (s₀[comm0 q ↦ s₀ ctrl]) = (catCopyBasis topo ctrl rest s₀)[comm0 q ↦ s₀ ctrl]`
      have hcomm : ∀ (l : List (Fin topo.numQpus)), q ∉ l →
          catCopyBasis topo ctrl l (s₀[topo.comm0 q ↦ s₀ ctrl]) =
          (catCopyBasis topo ctrl l s₀)[topo.comm0 q ↦ s₀ ctrl] := by
        intro l hl
        induction l with
        | nil => rfl
        | cons q' l' ihl =>
          have hqq' : q ≠ q' := fun h => hl (h ▸ List.mem_cons_self)
          have hne_c : topo.comm0 q' ≠ topo.comm0 q := fun h => hqq'.symm (topo.comm0_inj h)
          have hsc : (s₀[topo.comm0 q ↦ s₀ ctrl]) ctrl = s₀ ctrl := by simp [upd, hca2]
          rw [catCopyBasis_cons, catCopyBasis_cons, hsc, ihl (fun h => hl (List.mem_cons_of_mem _ h)),
              upd_comm' _ hne_c]
      rw [catCopyBasis_cons, hcomm rest hnd'.1]

private theorem catCloseKrausList_ket (topo : DistTopology) (ctrl : Wire) (hctrl : ctrl < topo.dataLimit)
    (qs : List (Fin topo.numQpus)) (hnodup : qs.Nodup)
    (bs : List Bool) (hlen : bs.length = qs.length)
    (s : BasisState) (hs : ∀ w, topo.dataLimit ≤ w → s w = false) :
    catCloseKrausList topo ctrl qs bs (ket (catCopyBasis topo ctrl qs s)) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ qs.length) • ket s := by
  induction qs generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [catCloseKrausList, catCopyBasis_nil, one_smul]
    | cons _ _ => simp at hlen
  | cons q rest ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs_r =>
      have hnd := List.nodup_cons.mp hnodup
      simp only [catCloseKrausList, LinearMap.comp_apply, catCopyBasis_cons, List.length_cons]
      have hsc : catCopyBasis topo ctrl rest s ctrl = s ctrl := catCopyBasis_data topo ctrl rest s hctrl
      have hsq : catCopyBasis topo ctrl rest s (topo.comm0 q) = false := by
        rw [catCopyBasis_comm0_not_mem topo ctrl rest s hnd.1]
        exact hs _ (topo.comm0_ge q)
      rw [← hsc, catDisentangleKraus_ket (topo.comm0 q) ctrl b (catCopyBasis topo ctrl rest s) hsq,
          map_smul, ih hnd.2 bs_r (by simp at hlen; omega), smul_smul, pow_succ']

/-- Full burst wrapper Kraus map equals `(1 / 2)^qs.length • Quantum.run (burstOrigCircuit ...)`! -/
private theorem burstWrapKraus_eq {n s : Nat} (topo : DistTopology) (ctrl : Wire)
    (hctrl : ctrl < topo.dataLimit) (items : List (BurstItem n s))
    (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (qs : List (Fin topo.numQpus)) (hnodup : qs.Nodup) (hne : ∀ q ∈ qs, q ≠ topo.owner ctrl)
    (hqs : ∀ it ∈ items, topo.owner it.target ≠ topo.owner ctrl → topo.owner it.target ∈ qs)
    (read : ConstantBit n → Bool) (hOrig : Fin s → Bool)
    (bsOpen bsClose : List Bool) (hlo : bsOpen.length = qs.length) (hlc : bsClose.length = qs.length)
    (ψ : State) (hψ : CleanComm topo ψ) :
    catCloseKrausList topo ctrl qs bsClose
      (Quantum.run (burstCompCircuit topo ctrl items read hOrig)
        (catOpenKrausList topo ctrl qs bsOpen ψ)) =
    (((1 / 2 : ℂ) ^ qs.length)) • Quantum.run (burstOrigCircuit items read hOrig) ψ := by
  have hlin :
      ((catCloseKrausList topo ctrl qs bsClose).comp
        ((Quantum.run (burstCompCircuit topo ctrl items read hOrig)).comp
          (catOpenKrausList topo ctrl qs bsOpen))) ψ =
      (((1 / 2 : ℂ) ^ qs.length) • Quantum.run (burstOrigCircuit items read hOrig)) ψ := by
    apply linearMap_eq_on_clean (V := fun st => ∀ w, topo.dataLimit ≤ w → st w = false) _ _ _ ψ hψ
    intro st hst
    obtain ⟨st', ho, hc, _, hcom⟩ := burstCircuit_ket topo ctrl items hvalid qs hqs read hOrig st
    have hst' : ∀ w, topo.dataLimit ≤ w → st' w = false := fun w hw => (hcom w hw).trans (hst w hw)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [catOpenKrausList_ket topo ctrl hctrl qs hnodup hne bsOpen hlo st hst, map_smul, hc,
        map_smul, catCloseKrausList_ket topo ctrl hctrl qs hnodup bsClose hlc st' hst',
        smul_smul, ← mul_pow, invSqrt2_mul_self, ho]
  simpa using hlin

private theorem cleanComm_burstOrig {n s : Nat} (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (read : ConstantBit n → Bool) (hOrig : Fin s → Bool)
    (ψ : State) (hψ : CleanComm topo ψ) :
    CleanComm topo (Quantum.run (burstOrigCircuit items read hOrig) ψ) := by
  induction items generalizing ψ with
  | nil => exact hψ
  | cons it rest ih =>
    have hvt := hvalid it List.mem_cons_self
    have hvr : ∀ x ∈ rest, BurstItemValid topo ctrl x := fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    have hrun1 (g : Gate) (hg : ∀ w ∈ gateWires g, w < topo.dataLimit) (P : Prop) [Decidable P]
        (φ : State) (hφ : CleanComm topo φ) : CleanComm topo (Quantum.run (if P then [g] else []) φ) := by
      by_cases hP : P
      · simp only [hP, ↓reduceIte]; exact cleanComm_applyGate g hg φ hφ
      · simp only [hP, ↓reduceIte]; exact hφ
    cases it with
    | cx op c t =>
      rcases hvt with ⟨hceq, hraw, _, hc, ht⟩; subst c
      simp only [burstOrigCircuit]
      rw [Quantum.run_append_map, LinearMap.comp_apply]
      apply ih hvr
      apply hrun1 op.rawGate _ _ ψ hψ
      rw [hraw]; intro w hw; simp [gateWires] at hw; rcases hw with rfl | rfl <;> assumption
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨hceq, h1, h2, _, _, _, _, hc, hsc, ht, _⟩; subst c
      simp only [burstOrigCircuit]
      simp only [Quantum.run_append_map, LinearMap.comp_apply]
      apply ih hvr
      have hg_cs : ∀ w ∈ gateWires (.CX ctrl sc), w < topo.dataLimit := fun w hw => by
        simp [gateWires] at hw; rcases hw with rfl | rfl <;> assumption
      have hg_st : ∀ w ∈ gateWires (.CX sc t), w < topo.dataLimit := fun w hw => by
        simp [gateWires] at hw; rcases hw with rfl | rfl <;> assumption
      rw [h1, h2]
      exact hrun1 (.CX sc t) hg_st (hOrig i = v) _ (hrun1 (.CX ctrl sc) hg_cs ((SlotOp.template tg₂).active read hOrig = true) _
        (hrun1 (.CX sc t) hg_st (hOrig i = v) _ (hrun1 (.CX ctrl sc) hg_cs ((SlotOp.template tg₁).active read hOrig = true) ψ hψ)))

/-- Opening `qs` cat-copies sums over all `2^qs.length` open outcomes `bsOpen`. -/
private theorem bornMass_catOpenList {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (hctrl : ctrl < topo.dataLimit) (qs : List (Fin topo.numQpus))
    (hnodup : qs.Nodup) (hne : ∀ q ∈ qs, q ≠ topo.owner ctrl)
    (next : DistributedStraight n (cur + qs.length) e)
    (read : ConstantBit n → Bool) (hComp : Fin cur → Bool)
    (P : List Bool → Bool) (ψ : State)
    (hclean_p : ∀ s, ψ s ≠ 0 → s (topo.comm0 (topo.owner ctrl)) = false)
    (hclean_q : ∀ q ∈ qs, ∀ s, ψ s ≠ 0 → s (topo.comm0 q) = false)
    (M : ℝ)
    (hnext : ∀ (bs : List Bool) (hbl : bs.length = qs.length)
        (h' : Fin (cur + qs.length) → Bool),
        (∀ i : Fin cur, h' ⟨i.val, by omega⟩ = hComp i) →
        Instrument.bornMass
          ((next.instantiate read h').run.filter (fun br => P br.history))
          (catOpenKrausList topo ctrl qs bs ψ) = (1 / 2 : ℝ) ^ qs.length * M) :
    Instrument.bornMass
      (((catOpenList topo ctrl qs next).instantiate read hComp).run.filter
        (fun br => P (br.history.drop qs.length))) ψ = M := by
  induction qs generalizing cur ψ M with
  | nil =>
    simp only [catOpenList, castStart_instantiate, List.length_nil, List.drop_zero]
    have h0 := hnext [] rfl (fun i => hComp ⟨i.val, by simpa using i.isLt⟩) (fun _ => rfl)
    simpa [catOpenKrausList] using h0
  | cons q rest ih =>
    have hnd := List.nodup_cons.mp hnodup
    have hq_ne : q ≠ topo.owner ctrl := hne q List.mem_cons_self
    have ha12 : topo.comm0 (topo.owner ctrl) ≠ topo.comm0 q := fun h => hq_ne.symm (topo.comm0_inj h)
    have hca1 : ctrl ≠ topo.comm0 (topo.owner ctrl) :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le hctrl (topo.comm0_ge _))
    have hca2 : ctrl ≠ topo.comm0 q :=
      Nat.ne_of_lt (Nat.lt_of_lt_of_le hctrl (topo.comm0_ge q))
    simp only [catOpenList, List.length_cons]
    rw [bornMass_ds_epr_clean _ _ _ read hComp (fun h => P (h.drop (rest.length + 1))) ψ
          hclean_p (hclean_q q List.mem_cons_self),
        bornMass_ds_gate_lit (p := fun h => P (h.drop (rest.length + 1))),
        bornMass_ds_gate_lit (p := fun h => P (h.drop (rest.length + 1))),
        bornMass_ds_measure (p := fun h => P (h.drop (rest.length + 1)))]
    have hbr (b : Bool) :
        Instrument.bornMass
          (((DistributedStraight.recordGate (Fin.last cur) true (.X (topo.comm0 q))
              (catOpenList topo ctrl rest (castStart (by simp only [List.length_cons]; omega) next))).instantiate
            read (Fin.lastCases b hComp)).run.filter
            (fun br => P ((b :: br.history).drop (rest.length + 1))))
          (xResetKraus (topo.comm0 (topo.owner ctrl)) b
            (Quantum.run [.H (topo.comm0 (topo.owner ctrl))]
              (Quantum.run [.CX ctrl (topo.comm0 (topo.owner ctrl))]
                (eprKraus (topo.comm0 (topo.owner ctrl)) (topo.comm0 q) false false ψ)))) =
        (1 / 2 : ℝ) * M := by
      rw [bornMass_ds_recordGate (p := fun h => P ((b :: h).drop (rest.length + 1)))]
      simp only [Fin.lastCases_last, List.drop_succ_cons]
      have hstate :
          Quantum.run (if b = true then [.X (topo.comm0 q)] else [])
            (xResetKraus (topo.comm0 (topo.owner ctrl)) b
              (Quantum.run [.H (topo.comm0 (topo.owner ctrl))]
                (Quantum.run [.CX ctrl (topo.comm0 (topo.owner ctrl))]
                  (eprKraus (topo.comm0 (topo.owner ctrl)) (topo.comm0 q) false false ψ)))) =
          catEntangleKraus (topo.comm0 (topo.owner ctrl)) (topo.comm0 q) ctrl b ψ := by
        cases b <;> rfl
      rw [hstate]
      -- Cleanliness of `catEntangleKraus ... b ψ` on `comm0 (owner ctrl)` and `comm0 q'` (`q' ∈ rest`)
      have hclean_after : ∀ (w : Wire), w ≠ topo.comm0 q →
          (∀ s, ψ s ≠ 0 → s w = false) →
          ∀ s, catEntangleKraus (topo.comm0 (topo.owner ctrl)) (topo.comm0 q) ctrl b ψ s ≠ 0 → s w = false := by
        intro w hw_q hψw
        have hlin : ∀ φ : State,
            (∀ s, φ s ≠ 0 → s (topo.comm0 (topo.owner ctrl)) = false ∧
              s (topo.comm0 q) = false ∧ s w = false) →
            ∀ s, catEntangleKraus (topo.comm0 (topo.owner ctrl)) (topo.comm0 q) ctrl b φ s ≠ 0 →
              s w = false := by
          classical
          intro φ
          induction φ using Finsupp.induction with
          | zero => intro _ s hs; simp at hs
          | single_add st c φ' hmem hc ihφ =>
            intro hφ s hs
            have hz : φ' st = 0 := by simpa using hmem
            have hst := hφ st (by simp [hz, hc])
            have hφ' : ∀ u, φ' u ≠ 0 → u (topo.comm0 (topo.owner ctrl)) = false ∧
                u (topo.comm0 q) = false ∧ u w = false := by
              intro u hu; apply hφ u
              by_cases he : u = st
              · subst u; exact (hu hz).elim
              · simpa [Ne.symm he] using hu
            have he : Finsupp.single st c = c • ket st := by ext u; simp [ket]
            rw [map_add, he, map_smul,
                catEntangleKraus_ket _ _ _ b ha12 hca1 hca2 st hst.1 hst.2.1,
                smul_smul] at hs
            rw [Finsupp.add_apply] at hs
            by_cases h1 : ((c * ((Real.sqrt 2)⁻¹ : ℝ)) • ket (st[topo.comm0 q ↦ st ctrl])) s ≠ 0
            · rw [Finsupp.smul_apply] at h1
              have hket : ket (st[topo.comm0 q ↦ st ctrl]) s ≠ 0 := fun h0 => h1 (by simp [h0])
              have heq : st[topo.comm0 q ↦ st ctrl] = s := by
                by_contra hneq; exact hket (ket_ne hneq)
              subst heq; simp [upd, hw_q, hst.2.2]
            · push_neg at h1
              have h2 : catEntangleKraus (topo.comm0 (topo.owner ctrl)) (topo.comm0 q) ctrl b φ' s ≠ 0 := by
                intro h0; exact hs (by rw [h1, h0]; simp)
              exact ihφ hφ' s h2
        exact hlin ψ (fun s hs => ⟨hclean_p s hs, hclean_q q List.mem_cons_self s hs, hψw s hs⟩)
      apply ih hnd.2 (fun q' h => hne q' (List.mem_cons_of_mem _ h)) _ (Fin.lastCases b hComp)
        (catEntangleKraus (topo.comm0 (topo.owner ctrl)) (topo.comm0 q) ctrl b ψ)
        (hclean_after _ ha12 hclean_p)
        (fun q' hq' => hclean_after _ (fun h => hnd.1 ((topo.comm0_inj h) ▸ hq'))
          (hclean_q q' (List.mem_cons_of_mem _ hq')))
        ((1 / 2 : ℝ) * M)
      intro bs_r hbl_r h' hh'
      rw [castStart_instantiate]
      have hcall := hnext (b :: bs_r) (by simp [hbl_r])
        (fun i => h' ⟨i.val, by have : (q :: rest).length = rest.length + 1 := rfl; omega⟩)
        (fun i => by
          have h1 := hh' i.castSucc
          simpa [Fin.lastCases_castSucc] using h1)
      simp only [catOpenKrausList, LinearMap.comp_apply, List.length_cons, pow_succ'] at hcall
      exact hcall.trans (by ring)
    rw [hbr false, hbr true]; ring

/-- Closing `qs` cat-copies sums over all `2^qs.length` close outcomes `bsClose`. -/
private theorem bornMass_catCloseList {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus))
    (next : DistributedStraight n (cur + qs.length) e)
    (read : ConstantBit n → Bool) (hComp : Fin cur → Bool)
    (P : List Bool → Bool) (ψ : State) (M : ℝ)
    (hnext : ∀ (bs : List Bool) (hbl : bs.length = qs.length)
        (h' : Fin (cur + qs.length) → Bool),
        (∀ i : Fin cur, h' ⟨i.val, by omega⟩ = hComp i) →
        Instrument.bornMass
          ((next.instantiate read h').run.filter (fun br => P br.history))
          (catCloseKrausList topo ctrl qs bs ψ) = (1 / 2 : ℝ) ^ qs.length * M) :
    Instrument.bornMass
      (((catCloseList topo ctrl qs next).instantiate read hComp).run.filter
        (fun br => P (br.history.drop qs.length))) ψ = M := by
  induction qs generalizing cur ψ M with
  | nil =>
    simp only [catCloseList, castStart_instantiate, List.length_nil, List.drop_zero]
    have h0 := hnext [] rfl (fun i => hComp ⟨i.val, by simpa using i.isLt⟩) (fun _ => rfl)
    simpa [catCloseKrausList] using h0
  | cons q rest ih =>
    simp only [catCloseList, List.length_cons]
    rw [bornMass_ds_measure (p := fun h => P (h.drop (rest.length + 1)))]
    have hbr (b : Bool) :
        Instrument.bornMass
          (((DistributedStraight.gate (.literal (.H ctrl))
              (.recordGate (Fin.last cur) true (.X ctrl)
                (.gate (.literal (.H ctrl))
                  (catCloseList topo ctrl rest (castStart (by simp only [List.length_cons]; omega) next))))).instantiate
            read (Fin.lastCases b hComp)).run.filter
            (fun br => P ((b :: br.history).drop (rest.length + 1))))
          (xResetKraus (topo.comm0 q) b ψ) = (1 / 2 : ℝ) * M := by
      rw [bornMass_ds_gate_lit (p := fun h => P ((b :: h).drop (rest.length + 1))),
          bornMass_ds_recordGate (p := fun h => P ((b :: h).drop (rest.length + 1))),
          bornMass_ds_gate_lit (p := fun h => P ((b :: h).drop (rest.length + 1)))]
      simp only [Fin.lastCases_last, List.drop_succ_cons]
      have hstate :
          Quantum.run [.H ctrl]
            (Quantum.run (if b = true then [.X ctrl] else [])
              (Quantum.run [.H ctrl] (xResetKraus (topo.comm0 q) b ψ))) =
          catDisentangleKraus (topo.comm0 q) ctrl b ψ := by
        cases b <;> rfl
      rw [hstate]
      apply ih _ (Fin.lastCases b hComp) (catDisentangleKraus (topo.comm0 q) ctrl b ψ) ((1 / 2 : ℝ) * M)
      intro bs_r hbl_r h' hh'
      rw [castStart_instantiate]
      have hcall := hnext (b :: bs_r) (by simp [hbl_r])
        (fun i => h' ⟨i.val, by have : (q :: rest).length = rest.length + 1 := rfl; omega⟩)
        (fun i => by
          have h1 := hh' i.castSucc
          simpa [Fin.lastCases_castSucc] using h1)
      simp only [catCloseKrausList, LinearMap.comp_apply, List.length_cons, pow_succ'] at hcall
      exact hcall.trans (by ring)
    rw [hbr false, hbr true]; ring

/-- Main Born-mass preservation theorem for `compileBatched`! -/
theorem compileBatched_bornMass {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur)
    (hwf : p.WellFormed) (hunder : StraightUnder topo.dataLimit p)
    (read : ConstantBit n → Bool) (hOrig : Fin s → Bool) (hComp : Fin cur → Bool)
    (hagree : ∀ i : Fin s, hComp (idxMap i) = hOrig i)
    (ψ : State) (hψ : CleanComm topo ψ) (P : List Bool → Bool) :
    Instrument.bornMass
      (((compileBatched topo p cur idxMap).instantiate read hComp).run.filter
        (fun b => P (projectBatchedHistory topo p b.history))) ψ =
    Instrument.bornMass
      (((p.instantiate read hOrig).run).filter (fun b => P b.history)) ψ := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur ψ P with
  | _ m ih =>
    subst hn
    rw [compileBatched]
    split
    · rename_i ctrl hb
      simp only [DistributedStraight.instantiate_castFinish]
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hre := reconstructBurst_splitBurst topo ctrl p
      have hval := splitBurst_valid topo ctrl p
      have hctrl := burstStart_lt topo p ctrl hb
      have hwf_tail : (splitBurst topo ctrl p).2.WellFormed :=
        wellFormed_reconstructBurst _ _ (by rw [hre]; exact hwf)
      have hu_tail : StraightUnder topo.dataLimit (splitBurst topo ctrl p).2 :=
        straightUnder_reconstructBurst _ _ (by rw [hre]; exact hunder)
      set r := splitBurst topo ctrl p
      set qs := burstQpus topo ctrl r.1
      have hproj : ∀ bh : List Bool,
          projectBatchedHistory topo p bh = projectBatchedHistory topo r.2 (bh.drop (2 * qs.length)) := by
        intro bh; rw [projectBatchedHistory]; split <;> simp_all [r, qs]
      simp only [hproj]
      have hdrop2 : ∀ bh : List Bool, bh.drop (2 * qs.length) = (bh.drop qs.length).drop qs.length := by
        intro bh; rw [List.drop_drop]; congr 1; omega
      simp only [hdrop2]
      conv_rhs => rw [← hre, bornMass_reconstructBurst]
      set ψ₁ := Quantum.run (burstOrigCircuit r.1 read hOrig) ψ
      have hψ₁ : CleanComm topo ψ₁ := cleanComm_burstOrig topo ctrl r.1 hval read hOrig ψ hψ
      apply bornMass_catOpenList topo ctrl hctrl qs (burstQpus_nodup topo ctrl r.1)
        (fun q hq => burstQpus_ne_owner topo ctrl r.1 hq) _ read hComp
        (fun h => P (projectBatchedHistory topo r.2 (h.drop qs.length))) ψ
        (clean_wire_of_cleanComm hψ (topo.comm0_ge _))
        (fun q _ => clean_wire_of_cleanComm hψ (topo.comm0_ge q))
      intro bsOpen hlo h1 hh1
      change Instrument.bornMass
          (((emitBurstItems topo ctrl (shiftIdxMap qs.length idxMap) r.1
              (catCloseList topo ctrl qs
                (castStart _ (compileBatched topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap))))).instantiate
            read h1).run.filter (fun br => P (projectBatchedHistory topo r.2 (br.history.drop qs.length))))
          (catOpenKrausList topo ctrl qs bsOpen ψ) = _
      rw [bornMass_emitBurstItems topo ctrl (shiftIdxMap qs.length idxMap) r.1 hval _ read hOrig h1
          (fun i => by simpa [shiftIdxMap, hagree i] using hh1 (idxMap i))
          (fun bh => P (projectBatchedHistory topo r.2 (bh.drop qs.length)))]
      apply bornMass_catCloseList topo ctrl qs _ read h1
        (fun h => P (projectBatchedHistory topo r.2 h)) _ ((1 / 2 : ℝ) ^ qs.length *
          Instrument.bornMass ((r.2.instantiate read hOrig).run.filter (fun b => P b.history)) ψ₁)
      intro bsClose hlc h2 hh2
      rw [castStart_instantiate]
      have hqs_mem : ∀ it ∈ r.1, topo.owner it.target ≠ topo.owner ctrl → topo.owner it.target ∈ qs := by
        intro it hit hne
        exact (mem_burstQpus_iff topo ctrl r.1 (topo.owner it.target)).mpr ⟨it, hit, rfl, hne⟩
      rw [burstWrapKraus_eq topo ctrl hctrl r.1 hval qs (burstQpus_nodup topo ctrl r.1)
          (fun q hq => burstQpus_ne_owner topo ctrl r.1 hq) hqs_mem read hOrig bsOpen bsClose hlo hlc ψ hψ]
      rw [bornMass_smul]
      have hnorm : Complex.normSq ((1 / 2 : ℂ) ^ qs.length) = (1 / 2 : ℝ) ^ qs.length * (1 / 2 : ℝ) ^ qs.length := by
        rw [map_pow, Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofNat]
        have : (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
        rw [show (2 : ℝ) * 2 = 4 by norm_num, this, mul_pow]
      rw [hnorm]
      have hih := ih _ hlt r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap)
        hwf_tail hu_tail hOrig (fun i => h2 ⟨i.val, by omega⟩)
        (fun i => by
          have h2i := hh2 ⟨(idxMap i).val, by omega⟩
          have h1i := hh1 (idxMap i)
          simpa [shiftIdxMap, hagree i] using h2i.trans h1i)
        ψ₁ hψ₁ P rfl
      rw [hih]
      ring
    · rename_i hb
      cases p with
      | done =>
        have hproj : ∀ bh : List Bool, projectBatchedHistory topo (@Straight.done n s) bh = [] := by
          intro bh; rw [projectBatchedHistory]; split
          · rename_i _ hc; rw [hb] at hc; cases hc
          · rfl
        simp [DistributedStraight.instantiate_castFinish, DistributedStraight.instantiate,
          Straight.instantiate, AdaptiveCircuit.run, DistributedCircuit.run, hproj, List.filter_cons]
      | gate tg next =>
        simp only [StraightUnder] at hunder
        simp only [DistributedStraight.instantiate_castFinish]
        have hproj : ∀ bh : List Bool,
            projectBatchedHistory topo (.gate tg next) bh =
              projectBatchedHistory topo next (bh.drop (gateExtraMeas topo (templateSlotGate tg))) := by
          intro bh; rw [projectBatchedHistory]; split
          · rename_i _ hc; rw [hb] at hc; cases hc
          · rfl
        simp only [hproj]
        have hact : (SlotOp.template tg).active read hComp = (SlotOp.template tg).active read hOrig := by
          cases tg <;> rfl
        have hgs : TemplateGate.instantiate read tg =
            if (SlotOp.template tg).active read hComp then [templateSlotGate tg] else [] := by
          cases tg with
          | literal g => rfl
          | whenBit r v g => simp [TemplateGate.instantiate, SlotOp.active, templateSlotGate]
        have hψ' : CleanComm topo (Quantum.run (if (SlotOp.template tg).active read hComp
            then [templateSlotGate tg] else []) ψ) := by
          cases (SlotOp.template tg).active read hComp
          · exact hψ
          · exact cleanComm_applyGate (templateSlotGate tg) hunder.1 ψ hψ
        have horig_step :
            Instrument.bornMass (((Straight.gate tg next).instantiate read hOrig).run.filter (fun b => P b.history)) ψ =
            Instrument.bornMass ((next.instantiate read hOrig).run.filter (fun b => P b.history))
              (Quantum.run (if (SlotOp.template tg).active read hComp then [templateSlotGate tg] else []) ψ) := by
          simp only [Straight.instantiate, AdaptiveCircuit.run, hgs]
          exact bornMass_filter_map_comp _ _ _ _
        rw [horig_step]
        have hwf_raw : (SlotOp.template (cur := cur) tg).rawGate.WellFormed := by cases tg <;> exact hwf.1
        apply compileSlot_bornMass topo (.template tg) hwf_raw hunder.1 _ read hComp ψ hψ
          (fun bh => P (projectBatchedHistory topo next bh))
        intro h' hh'
        exact ih _ (by simp) next _ (shiftIdxMap _ idxMap) hwf.2 hunder.2 hOrig h'
          (fun i => by simpa [shiftIdxMap, hagree i] using hh' (idxMap i)) _ hψ' P rfl
      | recordGate i v g next =>
        simp only [StraightUnder] at hunder
        simp only [DistributedStraight.instantiate_castFinish]
        have hproj : ∀ bh : List Bool,
            projectBatchedHistory topo (.recordGate i v g next) bh =
              projectBatchedHistory topo next (bh.drop (gateExtraMeas topo g)) := by
          intro bh; rw [projectBatchedHistory]; split
          · rename_i _ hc; rw [hb] at hc; cases hc
          · rfl
        simp only [hproj]
        have hact : (SlotOp.record (idxMap i) v g).active read hComp = decide (hOrig i = v) := by
          simp [SlotOp.active, hagree i]
        have hψ' : CleanComm topo (Quantum.run (if (SlotOp.record (idxMap i) v g).active read hComp
            then [g] else []) ψ) := by
          cases (SlotOp.record (idxMap i) v g).active read hComp
          · exact hψ
          · exact cleanComm_applyGate g hunder.1 ψ hψ
        have horig_step :
            Instrument.bornMass (((Straight.recordGate i v g next).instantiate read hOrig).run.filter (fun b => P b.history)) ψ =
            Instrument.bornMass ((next.instantiate read hOrig).run.filter (fun b => P b.history))
              (Quantum.run (if (SlotOp.record (idxMap i) v g).active read hComp then [g] else []) ψ) := by
          simp only [Straight.instantiate, AdaptiveCircuit.run, hact, decide_eq_true_eq]
          split_ifs <;> exact bornMass_filter_map_comp _ _ _ _
        rw [horig_step]
        apply compileSlot_bornMass topo (.record (idxMap i) v g) hwf.1 hunder.1 _ read hComp ψ hψ
          (fun bh => P (projectBatchedHistory topo next bh))
        intro h' hh'
        exact ih _ (by simp) next _ (shiftIdxMap _ idxMap) hwf.2 hunder.2 hOrig h'
          (fun j => by simpa [shiftIdxMap, hagree j] using hh' (idxMap j)) _ hψ' P rfl
      | measure w next =>
        simp only [StraightUnder] at hunder
        simp only [DistributedStraight.instantiate_castFinish]
        have hproj : ∀ b bh,
            projectBatchedHistory topo (.measure w next) (b :: bh) =
              b :: projectBatchedHistory topo next bh := by
          intro b bh; rw [projectBatchedHistory]; split
          · rename_i _ hc; rw [hb] at hc; cases hc
          · rfl
        rw [bornMass_ds_measure (p := fun bh => P (projectBatchedHistory topo (.measure w next) bh))]
        simp only [hproj]
        have horig_step :
            Instrument.bornMass (((Straight.measure w next).instantiate read hOrig).run.filter (fun b => P b.history)) ψ =
            Instrument.bornMass ((next.instantiate read (Fin.lastCases false hOrig)).run.filter (fun b => P (false :: b.history)))
              (xResetKraus w false ψ) +
            Instrument.bornMass ((next.instantiate read (Fin.lastCases true hOrig)).run.filter (fun b => P (true :: b.history)))
              (xResetKraus w true ψ) := by
          simp only [Straight.instantiate, AdaptiveCircuit.run]
          have hbm_app : ∀ (I₁ I₂ : Instrument) (f : InstrumentBranch → Bool),
              Instrument.bornMass ((I₁ ++ I₂).filter f) ψ =
                Instrument.bornMass (I₁.filter f) ψ + Instrument.bornMass (I₂.filter f) ψ := by
            intro I₁ I₂ f; simp [List.filter_append, Instrument.bornMass]
          rw [hbm_app]
          congr 1
          · exact bornMass_filter_map_cons _ false (xResetKraus w false) P ψ
          · exact bornMass_filter_map_cons _ true (xResetKraus w true) P ψ
        rw [horig_step]
        congr 1
        · exact ih _ (by simp) next _ (extendIdxMap idxMap) hwf hunder.2
            (Fin.lastCases false hOrig) (Fin.lastCases false hComp)
            (fun j => Fin.lastCases (by simp [extendIdxMap]) (fun j' => by simp [extendIdxMap, hagree j']) j)
            (xResetKraus w false ψ) (cleanComm_xReset w hunder.1 false ψ hψ) (fun h => P (false :: h)) rfl
        · exact ih _ (by simp) next _ (extendIdxMap idxMap) hwf hunder.2
            (Fin.lastCases true hOrig) (Fin.lastCases true hComp)
            (fun j => Fin.lastCases (by simp [extendIdxMap]) (fun j' => by simp [extendIdxMap, hagree j']) j)
            (xResetKraus w true ψ) (cleanComm_xReset w hunder.1 true ψ hψ) (fun h => P (true :: h)) rfl

/-! ### History Projection & DecodeLayout Remapping -/

theorem projectBatchedHistory_length {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (hist : List Bool) (hlen : hist.length = batchedMeas topo p) :
    (projectBatchedHistory topo p hist).length = e - s := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e hist with
  | _ m ih =>
    subst hn
    rw [projectBatchedHistory]
    split
    · rename_i ctrl hb
      rw [batchedMeas_some topo p ctrl hb] at hlen
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      exact ih _ hlt (splitBurst topo ctrl p).2 (hist.drop _) (by simp [hlen]) rfl
    · rename_i hb
      cases p with
      | done => simp
      | gate tg next =>
        rw [batchedMeas_none_gate topo tg next hb] at hlen
        exact ih _ (by simp) next (hist.drop _) (by simp [hlen]) rfl
      | recordGate i v g next =>
        rw [batchedMeas_none_recordGate topo i v g next hb] at hlen
        exact ih _ (by simp) next (hist.drop _) (by simp [hlen]) rfl
      | measure w next =>
        rw [batchedMeas_measure] at hlen
        cases hist with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons b bs =>
          simp only [List.length_cons] at hlen ⊢
          have hrec := ih _ (by simp) next bs (by omega) rfl
          have hmono := next.cursor_mono
          omega

theorem projectBatchedHistory_getElem_eq {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur)
    (prefOrig prefComp hist : List Bool)
    (hpo : prefOrig.length = s) (hpc : prefComp.length = cur)
    (hlen : hist.length = batchedMeas topo p)
    (hpref : ∀ j : Fin s, prefComp[(idxMap j).val]? = prefOrig[j.val]?) :
    ∀ i : Fin e,
      (prefComp ++ hist)[(batchedIdxMap topo p cur idxMap i).val]? =
        (prefOrig ++ projectBatchedHistory topo p hist)[i.val]? := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur prefOrig prefComp hist with
  | _ m ih =>
    subst hn
    intro i
    cases hb : burstStart topo p with
    | some ctrl =>
      set r := splitBurst topo ctrl p
      set qs := burstQpus topo ctrl r.1
      have hidx_val : (batchedIdxMap topo p cur idxMap i).val =
          (batchedIdxMap topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap) i).val := by
        have hfn : batchedIdxMap topo p cur idxMap =
            fun j => ⟨(batchedIdxMap topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap) j).val,
              by dsimp only [r, qs]; rw [batchedMeas_some topo p ctrl hb]; have := (batchedIdxMap topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap) j).isLt; dsimp only [r, qs] at this; omega⟩ := by
          rw [batchedIdxMap]; split
          · rename_i c hc; rw [hb] at hc; cases hc; rfl
          · rename_i hc; rw [hb] at hc; cases hc
        rw [hfn]
      have hproj_eq : projectBatchedHistory topo p hist =
          projectBatchedHistory topo r.2 (hist.drop (2 * qs.length)) := by
        rw [projectBatchedHistory]; split
        · rename_i c hc; rw [hb] at hc; cases hc; rfl
        · rename_i hc; rw [hb] at hc; cases hc
      rw [hidx_val, hproj_eq]
      rw [batchedMeas_some topo p ctrl hb] at hlen
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hsplit : prefComp ++ hist = (prefComp ++ hist.take (2 * qs.length)) ++ hist.drop (2 * qs.length) := by
        rw [List.append_assoc, List.take_append_drop]
      rw [hsplit]
      apply ih (straightSize r.2) hlt r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap)
        prefOrig (prefComp ++ hist.take (2 * qs.length)) (hist.drop (2 * qs.length))
        hpo (by simp [hpc, hlen, r, qs]) (by simp [hlen, r, qs])
      · intro j
        have hjlt : (idxMap j).val < prefComp.length := hpc ▸ (idxMap j).isLt
        simpa [shiftIdxMap, List.getElem?_append_left hjlt] using hpref j
      · rfl
    | none =>
      cases p with
      | done =>
        have hidx_val : (batchedIdxMap topo (@Straight.done n s) cur idxMap i).val = (idxMap i).val := by
          have hfn : batchedIdxMap topo (@Straight.done n s) cur idxMap =
              fun j => ⟨(idxMap j).val, by rw [batchedMeas_done]; have := (idxMap j).isLt; omega⟩ := by
            rw [batchedIdxMap]; split
            · rename_i _ hc; rw [hb] at hc; cases hc
            · rfl
          rw [hfn]
        have hproj_eq : projectBatchedHistory topo (@Straight.done n s) hist = [] := by
          rw [projectBatchedHistory]; split
          · rename_i _ hc; rw [hb] at hc; cases hc
          · rfl
        rw [hidx_val, hproj_eq, List.append_nil]
        have hilt : (idxMap i).val < prefComp.length := hpc ▸ (idxMap i).isLt
        rw [List.getElem?_append_left hilt]
        exact hpref i
      | gate tg next =>
        set extra := gateExtraMeas topo (templateSlotGate tg)
        have hidx_val : (batchedIdxMap topo (.gate tg next) cur idxMap i).val =
            (batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) i).val := by
          have hfn : batchedIdxMap topo (.gate tg next) cur idxMap =
              fun j => ⟨(batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) j).val,
                by dsimp only [extra]; rw [batchedMeas_none_gate topo tg next hb]; have := (batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) j).isLt; dsimp only [extra] at this; omega⟩ := by
            rw [batchedIdxMap]; split
            · rename_i _ hc; rw [hb] at hc; cases hc
            · rfl
          rw [hfn]
        have hproj_eq : projectBatchedHistory topo (.gate tg next) hist =
            projectBatchedHistory topo next (hist.drop extra) := by
          rw [projectBatchedHistory]; split
          · rename_i _ hc; rw [hb] at hc; cases hc
          · rfl
        rw [hidx_val, hproj_eq]
        rw [batchedMeas_none_gate topo tg next hb] at hlen
        have hsplit : prefComp ++ hist = (prefComp ++ hist.take extra) ++ hist.drop extra := by
          rw [List.append_assoc, List.take_append_drop]
        rw [hsplit]
        apply ih (straightSize next) (by simp) next (cur + extra) (shiftIdxMap extra idxMap)
          prefOrig (prefComp ++ hist.take extra) (hist.drop extra)
          hpo (by simp [hpc, hlen, extra]) (by simp [hlen, extra])
        · intro j
          have hjlt : (idxMap j).val < prefComp.length := hpc ▸ (idxMap j).isLt
          simpa [shiftIdxMap, List.getElem?_append_left hjlt] using hpref j
        · rfl
      | recordGate rec val g next =>
        set extra := gateExtraMeas topo g
        have hidx_val : (batchedIdxMap topo (.recordGate rec val g next) cur idxMap i).val =
            (batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) i).val := by
          have hfn : batchedIdxMap topo (.recordGate rec val g next) cur idxMap =
              fun j => ⟨(batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) j).val,
                by dsimp only [extra]; rw [batchedMeas_none_recordGate topo rec val g next hb]; have := (batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) j).isLt; dsimp only [extra] at this; omega⟩ := by
            rw [batchedIdxMap]; split
            · rename_i _ hc; rw [hb] at hc; cases hc
            · rfl
          rw [hfn]
        have hproj_eq : projectBatchedHistory topo (.recordGate rec val g next) hist =
            projectBatchedHistory topo next (hist.drop extra) := by
          rw [projectBatchedHistory]; split
          · rename_i _ hc; rw [hb] at hc; cases hc
          · rfl
        rw [hidx_val, hproj_eq]
        rw [batchedMeas_none_recordGate topo rec val g next hb] at hlen
        have hsplit : prefComp ++ hist = (prefComp ++ hist.take extra) ++ hist.drop extra := by
          rw [List.append_assoc, List.take_append_drop]
        rw [hsplit]
        apply ih (straightSize next) (by simp) next (cur + extra) (shiftIdxMap extra idxMap)
          prefOrig (prefComp ++ hist.take extra) (hist.drop extra)
          hpo (by simp [hpc, hlen, extra]) (by simp [hlen, extra])
        · intro j
          have hjlt : (idxMap j).val < prefComp.length := hpc ▸ (idxMap j).isLt
          simpa [shiftIdxMap, List.getElem?_append_left hjlt] using hpref j
        · rfl
      | measure w next =>
        rw [batchedMeas_measure] at hlen
        cases hist with
        | nil => simp only [List.length_nil] at hlen; omega
        | cons b bs =>
          have hidx_val : (batchedIdxMap topo (.measure w next) cur idxMap i).val =
              (batchedIdxMap topo next (cur + 1) (extendIdxMap idxMap) i).val := by
            have hfn : batchedIdxMap topo (.measure w next) cur idxMap =
                fun j => ⟨(batchedIdxMap topo next (cur + 1) (extendIdxMap idxMap) j).val,
                  by rw [batchedMeas_measure]; have := (batchedIdxMap topo next (cur + 1) (extendIdxMap idxMap) j).isLt; omega⟩ := by
              rw [batchedIdxMap]; split
              · rename_i _ hc; rw [hb] at hc; cases hc
              · rfl
            rw [hfn]
          have hproj_eq : projectBatchedHistory topo (.measure w next) (b :: bs) =
              b :: projectBatchedHistory topo next bs := by
            rw [projectBatchedHistory]; split
            · rename_i _ hc; rw [hb] at hc; cases hc
            · rfl
          rw [hidx_val, hproj_eq]
          simp only [List.length_cons] at hlen
          have h1 : prefComp ++ (b :: bs) = (prefComp ++ [b]) ++ bs := by simp [List.append_assoc]
          have h2 : prefOrig ++ (b :: projectBatchedHistory topo next bs) =
              (prefOrig ++ [b]) ++ projectBatchedHistory topo next bs := by simp [List.append_assoc]
          rw [h1, h2]
          apply ih (straightSize next) (by simp) next (cur + 1) (extendIdxMap idxMap)
            (prefOrig ++ [b]) (prefComp ++ [b]) bs
            (by simp [hpo]) (by simp [hpc]) (by omega)
          · intro j
            refine Fin.lastCases ?_ ?_ j
            · simp [extendIdxMap, hpc, hpo]
            · intro j'
              have hc : (idxMap j').val < prefComp.length := hpc ▸ (idxMap j').isLt
              have ho : j'.val < prefOrig.length := hpo ▸ j'.isLt
              simp [extendIdxMap, List.getElem?_append_left hc, List.getElem?_append_left ho, hpref j']
          · rfl

private theorem verifiedCandidate_remapBatchedLayout (topo : DistTopology)
    (e : StraightEntry) (layout : DecodeLayout) (Q : Point) (compH : List Bool)
    (hlen : compH.length = batchedMeas topo e.program) :
    verifiedCandidate (remapBatchedLayout topo e layout) Q compH =
      verifiedCandidate layout Q (projectBatchedHistory topo e.program compH) := by
  let idxMap := batchedIdxMap topo e.program 0 Fin.elim0
  let remap : Nat → Nat := fun i =>
    if h : i < e.finalCursor then (idxMap ⟨i, h⟩).val else batchedMeas topo e.program
  have hget : ∀ i : Nat, compH[remap i]? = (projectBatchedHistory topo e.program compH)[i]? := by
    intro i
    by_cases hi : i < e.finalCursor
    · simp only [remap, dif_pos hi]
      have h := projectBatchedHistory_getElem_eq topo e.program 0 (Fin.elim0 : Fin 0 → Fin 0)
        ([] : List Bool) ([] : List Bool) compH rfl rfl hlen
        (fun j => Fin.elim0 j) ⟨i, hi⟩
      simpa using h
    · simp only [remap, dif_neg hi]
      have h1 : compH[batchedMeas topo e.program]? = none := List.getElem?_eq_none (by omega)
      have hlen_p : (projectBatchedHistory topo e.program compH).length = e.finalCursor := by
        simpa using projectBatchedHistory_length topo e.program compH hlen
      have h2 : (projectBatchedHistory topo e.program compH)[i]? = none :=
        List.getElem?_eq_none (by omega)
      rw [h1, h2]
  have hcand : candidates (remapBatchedLayout topo e layout) compH =
      candidates layout (projectBatchedHistory topo e.program compH) := by
    unfold candidates remapBatchedLayout
    simp only [List.flatMap_map]
    congr 1; funext t
    have hL : readWord compH (t.left.map remap).toList =
        readWord (projectBatchedHistory topo e.program compH) t.left.toList := by
      have hm : (t.left.map remap).toList = t.left.toList.map remap := by simp [Vector.toList_map]
      rw [hm]; exact readWord_map_eq compH (projectBatchedHistory topo e.program compH) remap hget t.left.toList
    have hR : readWord compH (t.right.map remap).toList =
        readWord (projectBatchedHistory topo e.program compH) t.right.toList := by
      have hm : (t.right.map remap).toList = t.right.toList.map remap := by simp [Vector.toList_map]
      rw [hm]; exact readWord_map_eq compH (projectBatchedHistory topo e.program compH) remap hget t.right.toList
    dsimp only [remap, idxMap] at hL hR
    cases hk : layout.kind <;> simp [decodeTrial, trialCandidates, hL, hR]
  unfold verifiedCandidate
  rw [hcand]

private theorem catOpenList_eprUsesCommOnly {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e)
    (hnext : EprUsesCommOnly topo.dataLimit next) :
    EprUsesCommOnly topo.dataLimit (catOpenList topo ctrl qs next) := by
  induction qs generalizing cur with
  | nil => exact hnext
  | cons q qs' ih =>
    refine ⟨topo.comm0_ge _, topo.comm0_ge _, ?_⟩
    exact ih (cur := cur + 1) _ ((eprUsesCommOnly_castStart _ _).mpr hnext)

private theorem catCloseList_eprUsesCommOnly {n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e)
    (hnext : EprUsesCommOnly topo.dataLimit next) :
    EprUsesCommOnly topo.dataLimit (catCloseList topo ctrl qs next) := by
  induction qs generalizing cur with
  | nil => exact hnext
  | cons q qs' ih =>
    exact ih (cur := cur + 1) _ ((eprUsesCommOnly_castStart _ _).mpr hnext)

private theorem emitBurstItems_eprUsesCommOnly {n s cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (idxMap : Fin s → Fin cur) (items : List (BurstItem n s))
    (next : DistributedStraight n cur e) (hnext : EprUsesCommOnly topo.dataLimit next) :
    EprUsesCommOnly topo.dataLimit (emitBurstItems topo ctrl idxMap items next) := by
  induction items with
  | nil => exact hnext
  | cons it rest ih =>
    cases it with
    | cx op _ t =>
      simp only [emitBurstItems]
      split_ifs
      · exact SlotOp.emit_eprUsesCommOnly _ _ ih
      · exact SlotOp.emit_eprUsesCommOnly _ _ ih
    | mixed tg₁ tg₂ i v _ sc t =>
      simp only [emitBurstItems]
      split_ifs <;> exact ih

theorem compileBatched_eprUsesCommOnly {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) :
    EprUsesCommOnly topo.dataLimit (compileBatched topo p cur idxMap) := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur with
  | _ m ih =>
    subst hn
    rw [compileBatched]
    split
    · rename_i ctrl hb
      rw [eprUsesCommOnly_castFinish]
      apply catOpenList_eprUsesCommOnly
      apply emitBurstItems_eprUsesCommOnly
      apply catCloseList_eprUsesCommOnly
      rw [eprUsesCommOnly_castStart]
      exact ih _ (splitBurst_size_lt_of_burstStart topo p ctrl hb) (splitBurst topo ctrl p).2 _ _ rfl
    · cases p with
      | done => rw [eprUsesCommOnly_castFinish]; trivial
      | gate tg next =>
        rw [eprUsesCommOnly_castFinish]
        exact compileSlot_eprUsesCommOnly topo _ _ (ih _ (by simp [straightSize]) next _ _ rfl)
      | recordGate i v g next =>
        rw [eprUsesCommOnly_castFinish]
        exact compileSlot_eprUsesCommOnly topo _ _ (ih _ (by simp [straightSize]) next _ _ rfl)
      | measure w next =>
        rw [eprUsesCommOnly_castFinish]
        exact ih _ (by simp [straightSize]) next _ _ rfl

private theorem catOpenList_phase {K n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e)
    (hnext : DistPhaseLe K next) :
    DistPhaseLe K (catOpenList topo ctrl qs next) ∧
    DistPhase4Slots (catOpenList topo ctrl qs next) = DistPhase4Slots next := by
  induction qs generalizing cur with
  | nil =>
    exact ⟨(distPhaseLe_castStart _ _).mpr hnext, by simp [catOpenList, distPhase4Slots_castStart]⟩
  | cons q qs' ih =>
    have hrec := ih (cur := cur + 1)
      (castStart (by simp only [List.length_cons]; omega) next)
      ((distPhaseLe_castStart _ _).mpr hnext)
    refine ⟨by simp only [catOpenList, DistPhaseLe, templateSlotGate]; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), hrec.1⟩, ?_⟩
    simp only [catOpenList, DistPhase4Slots, templateSlotGate, hrec.2, distPhase4Slots_castStart]; omega

private theorem catCloseList_phase {K n cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (qs : List (Fin topo.numQpus)) (next : DistributedStraight n (cur + qs.length) e)
    (hnext : DistPhaseLe K next) :
    DistPhaseLe K (catCloseList topo ctrl qs next) ∧
    DistPhase4Slots (catCloseList topo ctrl qs next) = DistPhase4Slots next := by
  induction qs generalizing cur with
  | nil =>
    exact ⟨(distPhaseLe_castStart _ _).mpr hnext, by simp [catCloseList, distPhase4Slots_castStart]⟩
  | cons q qs' ih =>
    have hrec := ih (cur := cur + 1)
      (castStart (by simp only [List.length_cons]; omega) next)
      ((distPhaseLe_castStart _ _).mpr hnext)
    refine ⟨by simp only [catCloseList, DistPhaseLe, templateSlotGate]; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), hrec.1⟩, ?_⟩
    simp only [catCloseList, DistPhase4Slots, templateSlotGate, hrec.2, distPhase4Slots_castStart]; omega

private theorem emitBurstItems_phase {K n s cur e : Nat} (topo : DistTopology) (ctrl : Wire)
    (idxMap : Fin s → Fin cur) (items : List (BurstItem n s))
    (hval : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (next : DistributedStraight n cur e) (hnext : DistPhaseLe K next) :
    DistPhaseLe K (emitBurstItems topo ctrl idxMap items next) ∧
    DistPhase4Slots (emitBurstItems topo ctrl idxMap items next) = DistPhase4Slots next := by
  have htrg : ∀ (tg : TemplateGate n) (g : Gate), templateSlotGate (templateReplaceGate tg g) = g := by
    intro tg g; cases tg <;> rfl
  induction items with
  | nil => exact ⟨hnext, rfl⟩
  | cons it rest ih =>
    have hvt := hval it List.mem_cons_self
    have hrec := ih (fun x hx => hval x (List.mem_cons_of_mem _ hx))
    cases it with
    | cx op c t =>
      rcases hvt with ⟨rfl, hraw, _, _, _⟩
      simp only [emitBurstItems]
      split_ifs
      · have hop : (remapSlotOp idxMap op).rawGate = .CX c t := by
          cases op <;> simpa [remapSlotOp, SlotOp.rawGate] using hraw
        have h1 := (remapSlotOp idxMap op).emit_phase (emitBurstItems topo c idxMap rest next)
          (fun _ _ _ h => by rw [hop] at h; cases h) hrec.1
        refine ⟨h1.1, ?_⟩
        rw [h1.2, hop, hrec.2]; simp
      · have h1 := ((remapSlotOp idxMap op).mapGate (fun _ => .CX (topo.comm0 (topo.owner t)) t)).emit_phase
          (emitBurstItems topo c idxMap rest next)
          (fun _ _ _ h => by rw [SlotOp.rawGate_mapGate] at h; cases h) hrec.1
        refine ⟨h1.1, ?_⟩
        rw [h1.2, SlotOp.rawGate_mapGate, hrec.2]; simp
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨_, h1, h2, _, _, _, _, _, _, _, _⟩
      simp only [emitBurstItems]
      split_ifs
      · refine ⟨by simp only [DistPhaseLe]; exact ⟨fun _ _ _ h => (by rw [h1] at h; cases h),
          fun _ _ _ h => (by cases h),
          fun _ _ _ h => (by rw [h2] at h; cases h),
          fun _ _ _ h => (by cases h), hrec.1⟩, ?_⟩
        simp only [DistPhase4Slots, h1, h2, hrec.2]; omega
      · refine ⟨by simp only [DistPhaseLe]; exact ⟨fun _ _ _ h => (by rw [htrg] at h; cases h),
          fun _ _ _ h => (by cases h),
          fun _ _ _ h => (by rw [htrg] at h; cases h),
          fun _ _ _ h => (by cases h), hrec.1⟩, ?_⟩
        simp only [DistPhase4Slots, htrg, hrec.2]; omega

private theorem reconstructBurst_phase {K n s e : Nat} (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n s)) (hval : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (tail : Straight n s e) :
    (StraightPhaseLe K (reconstructBurst items tail) ↔ StraightPhaseLe K tail) ∧
    StraightPhase4Slots (reconstructBurst items tail) = StraightPhase4Slots tail := by
  induction items with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons it rest ih =>
    have hvt := hval it List.mem_cons_self
    have hrec := ih (fun x hx => hval x (List.mem_cons_of_mem _ hx))
    cases it with
    | cx op c t =>
      rcases hvt with ⟨rfl, hraw, _, _, _⟩
      cases op with
      | template tg =>
        simp only [SlotOp.rawGate] at hraw
        simp only [reconstructBurst, StraightPhaseLe, StraightPhase4Slots, hraw]
        exact ⟨⟨fun h => hrec.1.mp h.2, fun h => ⟨fun _ _ _ hc => (by cases hc), hrec.1.mpr h⟩⟩,
          by rw [hrec.2]; omega⟩
      | record i v g =>
        simp only [SlotOp.rawGate] at hraw; subst g
        simp only [reconstructBurst, StraightPhaseLe, StraightPhase4Slots]
        exact ⟨⟨fun h => hrec.1.mp h.2, fun h => ⟨fun _ _ _ hc => (by cases hc), hrec.1.mpr h⟩⟩,
          by rw [hrec.2]; omega⟩
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨_, h1, h2, _, _, _, _, _, _, _, _⟩
      simp only [reconstructBurst, StraightPhaseLe, StraightPhase4Slots, h1, h2]
      exact ⟨⟨fun h => hrec.1.mp h.2.2.2.2,
        fun h => ⟨fun _ _ _ hc => (by cases hc), fun _ _ _ hc => (by cases hc),
          fun _ _ _ hc => (by cases hc), fun _ _ _ hc => (by cases hc), hrec.1.mpr h⟩⟩,
        by rw [hrec.2]; omega⟩

theorem compileBatched_phase {K n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) (hK : StraightPhaseLe K p) :
    DistPhaseLe K (compileBatched topo p cur idxMap) ∧
    DistPhase4Slots (compileBatched topo p cur idxMap) = StraightPhase4Slots p := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur with
  | _ m ih =>
    subst hn
    rw [compileBatched]
    split
    · rename_i ctrl hb
      let r := splitBurst topo ctrl p
      let qs := burstQpus topo ctrl r.1
      have hre := reconstructBurst_splitBurst topo ctrl p
      have hval := splitBurst_valid topo ctrl p
      have hrb := reconstructBurst_phase (K := K) topo ctrl r.1 hval r.2
      rw [hre] at hrb
      have hrec := ih _ (splitBurst_size_lt_of_burstStart topo p ctrl hb) r.2
        (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap) (hrb.1.mp hK) rfl
      have hc := catCloseList_phase (cur := cur + qs.length) (K := K) topo ctrl qs
        (castStart (by omega) (compileBatched topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap)))
        ((distPhaseLe_castStart _ _).mpr hrec.1)
      have he := emitBurstItems_phase (K := K) topo ctrl (shiftIdxMap qs.length idxMap) r.1 hval _ hc.1
      have ho := catOpenList_phase (K := K) topo ctrl qs _ he.1
      refine ⟨(distPhaseLe_castFinish _ _).mpr ho.1, ?_⟩
      rw [distPhase4Slots_castFinish, ho.2, he.2, hc.2, distPhase4Slots_castStart, hrec.2, hrb.2]
    · cases p with
      | done =>
        exact ⟨(distPhaseLe_castFinish _ _).mpr trivial, by rw [distPhase4Slots_castFinish]; rfl⟩
      | gate tg next =>
        let extra := gateExtraMeas topo (templateSlotGate tg)
        have hrec := ih _ (by simp [straightSize]) next (cur + extra) (shiftIdxMap extra idxMap) hK.2 rfl
        have h1 := compileSlot_phase (K := K) topo (.template tg)
          (compileBatched topo next (cur + extra) (shiftIdxMap extra idxMap)) hK.1 hrec.1
        refine ⟨(distPhaseLe_castFinish _ _).mpr h1.1, ?_⟩
        rw [distPhase4Slots_castFinish, h1.2, hrec.2]; rfl
      | recordGate i v g next =>
        let extra := gateExtraMeas topo g
        have hrec := ih _ (by simp [straightSize]) next (cur + extra) (shiftIdxMap extra idxMap) hK.2 rfl
        have h1 := compileSlot_phase (K := K) topo (.record (idxMap i) v g)
          (compileBatched topo next (cur + extra) (shiftIdxMap extra idxMap)) hK.1 hrec.1
        refine ⟨(distPhaseLe_castFinish _ _).mpr h1.1, ?_⟩
        rw [distPhase4Slots_castFinish, h1.2, hrec.2]; rfl
      | measure w next =>
        have hrec := ih _ (by simp [straightSize]) next (cur + 1) (extendIdxMap idxMap) hK rfl
        exact ⟨(distPhaseLe_castFinish _ _).mpr hrec.1, by rw [distPhase4Slots_castFinish]; exact hrec.2⟩

/-! ## Section 5. Tight Compositional Cross-QPU Cbit Bound for `compileBatched` -/

private theorem batchedIdxMap_some_val {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) (ctrl : Wire) (hb : burstStart topo p = some ctrl)
    (i : Fin e) :
    (batchedIdxMap topo p cur idxMap i).val =
      (batchedIdxMap topo (splitBurst topo ctrl p).2
        (cur + 2 * (burstQpus topo ctrl (splitBurst topo ctrl p).1).length)
        (shiftIdxMap (2 * (burstQpus topo ctrl (splitBurst topo ctrl p).1).length) idxMap) i).val := by
  set r := splitBurst topo ctrl p
  set qs := burstQpus topo ctrl r.1
  have hfn : batchedIdxMap topo p cur idxMap =
      fun j => ⟨(batchedIdxMap topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap) j).val,
        by dsimp only [r, qs]; rw [batchedMeas_some topo p ctrl hb]; have := (batchedIdxMap topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap) j).isLt; dsimp only [r, qs] at this; omega⟩ := by
    rw [batchedIdxMap]; split
    · rename_i c hc; rw [hb] at hc; cases hc; rfl
    · rename_i hc; rw [hb] at hc; cases hc
  rw [hfn]

private theorem batchedIdxMap_done_val {n s : Nat} (topo : DistTopology)
    (cur : Nat) (idxMap : Fin s → Fin cur) (i : Fin s) :
    (batchedIdxMap topo (@Straight.done n s) cur idxMap i).val = (idxMap i).val := by
  have hfn : batchedIdxMap topo (@Straight.done n s) cur idxMap =
      fun j => ⟨(idxMap j).val, by rw [batchedMeas_done]; have := (idxMap j).isLt; omega⟩ := by
    rw [batchedIdxMap]; split
    · rename_i _ hc; simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl] at hc
    · rfl
  rw [hfn]

private theorem batchedIdxMap_none_gate_val {n s e : Nat} (topo : DistTopology)
    (tg : TemplateGate n) (next : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur)
    (hb : burstStart topo (.gate tg next) = none) (i : Fin e) :
    (batchedIdxMap topo (.gate tg next) cur idxMap i).val =
      (batchedIdxMap topo next (cur + gateExtraMeas topo (templateSlotGate tg))
        (shiftIdxMap (gateExtraMeas topo (templateSlotGate tg)) idxMap) i).val := by
  set extra := gateExtraMeas topo (templateSlotGate tg)
  have hfn : batchedIdxMap topo (.gate tg next) cur idxMap =
      fun j => ⟨(batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) j).val,
        by dsimp only [extra]; rw [batchedMeas_none_gate topo tg next hb]; have := (batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) j).isLt; dsimp only [extra] at this; omega⟩ := by
    rw [batchedIdxMap]; split
    · rename_i _ hc; rw [hb] at hc; cases hc
    · rfl
  rw [hfn]

private theorem batchedIdxMap_none_recordGate_val {n s e : Nat} (topo : DistTopology)
    (rec : Fin s) (v : Bool) (g : Gate) (next : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur)
    (hb : burstStart topo (.recordGate rec v g next) = none) (i : Fin e) :
    (batchedIdxMap topo (.recordGate rec v g next) cur idxMap i).val =
      (batchedIdxMap topo next (cur + gateExtraMeas topo g)
        (shiftIdxMap (gateExtraMeas topo g) idxMap) i).val := by
  set extra := gateExtraMeas topo g
  have hfn : batchedIdxMap topo (.recordGate rec v g next) cur idxMap =
      fun j => ⟨(batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) j).val,
        by dsimp only [extra]; rw [batchedMeas_none_recordGate topo rec v g next hb]; have := (batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap) j).isLt; dsimp only [extra] at this; omega⟩ := by
    rw [batchedIdxMap]; split
    · rename_i _ hc; rw [hb] at hc; cases hc
    · rfl
  rw [hfn]

private theorem batchedIdxMap_measure_val {n s e : Nat} (topo : DistTopology)
    (w : Wire) (next : Straight n (s + 1) e) (cur : Nat) (idxMap : Fin s → Fin cur) (i : Fin e) :
    (batchedIdxMap topo (.measure w next) cur idxMap i).val =
      (batchedIdxMap topo next (cur + 1) (extendIdxMap idxMap) i).val := by
  have hfn : batchedIdxMap topo (.measure w next) cur idxMap =
      fun j => ⟨(batchedIdxMap topo next (cur + 1) (extendIdxMap idxMap) j).val,
        by rw [batchedMeas_measure]; have := (batchedIdxMap topo next (cur + 1) (extendIdxMap idxMap) j).isLt; omega⟩ := by
    rw [batchedIdxMap]; split
    · rename_i _ hc; simp [burstStart, headRemoteMixedCtrl, headRemoteCxCtrl] at hc
    · rfl
  rw [hfn]

theorem batchedIdxMap_castLE {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) (i : Fin s) :
    (batchedIdxMap topo p cur idxMap (Fin.castLE p.cursor_mono i)).val = (idxMap i).val := by
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur with
  | _ m ih =>
    subst hn
    cases hb : burstStart topo p with
    | some ctrl =>
      rw [batchedIdxMap_some_val topo p cur idxMap ctrl hb]
      have hlt := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hrec := ih _ hlt (splitBurst topo ctrl p).2
        (cur + 2 * (burstQpus topo ctrl (splitBurst topo ctrl p).1).length)
        (shiftIdxMap (2 * (burstQpus topo ctrl (splitBurst topo ctrl p).1).length) idxMap) i rfl
      simpa [shiftIdxMap] using hrec
    | none =>
      cases p with
      | done => exact batchedIdxMap_done_val topo cur idxMap i
      | gate tg next =>
        rw [batchedIdxMap_none_gate_val topo tg next cur idxMap hb]
        have hrec := ih _ (by simp) next (cur + gateExtraMeas topo (templateSlotGate tg))
          (shiftIdxMap (gateExtraMeas topo (templateSlotGate tg)) idxMap) i rfl
        simpa [shiftIdxMap] using hrec
      | recordGate rec v g next =>
        rw [batchedIdxMap_none_recordGate_val topo rec v g next cur idxMap hb]
        have hrec := ih _ (by simp) next (cur + gateExtraMeas topo g)
          (shiftIdxMap (gateExtraMeas topo g) idxMap) i rfl
        simpa [shiftIdxMap] using hrec
      | measure w next =>
        rw [batchedIdxMap_measure_val topo w next cur idxMap]
        have hrec := ih _ (by simp) next (cur + 1) (extendIdxMap idxMap) i.castSucc rfl
        simpa [extendIdxMap] using hrec

private theorem catOpenList_crossQpuMsgs_decomp {n cur e : Nat} (qpus : QpuLayout)
    (topo : DistTopology) (ctrl : Wire) (qs : List (Fin topo.numQpus))
    (next : DistributedStraight n (cur + qs.length) e)
    (measOwners : Fin cur → Option Nat) :
    ∃ (W : Finset (Nat × Nat)) (mo' : Fin (cur + qs.length) → Option Nat),
      W.card ≤ qs.length ∧
      (∀ j : Fin cur, mo' ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = measOwners j) ∧
      ∀ x ∈ (catOpenList topo ctrl qs next).crossQpuMsgs qpus measOwners,
        x ∈ W ∨ x ∈ next.crossQpuMsgs qpus mo' := by
  classical
  induction qs generalizing cur with
  | nil =>
    refine ⟨∅, fun j => measOwners ⟨j.val, by simpa using j.isLt⟩, by simp, fun j => rfl,
      fun x hx => ?_⟩
    simp only [catOpenList, castStart_crossQpuMsgs] at hx
    exact Or.inr hx
  | cons q qs' ih =>
    set mo1 : Fin (cur + 1) → Option Nat :=
      Fin.lastCases (wireOwner? qpus (topo.comm0 (topo.owner ctrl))) measOwners
    obtain ⟨W1, hW1, h1⟩ := recordGate_crossQpuMsgs_decomp qpus mo1 (Fin.last cur) true
      (.X (topo.comm0 q))
      (catOpenList topo ctrl qs' (castStart (by simp only [List.length_cons]; omega) next))
    obtain ⟨W2, mo2, hW2, hmo2, h2⟩ := ih (cur := cur + 1)
      (castStart (by simp only [List.length_cons]; omega) next) mo1
    refine ⟨W1 ∪ W2, fun j => mo2 ⟨j.val, by simp only [List.length_cons] at j ⊢; omega⟩,
      (Finset.card_union_le W1 W2).trans (by simp only [List.length_cons]; omega),
      fun j => by
        dsimp only
        have ha := hmo2 j.castSucc
        have hb : (⟨j.val, by omega⟩ : Fin ((cur + 1) + qs'.length)) =
            ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt (Nat.le_add_right _ _)⟩ := rfl
        rw [hb, ha]
        exact Fin.lastCases_castSucc j,
      fun x hx => ?_⟩
    simp only [catOpenList, DistributedStraight.crossQpuMsgs] at hx
    rcases h1 x hx with hx1 | hx1
    · exact Or.inl (Finset.mem_union_left _ hx1)
    · rcases h2 x hx1 with hx2 | hx2
      · exact Or.inl (Finset.mem_union_right _ hx2)
      · rw [castStart_crossQpuMsgs] at hx2
        exact Or.inr hx2

private theorem catCloseList_crossQpuMsgs_decomp {n cur e : Nat} (qpus : QpuLayout)
    (topo : DistTopology) (ctrl : Wire) (qs : List (Fin topo.numQpus))
    (next : DistributedStraight n (cur + qs.length) e)
    (measOwners : Fin cur → Option Nat) :
    ∃ (W : Finset (Nat × Nat)) (mo' : Fin (cur + qs.length) → Option Nat),
      W.card ≤ qs.length ∧
      (∀ j : Fin cur, mo' ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = measOwners j) ∧
      ∀ x ∈ (catCloseList topo ctrl qs next).crossQpuMsgs qpus measOwners,
        x ∈ W ∨ x ∈ next.crossQpuMsgs qpus mo' := by
  classical
  induction qs generalizing cur with
  | nil =>
    refine ⟨∅, fun j => measOwners ⟨j.val, by simpa using j.isLt⟩, by simp, fun j => rfl,
      fun x hx => ?_⟩
    simp only [catCloseList, castStart_crossQpuMsgs] at hx
    exact Or.inr hx
  | cons q qs' ih =>
    set mo1 : Fin (cur + 1) → Option Nat :=
      Fin.lastCases (wireOwner? qpus (topo.comm0 q)) measOwners
    obtain ⟨W1, hW1, h1⟩ := recordGate_crossQpuMsgs_decomp qpus mo1 (Fin.last cur) true (.X ctrl)
      (.gate (.literal (.H ctrl))
        (catCloseList topo ctrl qs' (castStart (by simp only [List.length_cons]; omega) next)))
    obtain ⟨W2, mo2, hW2, hmo2, h2⟩ := ih (cur := cur + 1)
      (castStart (by simp only [List.length_cons]; omega) next) mo1
    refine ⟨W1 ∪ W2, fun j => mo2 ⟨j.val, by simp only [List.length_cons] at j ⊢; omega⟩,
      (Finset.card_union_le W1 W2).trans (by simp only [List.length_cons]; omega),
      fun j => by
        dsimp only
        have ha := hmo2 j.castSucc
        have hb : (⟨j.val, by omega⟩ : Fin ((cur + 1) + qs'.length)) =
            ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt (Nat.le_add_right _ _)⟩ := rfl
        rw [hb, ha]
        exact Fin.lastCases_castSucc j,
      fun x hx => ?_⟩
    simp only [catCloseList, DistributedStraight.crossQpuMsgs] at hx
    rcases h1 x hx with hx1 | hx1
    · exact Or.inl (Finset.mem_union_left _ hx1)
    · simp only [DistributedStraight.crossQpuMsgs] at hx1
      rcases h2 x hx1 with hx2 | hx2
      · exact Or.inl (Finset.mem_union_right _ hx2)
      · rw [castStart_crossQpuMsgs] at hx2
        exact Or.inr hx2

private theorem straightCrossMsgs_reconstructBurst_cons_sub {n s e : Nat} (topo : DistTopology)
    (origOwners : Fin s → Fin topo.numQpus) (it : BurstItem n s)
    (rest : List (BurstItem n s)) (tail : Straight n s e) {x : Nat × Nat}
    (hx : x ∈ straightCrossMsgs topo origOwners (reconstructBurst rest tail)) :
    x ∈ straightCrossMsgs topo origOwners (reconstructBurst (it :: rest) tail) := by
  cases it with
  | cx op _ _ =>
    cases op with
    | template tg => exact hx
    | record i v g =>
      simp only [reconstructBurst, straightCrossMsgs]
      split_ifs
      · exact List.mem_cons_of_mem _ hx
      · exact hx
  | mixed tg₁ tg₂ i v _ sc t =>
    simp only [reconstructBurst, straightCrossMsgs]
    split_ifs
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    · exact hx

private theorem straightCrossMsgs_reconstructBurst_tail_sub {n s e : Nat} (topo : DistTopology)
    (origOwners : Fin s → Fin topo.numQpus) (items : List (BurstItem n s))
    (tail : Straight n s e) {x : Nat × Nat}
    (hx : x ∈ straightCrossMsgs topo origOwners tail) :
    x ∈ straightCrossMsgs topo origOwners (reconstructBurst items tail) := by
  induction items with
  | nil => exact hx
  | cons it rest ih =>
    exact straightCrossMsgs_reconstructBurst_cons_sub topo origOwners it rest tail ih

private theorem emitBurstItems_crossQpuMsgs_sub {n s e cur e' : Nat} (topo : DistTopology)
    (ctrl : Wire) (idxMap : Fin s → Fin cur)
    (origOwners : Fin s → Fin topo.numQpus)
    (measOwners : Fin cur → Option Nat)
    (hmo : ∀ i : Fin s, measOwners (idxMap i) = some (origOwners i).val)
    (items : List (BurstItem n s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (tail : Straight n s e)
    (next : DistributedStraight n cur e') :
    ∀ x ∈ (emitBurstItems topo ctrl idxMap items next).crossQpuMsgs topo.layout measOwners,
      (∃ (i : Fin s) (dq : Fin topo.numQpus),
        x = ((idxMap i).val, dq.val) ∧
        (i.val, dq.val) ∈ straightCrossMsgs topo origOwners (reconstructBurst items tail)) ∨
      x ∈ next.crossQpuMsgs topo.layout measOwners := by
  induction items with
  | nil => intro x hx; exact Or.inr hx
  | cons it rest ih =>
    have hvt := hvalid it List.mem_cons_self
    have hih := ih (fun y hy => hvalid y (List.mem_cons_of_mem _ hy))
    intro x hx
    cases it with
    | cx op c t =>
      rcases hvt with ⟨rfl, hraw, _, hctrl_lt, ht_lt⟩
      cases op with
      | template tg =>
        simp only [emitBurstItems, remapSlotOp] at hx
        split_ifs at hx
        · rcases hih x hx with ⟨i, dq, rfl, hm⟩ | htail
          · exact Or.inl ⟨i, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
          · exact Or.inr htail
        · cases tg <;>
          · simp only [SlotOp.mapGate, SlotOp.emit, DistributedStraight.crossQpuMsgs] at hx
            rcases hih x hx with ⟨i, dq, rfl, hm⟩ | htail
            · exact Or.inl ⟨i, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
            · exact Or.inr htail
      | record i v g =>
        simp only [SlotOp.rawGate] at hraw; subst g
        simp only [emitBurstItems, remapSlotOp] at hx
        split_ifs at hx with hown
        · simp only [SlotOp.emit, DistributedStraight.crossQpuMsgs, hmo i] at hx
          have hgo : gateOwner? topo.layout (.CX c t) = some (topo.owner t).val := by
            change wireOwner? topo.layout c = _
            rw [topo.wireOwner?_data hctrl_lt, hown]
          rw [hgo] at hx
          dsimp only at hx
          by_cases hne : (origOwners i).val ≠ (topo.owner t).val
          · rw [if_pos hne, List.mem_cons] at hx
            rcases hx with rfl | hrest
            · left
              have hne' : origOwners i ≠ topo.owner t := fun h => hne (congrArg Fin.val h)
              exact ⟨i, topo.owner t, rfl, by simp [reconstructBurst, straightCrossMsgs, gateTarget, hne']⟩
            · rcases hih x hrest with ⟨j, dq, rfl, hm⟩ | htail
              · exact Or.inl ⟨j, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
              · exact Or.inr htail
          · rw [if_neg hne] at hx
            rcases hih x hx with ⟨j, dq, rfl, hm⟩ | htail
            · exact Or.inl ⟨j, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
            · exact Or.inr htail
        · simp only [SlotOp.mapGate, SlotOp.emit, DistributedStraight.crossQpuMsgs, hmo i] at hx
          have hgo : gateOwner? topo.layout (.CX (topo.comm0 (topo.owner t)) t) = some (topo.owner t).val :=
            topo.wireOwner?_comm0 (topo.owner t)
          rw [hgo] at hx
          dsimp only at hx
          by_cases hne : (origOwners i).val ≠ (topo.owner t).val
          · rw [if_pos hne, List.mem_cons] at hx
            rcases hx with rfl | hrest
            · left
              have hne' : origOwners i ≠ topo.owner t := fun h => hne (congrArg Fin.val h)
              exact ⟨i, topo.owner t, rfl, by simp [reconstructBurst, straightCrossMsgs, gateTarget, hne']⟩
            · rcases hih x hrest with ⟨j, dq, rfl, hm⟩ | htail
              · exact Or.inl ⟨j, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
              · exact Or.inr htail
          · rw [if_neg hne] at hx
            rcases hih x hx with ⟨j, dq, rfl, hm⟩ | htail
            · exact Or.inl ⟨j, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
            · exact Or.inr htail
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨rfl, _, _, _, _, _, _, _, hsc_lt, ht_lt, hown_sc⟩
      simp only [emitBurstItems] at hx
      split_ifs at hx with hown
      · have hgo : gateOwner? topo.layout (.CX sc t) = some (topo.owner t).val := by
          change wireOwner? topo.layout sc = _
          rw [topo.wireOwner?_data hsc_lt, hown_sc, hown]
        simp only [DistributedStraight.crossQpuMsgs, hmo i, hgo] at hx
        by_cases hne : (origOwners i).val ≠ (topo.owner t).val
        · rw [if_pos hne, if_pos hne, List.mem_cons, List.mem_cons] at hx
          rcases hx with rfl | rfl | hrest
          · left
            have hne' : origOwners i ≠ topo.owner t := fun h => hne (congrArg Fin.val h)
            exact ⟨i, topo.owner t, rfl, by simp [reconstructBurst, straightCrossMsgs, gateTarget, hne']⟩
          · left
            have hne' : origOwners i ≠ topo.owner t := fun h => hne (congrArg Fin.val h)
            exact ⟨i, topo.owner t, rfl, by simp [reconstructBurst, straightCrossMsgs, gateTarget, hne']⟩
          · rcases hih x hrest with ⟨j, dq, rfl, hm⟩ | htail
            · exact Or.inl ⟨j, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
            · exact Or.inr htail
        · rw [if_neg hne, if_neg hne] at hx
          rcases hih x hx with ⟨j, dq, rfl, hm⟩ | htail
          · exact Or.inl ⟨j, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
          · exact Or.inr htail
      · have hgo : gateOwner? topo.layout (.CX (topo.comm1 (topo.owner t)) t) = some (topo.owner t).val :=
          topo.wireOwner?_comm1 (topo.owner t)
        simp only [DistributedStraight.crossQpuMsgs, hmo i, hgo] at hx
        by_cases hne : (origOwners i).val ≠ (topo.owner t).val
        · rw [if_pos hne, if_pos hne, List.mem_cons, List.mem_cons] at hx
          rcases hx with rfl | rfl | hrest
          · left
            have hne' : origOwners i ≠ topo.owner t := fun h => hne (congrArg Fin.val h)
            exact ⟨i, topo.owner t, rfl, by simp [reconstructBurst, straightCrossMsgs, gateTarget, hne']⟩
          · left
            have hne' : origOwners i ≠ topo.owner t := fun h => hne (congrArg Fin.val h)
            exact ⟨i, topo.owner t, rfl, by simp [reconstructBurst, straightCrossMsgs, gateTarget, hne']⟩
          · rcases hih x hrest with ⟨j, dq, rfl, hm⟩ | htail
            · exact Or.inl ⟨j, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
            · exact Or.inr htail
        · rw [if_neg hne, if_neg hne] at hx
          rcases hih x hx with ⟨j, dq, rfl, hm⟩ | htail
          · exact Or.inl ⟨j, dq, rfl, straightCrossMsgs_reconstructBurst_cons_sub topo origOwners _ rest tail hm⟩
          · exact Or.inr htail

theorem compileBatched_crossQpuMsgs_decomp {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur)
    (origOwners : Fin s → Fin topo.numQpus)
    (measOwners : Fin cur → Option Nat)
    (hmo : ∀ i : Fin s, measOwners (idxMap i) = some (origOwners i).val)
    (hunder : StraightUnder topo.dataLimit p) :
    ∃ W : Finset (Nat × Nat),
      W.card ≤ 2 * batchedEpr topo p ∧
      ∀ x ∈ (compileBatched topo p cur idxMap).crossQpuMsgs topo.layout measOwners,
        x ∈ W ∨
        x ∈ (straightCrossMsgs topo origOwners p).toFinset.image
              (mapMsg (batchedIdxMap topo p cur idxMap)) := by
  classical
  induction hn : straightSize p using Nat.strong_induction_on generalizing s e cur with
  | _ m ih =>
    subst hn
    rw [compileBatched]
    split
    · rename_i ctrl hb
      set r := splitBurst topo ctrl p
      set qs := burstQpus topo ctrl r.1
      have hre : reconstructBurst r.1 r.2 = p := reconstructBurst_splitBurst topo ctrl p
      have hval : ∀ it ∈ r.1, BurstItemValid topo ctrl it := splitBurst_valid topo ctrl p
      have hlt : straightSize r.2 < straightSize p := splitBurst_size_lt_of_burstStart topo p ctrl hb
      have hu_tail : StraightUnder topo.dataLimit r.2 :=
        straightUnder_reconstructBurst r.1 r.2 (by rw [hre]; exact hunder)
      set bodyCont := compileBatched topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap)
      obtain ⟨Wopen, mo1, hWopen, hmo1, hopen⟩ := catOpenList_crossQpuMsgs_decomp topo.layout topo ctrl qs
        (emitBurstItems topo ctrl (shiftIdxMap qs.length idxMap) r.1
          (catCloseList topo ctrl qs (castStart (by omega) bodyCont)))
        measOwners
      have hmo1_idx : ∀ i : Fin s, mo1 (shiftIdxMap qs.length idxMap i) = some (origOwners i).val := by
        intro i; rw [shiftIdxMap, hmo1 (idxMap i), hmo i]
      obtain ⟨Wclose, mo2, hWclose, hmo2, hclose⟩ := catCloseList_crossQpuMsgs_decomp topo.layout topo ctrl qs
        (castStart (by omega) bodyCont) mo1
      let mo2' : Fin (cur + 2 * qs.length) → Option Nat := fun j => mo2 ⟨j.val, by omega⟩
      have hmo2'_idx : ∀ i : Fin s, mo2' (shiftIdxMap (2 * qs.length) idxMap i) = some (origOwners i).val := by
        intro i
        dsimp only [mo2', shiftIdxMap]
        have ha := hmo2 (shiftIdxMap qs.length idxMap i)
        have hb' : (⟨(idxMap i).val, by omega⟩ : Fin ((cur + qs.length) + qs.length)) =
            ⟨(shiftIdxMap qs.length idxMap i).val,
              Nat.lt_of_lt_of_le (shiftIdxMap qs.length idxMap i).isLt (Nat.le_add_right _ _)⟩ := rfl
        rw [hb', ha, hmo1_idx i]
      obtain ⟨Wtail, hWtail, htail⟩ := ih _ hlt r.2 (cur + 2 * qs.length)
        (shiftIdxMap (2 * qs.length) idxMap) origOwners mo2' hmo2'_idx hu_tail rfl
      have hmap : mapMsg (batchedIdxMap topo p cur idxMap) =
          mapMsg (batchedIdxMap topo r.2 (cur + 2 * qs.length) (shiftIdxMap (2 * qs.length) idxMap)) := by
        funext y
        simp only [mapMsg]
        split_ifs with hy
        · exact Prod.ext (batchedIdxMap_some_val topo p cur idxMap ctrl hb ⟨y.1, hy⟩) rfl
        · rfl
      refine ⟨(Wopen ∪ Wclose) ∪ Wtail, ?_, fun x hx => ?_⟩
      · have hc1 := Finset.card_union_le Wopen Wclose
        have hc2 := Finset.card_union_le (Wopen ∪ Wclose) Wtail
        rw [batchedEpr_some topo p ctrl hb]
        change ((Wopen ∪ Wclose) ∪ Wtail).card ≤ 2 * (qs.length + batchedEpr topo r.2)
        omega
      · rw [DistributedStraight.crossQpuMsgs_castFinish] at hx
        rcases hopen x hx with hxO | hxE
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hxO))
        · rcases emitBurstItems_crossQpuMsgs_sub topo ctrl (shiftIdxMap qs.length idxMap)
              origOwners mo1 hmo1_idx r.1 hval r.2 _ x hxE with ⟨i, dq, rfl, hm⟩ | hxC
          · right
            rw [hre] at hm
            refine Finset.mem_image.mpr ⟨(i.val, dq.val), List.mem_toFinset.mpr hm, ?_⟩
            have hi : i.val < e := Nat.lt_of_lt_of_le i.isLt p.cursor_mono
            simp only [mapMsg, hi, ↓reduceDIte]
            have hcl := batchedIdxMap_castLE topo p cur idxMap i
            exact Prod.ext hcl rfl
          · rcases hclose x hxC with hxCl | hxB
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hxCl))
            · rw [castStart_crossQpuMsgs] at hxB
              rcases htail x hxB with hxT | hxImg
              · exact Or.inl (Finset.mem_union_right _ hxT)
              · right
                rw [hmap]
                obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxImg
                refine Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr ?_, rfl⟩
                rw [← hre]
                exact straightCrossMsgs_reconstructBurst_tail_sub topo origOwners r.1 r.2
                  (List.mem_toFinset.mp hy)
    · rename_i hb
      cases p with
      | done =>
        refine ⟨∅, by simp [batchedEpr_done], fun x hx => ?_⟩
        simp [DistributedStraight.crossQpuMsgs_castFinish, DistributedStraight.crossQpuMsgs] at hx
      | gate tg next =>
        simp only [StraightUnder] at hunder
        set extra := gateExtraMeas topo (templateSlotGate tg)
        obtain ⟨W1, mo', hW1, hmo', hslot⟩ := compileSlot_crossQpuMsgs_decomp topo
          (.template tg) hunder.1
          (compileBatched topo next (cur + extra) (shiftIdxMap extra idxMap))
          measOwners
        have hmo_next : ∀ i : Fin s, mo' (shiftIdxMap extra idxMap i) = some (origOwners i).val := by
          intro i; rw [shiftIdxMap, hmo' (idxMap i), hmo i]
        obtain ⟨W2, hW2, hrec⟩ := ih _ (by simp) next (cur + extra) (shiftIdxMap extra idxMap)
          origOwners mo' hmo_next hunder.2 rfl
        have hmap : mapMsg (batchedIdxMap topo (.gate tg next) cur idxMap) =
            mapMsg (batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap)) := by
          funext y; simp only [mapMsg]
          split_ifs with hy
          · exact Prod.ext (batchedIdxMap_none_gate_val topo tg next cur idxMap hb ⟨y.1, hy⟩) rfl
          · rfl
        refine ⟨W1 ∪ W2, (Finset.card_union_le W1 W2).trans (by
            rw [batchedEpr_none_gate topo tg next hb]; simp only [SlotOp.rawGate] at hW1; omega), fun x hx => ?_⟩
        rw [DistributedStraight.crossQpuMsgs_castFinish] at hx
        rcases hslot x hx with hxW1 | ⟨_, _, _, hcontra, _, _, _⟩ | hxNext
        · exact Or.inl (Finset.mem_union_left _ hxW1)
        · cases hcontra
        · rcases hrec x hxNext with hxW2 | hxImg
          · exact Or.inl (Finset.mem_union_right _ hxW2)
          · right; rw [hmap]; exact hxImg
      | recordGate i v g next =>
        simp only [StraightUnder] at hunder
        set extra := gateExtraMeas topo g
        obtain ⟨W1, mo', hW1, hmo', hslot⟩ := compileSlot_crossQpuMsgs_decomp topo
          (.record (idxMap i) v g) hunder.1
          (compileBatched topo next (cur + extra) (shiftIdxMap extra idxMap))
          measOwners
        have hmo_next : ∀ j : Fin s, mo' (shiftIdxMap extra idxMap j) = some (origOwners j).val := by
          intro j; rw [shiftIdxMap, hmo' (idxMap j), hmo j]
        obtain ⟨W2, hW2, hrec⟩ := ih _ (by simp) next (cur + extra) (shiftIdxMap extra idxMap)
          origOwners mo' hmo_next hunder.2 rfl
        have hmap : mapMsg (batchedIdxMap topo (.recordGate i v g next) cur idxMap) =
            mapMsg (batchedIdxMap topo next (cur + extra) (shiftIdxMap extra idxMap)) := by
          funext y; simp only [mapMsg]
          split_ifs with hy
          · exact Prod.ext (batchedIdxMap_none_recordGate_val topo i v g next cur idxMap hb ⟨y.1, hy⟩) rfl
          · rfl
        refine ⟨W1 ∪ W2, (Finset.card_union_le W1 W2).trans (by
            rw [batchedEpr_none_recordGate topo i v g next hb]; simp only [SlotOp.rawGate] at hW1; omega), fun x hx => ?_⟩
        rw [DistributedStraight.crossQpuMsgs_castFinish] at hx
        rcases hslot x hx with hxW1 | ⟨idx', v', g', heq, hne, _, rfl⟩ | hxNext
        · exact Or.inl (Finset.mem_union_left _ hxW1)
        · cases heq
          right
          rw [hmo i] at hne
          have hne' : origOwners i ≠ topo.owner (gateTarget g) := fun h =>
            hne (congrArg some (congrArg Fin.val h))
          have hmem : (i.val, (topo.owner (gateTarget g)).val) ∈
              straightCrossMsgs topo origOwners (.recordGate i v g next) := by
            simp [straightCrossMsgs, hne']
          refine Finset.mem_image.mpr ⟨(i.val, (topo.owner (gateTarget g)).val),
            List.mem_toFinset.mpr hmem, ?_⟩
          have hi : i.val < e := Nat.lt_of_lt_of_le i.isLt next.cursor_mono
          simp only [mapMsg, hi, ↓reduceDIte]
          have hcl := batchedIdxMap_castLE topo (.recordGate i v g next) cur idxMap i
          exact Prod.ext hcl rfl
        · rcases hrec x hxNext with hxW2 | hxImg
          · exact Or.inl (Finset.mem_union_right _ hxW2)
          · right
            rw [hmap]
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxImg
            refine Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr ?_, rfl⟩
            have hy' := List.mem_toFinset.mp hy
            simp only [straightCrossMsgs]
            split_ifs
            · exact List.mem_cons_of_mem _ hy'
            · exact hy'
      | measure w next =>
        simp only [StraightUnder] at hunder
        let origNext : Fin (s + 1) → Fin topo.numQpus := Fin.lastCases (topo.owner w) origOwners
        let measNext : Fin (cur + 1) → Option Nat := Fin.lastCases (wireOwner? topo.layout w) measOwners
        have hmo_next : ∀ j : Fin (s + 1),
            measNext (extendIdxMap idxMap j) = some (origNext j).val := by
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simp only [origNext, measNext, extendIdxMap, Fin.lastCases_last, topo.wireOwner?_data hunder.1]
          · intro j'
            simp only [origNext, measNext, extendIdxMap, Fin.lastCases_castSucc, hmo j']
        obtain ⟨W, hW, hrec⟩ := ih _ (by simp) next (cur + 1) (extendIdxMap idxMap)
          origNext measNext hmo_next hunder.2 rfl
        have hmap : mapMsg (batchedIdxMap topo (.measure w next) cur idxMap) =
            mapMsg (batchedIdxMap topo next (cur + 1) (extendIdxMap idxMap)) := by
          funext y; simp only [mapMsg]
          split_ifs with hy
          · exact Prod.ext (batchedIdxMap_measure_val topo w next cur idxMap ⟨y.1, hy⟩) rfl
          · rfl
        refine ⟨W, by rw [batchedEpr_measure]; exact hW, fun x hx => ?_⟩
        rw [DistributedStraight.crossQpuMsgs_castFinish] at hx
        simp only [DistributedStraight.crossQpuMsgs] at hx
        rcases hrec x hx with hxW | hxImg
        · exact Or.inl hxW
        · right; rw [hmap]; exact hxImg

/-- Tight compositional cross-QPU classical-bit bound for `compileBatched`:
at most `2` wrapper cbits per batched EPR pair plus the intrinsic cross-QPU cbits of `p`. -/
theorem compileBatched_crossQpuCbits_le {n e : Nat} (topo : DistTopology)
    (p : Straight n 0 e) (hunder : StraightUnder topo.dataLimit p) :
    (compileBatched topo p 0 Fin.elim0).crossQpuCbits topo.layout Fin.elim0 ≤
      2 * batchedEpr topo p + straightCrossCbits topo Fin.elim0 p := by
  classical
  obtain ⟨W, hW, hsub⟩ := compileBatched_crossQpuMsgs_decomp topo p 0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) hunder
  have hcb := DistributedStraight.crossQpuCbits_le_of_subset topo.layout Fin.elim0
    (compileBatched topo p 0 Fin.elim0)
    (W ∪ (straightCrossMsgs topo Fin.elim0 p).toFinset.image
      (mapMsg (batchedIdxMap topo p 0 Fin.elim0)))
    (fun x hx => by
      rcases hsub x hx with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ h2)
  refine hcb.trans ?_
  calc (W ∪ (straightCrossMsgs topo Fin.elim0 p).toFinset.image
            (mapMsg (batchedIdxMap topo p 0 Fin.elim0))).card
      ≤ W.card + ((straightCrossMsgs topo Fin.elim0 p).toFinset.image
            (mapMsg (batchedIdxMap topo p 0 Fin.elim0))).card := Finset.card_union_le _ _
    _ ≤ W.card + (straightCrossMsgs topo Fin.elim0 p).toFinset.card :=
          Nat.add_le_add_left Finset.card_image_le _
    _ = W.card + straightCrossCbits topo Fin.elim0 p := by
          unfold straightCrossCbits; rw [List.card_toFinset]
    _ ≤ 2 * batchedEpr topo p + straightCrossCbits topo Fin.elim0 p :=
          Nat.add_le_add_right hW _

/-- Master generic certificate lifting theorem for the **Shared-Control Cat-State Batched
Distributed Compiler**: compiles ANY verified single-QPU `StraightEntry` onto ANY multi-QPU
`DistTopology` with ZERO T-model overhead, batched entanglement (`≤ numQpus - 1` per burst),
dedicated 2-port communication interfaces, realistic T-synthesis & cross-QPU cbit bounds,
and exact Born-mass preservation (`≥ 99/100`). -/
theorem compileBatchedEntry_certificate (topo : DistTopology) (limits : DistributedLimits)
    (e : StraightEntry) (layout : DecodeLayout) (sBounds : Bounds)
    (hcert : Certificate officialLimits layout e sBounds)
    (hunder : StraightUnder topo.dataLimit e.program)
    (maxPhaseK phase4Bound : Nat)
    (hphaseK : StraightPhaseLe maxPhaseK e.program)
    (hphase4 : StraightPhase4Slots e.program ≤ phase4Bound)
    (maxQpuBound entBound allGatesBound measBound realisticTBound cbitBound : Nat)
    (hpeak : peakQubits topo.layout ≤ maxQpuBound)
    (hent : batchedEpr topo e.program ≤ entBound)
    (hall : e.program.gateSlots + 6 * entBound ≤ allGatesBound)
    (hmeas : e.finalCursor + 2 * entBound ≤ measBound)
    (hrealT : sBounds.tModel + 3 * maxPhaseK * phase4Bound ≤ realisticTBound)
    (hcbit : 2 * entBound + straightCrossCbits topo Fin.elim0 e.program ≤ cbitBound)
    (hgateLim : allGatesBound ≤ limits.gateSlots)
    (hmeasLim : measBound ≤ limits.measurements)
    (htabLim : officialLimits.coefficientRows ≤ limits.coefficientRows)
    (hcandLim : officialLimits.candidateChecks ≤ limits.candidateChecks)
    (hentLim : entBound ≤ limits.entanglement)
    (hqpuLim : topo.numQpus ≤ limits.maxQpus)
    (hmaxqLim : maxQpuBound ≤ limits.maxQubitsPerQpu)
    (hcommLim : 2 ≤ limits.maxCommQubitsPerQpu) :
    DistributedCertificate limits
      (remapBatchedLayout topo e layout)
      (compileBatchedEntry topo e)
      ⟨sBounds.tModel, realisticTBound, allGatesBound, entBound, cbitBound,
       topo.numQpus, topo.dataLimit + 2 * topo.numQpus, maxQpuBound, 2, measBound⟩ := by
  have hslots_eq : (compileBatchedEntry topo e).program.gateSlots =
      e.program.gateSlots + 6 * batchedEpr topo e.program := by
    simp [compileBatchedEntry, DistributedStraight.gateSlots_castFinish, compileBatched_gateSlots]
  have hepr_eq : (compileBatchedEntry topo e).program.eprSlots = batchedEpr topo e.program := by
    simp [compileBatchedEntry, DistributedStraight.eprSlots_castFinish, compileBatched_eprSlots]
  have hcur_eq : (compileBatchedEntry topo e).finalCursor = e.finalCursor + 2 * batchedEpr topo e.program := by
    change batchedMeas topo e.program = _
    simpa using batchedMeas_eq topo e.program
  have hplaced : (compileBatchedEntry topo e).program.Placed topo.layout := by
    simp only [compileBatchedEntry, DistributedStraight.placed_castFinish]
    exact compileBatched_placed topo e.program 0 Fin.elim0 hcert.wellFormed hunder
  have hnetPlaced : (compileBatchedEntry topo e).program.NetworkPlaced topo.layout .allToAll topo.commPorts := by
    apply networkPlaced_allToAll_of_placed topo _ hplaced
    simp only [compileBatchedEntry, eprUsesCommOnly_castFinish]
    exact compileBatched_eprUsesCommOnly topo e.program 0 Fin.elim0
  have hph := compileBatched_phase (K := maxPhaseK) topo e.program 0 Fin.elim0 hphaseK
  refine {
    gateBudget := by rw [hslots_eq]; omega
    recordBudget := by rw [hcur_eq]; omega
    tableBudget := hcert.tableBudget.trans htabLim
    candidateBudget := by
      have hl : (remapBatchedLayout topo e layout).trials.length = layout.trials.length := by
        simp [remapBatchedLayout]
      have hcb0 : (remapBatchedLayout topo e layout).trials.length *
          decoderCandidateLimit (remapBatchedLayout topo e layout).kind (remapBatchedLayout topo e layout).params ≤
          officialLimits.candidateChecks := by
        simpa [remapBatchedLayout, hl] using hcert.candidateBudget
      exact hcb0.trans hcandLim
    entanglementBudget := by rw [hepr_eq]; omega
    qpuBudget := by simpa [compileBatchedEntry, DistTopology.layout_length] using hqpuLim
    maxQubitsBudget := hpeak.trans hmaxqLim
    maxCommBudget := topo.commPorts_peak_le.trans hcommLim
    qpusNonempty := topo.layout_ne_nil
    qpusAllNonempty := topo.layout_all_nonempty
    qpusDisjoint := topo.layout_nodup
    commPortsAligned := by simp [compileBatchedEntry, topo.commPorts_length, topo.layout_length]
    commPortsSubset := topo.commPorts_subset
    placed := hnetPlaced
    commBounds := topo.commPorts_peak_le
    cbitBounds := by
      change ((compileBatched topo e.program 0 Fin.elim0).castFinish (Nat.zero_add _)).crossQpuCbits
        topo.layout Fin.elim0 ≤ cbitBound
      rw [DistributedStraight.crossQpuCbits_castFinish]
      have hcb := compileBatched_crossQpuCbits_le topo e.program hunder
      omega
    resources := fun Q => by
      have horig := hcert.resources Q
      have ht_le : ((compileBatchedEntry topo e).instantiate Q).tCount ≤ sBounds.tModel := by
        simp only [compileBatchedEntry, DistributedEntry.instantiate, DistributedStraight.instantiate_castFinish]
        exact (compileBatched_tCount_le topo e.program 0 Fin.elim0 _ Fin.elim0 Fin.elim0
          (fun i => Fin.elim0 i)).trans horig.2.1
      refine ⟨?_, ?_, ?_, ht_le, ?_, ?_, ?_, ?_⟩
      · simp [distributedResources, compileBatchedEntry, DistTopology.layout_length]
      · simp [distributedResources, compileBatchedEntry, topo.layout_totalQubits]
      · simpa [distributedResources, compileBatchedEntry] using hpeak
      · change ((compileBatchedEntry topo e).instantiate Q).realisticTCount ≤ realisticTBound
        have h1 : ((compileBatchedEntry topo e).instantiate Q).realisticTCount ≤
            ((compileBatchedEntry topo e).instantiate Q).tCount +
              3 * maxPhaseK * DistPhase4Slots (compileBatchedEntry topo e).program :=
          realisticTCount_le_tCount_add_phase4 maxPhaseK (compileBatchedEntry topo e).program
            (by simp only [compileBatchedEntry, distPhaseLe_castFinish]; exact hph.1)
            (readConstant e.coefficients.get Q) Fin.elim0
        have h2 : DistPhase4Slots (compileBatchedEntry topo e).program ≤ phase4Bound := by
          simp only [compileBatchedEntry, distPhase4Slots_castFinish, hph.2]; exact hphase4
        have h3 := Nat.mul_le_mul_left (3 * maxPhaseK) h2
        omega
      · change ((compileBatchedEntry topo e).instantiate Q).allGateCount ≤ allGatesBound
        exact ((compileBatchedEntry topo e).program.allGateCount_le _ _).trans (by rw [hslots_eq]; omega)
      · change ((compileBatchedEntry topo e).program.instantiate _ _).entanglementCount ≤ entBound
        rw [(compileBatchedEntry topo e).program.entanglementCount_eq, hepr_eq]
        exact hent
      · change ((compileBatchedEntry topo e).program.instantiate _ _).measurementCount ≤ measBound
        rw [(compileBatchedEntry topo e).program.measurementCount]
        simp only [Nat.sub_zero, hcur_eq]
        omega
    success := fun Q d hn hd => by
      have hsucc := hcert.success Q d hn hd
      apply hsucc.trans
      apply le_of_eq
      change Instrument.bornMass
          ((e.program.instantiate (readConstant e.coefficients.get Q) Fin.elim0).run.filter
            (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState) =
        Instrument.bornMass
          ((((compileBatched topo e.program 0 Fin.elim0).castFinish (Nat.zero_add _)).instantiate
            (readConstant e.coefficients.get Q) Fin.elim0).run.filter
            (fun b => (verifiedCandidate (remapBatchedLayout topo e layout) Q b.history).isSome))
          (ket zeroBasisState)
      rw [DistributedStraight.instantiate_castFinish]
      have hclean0 : CleanComm topo (ket zeroBasisState) :=
        cleanComm_ket (fun _ _ => rfl)
      have hbm := compileBatched_bornMass topo e.program 0 Fin.elim0 hcert.wellFormed hunder
        (readConstant e.coefficients.get Q) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
        (ket zeroBasisState) hclean0 (fun h => (verifiedCandidate layout Q h).isSome)
      rw [← hbm]
      apply bornMass_filter_congr
      intro b hb
      have hblen : b.history.length = batchedMeas topo e.program := by
        simpa using distributedStraight_history_length
          (compileBatched topo e.program 0 Fin.elim0)
          (readConstant e.coefficients.get Q) Fin.elim0 b hb
      rw [verifiedCandidate_remapBatchedLayout topo e layout Q b.history hblen]
  }

end

end ShorECDLP.Entrant.BatchedCompiler
