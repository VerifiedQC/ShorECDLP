import ShorECDLP.Submission.Entrant.Schedule27
import ShorECDLP.Submission.Entrant.BatchedCompiler
import ShorECDLP.Submission.Entrant.CbitsBounds

/-!
# Partition-Generic Batched Lifting, Barrier, `StraightTransform`, and Unary-Tree Machinery

Standalone, 100% partition-generic lifting library for the Shared-Control Cat-State Batched
Distributed Compiler (`BatchedCompiler`), parameterized over an arbitrary distributed topology
`(topo : DistTopology)` and hub QPU `(q0 : Fin topo.numQpus)`.

Contains:
1. Strong barriers (`IsStrongBarrierGate`, `StartsStrongBarrier`, `EndsStrongBarrier`),
   `IsNonEmpty`, `Straight` append/cast algebra, `batchedEpr_gate_cx_le_add_one`, and
   `batchedEpr_append_of_onQpu_left`.
2. `StraightTransform`: structure-preserving transformations (`id`, `comp`, `reindex`,
   `specializeT`, `trimT`) with barrier-aware `batchedEpr` additivity and burst lifting.
3. `compiledEpr`, `circuitEpr`, `compiledEprNoCCX`, and `NoCCX` helpers for arbitrary `topo`.
4. `compileLower` commutation with `append`/`castFinish`, batched unary-tree (`portOps`) and
   `recordLookupProgram` lifting (`≤ (topo.numQpus - 1) * leaves`), and `clCXWord` burst lifting.
5. Generic `compiledEpr`/barrier/Y-blinding/Fourier/`axisCat` primitive lemmas for arbitrary `topo`.
-/

namespace ShorECDLP.Entrant.BatchedLifting

open Quantum Challenge Distributed Secp256k1
open DistributedCompiler BatchedCompiler
open ShorECDLP.Entrant.CbitsBounds
open ShorECDLP.Entrant.AndGadget
open ShorECDLP.Entrant.ConditionalCatalyst
open ShorECDLP.Entrant.ApproximatePhase34
open ShorECDLP.Entrant.LocalFour
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
open ShorECDLP.Entrant.YBlindingEndToEnd
open ShorECDLP.Entrant.PMFusedWalk
open ShorECDLP.Entrant.LowQPeripherals
open ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.R0Blinding
open ShorECDLP.Entrant.SignWrappedBody
open ShorECDLP.Entrant.Width16Schedule.Specialization
open ShorECDLP.Entrant.Schedule27
open ShorECDLP.Paper2607_13816
open ShorECDLP.Paper2607_13816.ChallengeMigration

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Section 1. Strong Barriers, `IsNonEmpty`, Cast/Append, & On-QPU Helpers -/

/-- A gate is a strong barrier if it is neither `CX` nor `P` (so it survives `trim` AND stops bursts). -/
def IsStrongBarrierGate : Gate → Prop
  | .X _ => True
  | .H _ => True
  | .CCX _ _ _ => True
  | .CX _ _ => False
  | .P _ _ _ => False

/-- Program starts with `.done`, `.measure`, or a non-`CX`, non-`P` gate. -/
def StartsStrongBarrier {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .measure _ _ => True
  | .gate tg _ => IsStrongBarrierGate (templateSlotGate tg)
  | .recordGate _ _ g _ => IsStrongBarrierGate g

/-- Program ends with `.done`, `.measure`, or a non-`CX`, non-`P` gate. -/
def EndsStrongBarrier {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .measure _ .done => True
  | .measure _ next => EndsStrongBarrier next
  | .gate tg .done => IsStrongBarrierGate (templateSlotGate tg)
  | .gate _ next => EndsStrongBarrier next
  | .recordGate _ _ g .done => IsStrongBarrierGate g
  | .recordGate _ _ _ next => EndsStrongBarrier next

/-- Non-empty `Straight` program (not `.done`), well-typed for any `a, b`. -/
def IsNonEmpty {n a b : Nat} : Straight n a b → Prop
  | .done => False
  | _ => True

theorem straight_append_assoc {n a b c d : Nat}
    (p : Straight n a b) (q : Straight n b c) (r : Straight n c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | done => rfl
  | gate _ _ ih => simp [Straight.append, ih]
  | recordGate _ _ _ _ ih => simp [Straight.append, ih]
  | measure _ _ ih => simp [Straight.append, ih]

theorem straight_append_done {n a b : Nat} (p : Straight n a b) :
    p.append .done = p := by
  induction p with
  | done => rfl
  | gate _ _ ih => simp [Straight.append, ih]
  | recordGate _ _ _ _ ih => simp [Straight.append, ih]
  | measure _ _ ih => simp [Straight.append, ih]

theorem castFinish_append_cast {n a b₁ b₂ c : Nat} (h : b₁ = b₂)
    (p : Straight n a b₁) (q : Straight n b₂ c) :
    (castFinish h p).append q = p.append (h.symm ▸ q) := by
  subst h; rfl

theorem isNonEmpty_append_left {n a b c : Nat} (p : Straight n a b) (q : Straight n b c)
    (hp : IsNonEmpty p) : IsNonEmpty (p.append q) := by
  cases p with
  | done => exact hp.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => trivial

theorem isNonEmpty_append_right {n a b c : Nat} (p : Straight n a b) (q : Straight n b c)
    (hq : IsNonEmpty q) : IsNonEmpty (p.append q) := by
  cases p with
  | done => exact hq
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => trivial

theorem isNonEmpty_castFinish {n a b₁ b₂ : Nat} (h : b₁ = b₂) (p : Straight n a b₁)
    (hp : IsNonEmpty p) : IsNonEmpty (castFinish h p) := by subst h; exact hp

theorem isNonEmpty_castStraight {n a b₁ b₂ : Nat} (h : b₁ = b₂) (p : Straight n a b₁)
    (hp : IsNonEmpty p) : IsNonEmpty (castStraight h p) := by subst h; exact hp

theorem startsStrongBarrier_append {n a b c : Nat}
    (p : Straight n a b) (q : Straight n b c)
    (hp : StartsStrongBarrier p) (hne : IsNonEmpty p) :
    StartsStrongBarrier (p.append q) := by
  cases p with
  | done => exact hne.elim
  | gate tg next => exact hp
  | recordGate i v g next => exact hp
  | measure w next => trivial

theorem startsStrongBarrier_castFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : Straight n s e₁) (hp : StartsStrongBarrier p) : StartsStrongBarrier (castFinish h p) := by
  subst h; exact hp

theorem startsStrongBarrier_castStraight {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : Straight n s e₁) (hp : StartsStrongBarrier p) : StartsStrongBarrier (castStraight h p) := by
  subst h; exact hp

theorem startsStrongBarrier_reindex {n m a b : Nat} (f : Fin n → Fin m) (p : Straight n a b)
    (hp : StartsStrongBarrier p) : StartsStrongBarrier (reindexStraight f p) := by
  cases p with
  | done => trivial
  | measure _ _ => trivial
  | recordGate _ _ _ _ => exact hp
  | gate tg _ => cases tg <;> exact hp

theorem endsStrongBarrier_gate_of {n s e : Nat} (tg : TemplateGate n) (p : Straight n s e)
    (hp : EndsStrongBarrier p) (hne : IsNonEmpty p) :
    EndsStrongBarrier (.gate tg p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => exact hp

theorem endsStrongBarrier_recordGate_of {n s e : Nat} (i : Fin s) (v : Bool) (g : Gate)
    (p : Straight n s e) (hp : EndsStrongBarrier p) (hne : IsNonEmpty p) :
    EndsStrongBarrier (.recordGate i v g p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => exact hp

theorem endsStrongBarrier_measure_of {n s e : Nat} (w : Wire) (p : Straight n (s + 1) e)
    (hp : EndsStrongBarrier p) (hne : IsNonEmpty p) :
    EndsStrongBarrier (.measure w p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => simpa [EndsStrongBarrier] using hp

theorem endsStrongBarrier_append {n a b c : Nat}
    (p : Straight n a b) (q : Straight n b c)
    (hq : EndsStrongBarrier q) (hne : IsNonEmpty q) :
    EndsStrongBarrier (p.append q) := by
  induction p with
  | done => exact hq
  | gate tg next ih =>
    exact endsStrongBarrier_gate_of tg (next.append q) (ih q hq hne) (isNonEmpty_append_right next q hne)
  | recordGate i v g next ih =>
    exact endsStrongBarrier_recordGate_of i v g (next.append q) (ih q hq hne) (isNonEmpty_append_right next q hne)
  | measure w next ih =>
    exact endsStrongBarrier_measure_of w (next.append q) (ih q hq hne) (isNonEmpty_append_right next q hne)

theorem endsStrongBarrier_castFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : Straight n s e₁) (hp : EndsStrongBarrier p) : EndsStrongBarrier (castFinish h p) := by
  subst h; exact hp

theorem endsStrongBarrier_castStraight {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : Straight n s e₁) (hp : EndsStrongBarrier p) : EndsStrongBarrier (castStraight h p) := by
  subst h; exact hp

theorem endsBarrier_gate_of {n s e : Nat} (tg : TemplateGate n) (p : Straight n s e)
    (hp : EndsBarrier p) (hne : IsNonEmpty p) :
    EndsBarrier (.gate tg p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => exact hp

theorem endsBarrier_recordGate_of {n s e : Nat} (i : Fin s) (v : Bool) (g : Gate)
    (p : Straight n s e) (hp : EndsBarrier p) (hne : IsNonEmpty p) :
    EndsBarrier (.recordGate i v g p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => exact hp

theorem endsBarrier_measure_of {n s e : Nat} (w : Wire) (p : Straight n (s + 1) e)
    (hp : EndsBarrier p) (hne : IsNonEmpty p) :
    EndsBarrier (.measure w p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => simpa [EndsBarrier] using hp

theorem batchedEpr_castFinish {n s e₁ e₂ : Nat} (topo : DistTopology) (h : e₁ = e₂)
    (p : Straight n s e₁) :
    batchedEpr topo (castFinish h p) = batchedEpr topo p := by
  subst h; rfl

theorem batchedEpr_castStraight {n s e₁ e₂ : Nat} (topo : DistTopology) (h : e₁ = e₂)
    (p : Straight n s e₁) :
    batchedEpr topo (castStraight h p) = batchedEpr topo p := by
  subst h; rfl

/-- Prepending a program `p` whose gates all live on a single QPU `q0` before a continuation `q`
    that does not start with `.recordGate` leaves `batchedEpr` completely unchanged. -/
theorem batchedEpr_append_of_onQpu_left {n a b c : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n a b) (q : Straight n b c)
    (hp : StraightOnQpu topo q0 p) (hq : ∀ i v g r, q ≠ .recordGate i v g r) :
    batchedEpr topo (p.append q) = batchedEpr topo q := by
  induction p with
  | done => rfl
  | measure w next ih =>
    simp only [StraightOnQpu] at hp
    simp only [Straight.append, batchedEpr_measure]
    exact ih q hp hq
  | recordGate i v g next ih =>
    simp only [StraightOnQpu] at hp
    have hg0 : gateEprCost topo g = 0 := gateEprCost_eq_zero_of_same_qpu topo q0 g hp.1
    have hcx : headRemoteCxCtrl topo (.recordGate i v g (next.append q)) = none := by
      cases g with
      | CX c t =>
        have hc : topo.owner c = q0 := hp.1 c (by simp [gateWires])
        have ht : topo.owner t = q0 := hp.1 t (by simp [gateWires])
        simp [headRemoteCxCtrl, hc, ht]
      | _ => rfl
    have hbs : burstStart topo (.recordGate i v g (next.append q)) = none := by
      simp [burstStart, headRemoteMixedCtrl, hcx]
    simp only [Straight.append]
    rw [batchedEpr_none_recordGate topo i v g (next.append q) hbs, hg0, Nat.zero_add]
    exact ih q hp.2 hq
  | gate tg next ih =>
    simp only [StraightOnQpu] at hp
    have hg0 : gateEprCost topo (templateSlotGate tg) = 0 :=
      gateEprCost_eq_zero_of_same_qpu topo q0 (templateSlotGate tg) hp.1
    have hcx : headRemoteCxCtrl topo (.gate tg (next.append q)) = none := by
      cases htg : templateSlotGate tg with
      | CX c t =>
        have hc : topo.owner c = q0 := hp.1 c (by rw [htg]; simp [gateWires])
        have ht : topo.owner t = q0 := hp.1 t (by rw [htg]; simp [gateWires])
        simp [headRemoteCxCtrl, htg, hc, ht]
      | _ => simp [headRemoteCxCtrl, htg]
    have hmx : headRemoteMixedCtrl topo (.gate tg (next.append q)) = none := by
      cases next with
      | done =>
        simp only [Straight.append]
        cases hq_c : q with
        | recordGate i v g r => exact absurd hq_c (hq i v g r)
        | _ => rfl
      | gate _ _ => rfl
      | measure _ _ => rfl
      | recordGate i₁ v₁ g₁ next₁ =>
        simp only [StraightOnQpu] at hp
        cases g₁ with
        | CX s₁ t₁ =>
          cases hnext : next₁.append q with
          | gate tg₂ next₂ =>
            cases next₂ with
            | recordGate i₂ v₂ g₂ next₃ =>
              cases g₂ with
              | CX s₂ t₂ =>
                simp only [Straight.append, hnext, headRemoteMixedCtrl]
                cases htg : templateSlotGate tg with
                | CX ctrl sc =>
                  have hctrl : topo.owner ctrl = q0 := hp.1 ctrl (by rw [htg]; simp [gateWires])
                  have ht1 : topo.owner t₁ = q0 := hp.2.1 t₁ (by simp [gateWires])
                  simp [hctrl, ht1]
                | _ => rfl
              | _ => simp [Straight.append, hnext, headRemoteMixedCtrl]
            | _ => simp [Straight.append, hnext, headRemoteMixedCtrl]
          | _ => simp [Straight.append, hnext, headRemoteMixedCtrl]
        | _ => rfl
    have hbs : burstStart topo (.gate tg (next.append q)) = none := by
      simp [burstStart, hmx, hcx]
    simp only [Straight.append]
    rw [batchedEpr_none_gate topo tg (next.append q) hbs, hg0, Nat.zero_add]
    exact ih q hp.2 hq

theorem straightUnder_of_within {limit n s e : Nat} {p : Straight n s e}
    (h : Within (List.range limit) p) : StraightUnder limit p := by
  induction p with
  | done => unfold StraightUnder; trivial
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [StraightUnder, templateSlotGate]
      exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
    | whenBit r v g =>
      simp only [StraightUnder, templateSlotGate]
      exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
  | recordGate i v g next ih =>
    simp only [StraightUnder]
    exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
  | measure w next ih =>
    simp only [StraightUnder]
    exact ⟨List.mem_range.mp h.1, ih h.2⟩

theorem within_specialize {n m s e : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (ws : List Wire) (p : Straight n s e) (h : Within ws p) :
    Within ws (specialize classify zero p) := by
  induction p with
  | done => simp [specialize, Within]
  | gate tg next ih =>
    cases tg with
    | literal g => exact ⟨h.1, ih h.2⟩
    | whenBit r v g =>
      simp only [specialize, specializeGate]
      cases classify r with
      | inl b =>
        by_cases hbv : b = v
        · simp only [hbv, ↓reduceIte, Within]; exact ⟨h.1, ih h.2⟩
        · simp only [hbv, ↓reduceIte, Within]; exact ⟨h.1, ih h.2⟩
      | inr r' => exact ⟨h.1, ih h.2⟩
  | recordGate i v g next ih => exact ⟨h.1, ih h.2⟩
  | measure w next ih => exact ⟨h.1, ih h.2⟩

/-! ## Section 2. `StraightTransform` -/

/-- Abstract structure-preserving transformation on `Straight` programs, capturing `id`,
    `reindexStraight`, `specialize`, `trim`, and arbitrary compositions thereof. -/
structure StraightTransform (n₁ n₂ : Nat) where
  apply : ∀ {s e : Nat}, Straight n₁ s e → Straight n₂ s e
  mapTG : TemplateGate n₁ → TemplateGate n₂
  mapTG_slot : ∀ tg, templateSlotGate (mapTG tg) = templateSlotGate tg
  mapTG_sameCond : ∀ tg₁ tg₂, templateSameCond tg₁ tg₂ = true →
    templateSameCond (mapTG tg₁) (mapTG tg₂) = true
  apply_done : ∀ {s : Nat}, apply (@Straight.done n₁ s) = .done
  apply_append : ∀ {a b c : Nat} (p : Straight n₁ a b) (q : Straight n₁ b c),
    apply (p.append q) = (apply p).append (apply q)
  apply_gate_nonP : ∀ {s e : Nat} (tg : TemplateGate n₁) (p : Straight n₁ s e),
    (∀ d k w, templateSlotGate tg ≠ .P d k w) → apply (.gate tg p) = .gate (mapTG tg) (apply p)
  apply_recordGate_nonP : ∀ {s e : Nat} (i : Fin s) (v : Bool) (g : Gate) (p : Straight n₁ s e),
    (∀ d k w, g ≠ .P d k w) → apply (.recordGate i v g p) = .recordGate i v g (apply p)
  apply_measure : ∀ {s e : Nat} (w : Wire) (p : Straight n₁ (s + 1) e),
    apply (.measure w p) = .measure w (apply p)
  apply_compiledEpr_le : ∀ {s e : Nat} (topo : DistTopology) (p : Straight n₁ s e),
    compiledEpr topo (apply p) ≤ compiledEpr topo p

namespace StraightTransform

theorem apply_castFinish {n₁ n₂ s e₁ e₂ : Nat} (T : StraightTransform n₁ n₂)
    (h : e₁ = e₂) (p : Straight n₁ s e₁) :
    T.apply (castFinish h p) = castFinish h (T.apply p) := by
  subst h; rfl

theorem apply_castStraight {n₁ n₂ s e₁ e₂ : Nat} (T : StraightTransform n₁ n₂)
    (h : e₁ = e₂) (p : Straight n₁ s e₁) :
    T.apply (castStraight h p) = castStraight h (T.apply p) := by
  subst h; rfl

def id (n : Nat) : StraightTransform n n where
  apply := fun p => p
  mapTG := fun tg => tg
  mapTG_slot _ := rfl
  mapTG_sameCond _ _ h := h
  apply_done := rfl
  apply_append _ _ := rfl
  apply_gate_nonP _ _ _ := rfl
  apply_recordGate_nonP _ _ _ _ _ := rfl
  apply_measure _ _ := rfl
  apply_compiledEpr_le _ _ := le_rfl

def comp {n₁ n₂ n₃ : Nat} (T₂ : StraightTransform n₂ n₃) (T₁ : StraightTransform n₁ n₂) :
    StraightTransform n₁ n₃ where
  apply := fun p => T₂.apply (T₁.apply p)
  mapTG := fun tg => T₂.mapTG (T₁.mapTG tg)
  mapTG_slot tg := by rw [T₂.mapTG_slot, T₁.mapTG_slot]
  mapTG_sameCond tg₁ tg₂ h := T₂.mapTG_sameCond _ _ (T₁.mapTG_sameCond _ _ h)
  apply_done := by intro s; rw [T₁.apply_done, T₂.apply_done]
  apply_append p q := by rw [T₁.apply_append, T₂.apply_append]
  apply_gate_nonP tg p h := by
    rw [T₁.apply_gate_nonP tg p h, T₂.apply_gate_nonP _ _ (by rw [T₁.mapTG_slot]; exact h)]
  apply_recordGate_nonP i v g p h := by
    rw [T₁.apply_recordGate_nonP i v g p h, T₂.apply_recordGate_nonP i v g _ h]
  apply_measure w p := by rw [T₁.apply_measure, T₂.apply_measure]
  apply_compiledEpr_le topo p := (T₂.apply_compiledEpr_le topo _).trans (T₁.apply_compiledEpr_le topo p)

def reindex {n m : Nat} (f : Fin n → Fin m) : StraightTransform n m where
  apply := reindexStraight f
  mapTG := reindexGate f
  mapTG_slot tg := by cases tg <;> rfl
  mapTG_sameCond tg₁ tg₂ h := by
    cases tg₁ with
    | literal _ => cases tg₂ <;> simp [templateSameCond, reindexGate] at h ⊢
    | whenBit r₁ v₁ _ =>
      cases tg₂ with
      | literal _ => simp [templateSameCond] at h
      | whenBit r₂ v₂ _ =>
        simp only [templateSameCond, decide_eq_true_eq] at h
        rcases h with ⟨h1, h2⟩; subst h1; subst h2
        simp [templateSameCond, reindexGate]
  apply_done := rfl
  apply_append p q := by
    induction p with
    | done => rfl
    | gate tg next ih => simp [Straight.append, reindexStraight, ih]
    | recordGate i v g next ih => simp [Straight.append, reindexStraight, ih]
    | measure w next ih => simp [Straight.append, reindexStraight, ih]
  apply_gate_nonP _ _ _ := rfl
  apply_recordGate_nonP _ _ _ _ _ := rfl
  apply_measure _ _ := rfl
  apply_compiledEpr_le topo p := by
    induction p with
    | done => exact le_rfl
    | gate tg next ih =>
      have htg : templateSlotGate (reindexGate f tg) = templateSlotGate tg := by cases tg <;> rfl
      simp only [reindexStraight, compiledEpr, htg]; omega
    | recordGate i v g next ih => simp only [reindexStraight, compiledEpr]; omega
    | measure w next ih => exact ih

def specializeT {n m : Nat} (classify : ConstantBit n → Bool ⊕ ConstantBit m)
    (zero : ConstantBit m) : StraightTransform n m where
  apply := specialize classify zero
  mapTG := specializeGate classify zero
  mapTG_slot tg := by
    cases tg with
    | literal _ => rfl
    | whenBit r v g =>
      simp only [specializeGate]
      cases classify r with
      | inl b => by_cases h : b = v <;> simp [h, templateSlotGate]
      | inr _ => rfl
  mapTG_sameCond tg₁ tg₂ h := by
    cases tg₁ with
    | literal _ => cases tg₂ <;> simp [templateSameCond, specializeGate] at h ⊢
    | whenBit r₁ v₁ g₁ =>
      cases tg₂ with
      | literal _ => simp [templateSameCond] at h
      | whenBit r₂ v₂ g₂ =>
        simp only [templateSameCond, decide_eq_true_eq] at h
        rcases h with ⟨h1, h2⟩; subst h1; subst h2
        simp only [specializeGate]
        cases classify r₁ with
        | inl b => by_cases hbv : b = v₁ <;> simp [hbv, templateSameCond]
        | inr r' => simp [templateSameCond]
  apply_done := rfl
  apply_append p q := by
    induction p with
    | done => rfl
    | gate tg next ih => simp [Straight.append, specialize, ih]
    | recordGate i v g next ih => simp [Straight.append, specialize, ih]
    | measure w next ih => simp [Straight.append, specialize, ih]
  apply_gate_nonP _ _ _ := rfl
  apply_recordGate_nonP _ _ _ _ _ := rfl
  apply_measure _ _ := rfl
  apply_compiledEpr_le topo p := by
    induction p with
    | done => exact le_rfl
    | gate tg next ih =>
      have htg : templateSlotGate (specializeGate classify zero tg) = templateSlotGate tg := by
        cases tg with
        | literal _ => rfl
        | whenBit r v g =>
          simp only [specializeGate]
          cases classify r with
          | inl b => by_cases h : b = v <;> simp [h, templateSlotGate]
          | inr _ => rfl
      simp only [specialize, compiledEpr, htg]; omega
    | recordGate i v g next ih => simp only [specialize, compiledEpr]; omega
    | measure w next ih => exact ih

def trimT (n cutoff : Nat) : StraightTransform n n where
  apply := trim cutoff
  mapTG := fun tg => tg
  mapTG_slot _ := rfl
  mapTG_sameCond _ _ h := h
  apply_done := rfl
  apply_append p q := by
    induction p with
    | done => rfl
    | gate tg next ih =>
      cases tg with
      | literal g => simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
      | whenBit r v g => simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
    | recordGate i v g next ih =>
      simp only [Straight.append, trim]; split_ifs <;> simp [Straight.append, ih]
    | measure w next ih => simp [Straight.append, trim, ih]
  apply_gate_nonP tg p h := by
    cases tg with
    | literal g =>
      cases g with
      | P d k w => exact absurd rfl (h d k w)
      | _ => rfl
    | whenBit r v g =>
      cases g with
      | P d k w => exact absurd rfl (h d k w)
      | _ => rfl
  apply_recordGate_nonP i v g p h := by
    cases g with
    | P d k w => exact absurd rfl (h d k w)
    | _ => rfl
  apply_measure _ _ := rfl
  apply_compiledEpr_le topo p := by
    induction p with
    | done => exact le_rfl
    | gate tg next ih =>
      cases tg with
      | literal g =>
        simp only [trim]; split_ifs
        · exact ih.trans (Nat.le_add_left _ _)
        · simp only [compiledEpr]; omega
      | whenBit r v g =>
        simp only [trim]; split_ifs
        · exact ih.trans (Nat.le_add_left _ _)
        · simp only [compiledEpr]; omega
    | recordGate i v g next ih =>
      simp only [trim]; split_ifs
      · exact ih.trans (Nat.le_add_left _ _)
      · simp only [compiledEpr]; omega
    | measure w next ih => exact ih

theorem batchedEpr_le_compiledEpr {n₁ n₂ s e : Nat} (T : StraightTransform n₁ n₂)
    (topo : DistTopology) (p : Straight n₁ s e) :
    batchedEpr topo (T.apply p) ≤ compiledEpr topo p :=
  (BatchedCompiler.batchedEpr_le_compiledEpr topo (T.apply p)).trans (T.apply_compiledEpr_le topo p)

theorem startsBarrier_of_strong {n₁ n₂ s e : Nat} (T : StraightTransform n₁ n₂)
    (p : Straight n₁ s e) (hp : StartsStrongBarrier p) :
    StartsBarrier (T.apply p) := by
  cases p with
  | done => rw [T.apply_done]; trivial
  | measure w next => rw [T.apply_measure]; trivial
  | gate tg next =>
    have hnonP : ∀ d k w, templateSlotGate tg ≠ .P d k w := by
      intro d k w h; simp [StartsStrongBarrier, h, IsStrongBarrierGate] at hp
    rw [T.apply_gate_nonP tg next hnonP]
    simp only [StartsBarrier, T.mapTG_slot]
    cases h : templateSlotGate tg with
    | CX _ _ => simp [StartsStrongBarrier, h, IsStrongBarrierGate] at hp
    | _ => trivial
  | recordGate i v g next =>
    have hnonP : ∀ d k w, g ≠ .P d k w := by
      intro d k w h; simp [StartsStrongBarrier, h, IsStrongBarrierGate] at hp
    rw [T.apply_recordGate_nonP i v g next hnonP]
    cases g with
    | CX _ _ => simp [StartsStrongBarrier, IsStrongBarrierGate] at hp
    | _ => simp [StartsBarrier]

theorem endsBarrier_of_strong {n₁ n₂ s e : Nat} (T : StraightTransform n₁ n₂)
    (p : Straight n₁ s e) (hp : EndsStrongBarrier p) :
    EndsBarrier (T.apply p) := by
  have happ : ∀ {x y z : Nat} (u : Straight n₂ x y) (v : Straight n₂ y z),
      IsNonEmpty v → EndsBarrier v → IsNonEmpty (u.append v) ∧ EndsBarrier (u.append v) := by
    intro x y z u
    induction u with
    | done => intro v hvne hveb; exact ⟨hvne, hveb⟩
    | gate tg' u' ihu =>
      intro v hvne hveb
      have hrec := ihu v hvne hveb
      exact ⟨trivial, endsBarrier_gate_of tg' (u'.append v) hrec.2 hrec.1⟩
    | recordGate i' v' g' u' ihu =>
      intro v hvne hveb
      have hrec := ihu v hvne hveb
      exact ⟨trivial, endsBarrier_recordGate_of i' v' g' (u'.append v) hrec.2 hrec.1⟩
    | measure w' u' ihu =>
      intro v hvne hveb
      have hrec := ihu v hvne hveb
      exact ⟨trivial, endsBarrier_measure_of w' (u'.append v) hrec.2 hrec.1⟩
  have hgen : ∀ {a b : Nat} (q : Straight n₁ a b), EndsStrongBarrier q →
      (¬ IsNonEmpty q ∧ ¬ IsNonEmpty (T.apply q)) ∨ (IsNonEmpty (T.apply q) ∧ EndsBarrier (T.apply q)) := by
    intro a b q
    induction q with
    | done => intro _; left; rw [T.apply_done]; exact ⟨fun h => h, fun h => h⟩
    | measure w next ih =>
      intro hq
      right
      rw [T.apply_measure]
      refine ⟨trivial, ?_⟩
      cases next with
      | done => rw [T.apply_done]; trivial
      | gate _ _ | recordGate _ _ _ _ | measure _ _ =>
        rcases ih (by simpa [EndsStrongBarrier] using hq) with ⟨h0, _⟩ | ⟨hne, heb⟩
        · exact (h0 trivial).elim
        · exact endsBarrier_measure_of w _ heb hne
    | gate tg next ih =>
      intro hq
      cases next with
      | done =>
        right
        have hnonP : ∀ d k w, templateSlotGate tg ≠ .P d k w := by
          intro d k w h; simp [EndsStrongBarrier, h, IsStrongBarrierGate] at hq
        rw [T.apply_gate_nonP tg .done hnonP, T.apply_done]
        refine ⟨trivial, ?_⟩
        simp only [EndsBarrier, T.mapTG_slot]
        cases h : templateSlotGate tg with
        | CX _ _ => simp [EndsStrongBarrier, h, IsStrongBarrierGate] at hq
        | _ => trivial
      | gate _ _ | recordGate _ _ _ _ | measure _ _ =>
        right
        rcases ih (by simpa [EndsStrongBarrier] using hq) with ⟨h0, _⟩ | ⟨hne, heb⟩
        · exact (h0 trivial).elim
        · have heq : ∀ {s₁ e₁ : Nat} (r : Straight n₁ s₁ e₁),
              Straight.gate tg r = (Straight.gate tg .done).append r := fun _ => rfl
          rw [heq, T.apply_append]
          exact happ _ _ hne heb
    | recordGate i v g next ih =>
      intro hq
      cases next with
      | done =>
        right
        have hnonP : ∀ d k w, g ≠ .P d k w := by
          intro d k w h; simp [EndsStrongBarrier, h, IsStrongBarrierGate] at hq
        rw [T.apply_recordGate_nonP i v g .done hnonP, T.apply_done]
        refine ⟨trivial, ?_⟩
        cases g with
        | CX _ _ => simp [EndsStrongBarrier, IsStrongBarrierGate] at hq
        | _ => simp [EndsBarrier]
      | gate _ _ | recordGate _ _ _ _ | measure _ _ =>
        right
        rcases ih (by simpa [EndsStrongBarrier] using hq) with ⟨h0, _⟩ | ⟨hne, heb⟩
        · exact (h0 trivial).elim
        · have heq : ∀ {e₁ : Nat} (r : Straight n₁ _ e₁),
              Straight.recordGate i v g r = (Straight.recordGate i v g .done).append r := fun _ => rfl
          rw [heq, T.apply_append]
          exact happ _ _ hne heb
  rcases hgen p hp with ⟨_, hnd⟩ | ⟨_, heb⟩
  · cases h : T.apply p with
    | done => trivial
    | _ => rw [h] at hnd; exact (hnd trivial).elim
  · exact heb

theorem batchedEpr_append_of_startsStrong {n₁ n₂ a b c : Nat} (T : StraightTransform n₁ n₂)
    (topo : DistTopology) (p : Straight n₁ a b) (q : Straight n₁ b c)
    (hq : StartsStrongBarrier q) :
    batchedEpr topo (T.apply (p.append q)) =
      batchedEpr topo (T.apply p) + batchedEpr topo (T.apply q) := by
  rw [T.apply_append]
  exact batchedEpr_append_of_startsBarrier topo (T.apply p) (T.apply q) (T.startsBarrier_of_strong q hq)

theorem batchedEpr_append_of_endsStrong {n₁ n₂ a b c : Nat} (T : StraightTransform n₁ n₂)
    (topo : DistTopology) (p : Straight n₁ a b) (q : Straight n₁ b c)
    (hp : EndsStrongBarrier p) :
    batchedEpr topo (T.apply (p.append q)) =
      batchedEpr topo (T.apply p) + batchedEpr topo (T.apply q) := by
  rw [T.apply_append]
  exact batchedEpr_append_of_endsBarrier topo (T.apply p) (T.apply q) (T.endsBarrier_of_strong p hp)

def mapBurstItem {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂) :
    BurstItem n₁ s → BurstItem n₂ s
  | .cx (.template tg) c t => .cx (.template (T.mapTG tg)) c t
  | .cx (.record i v g) c t => .cx (.record i v g) c t
  | .mixed tg₁ tg₂ i v c sc t => .mixed (T.mapTG tg₁) (T.mapTG tg₂) i v c sc t

theorem apply_reconstructBurst {n₁ n₂ s e : Nat} (T : StraightTransform n₁ n₂)
    (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n₁ s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it)
    (tail : Straight n₁ s e) :
    T.apply (reconstructBurst items tail) =
      reconstructBurst (items.map T.mapBurstItem) (T.apply tail) := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    have hvt := hvalid it List.mem_cons_self
    have hih := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
    cases it with
    | cx op c t =>
      rcases hvt with ⟨rfl, hraw, _, _, _⟩
      cases op with
      | template tg =>
        simp only [SlotOp.rawGate] at hraw
        simp only [reconstructBurst, List.map_cons, mapBurstItem]
        rw [T.apply_gate_nonP tg _ (by rw [hraw]; intro _ _ _ h; cases h), hih]
      | record i v g =>
        simp only [SlotOp.rawGate] at hraw; subst g
        simp only [reconstructBurst, List.map_cons, mapBurstItem]
        rw [T.apply_recordGate_nonP i v (.CX c t) _ (by intro _ _ _ h; cases h), hih]
    | mixed tg₁ tg₂ i v c sc t =>
      rcases hvt with ⟨rfl, h1, h2, _, _, _, _, _, _, _, _⟩
      simp only [reconstructBurst, List.map_cons, mapBurstItem]
      rw [T.apply_gate_nonP tg₁ _ (by rw [h1]; intro _ _ _ h; cases h),
          T.apply_recordGate_nonP i v (.CX sc t) _ (by intro _ _ _ h; cases h),
          T.apply_gate_nonP tg₂ _ (by rw [h2]; intro _ _ _ h; cases h),
          T.apply_recordGate_nonP i v (.CX sc t) _ (by intro _ _ _ h; cases h), hih]

theorem mapBurstItem_valid {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂)
    (topo : DistTopology) (ctrl : Wire)
    (items : List (BurstItem n₁ s)) (hvalid : ∀ it ∈ items, BurstItemValid topo ctrl it) :
    ∀ it ∈ items.map T.mapBurstItem, BurstItemValid topo ctrl it := by
  intro it hit
  obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
  have hv0 := hvalid it₀ hit₀
  cases it₀ with
  | cx op c t =>
    rcases hv0 with ⟨rfl, hraw, h1, h2, h3⟩
    cases op with
    | template tg => exact ⟨rfl, by simpa [SlotOp.rawGate, T.mapTG_slot] using hraw, h1, h2, h3⟩
    | record i v g => exact ⟨rfl, hraw, h1, h2, h3⟩
  | mixed tg₁ tg₂ i v c sc t =>
    rcases hv0 with ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨rfl, by rw [T.mapTG_slot, h1], by rw [T.mapTG_slot, h2],
      T.mapTG_sameCond _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩

end StraightTransform

/-! ## Section 3. `compiledEpr`, `circuitEpr`, `compiledEprNoCCX`, & `NoCCX` Helpers -/

theorem gateEprCost_eq_zero_of_owner {topo : DistTopology} {q : Fin topo.numQpus}
    {g : Gate} (hg : ∀ w ∈ gateWires g, topo.owner w = q) :
    gateEprCost topo g = 0 :=
  gateEprCost_eq_zero_of_same_qpu topo q g hg

theorem compiledEpr_eq_zero_of_within_qpu {n s e : Nat} (topo : DistTopology)
    (q : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q)
    (p : Straight n s e) (hp : Within ws p) :
    compiledEpr topo p = 0 := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      have hg := gateEprCost_eq_zero_of_owner (fun w hw => hq w (hp.1 hw))
      simp only [compiledEpr, templateSlotGate, hg, Nat.zero_add]; exact ih hp.2
    | whenBit _ _ g =>
      have hg := gateEprCost_eq_zero_of_owner (fun w hw => hq w (hp.1 hw))
      simp only [compiledEpr, templateSlotGate, hg, Nat.zero_add]; exact ih hp.2
  | recordGate i v g next ih =>
    have hg := gateEprCost_eq_zero_of_owner (fun w hw => hq w (hp.1 hw))
    simp only [compiledEpr, hg, Nat.zero_add]; exact ih hp.2
  | measure w next ih => exact ih hp.2

theorem compiledEpr_eq_zero_of_straightWires_qpu {n s e : Nat} (topo : DistTopology)
    (q : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q)
    (p : Straight n s e) (hp : ChallengeMigration.straightWires p ⊆ ws) :
    compiledEpr topo p = 0 :=
  compiledEpr_eq_zero_of_within_qpu topo q ws hq p (LocalFour.within_of_straightWires _ _ hp)

theorem compiledEpr_castFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    compiledEpr topo (castFinish h p) = compiledEpr topo p := by
  subst h; rfl

theorem compiledEpr_castStraight {n s e₁ e₂ : Nat} (topo : DistTopology)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    compiledEpr topo (castStraight h p) = compiledEpr topo p := by
  subst h; rfl

def circuitEpr (topo : DistTopology) (gs : Circuit) : Nat :=
  (gs.map (gateEprCost topo)).sum

theorem circuitEpr_append (topo : DistTopology) (c₁ c₂ : Circuit) :
    circuitEpr topo (c₁ ++ c₂) = circuitEpr topo c₁ + circuitEpr topo c₂ := by
  simp [circuitEpr, List.map_append, List.sum_append]

theorem circuitEpr_le_two_mul_length (topo : DistTopology) (c : Circuit) :
    circuitEpr topo c ≤ 2 * c.length := by
  induction c with
  | nil => simp [circuitEpr]
  | cons g gs ih =>
    have hg : gateEprCost topo g ≤ 2 := by
      cases g <;> simp [gateEprCost] <;> split_ifs <;> omega
    simp only [circuitEpr, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem circuitEpr_eq_zero_of_wires_qpu (topo : DistTopology) (q : Fin topo.numQpus)
    (S : List Wire) (hS : ∀ w ∈ S, topo.owner w = q) (c : Circuit) (hc : circuitWires c ⊆ S) :
    circuitEpr topo c = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [circuitEpr, List.map_cons, List.sum_cons]
    have hg : gateEprCost topo g = 0 :=
      gateEprCost_eq_zero_of_owner (topo := topo) (q := q) (fun w hw =>
        hS w (hc (List.mem_flatMap.mpr ⟨g, List.mem_cons_self, hw⟩)))
    rw [hg, Nat.zero_add]
    exact ih (fun w hw => hc (by
      rcases List.mem_flatMap.mp hw with ⟨g', hg', hw'⟩
      exact List.mem_flatMap.mpr ⟨g', List.mem_cons_of_mem _ hg', hw'⟩))

theorem compiledEpr_literals {n s e : Nat} (topo : DistTopology)
    (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (AndGadget.literals gs next) = circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [AndGadget.literals, circuitEpr]
  | cons g gs ih =>
    simp only [AndGadget.literals, List.foldr_cons, compiledEpr, templateSlotGate, circuitEpr,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem compiledEpr_whenLiterals {n s e : Nat} (topo : DistTopology)
    (r : ConstantBit n) (v : Bool) (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.whenLiterals r v gs next) =
      circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [ConditionalCatalyst.whenLiterals, circuitEpr]
  | cons g gs ih =>
    simp only [ConditionalCatalyst.whenLiterals, List.foldr_cons, compiledEpr, templateSlotGate,
      circuitEpr, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem compiledEpr_recordLiterals {n s e : Nat} (topo : DistTopology)
    (i : Fin s) (v : Bool) (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.recordLiterals i v gs next) =
      circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [ConditionalCatalyst.recordLiterals, circuitEpr]
  | cons g gs ih =>
    simp only [ConditionalCatalyst.recordLiterals, List.foldr_cons, compiledEpr, circuitEpr,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem compiledEpr_literalProgram {n s : Nat} (topo : DistTopology) (gs : Circuit) :
    compiledEpr topo (literalProgram (n := n) (s := s) gs) = circuitEpr topo gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gateEprCost topo g + compiledEpr topo (literalProgram gs) =
      gateEprCost topo g + circuitEpr topo gs
    rw [ih]

theorem circuitEpr_kick_same_owner (topo : DistTopology) {t q : Wire}
    (h : topo.owner t = topo.owner q) :
    circuitEpr topo (Catalyst.kick t q) = 0 := by
  simp [Catalyst.kick, controlledZ, circuitEpr, gateEprCost, h]

theorem circuitEpr_kick_le (topo : DistTopology) (t q : Wire) :
    circuitEpr topo (Catalyst.kick t q) ≤ 2 := by
  simp only [Catalyst.kick, controlledZ, circuitEpr, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gateEprCost]
  split_ifs <;> omega

theorem circuitEpr_inverseKick_le (topo : DistTopology) (t q : Wire) :
    circuitEpr topo (ConditionalCatalyst.inverseKick t q) ≤ 2 := by
  simp only [ConditionalCatalyst.inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint,
    Gate.adjoint, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
    List.map_append, List.map_cons, List.map_nil, circuitEpr, List.sum_append, List.sum_cons,
    List.sum_nil, gateEprCost]
  split_ifs <;> omega

theorem circuitEpr_replacement_le (topo : DistTopology) (y : Wire) (g : Gate) :
    circuitEpr topo (ConditionalCatalyst.replacement y g) ≤
      gateEprCost topo g + 2 * ConditionalCatalyst.phaseTwoGate g := by
  cases g with
  | X _ | H _ | CX _ _ | CCX _ _ _ =>
    simp [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, circuitEpr, gateEprCost]
  | P dir k t =>
    match dir, k with
    | .forward, 2 =>
      have h := circuitEpr_kick_le topo t y
      simp only [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, gateEprCost]; omega
    | .inverse, 2 =>
      have h := circuitEpr_inverseKick_le topo t y
      simp only [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, gateEprCost]; omega
    | .forward, 0 | .forward, 1 | .forward, (_ + 3)
    | .inverse, 0 | .inverse, 1 | .inverse, (_ + 3) =>
      simp [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, circuitEpr, gateEprCost]

theorem compiledEpr_conditionalCatalyst_le {n s e : Nat} (topo : DistTopology)
    (y : Wire) (p : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.compile y p) ≤
      compiledEpr topo p + 2 * ConditionalCatalyst.phaseTwos p := by
  induction p with
  | done => simp [ConditionalCatalyst.compile, compiledEpr, ConditionalCatalyst.phaseTwos]
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [ConditionalCatalyst.compile, compiledEpr_literals, compiledEpr, templateSlotGate,
        ConditionalCatalyst.phaseTwos]
      have h := circuitEpr_replacement_le topo y g; omega
    | whenBit r v g =>
      simp only [ConditionalCatalyst.compile, compiledEpr_whenLiterals, compiledEpr, templateSlotGate,
        ConditionalCatalyst.phaseTwos]
      have h := circuitEpr_replacement_le topo y g; omega
  | recordGate i v g next ih =>
    simp only [ConditionalCatalyst.compile, compiledEpr_recordLiterals, compiledEpr,
      ConditionalCatalyst.phaseTwos]
    have h := circuitEpr_replacement_le topo y g; omega
  | measure w next ih =>
    simpa only [ConditionalCatalyst.compile, compiledEpr, ConditionalCatalyst.phaseTwos] using ih

theorem gateEprCost_cx_le (topo : DistTopology) (c t : Wire) :
    gateEprCost topo (.CX c t) ≤ 1 := by
  simp only [gateEprCost]; split_ifs <;> omega

/-- Gate EPR cost ignoring `CCX` (since `AndGadget.lower` replaces every literal `CCX` with `toffoliPrefix`). -/
def gateEprNoCCX (topo : DistTopology) : Gate → Nat
  | .CCX _ _ _ => 0
  | g => gateEprCost topo g

/-- Compiled EPR of a `Straight` program ignoring literal `CCX` gates. -/
def compiledEprNoCCX {n s e : Nat} (topo : DistTopology) : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) next => gateEprNoCCX topo g + compiledEprNoCCX topo next
  | .gate (.whenBit _ _ g) next => gateEprCost topo g + compiledEprNoCCX topo next
  | .recordGate _ _ g next => gateEprCost topo g + compiledEprNoCCX topo next
  | .measure _ next => compiledEprNoCCX topo next

theorem compiledEpr_cc_toffoliPrefix_same_qy_le {n s e : Nat} (topo : DistTopology)
    (a b t q y : Wire) (hqy : topo.owner q = topo.owner y) (next : Straight n (s + 1) e) :
    compiledEpr topo (ConditionalCatalyst.compile y (AndGadget.toffoliPrefix a b t q next)) ≤
      10 + compiledEpr topo (ConditionalCatalyst.compile y next) := by
  have hcc_lits : ∀ (gs : Circuit) (nxt : Straight n s e),
      compiledEpr topo (ConditionalCatalyst.compile y (AndGadget.literals gs nxt)) =
        (gs.map (fun g => circuitEpr topo (ConditionalCatalyst.replacement y g))).sum +
          compiledEpr topo (ConditionalCatalyst.compile y nxt) := by
    intro gs nxt
    induction gs with
    | nil => simp [AndGadget.literals]
    | cons g gs ih =>
      unfold AndGadget.literals at ih ⊢
      simp only [List.foldr_cons, ConditionalCatalyst.compile, List.map_cons, List.sum_cons]
      rw [compiledEpr_literals, ih]; omega
  unfold AndGadget.toffoliPrefix
  rw [hcc_lits]
  have h0 : ∀ w, circuitEpr topo (ConditionalCatalyst.replacement y (.H w)) = 0 := fun _ => rfl
  have h1 : ∀ w, circuitEpr topo (ConditionalCatalyst.replacement y (.P .forward 3 w)) = 0 := fun _ => rfl
  have h2 : ∀ w, circuitEpr topo (ConditionalCatalyst.replacement y (.P .inverse 3 w)) = 0 := fun _ => rfl
  have h3 : circuitEpr topo (ConditionalCatalyst.replacement y (.P .forward 2 q)) = 0 := by
    simpa [ConditionalCatalyst.replacement] using circuitEpr_kick_same_owner topo hqy
  simp only [AndGadget.andCompute, AndGadget.parityPhase, AndGadget.xorPhase,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, h1, h2, h3, ConditionalCatalyst.compile, compiledEpr_literals, compiledEpr_recordLiterals,
    compiledEpr, ConditionalCatalyst.replacement, circuitEpr, Nat.add_zero, Nat.zero_add]
  have ha := gateEprCost_cx_le topo a q
  have hb := gateEprCost_cx_le topo b q
  have hqt := gateEprCost_cx_le topo q t
  have hab := gateEprCost_cx_le topo a b
  have hHb : gateEprCost topo (.H b) = 0 := rfl
  have hHq : gateEprCost topo (.H q) = 0 := rfl
  have hP1 : gateEprCost topo (.P .forward 3 q) = 0 := rfl
  have hP2 : gateEprCost topo (.P .inverse 3 q) = 0 := rfl
  have hkick : (List.map (gateEprCost topo) (Catalyst.kick q y)).sum = 0 :=
    circuitEpr_kick_same_owner topo hqy
  rw [hHb, hHq, hP1, hP2, hkick]
  omega

/-- Tight `compileLower` bound when `topo.owner q = topo.owner y` and `residue p = 0`:
    every literal `CCX` contributes at most `10` EPR because `Catalyst.kick q y` is `0` EPR. -/
theorem compiledEpr_compileLower_same_qy_le {n oldStart oldFinish : Nat} (topo : DistTopology)
    (q y : Wire) (hqy : topo.owner q = topo.owner y)
    (p : Straight n oldStart oldFinish) (hres : AndGadget.residue p = 0) :
    ∀ (start : Nat) (recs : Fin oldStart → Fin start),
      compiledEpr topo (compileLower q y p start recs).program ≤
        compiledEprNoCCX topo p + 10 * AndGadget.added p := by
  induction p with
  | done => intro _ _; simp [compileLower, AndGadget.lower, ConditionalCatalyst.compile, compiledEpr]
  | gate tg next ih =>
    intro start recs
    cases tg with
    | literal g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hres
      cases g with
      | CCX a b t =>
        unfold compileLower; dsimp only [AndGadget.lower]
        have h1 := compiledEpr_cc_toffoliPrefix_same_qy_le topo a b t q y hqy
          (AndGadget.lower q next (start + 1) (fun i => (recs i).castSucc)).program
        have h2 := ih hres.2 (start + 1) (fun i => (recs i).castSucc)
        unfold compileLower at h2; dsimp only at h2
        simp only [compiledEprNoCCX, gateEprNoCCX, AndGadget.added]
        omega
      | X _ | H _ | CX _ _ =>
        unfold compileLower; dsimp only [AndGadget.lower, ConditionalCatalyst.compile]
        rw [compiledEpr_literals]
        have h2 := ih hres.2 start recs
        unfold compileLower at h2; dsimp only at h2
        simp only [ConditionalCatalyst.replacement, circuitEpr, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, compiledEprNoCCX, gateEprNoCCX, AndGadget.added]
        omega
      | P dir k w =>
        have hnk : k ≠ 2 := by intro hk; subst hk; simp [primitivePhaseCost] at hres
        unfold compileLower; dsimp only [AndGadget.lower, ConditionalCatalyst.compile]
        rw [compiledEpr_literals]
        have hrep : circuitEpr topo (ConditionalCatalyst.replacement y (.P dir k w)) = 0 := by
          cases dir <;> match k with
            | 2 => exact absurd rfl hnk
            | 0 | 1 | _ + 3 => rfl
        have h2 := ih hres.2 start recs
        unfold compileLower at h2; dsimp only at h2
        simp only [hrep, compiledEprNoCCX, gateEprNoCCX, AndGadget.added]; omega
    | whenBit r v g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hres
      have hrep : circuitEpr topo (ConditionalCatalyst.replacement y g) = gateEprCost topo g := by
        cases g with
        | P dir k w => simp [tCost] at hres
        | _ => simp [ConditionalCatalyst.replacement, circuitEpr]
      unfold compileLower; dsimp only [AndGadget.lower, ConditionalCatalyst.compile]
      rw [compiledEpr_whenLiterals, hrep]
      have h2 := ih hres.2 start recs
      unfold compileLower at h2; dsimp only at h2
      simp only [compiledEprNoCCX, AndGadget.added]; omega
  | recordGate i v g next ih =>
    intro start recs
    simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hres
    have hrep : circuitEpr topo (ConditionalCatalyst.replacement y g) = gateEprCost topo g := by
      cases g with
      | P dir k w => simp [tCost] at hres
      | _ => simp [ConditionalCatalyst.replacement, circuitEpr]
    unfold compileLower; dsimp only [AndGadget.lower, ConditionalCatalyst.compile]
    rw [compiledEpr_recordLiterals, hrep]
    have h2 := ih hres.2 start recs
    unfold compileLower at h2; dsimp only at h2
    simp only [compiledEprNoCCX, AndGadget.added]; omega
  | measure w next ih =>
    intro start recs
    unfold compileLower; dsimp only [AndGadget.lower, ConditionalCatalyst.compile, compiledEpr]
    have h2 := ih hres (start + 1) (Fin.lastCases (Fin.last start) (fun i => (recs i).castSucc))
    unfold compileLower at h2; dsimp only at h2
    exact h2

/-- Tight EPR of `Bridge.translate (literalT P)`: `≤ 1 * gateSlots P`. -/
theorem compiledEprNoCCX_literalT_le {n : Nat} (topo : DistTopology) (P : ECDSAAdd.Program) :
    ∀ k, compiledEprNoCCX topo (Bridge.translate (WEX.literalT (n := n) P) k) +
        AndGadget.added (Bridge.translate (WEX.literalT (n := n) P) k) ≤
      ECDSAAdd.Challenge.gateSlots P := by
  have hcf : ∀ {s e₁ e₂ : Nat} (h : e₁ = e₂) (p : Straight n s e₁),
      compiledEprNoCCX topo (NaiveChallenge.castFinish h p) = compiledEprNoCCX topo p ∧
      AndGadget.added (NaiveChallenge.castFinish h p) = AndGadget.added p := by
    rintro _ _ _ rfl _; exact ⟨rfl, rfl⟩
  have hrecGates : ∀ {s e : Nat} (r : Fin s) (v : Bool) (gs : Circuit) (nxt : Straight n s e),
      compiledEprNoCCX topo (Bridge.recordGates r v gs nxt) =
        circuitEpr topo gs + compiledEprNoCCX topo nxt ∧
      AndGadget.added (Bridge.recordGates r v gs nxt) = AndGadget.added nxt := by
    intro s e r v gs nxt
    induction gs with
    | nil => simp [Bridge.recordGates, circuitEpr]
    | cons g gs ih =>
      simp only [Bridge.recordGates, compiledEprNoCCX, AndGadget.added, circuitEpr,
        List.map_cons, List.sum_cons] at ih ⊢
      exact ⟨by rw [ih.1]; omega, ih.2⟩
  have hcorrs : ∀ (cs : List ECDSAAdd.Correction), circuitEpr topo (Bridge.corrsCircuit cs) ≤ cs.length := by
    intro cs
    induction cs with
    | nil => simp [Bridge.corrsCircuit, circuitEpr]
    | cons c cs ih =>
      simp only [Bridge.corrsCircuit, List.flatMap_cons, circuitEpr_append, List.length_cons] at ih ⊢
      have hc : circuitEpr topo (Bridge.corrCircuit c) ≤ 1 := by
        cases c with
        | Z a => simp [Bridge.corrCircuit, pauliZ, circuitEpr, gateEprCost]
        | CZ a b =>
          simp only [Bridge.corrCircuit]
          split_ifs
          · simp [pauliZ, circuitEpr, gateEprCost]
          · simp only [controlledZ, circuitEpr, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, gateEprCost, Nat.add_zero, Nat.zero_add]
            split_ifs <;> omega
      omega
  induction P with
  | nil =>
    intro k
    simp [WEX.literalT, Bridge.translate, (hcf _ _).1, (hcf _ _).2, compiledEprNoCCX, AndGadget.added,
      ECDSAAdd.Challenge.gateSlots]
  | cons instr rest ih =>
    intro k
    have hih := ih (k + (Bridge.TInstr.lit (n := n) instr).meas)
    simp only [WEX.literalT] at hih
    cases instr with
    | X a =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        compiledEprNoCCX, gateEprNoCCX, gateEprCost, AndGadget.added,
        (hcf _ _).1, (hcf _ _).2, ECDSAAdd.Challenge.gateSlots, List.map_cons, List.sum_cons,
        ECDSAAdd.Challenge.instructionSlots, Bridge.TInstr.meas, Nat.add_zero] at hih ⊢
      omega
    | CX a b =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        compiledEprNoCCX, gateEprNoCCX, AndGadget.added,
        (hcf _ _).1, (hcf _ _).2, ECDSAAdd.Challenge.gateSlots, List.map_cons, List.sum_cons,
        ECDSAAdd.Challenge.instructionSlots, Bridge.TInstr.meas, Nat.add_zero] at hih ⊢
      have hcx := gateEprCost_cx_le topo a b; omega
    | CCX a b c =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        compiledEprNoCCX, gateEprNoCCX, AndGadget.added,
        (hcf _ _).1, (hcf _ _).2, ECDSAAdd.Challenge.gateSlots, List.map_cons, List.sum_cons,
        ECDSAAdd.Challenge.instructionSlots, Bridge.TInstr.meas, Nat.add_zero] at hih ⊢
      omega
    | measureX w c₀ c₁ =>
      simp only [WEX.literalT, List.map_cons, Bridge.translate, Bridge.TInstr.step,
        compiledEprNoCCX, AndGadget.added, (hrecGates _ _ _ _).1, (hrecGates _ _ _ _).2,
        (hcf _ _).1, (hcf _ _).2, ECDSAAdd.Challenge.gateSlots, List.map_cons, List.sum_cons,
        ECDSAAdd.Challenge.instructionSlots, Bridge.TInstr.meas] at hih ⊢
      have h0 := hcorrs c₀
      have h1 := hcorrs c₁
      omega

/-- A `Straight` program with no `CCX` gates has `compiledEpr topo p ≤ p.gateSlots`. -/
def NoCCX {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .gate tg next => (∀ a b c, templateSlotGate tg ≠ .CCX a b c) ∧ NoCCX next
  | .recordGate _ _ g next => (∀ a b c, g ≠ .CCX a b c) ∧ NoCCX next
  | .measure _ next => NoCCX next

theorem compiledEpr_le_gateSlots_of_noCCX {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (h : NoCCX p) :
    compiledEpr topo p ≤ p.gateSlots := by
  induction p with
  | done => exact le_rfl
  | gate tg next ih =>
    have hg : gateEprCost topo (templateSlotGate tg) ≤ 1 := by
      cases ht : templateSlotGate tg with
      | CCX a b c => exact absurd ht (h.1 a b c)
      | CX a b => exact gateEprCost_cx_le topo a b
      | _ => simp [gateEprCost]
    have hrec := ih h.2
    simp only [compiledEpr, Straight.gateSlots]; omega
  | recordGate i v g next ih =>
    have hg : gateEprCost topo g ≤ 1 := by
      cases g with
      | CCX a b c => exact absurd rfl (h.1 a b c)
      | CX a b => exact gateEprCost_cx_le topo a b
      | _ => simp [gateEprCost]
    have hrec := ih h.2
    simp only [compiledEpr, Straight.gateSlots]; omega
  | measure _ next ih => exact ih h

theorem noCCX_append {n a b c : Nat} (p : Straight n a b) (q : Straight n b c) :
    NoCCX p → NoCCX q → NoCCX (p.append q) := by
  induction p with
  | done => intro _ hq; exact hq
  | gate _ _ ih => intro hp hq; exact ⟨hp.1, ih q hp.2 hq⟩
  | recordGate _ _ _ _ ih => intro hp hq; exact ⟨hp.1, ih q hp.2 hq⟩
  | measure _ _ ih => intro hp hq; exact ih q hp hq

theorem noCCX_castFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂) (p : Straight n s e₁)
    (hp : NoCCX p) : NoCCX (castFinish h p) := by subst h; exact hp

theorem noCCX_castStraight {n s e₁ e₂ : Nat} (h : e₁ = e₂) (p : Straight n s e₁)
    (hp : NoCCX p) : NoCCX (castStraight h p) := by subst h; exact hp

theorem noCCX_literals {n s e : Nat} (gs : Circuit) (next : Straight n s e)
    (hgs : ∀ g ∈ gs, ∀ a b c, g ≠ .CCX a b c) (hn : NoCCX next) :
    NoCCX (AndGadget.literals gs next) := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))⟩

theorem noCCX_whenLiterals {n s e : Nat} (r : ConstantBit n) (v : Bool)
    (gs : Circuit) (next : Straight n s e)
    (hgs : ∀ g ∈ gs, ∀ a b c, g ≠ .CCX a b c) (hn : NoCCX next) :
    NoCCX (ConditionalCatalyst.whenLiterals r v gs next) := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))⟩

theorem noCCX_recordLiterals {n s e : Nat} (i : Fin s) (v : Bool)
    (gs : Circuit) (next : Straight n s e)
    (hgs : ∀ g ∈ gs, ∀ a b c, g ≠ .CCX a b c) (hn : NoCCX next) :
    NoCCX (ConditionalCatalyst.recordLiterals i v gs next) := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))⟩

theorem noCCX_andGadget_lower {n oldStart oldFinish : Nat} (q : Wire)
    (p : Straight n oldStart oldFinish) (hres : AndGadget.residue p = 0) :
    ∀ (start : Nat) (recs : Fin oldStart → Fin start),
      NoCCX (AndGadget.lower q p start recs).program := by
  induction p with
  | done => intro _ _; trivial
  | gate tg next ih =>
    intro start recs
    cases tg with
    | literal g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hres
      cases g with
      | CCX a b t =>
        dsimp only [AndGadget.lower]
        unfold AndGadget.toffoliPrefix
        apply noCCX_literals
        · intro g hg a' b' c' hccx
          simp only [AndGadget.andCompute, AndGadget.parityPhase, AndGadget.xorPhase,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hccx
        · exact ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ h; cases h), (by intro _ _ _ h; cases h),
            ih hres.2 _ _⟩
      | X _ | H _ | P _ _ _ | CX _ _ =>
        exact ⟨(by intro _ _ _ h; cases h), ih hres.2 _ _⟩
    | whenBit r v g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hres
      have hnc : ∀ a b c, g ≠ .CCX a b c := by intro a b c h; subst h; simp [tCost] at hres
      exact ⟨hnc, ih hres.2 _ _⟩
  | recordGate i v g next ih =>
    intro start recs
    simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hres
    have hnc : ∀ a b c, g ≠ .CCX a b c := by intro a b c h; subst h; simp [tCost] at hres
    exact ⟨hnc, ih hres.2 _ _⟩
  | measure w next ih =>
    intro start recs
    exact ih hres _ _

theorem noCCX_conditionalCatalyst {n s e : Nat} (y : Wire) (p : Straight n s e)
    (hp : NoCCX p) : NoCCX (ConditionalCatalyst.compile y p) := by
  have hrep : ∀ g, (∀ a b c, g ≠ .CCX a b c) →
      ∀ g' ∈ ConditionalCatalyst.replacement y g, ∀ a b c, g' ≠ .CCX a b c := by
    intro g hg g' hg' a b c hccx
    cases g with
    | CCX a' b' c' => exact hg a' b' c' rfl
    | X _ | H _ | CX _ _ =>
      simp only [ConditionalCatalyst.replacement, List.mem_singleton] at hg'
      subst hg'; cases hccx
    | P dir k t =>
      match dir, k with
      | .forward, 2 =>
        simp only [ConditionalCatalyst.replacement, Catalyst.kick, controlledZ,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl <;> cases hccx
      | .inverse, 2 =>
        simp only [ConditionalCatalyst.replacement, ConditionalCatalyst.inverseKick,
          Catalyst.kick, controlledZ, Circuit.adjoint, Gate.adjoint, List.cons_append,
          List.nil_append, List.reverse_cons, List.reverse_nil, List.map_append, List.map_cons,
          List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg'
        rcases hg' with rfl | rfl | rfl | rfl <;> cases hccx
      | .forward, 0 | .forward, 1 | .forward, (_ + 3)
      | .inverse, 0 | .inverse, 1 | .inverse, (_ + 3) =>
        simp only [ConditionalCatalyst.replacement, List.mem_singleton] at hg'
        subst hg'; cases hccx
  induction p with
  | done => trivial
  | gate tg next ih =>
    cases tg with
    | literal g => exact noCCX_literals _ _ (hrep g hp.1) (ih hp.2)
    | whenBit r v g => exact noCCX_whenLiterals r v _ _ (hrep g hp.1) (ih hp.2)
  | recordGate i v g next ih =>
    exact noCCX_recordLiterals i v _ _ (hrep g hp.1) (ih hp.2)
  | measure _ next ih => exact ih hp

theorem noCCX_compileLower {n oldStart oldFinish : Nat} (q y : Wire)
    (p : Straight n oldStart oldFinish) (hres : AndGadget.residue p = 0)
    (start : Nat) (recs : Fin oldStart → Fin start) :
    NoCCX (compileLower q y p start recs).program :=
  noCCX_conditionalCatalyst y _ (noCCX_andGadget_lower q p hres start recs)

theorem noCCX_compileProg {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program) :
    NoCCX (CatProg.compileProg (n := n) (start := start) q y P).prog :=
  noCCX_compileLower q y _ (WEXCredit.literal_residue _ 0) start Fin.elim0

theorem noCCX_clLoadWord {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    NoCCX (clLoadWord (n := n) ws v) := by
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨(by intro _ _ _ h; cases h), ih _⟩

theorem noCCX_clCXWord {n s : Nat} (c : Wire) (ws : List Wire) (v : ClVec ws.length s) :
    NoCCX (clCXWord (n := n) c ws v) := by
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨(by intro _ _ _ h; cases h), ih _⟩

theorem noCCX_clZGate {n s : Nat} (r : Fin s) (w : Wire) :
    NoCCX (clZGate (n := n) r w) :=
  ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ h; cases h), (by intro _ _ _ h; cases h), trivial⟩

theorem noCCX_sampleUniformBits {n : Nat} (w : Wire) (m : Nat) :
    ∀ s, NoCCX (sampleUniformBits (n := n) w m s) := by
  induction m with
  | zero => intro _; trivial
  | succ m ih =>
    intro s; unfold sampleUniformBits
    exact noCCX_castFinish _ _ (ih (s + 1))

theorem noCCX_unaryIterSome {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, NoCCX (leaf cur hle c idx)) :
    ∀ (c : Wire) (addrs ancs : List Wire) (base s : Nat) (hle : s0 ≤ s),
      NoCCX (unaryIterSome q y leaf c addrs ancs base s hle) := by
  intro c addrs
  induction addrs generalizing c with
  | nil => intro _ _ _ _; exact noCCX_castStraight _ _ (hleaf _ _ _ _)
  | cons a rest ih =>
    intro ancs base s hle
    cases ancs with
    | nil => exact noCCX_sampleUniformBits c _ s
    | cons t ancs =>
      unfold unaryIterSome
      apply noCCX_castStraight
      refine noCCX_append _ _ (noCCX_append _ _ (noCCX_append _ _ ?_ ?_) ?_) ?_
      · refine ⟨(by intro _ _ _ h; cases h), ?_⟩
        unfold andFwd
        split_ifs
        · trivial
        · apply noCCX_castStraight; exact noCCX_compileProg q y _
      · exact ih t ancs base (s + 1) (by omega)
      · exact ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ h; cases h),
          ih t ancs (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)⟩
      · unfold andUncomp
        apply noCCX_castStraight
        have hrg : ∀ {s' e' : Nat} (r : Fin s') (v : Bool) (gs : Circuit) (nxt : Straight n s' e'),
            (∀ g ∈ gs, ∀ a' b' c', g ≠ .CCX a' b' c') → NoCCX nxt → NoCCX (Bridge.recordGates r v gs nxt) := by
          intro s' e' r v gs nxt hgs hnxt
          induction gs with
          | nil => exact hnxt
          | cons g gs ihg => exact ⟨hgs g List.mem_cons_self, ihg (fun x hx => hgs x (List.mem_cons_of_mem _ hx))⟩
        dsimp only [CatProg.noT, mkAndUncompProg, ECDSAAdd.Baselines.normalizeProgram,
          ECDSAAdd.Baselines.normalizeInstr, WEX.literalT, List.map, Bridge.translate, Bridge.TInstr.step]
        apply hrg _ _ _ _ (by intro g hg; simp [Bridge.corrsCircuit] at hg)
        apply hrg _ _ _ _ (by
          intro g hg a' b' c' hccx
          simp only [Bridge.corrsCircuit, ECDSAAdd.Baselines.normalizeCorrection, List.map_cons,
            List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bridge.corrCircuit] at hg
          by_cases hca : c = a
          · simp only [hca, ↓reduceIte, Bridge.corrCircuit, pauliZ, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> cases hccx
          · simp only [hca, ↓reduceIte, Bridge.corrCircuit, controlledZ, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> cases hccx)
        have hncf : ∀ {s' e₁' e₂' : Nat} (h : e₁' = e₂') (p : Straight n s' e₁'),
            NoCCX p → NoCCX (NaiveChallenge.castFinish h p) := by rintro _ _ _ rfl _ hp; exact hp
        apply hncf; apply hncf; trivial

theorem noCCX_unaryIterRoot {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, NoCCX (leaf cur hle c idx))
    (a : Wire) (rest ancs : List Wire) (s : Nat) (hle : s0 ≤ s) :
    NoCCX (unaryIterRoot q y leaf a rest ancs s hle) := by
  unfold unaryIterRoot
  apply noCCX_castStraight
  exact noCCX_append _ _ ⟨(by intro _ _ _ h; cases h), noCCX_unaryIterSome q y leaf hleaf a rest ancs 0 s hle⟩
    ⟨(by intro _ _ _ h; cases h), noCCX_unaryIterSome q y leaf hleaf a rest ancs (2 ^ rest.length) _ (by omega)⟩

/-! ## Section 4. `compileLower` Commutation & Partition-Generic Batched Unary-Tree / `recordLookup` Lifting -/

theorem literals_append {n a b c : Nat} (gs : Circuit)
    (p : Straight n a b) (q : Straight n b c) :
    (AndGadget.literals gs p).append q = AndGadget.literals gs (p.append q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [AndGadget.literals, List.foldr_cons, Straight.append]; exact congrArg _ ih

theorem whenLiterals_append {n a b c : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n a b) (q : Straight n b c) :
    (ConditionalCatalyst.whenLiterals r v gs p).append q =
      ConditionalCatalyst.whenLiterals r v gs (p.append q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [ConditionalCatalyst.whenLiterals, List.foldr_cons, Straight.append]; exact congrArg _ ih

theorem recordLiterals_append {n a b c : Nat} (i : Fin a) (v : Bool) (gs : Circuit)
    (p : Straight n a b) (q : Straight n b c) :
    (ConditionalCatalyst.recordLiterals i v gs p).append q =
      ConditionalCatalyst.recordLiterals i v gs (p.append q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [ConditionalCatalyst.recordLiterals, List.foldr_cons, Straight.append]; exact congrArg _ ih

theorem conditionalCatalyst_append {n a b c : Nat} (y : Wire)
    (p : Straight n a b) (q : Straight n b c) :
    ConditionalCatalyst.compile y (p.append q) =
      (ConditionalCatalyst.compile y p).append (ConditionalCatalyst.compile y q) := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g => simp [Straight.append, ConditionalCatalyst.compile, literals_append, ih]
    | whenBit r v g => simp [Straight.append, ConditionalCatalyst.compile, whenLiterals_append, ih]
  | recordGate i v g next ih =>
    simp [Straight.append, ConditionalCatalyst.compile, recordLiterals_append, ih]
  | measure w next ih =>
    simp [Straight.append, ConditionalCatalyst.compile, Straight.append, ih]

theorem toffoliPrefix_append {n a b c : Nat} (x y t q : Wire)
    (p : Straight n (a + 1) b) (r : Straight n b c) :
    (AndGadget.toffoliPrefix x y t q p).append r = AndGadget.toffoliPrefix x y t q (p.append r) := by
  unfold AndGadget.toffoliPrefix
  rw [literals_append]
  rfl

theorem andGadget_lower_append {n a b c : Nat} (scratch : Wire)
    (p : Straight n a b) (q : Straight n b c) :
    ∀ (start : Nat) (recs : Fin a → Fin start),
      ∃ hfin : (AndGadget.lower scratch (p.append q) start recs).finish =
          (AndGadget.lower scratch q (AndGadget.lower scratch p start recs).finish
            (AndGadget.lower scratch p start recs).records).finish,
        (AndGadget.lower scratch (p.append q) start recs).program =
          castFinish hfin.symm ((AndGadget.lower scratch p start recs).program.append
            (AndGadget.lower scratch q (AndGadget.lower scratch p start recs).finish
              (AndGadget.lower scratch p start recs).records).program) := by
  induction p with
  | done => intro start recs; exact ⟨rfl, rfl⟩
  | gate tg next ih =>
    intro start recs
    cases tg with
    | literal g =>
      cases g with
      | CCX x y t =>
        obtain ⟨hf, hp⟩ := ih q (start + 1) (fun i => (recs i).castSucc)
        refine ⟨hf, ?_⟩
        simp only [Straight.append, AndGadget.lower, toffoliPrefix_append]
        rw [hp]
        have hcf : ∀ {e₁ e₂ : Nat} (h : e₁ = e₂) (u : Straight n (start + 1) e₁),
            AndGadget.toffoliPrefix x y t scratch (castFinish h u) =
            castFinish h (AndGadget.toffoliPrefix x y t scratch u) := by rintro _ _ rfl _; rfl
        exact hcf hf.symm _
      | X _ | H _ | P _ _ _ | CX _ _ =>
        obtain ⟨hf, hp⟩ := ih q start recs
        refine ⟨hf, ?_⟩
        simp only [Straight.append, AndGadget.lower]
        rw [hp]
        have hcf : ∀ {e₁ e₂ : Nat} (h : e₁ = e₂) (g' : TemplateGate n) (u : Straight n start e₁),
            Straight.gate g' (castFinish h u) = castFinish h (Straight.gate g' u) := by rintro _ _ rfl _ _; rfl
        exact hcf hf.symm _ _
    | whenBit r v g =>
      obtain ⟨hf, hp⟩ := ih q start recs
      refine ⟨hf, ?_⟩
      simp only [Straight.append, AndGadget.lower]
      rw [hp]
      have hcf : ∀ {e₁ e₂ : Nat} (h : e₁ = e₂) (g' : TemplateGate n) (u : Straight n start e₁),
          Straight.gate g' (castFinish h u) = castFinish h (Straight.gate g' u) := by rintro _ _ rfl _ _; rfl
      exact hcf hf.symm _ _
  | recordGate i v g next ih =>
    intro start recs
    obtain ⟨hf, hp⟩ := ih q start recs
    refine ⟨hf, ?_⟩
    simp only [Straight.append, AndGadget.lower]
    rw [hp]
    have hcf : ∀ {e₁ e₂ : Nat} (h : e₁ = e₂) (u : Straight n start e₁),
        Straight.recordGate (recs i) v g (castFinish h u) =
        castFinish h (Straight.recordGate (recs i) v g u) := by rintro _ _ rfl _; rfl
    exact hcf hf.symm _
  | measure w next ih =>
    intro start recs
    obtain ⟨hf, hp⟩ := ih q (start + 1) (Fin.lastCases (Fin.last start) (fun i => (recs i).castSucc))
    refine ⟨hf, ?_⟩
    simp only [Straight.append, AndGadget.lower]
    rw [hp]
    have hcf : ∀ {e₁ e₂ : Nat} (h : e₁ = e₂) (u : Straight n (start + 1) e₁),
        Straight.measure w (castFinish h u) = castFinish h (Straight.measure w u) := by rintro _ _ rfl _; rfl
    exact hcf hf.symm _

theorem conditionalCatalyst_castFinish {n s e₁ e₂ : Nat} (y : Wire)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    ConditionalCatalyst.compile y (castFinish h p) = castFinish h (ConditionalCatalyst.compile y p) := by
  subst h; rfl

theorem compileLower_append {n a b c : Nat} (q y : Wire)
    (p : Straight n a b) (r : Straight n b c) (start : Nat) (recs : Fin a → Fin start) :
    ∃ hfin : (compileLower q y (p.append r) start recs).finish =
        (compileLower q y r (compileLower q y p start recs).finish
          (compileLower q y p start recs).records).finish,
      (compileLower q y (p.append r) start recs).program =
        castFinish hfin.symm ((compileLower q y p start recs).program.append
          (compileLower q y r (compileLower q y p start recs).finish
            (compileLower q y p start recs).records).program) := by
  obtain ⟨hf, hp⟩ := andGadget_lower_append q p r start recs
  refine ⟨hf, ?_⟩
  unfold compileLower
  dsimp only
  rw [hp, conditionalCatalyst_castFinish, conditionalCatalyst_append]

theorem compileLower_castFinish {n a b₁ b₂ : Nat} (q y : Wire) (h : b₁ = b₂)
    (p : Straight n a b₁) (start : Nat) (recs : Fin a → Fin start) :
    ∃ hfin : (compileLower q y (castFinish h p) start recs).finish =
        (compileLower q y p start recs).finish,
      (compileLower q y (castFinish h p) start recs).program =
        castFinish hfin.symm (compileLower q y p start recs).program := by
  subst h; exact ⟨rfl, rfl⟩

theorem compileLower_naiveCastFinish {n a b₁ b₂ : Nat} (q y : Wire) (h : b₁ = b₂)
    (p : Straight n a b₁) (start : Nat) (recs : Fin a → Fin start) :
    ∃ hfin : (compileLower q y (NaiveChallenge.castFinish h p) start recs).finish =
        (compileLower q y p start recs).finish,
      (compileLower q y (NaiveChallenge.castFinish h p) start recs).program =
        castFinish hfin.symm (compileLower q y p start recs).program := by
  subst h; exact ⟨rfl, rfl⟩

/-- `compileLower q y` on `literalProgram (computeZeroAnd root bit path)` starts with `X bit`,
    ends with `X bit`, and has `0` EPR on `topo` whenever `{q, y, root, bit, path}` all lie on `q0`. -/
theorem compileLower_computeZeroAnd_props {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y : Wire) (hq0 : topo.owner q = q0) (hy0 : topo.owner y = q0)
    (root bit path : Wire)
    (hroot : topo.owner root = q0) (hbit : topo.owner bit = q0) (hpath : topo.owner path = q0)
    (start : Nat) (recs : Fin s → Fin start) :
    let r := compileLower (n := n) q y (literalProgram (computeZeroAnd root bit path)) start recs
    StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧
    compiledEpr topo r.program = 0 := by
  simp only [computeZeroAnd, literalProgram, gateProgram, compileLower, AndGadget.lower,
    ConditionalCatalyst.compile, AndGadget.literals, List.map, List.foldr,
    ConditionalCatalyst.replacement, AndGadget.toffoliPrefix, AndGadget.andCompute,
    AndGadget.parityPhase, AndGadget.xorPhase, List.cons_append, List.nil_append,
    Catalyst.kick, controlledZ, StartsStrongBarrier, EndsStrongBarrier,
    IsStrongBarrierGate, templateSlotGate]
  refine ⟨trivial, trivial, ?_⟩
  simp [compiledEpr, ConditionalCatalyst.recordLiterals, List.foldr, templateSlotGate, gateEprCost,
    hq0, hy0, hroot, hbit, hpath]

/-- `compileLower q y` on `literalProgram [.X w]` is `.gate (.literal (.X w)) .done`. -/
theorem compileLower_litX {n s : Nat} (q y w : Wire) (start : Nat) (recs : Fin s → Fin start) :
    (compileLower (n := n) q y (literalProgram [.X w]) start recs).program =
      castFinish rfl (.gate (.literal (.X w)) .done) := rfl

theorem compiledEpr_compileLower_litX {n s : Nat} (topo : DistTopology) (q y w : Wire)
    (start : Nat) (recs : Fin s → Fin start) :
    compiledEpr topo (compileLower (n := n) q y (literalProgram [.X w]) start recs).program = 0 :=
  rfl

/-- `compileLower q y` on `literalProgram [.CX a b]` is `.gate (.literal (.CX a b)) .done`. -/
theorem compileLower_litCX {n s : Nat} (q y a b : Wire) (start : Nat) (recs : Fin s → Fin start) :
    (compileLower (n := n) q y (literalProgram [.CX a b]) start recs).program =
      castFinish rfl (.gate (.literal (.CX a b)) .done) := rfl

/-- `compileLower q y` on `andEraseProgram` starts with `.measure` and has `0` EPR on `topo`
    whenever `a` and `b` lie on `q0`. -/
theorem compileLower_andErase_props {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y a b t : Wire) (ha : topo.owner a = q0) (hb : topo.owner b = q0)
    (start : Nat) (recs : Fin s → Fin start) :
    let r := compileLower (n := n) q y (andEraseProgram n s a b t) start recs
    StartsStrongBarrier r.program ∧ compiledEpr topo r.program = 0 := by
  dsimp only [andEraseProgram, recordGates, controlledZ, compileLower, AndGadget.lower,
    ConditionalCatalyst.compile, ConditionalCatalyst.recordLiterals, List.foldr,
    ConditionalCatalyst.replacement]
  refine ⟨trivial, ?_⟩
  simp [compiledEpr, gateEprCost, ha, hb]

/-- `compileLower q y` on `gateProgram (portLeaf ports addr ctrl)` is a pure valid `CX` burst
    of template gates for any `topo : DistTopology`. -/
theorem compileLower_portLeaf_burst {n s : Nat} (topo : DistTopology) (q y : Wire)
    (ports : List (WEX.LookupPort n)) (addr : Nat) (ctrl : Wire)
    (hctrl : ctrl < topo.dataLimit)
    (hports : ∀ p ∈ ports, p.target < topo.dataLimit ∧ p.target ≠ ctrl)
    (start : Nat) (recs : Fin s → Fin start) :
    ∃ items : List (BurstItem n start),
      (∀ it ∈ items, BurstItemValid topo ctrl it) ∧
      (∀ it ∈ items, ∃ tg c t, it = .cx (.template tg) c t) ∧
      ∃ hfin : (compileLower q y (gateProgram (WEX.portLeaf ports addr ctrl)) start recs).finish = start,
        (compileLower q y (gateProgram (WEX.portLeaf ports addr ctrl)) start recs).program =
          castFinish hfin.symm (reconstructBurst items .done) := by
  induction ports with
  | nil => exact ⟨[], (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl⟩
  | cons p ps ih =>
    have hp := hports p List.mem_cons_self
    obtain ⟨items, hval, htm, hf, hprog⟩ := ih (fun x hx => hports x (List.mem_cons_of_mem _ hx))
    let it0 : BurstItem n start := .cx (.template (.whenBit (p.ref addr) p.value (.CX ctrl p.target))) ctrl p.target
    refine ⟨it0 :: items, ?_, ?_, hf, ?_⟩
    · intro it hit
      rcases List.mem_cons.mp hit with rfl | hm
      · exact ⟨rfl, rfl, hp.2.symm, hctrl, hp.1⟩
      · exact hval it hm
    · intro it hit
      rcases List.mem_cons.mp hit with rfl | hm
      · exact ⟨_, _, _, rfl⟩
      · exact htm it hm
    · change (compileLower q y
        (.gate (.whenBit (p.ref addr) p.value (.CX ctrl p.target)) (gateProgram (WEX.portLeaf ps addr ctrl)))
        start recs).program = _
      unfold compileLower at hprog ⊢
      dsimp only [AndGadget.lower, ConditionalCatalyst.compile, ConditionalCatalyst.replacement,
        ConditionalCatalyst.whenLiterals, List.foldr] at hprog ⊢
      rw [hprog]
      have hcf : ∀ {e₁ e₂ : Nat} (h : e₁ = e₂) (tg' : TemplateGate n) (u : Straight n start e₁),
          Straight.gate tg' (castFinish h u) = castFinish h (Straight.gate tg' u) := by rintro _ _ rfl _ _; rfl
      exact hcf hf.symm _ _

theorem lookupProgram_append {n₁ : Nat} (ops₁ ops₂ : List (LookupOp n₁)) :
    ∀ (s : Nat),
      lookupProgram n₁ (ops₁ ++ ops₂) s =
        castFinish (by rw [lookupMeasurements_append]; omega)
          ((lookupProgram n₁ ops₁ s).append (lookupProgram n₁ ops₂ (s + lookupMeasurements ops₁))) := by
  induction ops₁ with
  | nil =>
    intro s
    simp only [List.nil_append, lookupProgram, lookupMeasurements, Straight.append, Nat.add_zero]
    rfl
  | cons op ops₁ ih =>
    intro s
    cases op with
    | gates gs =>
      simp only [List.cons_append, lookupProgram, lookupMeasurements]
      rw [ih s]
      have hcf_r : ∀ {a' b' c₁ c₂ : Nat} (hc : c₁ = c₂) (u : Straight n₁ a' b') (v : Straight n₁ b' c₁),
          u.append (castFinish hc v) = castFinish hc (u.append v) := by rintro _ _ _ _ rfl _ _; rfl
      rw [hcf_r, ← straight_append_assoc]
    | erase a b t =>
      simp only [List.cons_append, lookupProgram, lookupMeasurements]
      rw [ih (s + 1)]
      have hcf_r : ∀ {a' b' c₁ c₂ : Nat} (hc : c₁ = c₂) (u : Straight n₁ a' b') (v : Straight n₁ b' c₁),
          u.append (castFinish hc v) = castFinish hc (u.append v) := by rintro _ _ _ _ rfl _ _; rfl
      have hcf_cf : ∀ {a' c₁ c₂ c₃ : Nat} (h1 : c₁ = c₂) (h2 : c₂ = c₃) (u : Straight n₁ a' c₁),
          castFinish h2 (castFinish h1 u) = castFinish (h1.trans h2) u := by rintro _ _ _ _ rfl rfl _; rfl
      rw [hcf_r, hcf_cf, ← straight_append_assoc]
      have hgen : ∀ (m1 m2 : Nat) (hm : m1 = m2)
          (u : Straight n₁ s m1)
          (h1 : m1 + lookupMeasurements ops₂ = s + lookupMeasurements (LookupOp.erase a b t :: (ops₁ ++ ops₂)))
          (h2 : m2 + lookupMeasurements ops₂ = s + lookupMeasurements (LookupOp.erase a b t :: (ops₁ ++ ops₂))),
          castFinish h1 (u.append (lookupProgram n₁ ops₂ m1)) =
          castFinish h2 ((castFinish hm u).append (lookupProgram n₁ ops₂ m2)) := by
        rintro m1 _ rfl u h1 h2; rfl
      exact hgen (s + 1 + lookupMeasurements ops₁) (s + (1 + lookupMeasurements ops₁)) (by omega)
        ((andEraseProgram n₁ s a b t).append (lookupProgram n₁ ops₁ (s + 1))) _ _

/-- Partition-generic batched EPR bound for `compileLower q y` on a `unaryLookupOps (portLeaf ports)`
    tree under ANY `T : StraightTransform` and ANY non-`recordGate` continuation `tail`. -/
private theorem batchedEpr_compileLower_unaryLookup_aux {n₁ n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y : Wire) (hq0 : topo.owner q = q0) (hy0 : topo.owner y = q0)
    (T : StraightTransform n₁ n₂)
    (ports : List (WEX.LookupPort n₁)) (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hl : tree.Layout root paths)
    (hroot_lt : root < topo.dataLimit) (hroot : topo.owner root = q0)
    (hpaths_lt : ∀ w ∈ paths, w < topo.dataLimit) (hpaths : ∀ w ∈ paths, topo.owner w = q0)
    (hidx : ∀ w ∈ tree.indexWires, topo.owner w = q0)
    (hports_lt : ∀ p ∈ ports, p.target < topo.dataLimit)
    (hdisj : ∀ p ∈ ports, p.target ≠ root ∧ p.target ∉ paths) :
    ∀ {e : Nat} (s start : Nat) (recs : Fin s → Fin start)
      (tail : Straight n₁ (compileLower q y
        (lookupProgram n₁ (unaryLookupOps (WEX.portLeaf ports) tree root paths) s) start recs).finish e),
      (∀ i v g r, T.apply tail ≠ .recordGate i v g r) →
      (splitBurst topo root (T.apply tail) = ([], T.apply tail)) →
      batchedEpr topo (T.apply ((compileLower q y
        (lookupProgram n₁ (unaryLookupOps (WEX.portLeaf ports) tree root paths) s) start recs).program.append tail)) ≤
      (topo.numQpus - 1) * tree.leaves + batchedEpr topo (T.apply tail) ∧
      (∀ i v g r, T.apply ((compileLower q y
        (lookupProgram n₁ (unaryLookupOps (WEX.portLeaf ports) tree root paths) s) start recs).program.append tail) ≠
        .recordGate i v g r) := by
  induction hl with
  | leaf label root paths _ =>
    intro e s start recs tail htail_notrec htail_stop
    revert tail htail_notrec htail_stop
    simp only [unaryLookupOps, lookupProgram, UnaryActionTree.leaves, Nat.mul_one]
    rw [straight_append_done]
    intro tail htail_notrec htail_stop
    obtain ⟨items, hval, htm, hfin, hprog⟩ := compileLower_portLeaf_burst topo q y ports label root hroot_lt
      (fun p hp => ⟨hports_lt p hp, (hdisj p hp).1⟩) start recs
    rw [hprog, castFinish_append_cast, ← reconstructBurst_append,
        T.apply_reconstructBurst topo root items hval]
    have htr_epr : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        batchedEpr topo (T.apply (h ▸ u)) = batchedEpr topo (T.apply u) := by rintro _ _ rfl _; rfl
    have htr_stop : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        splitBurst topo root (T.apply u) = ([], T.apply u) →
        splitBurst topo root (T.apply (h ▸ u)) = ([], T.apply (h ▸ u)) := by rintro _ _ rfl _ hs; exact hs
    have htr_nr : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        (∀ i v g r, T.apply u ≠ .recordGate i v g r) →
        (∀ i v g r, T.apply (h ▸ u) ≠ .recordGate i v g r) := by rintro _ _ rfl _ hn; exact hn
    have hbm := batchedEpr_reconstructBurst_le_of_stop topo root (items.map T.mapBurstItem)
      (T.mapBurstItem_valid topo root items hval) (T.apply (hfin.symm.symm ▸ tail))
      (htr_stop hfin.symm.symm tail htail_stop) (htr_nr hfin.symm.symm tail htail_notrec)
    rw [htr_epr hfin.symm.symm tail] at hbm
    refine ⟨hbm, ?_⟩
    cases items with
    | nil => exact htr_nr hfin.symm.symm tail htail_notrec
    | cons it rest =>
      obtain ⟨tg, c, t, rfl⟩ := htm it List.mem_cons_self
      simp [List.map_cons, StraightTransform.mapBurstItem, reconstructBurst]
  | node bit root path zero one rest hnd _ _ ihz iho =>
    intro e s start recs tail htail_notrec _
    have hbit : topo.owner bit = q0 := hidx bit (by simp [UnaryActionTree.indexWires])
    have hpath_lt : path < topo.dataLimit := hpaths_lt path List.mem_cons_self
    have hpath : topo.owner path = q0 := hpaths path List.mem_cons_self
    have hrest_lt : ∀ w ∈ rest, w < topo.dataLimit := fun w hw => hpaths_lt w (List.mem_cons_of_mem _ hw)
    have hrest : ∀ w ∈ rest, topo.owner w = q0 := fun w hw => hpaths w (List.mem_cons_of_mem _ hw)
    have hidxZ : ∀ w ∈ zero.indexWires, topo.owner w = q0 := fun w hw => hidx w (by simp [UnaryActionTree.indexWires, hw])
    have hidxO : ∀ w ∈ one.indexWires, topo.owner w = q0 := fun w hw => hidx w (by simp [UnaryActionTree.indexWires, hw])
    have hdisjP : ∀ p ∈ ports, p.target ≠ path ∧ p.target ∉ rest := fun p hp => by
      have hnp := (hdisj p hp).2
      exact ⟨fun h => hnp (h ▸ List.mem_cons_self), fun h => hnp (List.mem_cons_of_mem _ h)⟩
    have hrp_ne : root ≠ path := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro h; exact h1 (h ▸ List.mem_append_right _ List.mem_cons_self)
    have hops_eq : unaryLookupOps (WEX.portLeaf ports) (.node bit zero one) root (path :: rest) =
        [ordinaryOp (computeZeroAnd root bit path)] ++
        (unaryLookupOps (WEX.portLeaf ports) zero path rest ++
          ([ordinaryOp [.CX root path]] ++
            (unaryLookupOps (WEX.portLeaf ports) one path rest ++
              ([ordinaryOp [.CX root path]] ++
                [ordinaryOp [.X bit], .erase root bit path, ordinaryOp [.X bit]])))) := by
      simp [unaryLookupOps, List.append_assoc]
    have hsplit : ∀ {e' : Nat} (l₁ l₂ : List (LookupOp n₁)) (s₀ st₀ : Nat) (rc₀ : Fin s₀ → Fin st₀)
        (t : Straight n₁ (compileLower q y (lookupProgram n₁ (l₁ ++ l₂) s₀) st₀ rc₀).finish e'),
        ∃ (r1 : Lowered n₁ (s₀ + lookupMeasurements l₁) st₀)
          (r2 : Lowered n₁ (s₀ + lookupMeasurements l₁ + lookupMeasurements l₂) r1.finish)
          (hf : (compileLower q y (lookupProgram n₁ (l₁ ++ l₂) s₀) st₀ rc₀).finish = r2.finish),
          r1 = compileLower q y (lookupProgram n₁ l₁ s₀) st₀ rc₀ ∧
          r2 = compileLower q y (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁)) r1.finish r1.records ∧
          (compileLower q y (lookupProgram n₁ (l₁ ++ l₂) s₀) st₀ rc₀).program.append t =
            r1.program.append (r2.program.append (hf ▸ t)) := by
      intro e' l₁ l₂ s₀ st₀ rc₀ t
      have hlp := lookupProgram_append l₁ l₂ s₀
      have hlen_eq : s₀ + lookupMeasurements l₁ + lookupMeasurements l₂ = s₀ + lookupMeasurements (l₁ ++ l₂) := by
        rw [lookupMeasurements_append]; omega
      obtain ⟨hf1, hp1⟩ := compileLower_castFinish q y hlen_eq
        ((lookupProgram n₁ l₁ s₀).append (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁))) st₀ rc₀
      obtain ⟨hf2, hp2⟩ := compileLower_append q y
        (lookupProgram n₁ l₁ s₀) (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁)) st₀ rc₀
      have hEq1 : compileLower q y (lookupProgram n₁ (l₁ ++ l₂) s₀) st₀ rc₀ =
          compileLower q y (castFinish hlen_eq
            ((lookupProgram n₁ l₁ s₀).append (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁)))) st₀ rc₀ := by
        rw [hlp]
      refine ⟨compileLower q y (lookupProgram n₁ l₁ s₀) st₀ rc₀,
              compileLower q y (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁))
                (compileLower q y (lookupProgram n₁ l₁ s₀) st₀ rc₀).finish
                (compileLower q y (lookupProgram n₁ l₁ s₀) st₀ rc₀).records,
              (congrArg Lowered.finish hEq1).trans (hf1.trans hf2), rfl, rfl, ?_⟩
      generalize_proofs hcomb
      revert hcomb t
      rw [hEq1]
      intro t hcomb
      rw [hp1, hp2, castFinish_append_cast, castFinish_append_cast, straight_append_assoc]
      have hcast_eq : ∀ {b₀ b₁ b₂ : Nat} (h1 : b₀ = b₁) (h2 : b₁ = b₂) (h12 : b₀ = b₂)
          (u : Straight n₁ b₀ e'), h2 ▸ (h1 ▸ u) = h12 ▸ u := by rintro _ _ _ rfl rfl _ _; rfl
      rw [hcast_eq _ _ hcomb t]
    have hord_eq : ∀ (gs : Circuit) (s₀ : Nat),
        lookupProgram n₁ ([ordinaryOp gs]) s₀ = literalProgram gs := by
      intro gs s₀
      simp only [lookupProgram, ordinaryOp, straight_append_done]
      rfl
    revert tail htail_notrec
    rw [hops_eq]
    intro tail _ _
    obtain ⟨rA, rRest1, hf1, hrA, hrRest1, hprog1⟩ := hsplit _ _ s start recs tail
    rw [hprog1]; subst hrRest1
    obtain ⟨rZ, rRest2, hf2, hrZ, hrRest2, hprog2⟩ := hsplit _ _ _ rA.finish rA.records (hf1 ▸ tail)
    rw [hprog2]; subst hrRest2
    obtain ⟨rC1, rRest3, hf3, hrC1, hrRest3, hprog3⟩ := hsplit _ _ _ rZ.finish rZ.records (hf2 ▸ hf1 ▸ tail)
    rw [hprog3]; subst hrRest3
    obtain ⟨rO, rRest4, hf4, hrO, hrRest4, hprog4⟩ := hsplit _ _ _ rC1.finish rC1.records (hf3 ▸ hf2 ▸ hf1 ▸ tail)
    rw [hprog4]; subst hrRest4
    obtain ⟨rC2, rE, hf5, hrC2, hrE, hprog5⟩ := hsplit _ _ _ rO.finish rO.records (hf4 ▸ hf3 ▸ hf2 ▸ hf1 ▸ tail)
    rw [hprog5]
    set tail' := hf5 ▸ hf4 ▸ hf3 ▸ hf2 ▸ hf1 ▸ tail
    have hrec_epr : ∀ {b₁ b₂ : Nat} (h : b₁ = b₂) (u : Straight n₁ b₁ e),
        batchedEpr topo (T.apply (h ▸ u)) = batchedEpr topo (T.apply u) := by rintro _ _ rfl _; rfl
    have hrec_nr : ∀ {b₁ b₂ : Nat} (h : b₁ = b₂) (u : Straight n₁ b₁ e),
        (∀ i v g r, T.apply u ≠ .recordGate i v g r) →
        (∀ i v g r, T.apply (h ▸ u) ≠ .recordGate i v g r) := by rintro _ _ rfl _ hn; exact hn
    have htail'_epr : batchedEpr topo (T.apply tail') = batchedEpr topo (T.apply tail) := by
      simp only [tail', hrec_epr]
    have hrE_props : StartsStrongBarrier rE.program ∧ EndsStrongBarrier rE.program ∧
        compiledEpr topo rE.program = 0 := by
      rw [hrE]
      have hE_lp : ∀ (s₀ : Nat), lookupProgram n₁ ([ordinaryOp [.X bit], .erase root bit path, ordinaryOp [.X bit]]) s₀ =
          castFinish (by simp [lookupMeasurements, ordinaryOp])
            ((literalProgram [.X bit]).append
              ((andEraseProgram n₁ s₀ root bit path).append (literalProgram [.X bit]))) := by
        intro s₀
        simp only [lookupProgram, ordinaryOp, gateProgram, literalProgram, List.map, straight_append_done,
          Straight.append]
        have hcf_g : ∀ {a' c₁ c₂ : Nat} (hc : c₁ = c₂) (tg : TemplateGate n₁) (v : Straight n₁ a' c₁),
            Straight.gate tg (castFinish hc v) = castFinish hc (Straight.gate tg v) := by rintro _ _ _ rfl _ _; rfl
        exact hcf_g _ _ _
      rw [hE_lp]
      obtain ⟨hfc, hpc⟩ := compileLower_castFinish q y _ _ rC2.finish rC2.records
      rw [hpc]
      obtain ⟨hfa1, hpa1⟩ := compileLower_append q y (literalProgram [.X bit])
        ((andEraseProgram n₁ _ root bit path).append (literalProgram [.X bit])) rC2.finish rC2.records
      rw [hpa1]
      obtain ⟨hfa2, hpa2⟩ := compileLower_append q y (andEraseProgram n₁ _ root bit path)
        (literalProgram [.X bit]) _ _
      rw [hpa2]
      have hX1 := compileLower_litX (n := n₁) q y bit rC2.finish rC2.records
      have hEr : ∀ {s' st'} (rc' : Fin s' → Fin st'),
          compiledEpr topo (compileLower (n := n₁) q y (andEraseProgram n₁ s' root bit path) st' rc').program = 0 :=
        fun rc' => (compileLower_andErase_props (n := n₁) topo q0 q y root bit path hroot hbit _ rc').2
      have hX2 : ∀ {s' st'} (rc' : Fin s' → Fin st'),
          (compileLower (n := n₁) q y (literalProgram [.X bit]) st' rc').program =
            .gate (.literal (.X bit)) .done :=
        fun rc' => compileLower_litX (n := n₁) q y bit _ rc'
      refine ⟨?_, ?_, ?_⟩
      · apply startsStrongBarrier_castFinish; apply startsStrongBarrier_castFinish
        rw [hX1]; trivial
      · apply endsStrongBarrier_castFinish; apply endsStrongBarrier_castFinish
        apply endsStrongBarrier_append
        · apply endsStrongBarrier_castFinish
          apply endsStrongBarrier_append
          · rw [hX2]; trivial
          · rw [hX2]; trivial
        · apply isNonEmpty_castFinish
          apply isNonEmpty_append_right
          rw [hX2]; trivial
      · rw [compiledEpr_castFinish, compiledEpr_castFinish, compiledEpr_append,
            compiledEpr_castFinish, compiledEpr_append, hX1, hX2, hEr]
        rfl
    have hE_epr : batchedEpr topo (T.apply (rE.program.append tail')) = batchedEpr topo (T.apply tail) := by
      rw [T.batchedEpr_append_of_endsStrong topo rE.program tail' hrE_props.2.1, htail'_epr]
      have h0 := (T.batchedEpr_le_compiledEpr topo rE.program).trans hrE_props.2.2.le
      omega
    have hE_notrec : ∀ i v g r, T.apply (rE.program.append tail') ≠ .recordGate i v g r := by
      cases hrE
      simp only [lookupProgram, ordinaryOp, gateProgram, List.map, Straight.append, compileLower,
        AndGadget.lower, ConditionalCatalyst.compile, AndGadget.literals, List.foldr,
        ConditionalCatalyst.replacement]
      rw [T.apply_gate_nonP (.literal (.X bit)) _ (by intro _ _ _ h; cases h)]
      intro _ _ _ _ h; cases h
    obtain ⟨hfc2, hpc2⟩ : ∃ h : rC2.finish = rO.finish,
        rC2.program = castFinish h.symm (.gate (.literal (.CX root path)) .done) := by
      rw [hrC2]; exact ⟨rfl, rfl⟩
    have hC2_eq : T.apply (rC2.program.append (rE.program.append tail')) =
        .gate (T.mapTG (.literal (.CX root path))) (T.apply (hfc2.symm.symm ▸ (rE.program.append tail'))) := by
      rw [hpc2, castFinish_append_cast, Straight.append, Straight.append,
          T.apply_gate_nonP (.literal (.CX root path)) _ (by intro _ _ _ h; cases h)]
    have hC2_epr : batchedEpr topo (T.apply (rC2.program.append (rE.program.append tail'))) =
        batchedEpr topo (T.apply tail) := by
      rw [hC2_eq, batchedEpr_local_gate_cx topo _ root path (by rw [T.mapTG_slot]; rfl)
          (by rw [hroot, hpath]) _ (hrec_nr hfc2.symm.symm _ hE_notrec),
          hrec_epr, hE_epr]
    have hC2_notrec : ∀ i v g r, T.apply (rC2.program.append (rE.program.append tail')) ≠ .recordGate i v g r := by
      rw [hC2_eq]; intro _ _ _ _ h; cases h
    have hC2_stop : splitBurst topo path (T.apply (rC2.program.append (rE.program.append tail'))) =
        ([], T.apply (rC2.program.append (rE.program.append tail'))) := by
      rw [hC2_eq]
      exact splitBurst_eq_nil_of_gate_cx_ne topo path _ root path (by rw [T.mapTG_slot]; rfl) hrp_ne _
    have hO_res := iho hpath_lt hpath hrest_lt hrest hidxO hdisjP
      _ rC1.finish rC1.records (hrO ▸ (rC2.program.append (rE.program.append tail')))
      (by cases hrO; exact hC2_notrec) (by cases hrO; exact hC2_stop)
    have hO_epr : batchedEpr topo (T.apply (rO.program.append (rC2.program.append (rE.program.append tail')))) ≤
        (topo.numQpus - 1) * one.leaves + batchedEpr topo (T.apply tail) := by
      cases hrO; rw [hC2_epr] at hO_res; exact hO_res.1
    have hO_notrec : ∀ i v g r,
        T.apply (rO.program.append (rC2.program.append (rE.program.append tail'))) ≠ .recordGate i v g r := by
      cases hrO; exact hO_res.2
    obtain ⟨hfc1, hpc1⟩ : ∃ h : rC1.finish = rZ.finish,
        rC1.program = castFinish h.symm (.gate (.literal (.CX root path)) .done) := by
      rw [hrC1]; exact ⟨rfl, rfl⟩
    have hC1_eq : T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))) =
        .gate (T.mapTG (.literal (.CX root path)))
          (T.apply (hfc1.symm.symm ▸ (rO.program.append (rC2.program.append (rE.program.append tail'))))) := by
      rw [hpc1, castFinish_append_cast, Straight.append, Straight.append,
          T.apply_gate_nonP (.literal (.CX root path)) _ (by intro _ _ _ h; cases h)]
    have hC1_epr : batchedEpr topo (T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) ≤
        (topo.numQpus - 1) * one.leaves + batchedEpr topo (T.apply tail) := by
      rw [hC1_eq, batchedEpr_local_gate_cx topo _ root path (by rw [T.mapTG_slot]; rfl)
          (by rw [hroot, hpath]) _ (hrec_nr hfc1.symm.symm _ hO_notrec), hrec_epr]
      exact hO_epr
    have hC1_notrec : ∀ i v g r,
        T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))) ≠ .recordGate i v g r := by
      rw [hC1_eq]; intro _ _ _ _ h; cases h
    have hC1_stop : splitBurst topo path (T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) =
        ([], T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) := by
      rw [hC1_eq]
      exact splitBurst_eq_nil_of_gate_cx_ne topo path _ root path (by rw [T.mapTG_slot]; rfl) hrp_ne _
    have hZ_res := ihz hpath_lt hpath hrest_lt hrest hidxZ hdisjP
      _ rA.finish rA.records
      (hrZ ▸ (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))))
      (by cases hrZ; exact hC1_notrec) (by cases hrZ; exact hC1_stop)
    have hZ_epr : batchedEpr topo (T.apply (rZ.program.append (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))))) ≤
        (topo.numQpus - 1) * (zero.leaves + one.leaves) + batchedEpr topo (T.apply tail) := by
      cases hrZ; dsimp only at hZ_res
      rw [Nat.mul_add]; omega
    have hrA_props : StartsStrongBarrier rA.program ∧ EndsStrongBarrier rA.program ∧
        compiledEpr topo rA.program = 0 := by
      rw [hrA, hord_eq]
      exact compileLower_computeZeroAnd_props topo q0 q y hq0 hy0 root bit path hroot hbit hpath start recs
    rw [T.batchedEpr_append_of_endsStrong topo rA.program _ hrA_props.2.1]
    have hA0 := (T.batchedEpr_le_compiledEpr topo rA.program).trans hrA_props.2.2.le
    refine ⟨by simp only [UnaryActionTree.leaves]; omega, ?_⟩
    cases hrA
    simp only [lookupProgram, ordinaryOp, computeZeroAnd, gateProgram, Straight.append, compileLower,
      AndGadget.lower, ConditionalCatalyst.compile, AndGadget.literals, List.map, List.foldr,
      ConditionalCatalyst.replacement]
    rw [T.apply_gate_nonP (.literal (.X bit)) _ (by intro _ _ _ h; cases h)]
    intro _ _ _ _ h; cases h

/-- Top-level partition-generic batched EPR bound for `compileLower q y (lookupProgram (portOps ...))`. -/
theorem batchedEpr_compileLower_portOps_le {n₁ n₂ : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y : Wire) (hq0 : topo.owner q = q0) (hy0 : topo.owner y = q0)
    (T : StraightTransform n₁ n₂)
    (ports : List (WEX.LookupPort n₁)) (bits paths : List Wire) (root : Wire)
    (hl : bits.length ≤ paths.length) (hnd : (root :: bits ++ paths).Nodup)
    (hroot_lt : root < topo.dataLimit) (hroot : topo.owner root = q0)
    (hpaths_lt : ∀ w ∈ paths, w < topo.dataLimit) (hpaths : ∀ w ∈ paths, topo.owner w = q0)
    (hbits : ∀ w ∈ bits, topo.owner w = q0)
    (hports_lt : ∀ p ∈ ports, p.target < topo.dataLimit)
    (hdisj : ∀ p ∈ ports, p.target ≠ root ∧ p.target ∉ paths)
    (s start : Nat) (recs : Fin s → Fin start) :
    batchedEpr topo (T.apply (compileLower q y
      (lookupProgram n₁ (WEX.portOps ports bits paths root) s) start recs).program) ≤
      (topo.numQpus - 1) * 2 ^ bits.length := by
  have hlay := tableAddressTree_layout bits paths root 0 1 hl hnd
  have hidx : ∀ w ∈ (tableAddressTree bits 0 1).indexWires, topo.owner w = q0 := fun w hw =>
    hbits w ((tableAddressTree_mem_index bits 0 1 w).mp hw)
  have hres := batchedEpr_compileLower_unaryLookup_aux topo q0 q y hq0 hy0 T ports
    (tableAddressTree bits 0 1) root paths hlay hroot_lt hroot hpaths_lt hpaths hidx hports_lt hdisj
    s start recs .done
    (by rw [T.apply_done]; intro _ _ _ _ h; cases h)
    (by rw [T.apply_done]; exact splitBurst_eq_nil_of_startsBarrier topo root .done trivial)
  rw [straight_append_done, T.apply_done, batchedEpr_done, Nat.add_zero] at hres
  have hlv := MeasuredClear.addressTree_leaves bits 0 1
  rw [hlv] at hres
  exact hres.1

/-- `compileLower q y` on `lookupProgram (portOps ...)` ends with a strong barrier whenever `bits ≠ []`. -/
theorem endsStrongBarrier_compileLower_portOps {n : Nat} (q y : Wire)
    (ports : List (WEX.LookupPort n)) (b : Wire) (bs : List Wire) (p0 : Wire) (ps : List Wire)
    (root s start : Nat) (recs : Fin s → Fin start) :
    EndsStrongBarrier (compileLower q y
      (lookupProgram n (WEX.portOps ports (b :: bs) (p0 :: ps) root) s) start recs).program ∧
    IsNonEmpty (compileLower q y
      (lookupProgram n (WEX.portOps ports (b :: bs) (p0 :: ps) root) s) start recs).program := by
  have hops : WEX.portOps ports (b :: bs) (p0 :: ps) root =
      ([ordinaryOp (computeZeroAnd root b p0)] ++
        unaryLookupOps (WEX.portLeaf ports) (tableAddressTree bs 0 2) p0 ps ++
        [ordinaryOp [.CX root p0]] ++
        unaryLookupOps (WEX.portLeaf ports) (tableAddressTree bs 1 2) p0 ps ++
        [ordinaryOp [.CX root p0], ordinaryOp [.X b], .erase root b p0]) ++
      [ordinaryOp [.X b]] := by
    simp [WEX.portOps, tableAddressTree, unaryLookupOps, List.append_assoc]
  rw [hops, lookupProgram_append]
  generalize_proofs hlen
  obtain ⟨hf1, hp1⟩ := compileLower_castFinish q y hlen _ start recs
  obtain ⟨hf2, hp2⟩ := compileLower_append q y _ _ start recs
  rw [hp1, hp2]
  have hX : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      EndsStrongBarrier (compileLower q y (lookupProgram n ([ordinaryOp [.X b]]) s') st' rc').program ∧
      IsNonEmpty (compileLower q y (lookupProgram n ([ordinaryOp [.X b]]) s') st' rc').program :=
    fun _ => ⟨trivial, trivial⟩
  refine ⟨?_, ?_⟩
  · apply endsStrongBarrier_castFinish; apply endsStrongBarrier_castFinish
    exact endsStrongBarrier_append _ _ (hX _).1 (hX _).2
  · apply isNonEmpty_castFinish; apply isNonEmpty_castFinish
    exact isNonEmpty_append_right _ _ (hX _).2

/-! ### Batched `recordLookupProgram` -/

/-- `compileLower q y` on `recordLeaf` is a pure valid `mixedCX` burst for any `topo`, `q0`. -/
theorem compileLower_recordLeaf_burst {n base : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y : Wire) (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (row control start : Nat) (hb : base ≤ start)
    (hctrl_lt : control < topo.dataLimit) (hctrl : topo.owner control = q0)
    (hscr_lt : scratch < topo.dataLimit) (hscr : topo.owner scratch = q0)
    (hcs : control ≠ scratch)
    (hports : ∀ p ∈ ports, p.target < topo.dataLimit ∧ p.target ≠ control ∧ p.target ≠ scratch)
    (st : Nat) (recs : Fin start → Fin st) :
    ∃ items : List (BurstItem n st),
      (∀ it ∈ items, BurstItemValid topo control it) ∧
      (∀ it ∈ items, ∃ tg₁ tg₂ i v c sc t, it = .mixed tg₁ tg₂ i v c sc t) ∧
      ∃ hfin : (compileLower q y (MeasuredClear.recordLeaf ports scratch row control start hb) st recs).finish = st,
        (compileLower q y (MeasuredClear.recordLeaf ports scratch row control start hb) st recs).program =
          castFinish hfin.symm (reconstructBurst items .done) := by
  induction ports with
  | nil => exact ⟨[], (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, rfl⟩
  | cons p ps ih =>
    have hp := hports p List.mem_cons_self
    obtain ⟨items, hval, hmx, hf, hprog⟩ := ih (fun x hx => hports x (List.mem_cons_of_mem _ hx))
    let tg : TemplateGate n := .whenBit (p.ref row) p.value (.CX control scratch)
    let it0 : BurstItem n st := .mixed tg tg (recs (Fin.castLE hb p.record)) true control scratch p.target
    refine ⟨it0 :: items, ?_, ?_, hf, ?_⟩
    · intro it hit
      rcases List.mem_cons.mp hit with rfl | hm
      · exact ⟨rfl, rfl, rfl, by simp [templateSameCond, tg], hcs, hp.2.2.symm, hp.2.1.symm,
          hctrl_lt, hscr_lt, hp.1, by rw [hscr, hctrl]⟩
      · exact hval it hm
    · intro it hit
      rcases List.mem_cons.mp hit with rfl | hm
      · exact ⟨_, _, _, _, _, _, _, rfl⟩
      · exact hmx it hm
    · simp only [MeasuredClear.recordLeaf, MeasuredClear.mixedCX, Straight.append]
      unfold compileLower at hprog ⊢
      dsimp only [AndGadget.lower, ConditionalCatalyst.compile, ConditionalCatalyst.replacement,
        ConditionalCatalyst.whenLiterals, ConditionalCatalyst.recordLiterals, List.foldr] at hprog ⊢
      rw [hprog]
      have hcf_g : ∀ {e₁ e₂ : Nat} (h : e₁ = e₂) (tg₁' tg₂' : TemplateGate n)
          (i' : Fin st) (v' : Bool) (g' : Gate) (u : Straight n st e₁),
          Straight.gate tg₁' (.recordGate i' v' g' (.gate tg₂' (.recordGate i' v' g' (castFinish h u)))) =
          castFinish h (Straight.gate tg₁' (.recordGate i' v' g' (.gate tg₂' (.recordGate i' v' g' u)))) := by
        rintro _ _ rfl _ _ _ _ _ _; rfl
      exact hcf_g hf.symm _ _ _ _ _ _

theorem recordLookupProgram_append {n₁ base : Nat}
    (ports : List (MeasuredClear.RecordPort n₁ base)) (scratch : Wire)
    (ops₁ ops₂ : List MeasuredClear.RecordLookupOp) :
    ∀ (s : Nat) (hb : base ≤ s),
      MeasuredClear.recordLookupProgram ports scratch (ops₁ ++ ops₂) s hb =
        castFinish (by rw [MeasuredClear.recordMeasurements_append]; omega)
          ((MeasuredClear.recordLookupProgram ports scratch ops₁ s hb).append
            (MeasuredClear.recordLookupProgram ports scratch ops₂
              (s + MeasuredClear.recordMeasurements ops₁) (hb.trans (Nat.le_add_right _ _)))) := by
  induction ops₁ with
  | nil =>
    intro s hb
    simp only [List.nil_append, MeasuredClear.recordLookupProgram, MeasuredClear.recordMeasurements,
      Straight.append, Nat.add_zero]
    rfl
  | cons op ops₁ ih =>
    intro s hb
    cases op with
    | gates gs =>
      simp only [List.cons_append, MeasuredClear.recordLookupProgram, MeasuredClear.recordMeasurements]
      rw [ih s hb]
      have hcf_r : ∀ {a' b' c₁ c₂ : Nat} (hc : c₁ = c₂) (u : Straight n₁ a' b') (v : Straight n₁ b' c₁),
          u.append (castFinish hc v) = castFinish hc (u.append v) := by rintro _ _ _ _ rfl _ _; rfl
      rw [hcf_r, ← straight_append_assoc]
    | leaf row ctrl =>
      simp only [List.cons_append, MeasuredClear.recordLookupProgram, MeasuredClear.recordMeasurements]
      rw [ih s hb]
      have hcf_r : ∀ {a' b' c₁ c₂ : Nat} (hc : c₁ = c₂) (u : Straight n₁ a' b') (v : Straight n₁ b' c₁),
          u.append (castFinish hc v) = castFinish hc (u.append v) := by rintro _ _ _ _ rfl _ _; rfl
      rw [hcf_r, ← straight_append_assoc]
    | erase a b t =>
      simp only [List.cons_append, MeasuredClear.recordLookupProgram, MeasuredClear.recordMeasurements]
      rw [ih (s + 1) (hb.trans (Nat.le_succ s))]
      have hcf_r : ∀ {a' b' c₁ c₂ : Nat} (hc : c₁ = c₂) (u : Straight n₁ a' b') (v : Straight n₁ b' c₁),
          u.append (castFinish hc v) = castFinish hc (u.append v) := by rintro _ _ _ _ rfl _ _; rfl
      have hcf_cf : ∀ {a' c₁ c₂ c₃ : Nat} (h1 : c₁ = c₂) (h2 : c₂ = c₃) (u : Straight n₁ a' c₁),
          castFinish h2 (castFinish h1 u) = castFinish (h1.trans h2) u := by rintro _ _ _ _ rfl rfl _; rfl
      rw [hcf_r, hcf_cf, ← straight_append_assoc]
      have hgen : ∀ (m1 m2 : Nat) (hm : m1 = m2) (hb1 : base ≤ m1) (hb2 : base ≤ m2)
          (u : Straight n₁ s m1)
          (h1 : m1 + MeasuredClear.recordMeasurements ops₂ =
            s + MeasuredClear.recordMeasurements (.erase a b t :: (ops₁ ++ ops₂)))
          (h2 : m2 + MeasuredClear.recordMeasurements ops₂ =
            s + MeasuredClear.recordMeasurements (.erase a b t :: (ops₁ ++ ops₂))),
          castFinish h1 (u.append (MeasuredClear.recordLookupProgram ports scratch ops₂ m1 hb1)) =
          castFinish h2 ((castFinish hm u).append (MeasuredClear.recordLookupProgram ports scratch ops₂ m2 hb2)) := by
        rintro m1 _ rfl hb1 hb2 u h1 h2; rfl
      exact hgen (s + 1 + MeasuredClear.recordMeasurements ops₁) (s + (1 + MeasuredClear.recordMeasurements ops₁))
        (by omega) _ _ ((andEraseProgram n₁ s a b t).append (MeasuredClear.recordLookupProgram ports scratch ops₁ (s + 1) (hb.trans (Nat.le_succ s)))) _ _

/-- Partition-generic batched EPR bound for `compileLower q y` on a `recordLookupProgram`. -/
private theorem batchedEpr_compileLower_recordLookup_aux {n₁ n₂ base : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y : Wire) (hq0 : topo.owner q = q0) (hy0 : topo.owner y = q0)
    (T : StraightTransform n₁ n₂)
    (ports : List (MeasuredClear.RecordPort n₁ base)) (scratch : Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hl : tree.Layout root paths)
    (hscr_lt : scratch < topo.dataLimit) (hscr : topo.owner scratch = q0)
    (hroot_lt : root < topo.dataLimit) (hroot : topo.owner root = q0) (hroot_scr : root ≠ scratch)
    (hpaths_lt : ∀ w ∈ paths, w < topo.dataLimit) (hpaths : ∀ w ∈ paths, topo.owner w = q0)
    (hpaths_scr : ∀ w ∈ paths, w ≠ scratch)
    (hidx : ∀ w ∈ tree.indexWires, topo.owner w = q0)
    (hports_lt : ∀ p ∈ ports, p.target < topo.dataLimit)
    (hdisj : ∀ p ∈ ports, p.target ≠ root ∧ p.target ≠ scratch ∧ p.target ∉ paths) :
    ∀ {e : Nat} (s : Nat) (hb : base ≤ s) (start : Nat) (recs : Fin s → Fin start)
      (tail : Straight n₁ (compileLower q y
        (MeasuredClear.recordLookupProgram ports scratch
          (MeasuredClear.recordUnaryOps tree root paths) s hb) start recs).finish e),
      (∀ i v g r, T.apply tail ≠ .recordGate i v g r) →
      (splitBurst topo root (T.apply tail) = ([], T.apply tail)) →
      batchedEpr topo (T.apply ((compileLower q y
        (MeasuredClear.recordLookupProgram ports scratch
          (MeasuredClear.recordUnaryOps tree root paths) s hb) start recs).program.append tail)) ≤
      (topo.numQpus - 1) * tree.leaves + batchedEpr topo (T.apply tail) ∧
      (∀ i v g r, T.apply ((compileLower q y
        (MeasuredClear.recordLookupProgram ports scratch
          (MeasuredClear.recordUnaryOps tree root paths) s hb) start recs).program.append tail) ≠
        .recordGate i v g r) := by
  induction hl with
  | leaf row root paths _ =>
    intro e s hb start recs tail htail_notrec htail_stop
    revert tail htail_notrec htail_stop
    simp only [MeasuredClear.recordUnaryOps, MeasuredClear.recordLookupProgram, UnaryActionTree.leaves, Nat.mul_one]
    rw [straight_append_done]
    intro tail htail_notrec htail_stop
    obtain ⟨items, hval, hmx, hfin, hprog⟩ := compileLower_recordLeaf_burst topo q0 q y ports scratch row root s hb
      hroot_lt hroot hscr_lt hscr hroot_scr
      (fun p hp => ⟨hports_lt p hp, (hdisj p hp).1, (hdisj p hp).2.1⟩) start recs
    rw [hprog, castFinish_append_cast, ← reconstructBurst_append,
        T.apply_reconstructBurst topo root items hval]
    have htr_epr : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        batchedEpr topo (T.apply (h ▸ u)) = batchedEpr topo (T.apply u) := by rintro _ _ rfl _; rfl
    have htr_stop : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        splitBurst topo root (T.apply u) = ([], T.apply u) →
        splitBurst topo root (T.apply (h ▸ u)) = ([], T.apply (h ▸ u)) := by rintro _ _ rfl _ hs; exact hs
    have htr_nr : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        (∀ i v g r, T.apply u ≠ .recordGate i v g r) →
        (∀ i v g r, T.apply (h ▸ u) ≠ .recordGate i v g r) := by rintro _ _ rfl _ hn; exact hn
    have hbm := batchedEpr_reconstructBurst_le_of_stop topo root (items.map T.mapBurstItem)
      (T.mapBurstItem_valid topo root items hval) (T.apply (hfin.symm.symm ▸ tail))
      (htr_stop hfin.symm.symm tail htail_stop) (htr_nr hfin.symm.symm tail htail_notrec)
    rw [htr_epr hfin.symm.symm tail] at hbm
    refine ⟨hbm, ?_⟩
    cases items with
    | nil => exact htr_nr hfin.symm.symm tail htail_notrec
    | cons it rest =>
      obtain ⟨tg₁, tg₂, i, v, c, sc, t, rfl⟩ := hmx it List.mem_cons_self
      simp [List.map_cons, StraightTransform.mapBurstItem, reconstructBurst]
  | node bit root path zero one rest hnd _ _ ihz iho =>
    intro e s hb start recs tail htail_notrec _
    have hbit : topo.owner bit = q0 := hidx bit (by simp [UnaryActionTree.indexWires])
    have hpath_lt : path < topo.dataLimit := hpaths_lt path List.mem_cons_self
    have hpath : topo.owner path = q0 := hpaths path List.mem_cons_self
    have hpath_scr : path ≠ scratch := hpaths_scr path List.mem_cons_self
    have hrest_lt : ∀ w ∈ rest, w < topo.dataLimit := fun w hw => hpaths_lt w (List.mem_cons_of_mem _ hw)
    have hrest : ∀ w ∈ rest, topo.owner w = q0 := fun w hw => hpaths w (List.mem_cons_of_mem _ hw)
    have hrest_scr : ∀ w ∈ rest, w ≠ scratch := fun w hw => hpaths_scr w (List.mem_cons_of_mem _ hw)
    have hidxZ : ∀ w ∈ zero.indexWires, topo.owner w = q0 := fun w hw => hidx w (by simp [UnaryActionTree.indexWires, hw])
    have hidxO : ∀ w ∈ one.indexWires, topo.owner w = q0 := fun w hw => hidx w (by simp [UnaryActionTree.indexWires, hw])
    have hdisjP : ∀ p ∈ ports, p.target ≠ path ∧ p.target ≠ scratch ∧ p.target ∉ rest := fun p hp => by
      have hnp := (hdisj p hp).2.2
      exact ⟨fun h => hnp (h ▸ List.mem_cons_self), (hdisj p hp).2.1, fun h => hnp (List.mem_cons_of_mem _ h)⟩
    have hrp_ne : root ≠ path := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro h; exact h1 (h ▸ List.mem_append_right _ List.mem_cons_self)
    have hops_eq : MeasuredClear.recordUnaryOps (.node bit zero one) root (path :: rest) =
        [.gates (computeZeroAnd root bit path)] ++
        (MeasuredClear.recordUnaryOps zero path rest ++
          ([.gates [.CX root path]] ++
            (MeasuredClear.recordUnaryOps one path rest ++
              ([.gates [.CX root path]] ++
                [.gates [.X bit], .erase root bit path, .gates [.X bit]])))) := by
      simp [MeasuredClear.recordUnaryOps, List.append_assoc]
    have hsplit : ∀ {e' : Nat} (l₁ l₂ : List MeasuredClear.RecordLookupOp)
        (s₀ : Nat) (hb₀ : base ≤ s₀) (st₀ : Nat) (rc₀ : Fin s₀ → Fin st₀)
        (t : Straight n₁ (compileLower q y
          (MeasuredClear.recordLookupProgram ports scratch (l₁ ++ l₂) s₀ hb₀) st₀ rc₀).finish e'),
        ∃ (r1 : Lowered n₁ (s₀ + MeasuredClear.recordMeasurements l₁) st₀)
          (r2 : Lowered n₁ (s₀ + MeasuredClear.recordMeasurements l₁ + MeasuredClear.recordMeasurements l₂) r1.finish)
          (hf : (compileLower q y
            (MeasuredClear.recordLookupProgram ports scratch (l₁ ++ l₂) s₀ hb₀) st₀ rc₀).finish = r2.finish),
          r1 = compileLower q y (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀) st₀ rc₀ ∧
          r2 = compileLower q y
            (MeasuredClear.recordLookupProgram ports scratch l₂
              (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _)))
            r1.finish r1.records ∧
          (compileLower q y
            (MeasuredClear.recordLookupProgram ports scratch (l₁ ++ l₂) s₀ hb₀) st₀ rc₀).program.append t =
            r1.program.append (r2.program.append (hf ▸ t)) := by
      intro e' l₁ l₂ s₀ hb₀ st₀ rc₀ t
      have hlp := recordLookupProgram_append ports scratch l₁ l₂ s₀ hb₀
      have hlen_eq : s₀ + MeasuredClear.recordMeasurements l₁ + MeasuredClear.recordMeasurements l₂ =
          s₀ + MeasuredClear.recordMeasurements (l₁ ++ l₂) := by
        rw [MeasuredClear.recordMeasurements_append]; omega
      obtain ⟨hf1, hp1⟩ := compileLower_castFinish q y hlen_eq
        ((MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀).append
          (MeasuredClear.recordLookupProgram ports scratch l₂
            (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _)))) st₀ rc₀
      obtain ⟨hf2, hp2⟩ := compileLower_append q y
        (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀)
        (MeasuredClear.recordLookupProgram ports scratch l₂
          (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _))) st₀ rc₀
      have hEq1 : compileLower q y (MeasuredClear.recordLookupProgram ports scratch (l₁ ++ l₂) s₀ hb₀) st₀ rc₀ =
          compileLower q y (castFinish hlen_eq
            ((MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀).append
              (MeasuredClear.recordLookupProgram ports scratch l₂
                (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _))))) st₀ rc₀ := by
        rw [hlp]
      refine ⟨compileLower q y (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀) st₀ rc₀,
              compileLower q y
                (MeasuredClear.recordLookupProgram ports scratch l₂
                  (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _)))
                (compileLower q y (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀) st₀ rc₀).finish
                (compileLower q y (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀) st₀ rc₀).records,
              (congrArg Lowered.finish hEq1).trans (hf1.trans hf2), rfl, rfl, ?_⟩
      generalize_proofs _ hcomb
      revert hcomb t
      rw [hEq1]
      intro t hcomb
      rw [hp1, hp2, castFinish_append_cast, castFinish_append_cast, straight_append_assoc]
      have hcast_eq : ∀ {b₀ b₁ b₂ : Nat} (h1 : b₀ = b₁) (h2 : b₁ = b₂) (h12 : b₀ = b₂)
          (u : Straight n₁ b₀ e'), h2 ▸ (h1 ▸ u) = h12 ▸ u := by rintro _ _ _ rfl rfl _ _; rfl
      rw [hcast_eq _ _ hcomb t]
    have hgates_eq : ∀ (gs : Circuit) (s₀ : Nat) (hb₀ : base ≤ s₀),
        MeasuredClear.recordLookupProgram ports scratch ([.gates gs]) s₀ hb₀ = literalProgram gs := by
      intro gs s₀ hb₀
      simp [MeasuredClear.recordLookupProgram, straight_append_done]
    revert tail htail_notrec
    rw [hops_eq]
    intro tail _ _
    obtain ⟨rA, rRest1, hf1, hrA, hrRest1, hprog1⟩ := hsplit _ _ s hb start recs tail
    rw [hprog1]; subst hrRest1
    obtain ⟨rZ, rRest2, hf2, hrZ, hrRest2, hprog2⟩ := hsplit _ _ _ _ rA.finish rA.records (hf1 ▸ tail)
    rw [hprog2]; subst hrRest2
    obtain ⟨rC1, rRest3, hf3, hrC1, hrRest3, hprog3⟩ := hsplit _ _ _ _ rZ.finish rZ.records (hf2 ▸ hf1 ▸ tail)
    rw [hprog3]; subst hrRest3
    obtain ⟨rO, rRest4, hf4, hrO, hrRest4, hprog4⟩ := hsplit _ _ _ _ rC1.finish rC1.records (hf3 ▸ hf2 ▸ hf1 ▸ tail)
    rw [hprog4]; subst hrRest4
    obtain ⟨rC2, rE, hf5, hrC2, hrE, hprog5⟩ := hsplit _ _ _ _ rO.finish rO.records (hf4 ▸ hf3 ▸ hf2 ▸ hf1 ▸ tail)
    rw [hprog5]
    set tail' := hf5 ▸ hf4 ▸ hf3 ▸ hf2 ▸ hf1 ▸ tail
    have hrec_epr : ∀ {b₁ b₂ : Nat} (h : b₁ = b₂) (u : Straight n₁ b₁ e),
        batchedEpr topo (T.apply (h ▸ u)) = batchedEpr topo (T.apply u) := by rintro _ _ rfl _; rfl
    have hrec_nr : ∀ {b₁ b₂ : Nat} (h : b₁ = b₂) (u : Straight n₁ b₁ e),
        (∀ i v g r, T.apply u ≠ .recordGate i v g r) →
        (∀ i v g r, T.apply (h ▸ u) ≠ .recordGate i v g r) := by rintro _ _ rfl _ hn; exact hn
    have htail'_epr : batchedEpr topo (T.apply tail') = batchedEpr topo (T.apply tail) := by
      simp only [tail', hrec_epr]
    have hrE_props : EndsStrongBarrier rE.program ∧ compiledEpr topo rE.program = 0 := by
      rw [hrE]
      have hE_lp : ∀ (s₀ : Nat) (hb₀ : base ≤ s₀), MeasuredClear.recordLookupProgram ports scratch
          ([.gates [.X bit], .erase root bit path, .gates [.X bit]]) s₀ hb₀ =
          castFinish (by simp [MeasuredClear.recordMeasurements])
            ((literalProgram [.X bit]).append
              ((andEraseProgram n₁ s₀ root bit path).append (literalProgram [.X bit]))) := by
        intro s₀ hb₀
        simp only [MeasuredClear.recordLookupProgram, literalProgram, gateProgram, List.map,
          straight_append_done, Straight.append]
        have hcf_g : ∀ {a' c₁ c₂ : Nat} (hc : c₁ = c₂) (tg : TemplateGate n₁) (v : Straight n₁ a' c₁),
            Straight.gate tg (castFinish hc v) = castFinish hc (Straight.gate tg v) := by rintro _ _ _ rfl _ _; rfl
        exact hcf_g _ _ _
      rw [hE_lp]
      obtain ⟨hfc, hpc⟩ := compileLower_castFinish q y _ _ rC2.finish rC2.records
      rw [hpc]
      obtain ⟨hfa1, hpa1⟩ := compileLower_append q y (literalProgram [.X bit])
        ((andEraseProgram n₁ _ root bit path).append (literalProgram [.X bit])) rC2.finish rC2.records
      rw [hpa1]
      obtain ⟨hfa2, hpa2⟩ := compileLower_append q y (andEraseProgram n₁ _ root bit path)
        (literalProgram [.X bit]) _ _
      rw [hpa2]
      have hX1 := compileLower_litX (n := n₁) q y bit rC2.finish rC2.records
      have hEr : ∀ {s' st'} (rc' : Fin s' → Fin st'),
          compiledEpr topo (compileLower (n := n₁) q y (andEraseProgram n₁ s' root bit path) st' rc').program = 0 :=
        fun rc' => (compileLower_andErase_props (n := n₁) topo q0 q y root bit path hroot hbit _ rc').2
      have hX2 : ∀ {s' st'} (rc' : Fin s' → Fin st'),
          (compileLower (n := n₁) q y (literalProgram [.X bit]) st' rc').program =
            .gate (.literal (.X bit)) .done :=
        fun rc' => compileLower_litX (n := n₁) q y bit _ rc'
      refine ⟨?_, ?_⟩
      · apply endsStrongBarrier_castFinish; apply endsStrongBarrier_castFinish
        apply endsStrongBarrier_append
        · apply endsStrongBarrier_castFinish
          apply endsStrongBarrier_append
          · rw [hX2]; trivial
          · rw [hX2]; trivial
        · apply isNonEmpty_castFinish
          apply isNonEmpty_append_right
          rw [hX2]; trivial
      · rw [compiledEpr_castFinish, compiledEpr_castFinish, compiledEpr_append,
            compiledEpr_castFinish, compiledEpr_append, hX1, hX2, hEr]
        rfl
    have hE_epr : batchedEpr topo (T.apply (rE.program.append tail')) = batchedEpr topo (T.apply tail) := by
      rw [T.batchedEpr_append_of_endsStrong topo rE.program tail' hrE_props.1, htail'_epr]
      have h0 := (T.batchedEpr_le_compiledEpr topo rE.program).trans hrE_props.2.le
      omega
    have hE_notrec : ∀ i v g r, T.apply (rE.program.append tail') ≠ .recordGate i v g r := by
      cases hrE
      simp only [MeasuredClear.recordLookupProgram, literalProgram, gateProgram, List.map,
        Straight.append, compileLower, AndGadget.lower, ConditionalCatalyst.compile,
        AndGadget.literals, List.foldr, ConditionalCatalyst.replacement]
      rw [T.apply_gate_nonP (.literal (.X bit)) _ (by intro _ _ _ h; cases h)]
      intro _ _ _ _ h; cases h
    obtain ⟨hfc2, hpc2⟩ : ∃ h : rC2.finish = rO.finish,
        rC2.program = castFinish h.symm (.gate (.literal (.CX root path)) .done) := by
      rw [hrC2]; exact ⟨rfl, rfl⟩
    have hC2_eq : T.apply (rC2.program.append (rE.program.append tail')) =
        .gate (T.mapTG (.literal (.CX root path))) (T.apply (hfc2.symm.symm ▸ (rE.program.append tail'))) := by
      rw [hpc2, castFinish_append_cast, Straight.append, Straight.append,
          T.apply_gate_nonP (.literal (.CX root path)) _ (by intro _ _ _ h; cases h)]
    have hC2_epr : batchedEpr topo (T.apply (rC2.program.append (rE.program.append tail'))) =
        batchedEpr topo (T.apply tail) := by
      rw [hC2_eq, batchedEpr_local_gate_cx topo _ root path (by rw [T.mapTG_slot]; rfl)
          (by rw [hroot, hpath]) _ (hrec_nr hfc2.symm.symm _ hE_notrec),
          hrec_epr, hE_epr]
    have hC2_notrec : ∀ i v g r, T.apply (rC2.program.append (rE.program.append tail')) ≠ .recordGate i v g r := by
      rw [hC2_eq]; intro _ _ _ _ h; cases h
    have hC2_stop : splitBurst topo path (T.apply (rC2.program.append (rE.program.append tail'))) =
        ([], T.apply (rC2.program.append (rE.program.append tail'))) := by
      rw [hC2_eq]
      exact splitBurst_eq_nil_of_gate_cx_ne topo path _ root path (by rw [T.mapTG_slot]; rfl) hrp_ne _
    have hO_res := iho hpath_lt hpath hpath_scr hrest_lt hrest hrest_scr hidxO hdisjP
      _ _ rC1.finish rC1.records (hrO ▸ (rC2.program.append (rE.program.append tail')))
      (by cases hrO; exact hC2_notrec) (by cases hrO; exact hC2_stop)
    have hO_epr : batchedEpr topo (T.apply (rO.program.append (rC2.program.append (rE.program.append tail')))) ≤
        (topo.numQpus - 1) * one.leaves + batchedEpr topo (T.apply tail) := by
      cases hrO; rw [hC2_epr] at hO_res; exact hO_res.1
    have hO_notrec : ∀ i v g r,
        T.apply (rO.program.append (rC2.program.append (rE.program.append tail'))) ≠ .recordGate i v g r := by
      cases hrO; exact hO_res.2
    obtain ⟨hfc1, hpc1⟩ : ∃ h : rC1.finish = rZ.finish,
        rC1.program = castFinish h.symm (.gate (.literal (.CX root path)) .done) := by
      rw [hrC1]; exact ⟨rfl, rfl⟩
    have hC1_eq : T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))) =
        .gate (T.mapTG (.literal (.CX root path)))
          (T.apply (hfc1.symm.symm ▸ (rO.program.append (rC2.program.append (rE.program.append tail'))))) := by
      rw [hpc1, castFinish_append_cast, Straight.append, Straight.append,
          T.apply_gate_nonP (.literal (.CX root path)) _ (by intro _ _ _ h; cases h)]
    have hC1_epr : batchedEpr topo (T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) ≤
        (topo.numQpus - 1) * one.leaves + batchedEpr topo (T.apply tail) := by
      rw [hC1_eq, batchedEpr_local_gate_cx topo _ root path (by rw [T.mapTG_slot]; rfl)
          (by rw [hroot, hpath]) _ (hrec_nr hfc1.symm.symm _ hO_notrec), hrec_epr]
      exact hO_epr
    have hC1_notrec : ∀ i v g r,
        T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))) ≠ .recordGate i v g r := by
      rw [hC1_eq]; intro _ _ _ _ h; cases h
    have hC1_stop : splitBurst topo path (T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) =
        ([], T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) := by
      rw [hC1_eq]
      exact splitBurst_eq_nil_of_gate_cx_ne topo path _ root path (by rw [T.mapTG_slot]; rfl) hrp_ne _
    have hZ_res := ihz hpath_lt hpath hpath_scr hrest_lt hrest hrest_scr hidxZ hdisjP
      _ _ rA.finish rA.records
      (hrZ ▸ (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))))
      (by cases hrZ; exact hC1_notrec) (by cases hrZ; exact hC1_stop)
    have hZ_epr : batchedEpr topo (T.apply (rZ.program.append (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))))) ≤
        (topo.numQpus - 1) * (zero.leaves + one.leaves) + batchedEpr topo (T.apply tail) := by
      cases hrZ; dsimp only at hZ_res
      rw [Nat.mul_add]; omega
    have hrA_props : StartsStrongBarrier rA.program ∧ EndsStrongBarrier rA.program ∧
        compiledEpr topo rA.program = 0 := by
      rw [hrA, hgates_eq]
      exact compileLower_computeZeroAnd_props topo q0 q y hq0 hy0 root bit path hroot hbit hpath start recs
    rw [T.batchedEpr_append_of_endsStrong topo rA.program _ hrA_props.2.1]
    have hA0 := (T.batchedEpr_le_compiledEpr topo rA.program).trans hrA_props.2.2.le
    refine ⟨by simp only [UnaryActionTree.leaves]; omega, ?_⟩
    cases hrA
    simp only [MeasuredClear.recordLookupProgram, computeZeroAnd, literalProgram, gateProgram, List.map,
      Straight.append, compileLower, AndGadget.lower, ConditionalCatalyst.compile, AndGadget.literals,
      List.foldr, ConditionalCatalyst.replacement]
    rw [T.apply_gate_nonP (.literal (.X bit)) _ (by intro _ _ _ h; cases h)]
    intro _ _ _ _ h; cases h

/-- Top-level partition-generic batched EPR bound for `compileLower q y (recordLookupProgram ...)`. -/
theorem batchedEpr_compileLower_recordLookup_le {n₁ n₂ base : Nat}
    (topo : DistTopology) (q0 : Fin topo.numQpus)
    (q y : Wire) (hq0 : topo.owner q = q0) (hy0 : topo.owner y = q0)
    (T : StraightTransform n₁ n₂)
    (ports : List (MeasuredClear.RecordPort n₁ base)) (scratch : Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hl : tree.Layout root paths)
    (hscr_lt : scratch < topo.dataLimit) (hscr : topo.owner scratch = q0)
    (hroot_lt : root < topo.dataLimit) (hroot : topo.owner root = q0) (hroot_scr : root ≠ scratch)
    (hpaths_lt : ∀ w ∈ paths, w < topo.dataLimit) (hpaths : ∀ w ∈ paths, topo.owner w = q0)
    (hpaths_scr : ∀ w ∈ paths, w ≠ scratch)
    (hidx : ∀ w ∈ tree.indexWires, topo.owner w = q0)
    (hports_lt : ∀ p ∈ ports, p.target < topo.dataLimit)
    (hdisj : ∀ p ∈ ports, p.target ≠ root ∧ p.target ≠ scratch ∧ p.target ∉ paths)
    (s : Nat) (hb : base ≤ s) (start : Nat) (recs : Fin s → Fin start) :
    batchedEpr topo (T.apply (compileLower q y
      (MeasuredClear.recordLookupProgram ports scratch
        (MeasuredClear.recordUnaryOps tree root paths) s hb) start recs).program) ≤
      (topo.numQpus - 1) * tree.leaves := by
  have hres := batchedEpr_compileLower_recordLookup_aux topo q0 q y hq0 hy0 T ports scratch tree root paths hl
    hscr_lt hscr hroot_lt hroot hroot_scr hpaths_lt hpaths hpaths_scr hidx hports_lt hdisj
    s hb start recs .done
    (by rw [T.apply_done]; intro _ _ _ _ h; cases h)
    (by rw [T.apply_done]; exact splitBurst_eq_nil_of_startsBarrier topo root .done trivial)
  rw [straight_append_done, T.apply_done, batchedEpr_done, Nat.add_zero] at hres
  exact hres.1

/-! ## Section 5. Simple `compiledEpr` Zero, Barrier, Y-Blinding Primitive, & Fourier Helpers -/

theorem compiledEpr_xMeasureReg {n : Nat} (topo : DistTopology) (ws : List Wire) :
    ∀ s, compiledEpr topo (xMeasureReg (n := n) ws s) = 0 := by
  induction ws with
  | nil => intro _; rfl
  | cons w ws ih => intro s; simp only [xMeasureReg, compiledEpr_castStraight, compiledEpr]; exact ih (s + 1)

theorem startsStrongBarrier_xMeasureReg {n : Nat} (ws : List Wire) :
    ∀ s, StartsStrongBarrier (xMeasureReg (n := n) ws s) := by
  cases ws with
  | nil => intro _; trivial
  | cons w ws => intro s; unfold xMeasureReg; apply startsStrongBarrier_castStraight; trivial

theorem endsStrongBarrier_xMeasureReg {n : Nat} (ws : List Wire) (hne : ws ≠ []) :
    ∀ s, EndsStrongBarrier (xMeasureReg (n := n) ws s) ∧ IsNonEmpty (xMeasureReg (n := n) ws s) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    intro s
    unfold xMeasureReg
    cases ws with
    | nil => exact ⟨endsStrongBarrier_castStraight _ _ trivial, isNonEmpty_castStraight _ _ trivial⟩
    | cons w' ws' =>
      have hrec := ih (by simp) (s + 1)
      refine ⟨endsStrongBarrier_castStraight _ _ (endsStrongBarrier_measure_of w _ hrec.1 hrec.2),
        isNonEmpty_castStraight _ _ trivial⟩

theorem compiledEpr_clLoadWord {n s : Nat} (topo : DistTopology)
    (ws : List Wire) (v : ClVec ws.length s) :
    compiledEpr topo (clLoadWord (n := n) ws v) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [clLoadWord, compiledEpr, gateEprCost, Nat.zero_add]; exact ih _

theorem clLoadWord_barriers {n s : Nat} (ws : List Wire) (hne : ws ≠ [])
    (v : ClVec ws.length s) :
    StartsStrongBarrier (clLoadWord (n := n) ws v) ∧
    EndsStrongBarrier (clLoadWord (n := n) ws v) ∧
    IsNonEmpty (clLoadWord (n := n) ws v) := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    cases ws with
    | nil => exact ⟨trivial, trivial, trivial⟩
    | cons w' ws' =>
      have hrec := ih (by simp) (fun i => v i.succ)
      exact ⟨trivial, endsStrongBarrier_recordGate_of _ _ _ _ hrec.2.1 hrec.2.2, trivial⟩

theorem startsStrongBarrier_clLoadWord {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    StartsStrongBarrier (clLoadWord (n := n) ws v) := by
  cases ws with
  | nil => trivial
  | cons _ _ => trivial

theorem endsStrongBarrier_clLoadWord {n s : Nat} (ws : List Wire) (hne : ws ≠ [])
    (v : ClVec ws.length s) :
    EndsStrongBarrier (clLoadWord (n := n) ws v) ∧ IsNonEmpty (clLoadWord (n := n) ws v) :=
  let h := clLoadWord_barriers ws hne v
  ⟨h.2.1, h.2.2⟩

theorem compiledEpr_sampleUniformBits {n : Nat} (topo : DistTopology)
    (w : Wire) (m : Nat) :
    ∀ s, compiledEpr topo (sampleUniformBits (n := n) w m s) = 0 := by
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro s
    simp only [sampleUniformBits, compiledEpr_castFinish, compiledEpr, templateSlotGate,
      gateEprCost, Nat.zero_add]
    exact ih (s + 1)

theorem startsStrongBarrier_sampleUniformBits {n : Nat} (w : Wire) (m s : Nat) :
    StartsStrongBarrier (sampleUniformBits (n := n) w m s) := by
  cases m with
  | zero => trivial
  | succ m => unfold sampleUniformBits; trivial

theorem endsStrongBarrier_sampleUniformBits {n : Nat} (w : Wire) (m : Nat) (hm : 0 < m) :
    ∀ s, EndsStrongBarrier (sampleUniformBits (n := n) w m s) ∧ IsNonEmpty (sampleUniformBits (n := n) w m s) := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro s
    unfold sampleUniformBits
    cases m with
    | zero =>
      refine ⟨?_, trivial⟩
      simp only [sampleUniformBits, castFinish, EndsStrongBarrier]
    | succ m' =>
      have hrec := ih (by omega) (s + 1)
      have hcf_ne := isNonEmpty_castFinish (by omega : s + 1 + (m' + 1) = s + (m' + 1 + 1))
        (sampleUniformBits (n := n) w (m' + 1) (s + 1)) hrec.2
      have hcf_eb := endsStrongBarrier_castFinish (by omega : s + 1 + (m' + 1) = s + (m' + 1 + 1))
        (sampleUniformBits (n := n) w (m' + 1) (s + 1)) hrec.1
      exact ⟨endsStrongBarrier_measure_of _ _ hcf_eb hcf_ne, trivial⟩

theorem compiledEpr_resetProgram (n start : Nat) (topo : DistTopology) (ws : List Wire) :
    compiledEpr topo (resetProgram n start ws) = 0 := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp only [resetProgram, compiledEpr_castFinish, compiledEpr]; exact ih (start + 1)

theorem startsStrongBarrier_resetProgram (n start : Nat) (ws : List Wire) :
    StartsStrongBarrier (resetProgram n start ws) := by
  cases ws with
  | nil => trivial
  | cons w ws => unfold resetProgram; apply startsStrongBarrier_castFinish; trivial

theorem compiledEpr_readout27Cat (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h0 : topo.owner 0 = q0) (h1 : topo.owner 1 = q0) :
    compiledEpr topo readout27Cat = 0 := by
  have hw : Within ([0, 1]) readout27Cat := by
    apply within_of_instantiate readout27Cat ([0, 1])
    intro read h
    unfold readout27Cat readoutL27 readoutR27
    rw [castFinish_instantiate]
    apply outer_append_support _ _ read h ([0, 1])
    · rw [castFinish_instantiate]; exact Readout5.suffix5_support _ _ _ _ read h
    · intro h1; rw [castFinish_instantiate]; exact Readout6.suffix6_support _ _ _ _ read h1
  exact compiledEpr_eq_zero_of_within_qpu topo q0 ([0, 1])
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact h0
      · exact h1)
    readout27Cat hw

theorem compiledEpr_prepareOuterBank {n s e : Nat} (topo : DistTopology)
    (ws : List Wire) (next : Straight n s e) :
    compiledEpr topo (prepareOuterBank ws next) = compiledEpr topo next := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [prepareOuterBank, List.foldr_cons, compiledEpr, templateSlotGate, gateEprCost,
      Nat.zero_add]
    exact ih

theorem startsStrongBarrier_prepareOuterBank {n s e : Nat}
    (ws : List Wire) (next : Straight n s e) (h : ws = [] → StartsStrongBarrier next) :
    StartsStrongBarrier (prepareOuterBank ws next) := by
  cases ws with
  | nil => exact h rfl
  | cons w ws => trivial

theorem compiledEpr_feedbackProgram {n s e : Nat} (topo : DistTopology)
    (dir : PhaseDir) (w : Wire) (indices : List (Fin s)) (k : Nat) (next : Straight n s e) :
    compiledEpr topo (feedbackProgram dir w indices k next) = compiledEpr topo next := by
  induction indices generalizing k with
  | nil => rfl
  | cons i is ih =>
    simp only [feedbackProgram, compiledEpr, gateEprCost, Nat.zero_add]; exact ih (k + 1)

theorem phaseTwos_feedbackProgram_le {n s e : Nat}
    (dir : PhaseDir) (w : Wire) (indices : List (Fin s)) (k : Nat) (next : Straight n s e) :
    ConditionalCatalyst.phaseTwos (feedbackProgram dir w indices k next) ≤
      (if k ≤ 2 then 1 else 0) + ConditionalCatalyst.phaseTwos next := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram]
  | cons i is ih =>
    simp only [feedbackProgram, ConditionalCatalyst.phaseTwos]
    have hrec := ih (k + 1)
    match k with
    | 0 | 1 | 2 | _ + 3 =>
      simp only [ConditionalCatalyst.phaseTwoGate] at hrec ⊢
      split_ifs at hrec ⊢ <;> omega

theorem compiledEpr_fourierCompiled_le (n : Nat) (topo : DistTopology)
    (y : Wire) (dir : PhaseDir) (ws : List Wire) :
    ∀ (start : Nat) (prior : List (Fin start)),
      compiledEpr topo (ConditionalCatalyst.compile y (fourierProgram n dir ws start prior)) ≤
        2 * ws.length := by
  have h1 : ∀ (ws : List Wire) (start : Nat) (prior : List (Fin start)),
      compiledEpr topo (fourierProgram n dir ws start prior) = 0 := by
    intro ws
    induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih =>
      intro start prior
      simp only [fourierProgram, compiledEpr_castFinish, compiledEpr_feedbackProgram, compiledEpr]
      exact ih _ _
  have h2 : ∀ (ws : List Wire) (start : Nat) (prior : List (Fin start)),
      ConditionalCatalyst.phaseTwos (fourierProgram n dir ws start prior) ≤ ws.length := by
    intro ws
    induction ws with
    | nil => intro _ _; simp [fourierProgram, ConditionalCatalyst.phaseTwos]
    | cons w ws ih =>
      intro start prior
      have hcf : ∀ {e₁ e₂} (heq : e₁ = e₂) (p : Straight n start e₁),
          ConditionalCatalyst.phaseTwos (castFinish heq p) = ConditionalCatalyst.phaseTwos p := by
        rintro _ _ rfl _; rfl
      simp only [fourierProgram, hcf, List.length_cons]
      have hf := phaseTwos_feedbackProgram_le dir w prior 2
        (.measure w (fourierProgram n dir ws (start + 1) (Fin.last start :: prior.map Fin.castSucc)))
      simp only [ConditionalCatalyst.phaseTwos, le_refl, ↓reduceIte] at hf
      have hih := ih (start + 1) (Fin.last start :: prior.map Fin.castSucc)
      omega
  intro start prior
  have hc := compiledEpr_conditionalCatalyst_le topo y (fourierProgram n dir ws start prior)
  have hz := h1 ws start prior
  have hp := h2 ws start prior
  omega

theorem endsStrongBarrier_fourierCompiled (n : Nat) (y : Wire) (dir : PhaseDir) (ws : List Wire) :
    ∀ (start : Nat) (prior : List (Fin start)),
      EndsStrongBarrier (ConditionalCatalyst.compile y (fourierProgram n dir ws start prior)) ∧
      (ws ≠ [] → IsNonEmpty (ConditionalCatalyst.compile y (fourierProgram n dir ws start prior))) := by
  have hfb : ∀ {s e : Nat} (w : Wire) (indices : List (Fin s)) (k : Nat) (nxt : Straight n s e),
      EndsStrongBarrier (ConditionalCatalyst.compile y nxt) →
      IsNonEmpty (ConditionalCatalyst.compile y nxt) →
      EndsStrongBarrier (ConditionalCatalyst.compile y (feedbackProgram dir w indices k nxt)) ∧
      IsNonEmpty (ConditionalCatalyst.compile y (feedbackProgram dir w indices k nxt)) := by
    intro s e w indices k nxt heb hne
    induction indices generalizing k with
    | nil => exact ⟨heb, hne⟩
    | cons i is ih =>
      have hrec := ih (k + 1)
      have heq : ConditionalCatalyst.compile y (feedbackProgram dir w (i :: is) k nxt) =
          (ConditionalCatalyst.recordLiterals i true (ConditionalCatalyst.replacement y (.P dir k w)) .done).append
            (ConditionalCatalyst.compile y (feedbackProgram dir w is (k + 1) nxt)) := by
        simp [feedbackProgram, ConditionalCatalyst.compile, recordLiterals_append, Straight.append]
      rw [heq]
      exact ⟨endsStrongBarrier_append _ _ hrec.1 hrec.2, isNonEmpty_append_right _ _ hrec.2⟩
  induction ws with
  | nil => intro _ _; exact ⟨trivial, fun h => absurd rfl h⟩
  | cons w ws ih =>
    intro start prior
    unfold fourierProgram
    rw [conditionalCatalyst_castFinish]
    have hmeas_ne : IsNonEmpty (ConditionalCatalyst.compile y
        (.measure w (fourierProgram n dir ws (start + 1) (Fin.last start :: prior.map Fin.castSucc)))) := by
      simp [ConditionalCatalyst.compile, IsNonEmpty]
    have hmeas_eb : EndsStrongBarrier (ConditionalCatalyst.compile y
        (.measure w (fourierProgram n dir ws (start + 1) (Fin.last start :: prior.map Fin.castSucc)))) := by
      simp only [ConditionalCatalyst.compile]
      cases ws with
      | nil => trivial
      | cons w' ws' =>
        have hih := ih (start + 1) (Fin.last start :: prior.map Fin.castSucc)
        exact endsStrongBarrier_measure_of w _ hih.1 (hih.2 (by simp))
    have hres := hfb w prior 2 _ hmeas_eb hmeas_ne
    exact ⟨endsStrongBarrier_castFinish _ _ hres.1, fun _ => isNonEmpty_castFinish _ _ hres.2⟩

theorem compileLower_mapH_props {n s : Nat} (topo : DistTopology) (q y : Wire)
    (ws : List Wire) (hne : ws ≠ []) (start : Nat) (recs : Fin s → Fin start) :
    let r := compileLower (n := n) q y (literalProgram (ws.map Gate.H)) start recs
    StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧ IsNonEmpty r.program ∧ compiledEpr topo r.program = 0 := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons w ws ih =>
    cases ws with
    | nil =>
      simp only [List.map, literalProgram, gateProgram, compileLower, AndGadget.lower,
        ConditionalCatalyst.compile, AndGadget.literals, List.foldr, ConditionalCatalyst.replacement]
      exact ⟨trivial, trivial, trivial, rfl⟩
    | cons w' ws' =>
      have hrec := ih (by simp)
      simp only [List.map, literalProgram, gateProgram, compileLower, AndGadget.lower,
        ConditionalCatalyst.compile, AndGadget.literals, List.foldr, ConditionalCatalyst.replacement] at hrec ⊢
      exact ⟨trivial, endsStrongBarrier_gate_of _ _ hrec.2.1 hrec.2.2.1, trivial,
        by simp only [compiledEpr, templateSlotGate, gateEprCost, Nat.zero_add] at hrec ⊢; exact hrec.2.2.2⟩

theorem compileLower_adjMapH_props {n s : Nat} (topo : DistTopology) (q y : Wire)
    (ws : List Wire) (hne : ws ≠ []) (start : Nat) (recs : Fin s → Fin start) :
    let r := compileLower (n := n) q y (literalProgram (Circuit.adjoint (ws.map Gate.H))) start recs
    StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧ IsNonEmpty r.program ∧ compiledEpr topo r.program = 0 := by
  have hrev : Circuit.adjoint (ws.map Gate.H) = ws.reverse.map Gate.H := by
    simp [Circuit.adjoint, List.map_reverse, List.map_map, Function.comp_def, Gate.adjoint]
  rw [hrev]
  exact compileLower_mapH_props topo q y ws.reverse (by simp [hne]) start recs

theorem compiledEpr_andFwd_le {n s : Nat} (topo : DistTopology) (q y : Wire)
    (hqy : topo.owner q = topo.owner y) (c a t : Wire) :
    compiledEpr topo (andFwd (n := n) (s := s) q y c a t) ≤ 10 := by
  unfold andFwd
  split_ifs with hca
  · simp [compiledEpr]
  · rw [compiledEpr_castStraight]
    have hnorm : ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t) = [.CCX c a t] := by
      simp [mkAndFwdProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, hca]
    have hgen : ∀ (P : ECDSAAdd.Program), P = [.CCX c a t] →
        compiledEpr topo (compileLower (n := n) q y (Bridge.translate (WEX.literalT P) 0) s Fin.elim0).program ≤ 10 := by
      rintro _ rfl
      have hres : AndGadget.residue (Bridge.translate (WEX.literalT (n := n) [.CCX c a t]) 0) = 0 :=
        WEXCredit.literal_residue [.CCX c a t] 0
      have h1 := compiledEpr_compileLower_same_qy_le topo q y hqy _ hres s Fin.elim0
      have h0 : compiledEprNoCCX topo (Bridge.translate (WEX.literalT (n := n) [.CCX c a t]) 0) = 0 := rfl
      have ha : AndGadget.added (Bridge.translate (WEX.literalT (n := n) [.CCX c a t]) 0) = 1 := rfl
      omega
    exact hgen (ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t)) hnorm

theorem andFwd_endsStrongBarrier {n s : Nat} (q y c a t : Wire) :
    EndsStrongBarrier (andFwd (n := n) (s := s) q y c a t) ∧
    IsNonEmpty (andFwd (n := n) (s := s) q y c a t) := by
  unfold andFwd
  split_ifs with hca
  · exact ⟨trivial, trivial⟩
  · have hnorm : ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t) = [.CCX c a t] := by
      simp [mkAndFwdProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, hca]
    have hgen : ∀ (P : ECDSAAdd.Program), P = [.CCX c a t] →
        EndsStrongBarrier (compileLower (n := n) q y (Bridge.translate (WEX.literalT P) 0) s Fin.elim0).program ∧
        IsNonEmpty (compileLower (n := n) q y (Bridge.translate (WEX.literalT P) 0) s Fin.elim0).program := by
      rintro _ rfl
      simp only [WEX.literalT, List.map, Bridge.translate, Bridge.TInstr.step, compileLower,
        AndGadget.lower, AndGadget.toffoliPrefix, AndGadget.andCompute, AndGadget.parityPhase,
        AndGadget.xorPhase, ConditionalCatalyst.compile, AndGadget.literals,
        ConditionalCatalyst.recordLiterals, List.cons_append, List.nil_append, List.foldr,
        ConditionalCatalyst.replacement, Catalyst.kick, controlledZ, NaiveChallenge.castFinish,
        EndsStrongBarrier, IsStrongBarrierGate, IsNonEmpty]
      exact ⟨trivial, trivial⟩
    have hres := hgen (ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t)) hnorm
    exact ⟨endsStrongBarrier_castStraight _ _ hres.1, isNonEmpty_castStraight _ _ hres.2⟩

theorem compiledEpr_andUncomp_le {n s : Nat} (topo : DistTopology) (c a t : Wire) :
    compiledEpr topo (andUncomp (n := n) (s := s) c a t) ≤ 1 := by
  unfold andUncomp
  rw [compiledEpr_castStraight]
  simp only [CatProg.noT, mkAndUncompProg, ECDSAAdd.Baselines.normalizeProgram,
    ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.Baselines.normalizeCorrection,
    WEX.literalT, List.map, Bridge.translate, Bridge.TInstr.step, Bridge.corrsCircuit,
    List.flatMap_nil, List.flatMap_cons, List.append_nil, Bridge.recordGates,
    NaiveChallenge.castFinish, compiledEpr]
  by_cases hca : c = a
  · simp [hca, Bridge.corrCircuit, pauliZ, Bridge.recordGates, compiledEpr, gateEprCost]
  · simp only [hca, ↓reduceIte, Bridge.corrCircuit, controlledZ, Bridge.recordGates,
      compiledEpr, gateEprCost, Nat.zero_add, Nat.add_zero]
    exact gateEprCost_cx_le topo c a

theorem andUncomp_barriers {n s : Nat} (c a t : Wire) :
    StartsStrongBarrier (andUncomp (n := n) (s := s) c a t) ∧
    EndsStrongBarrier (andUncomp (n := n) (s := s) c a t) ∧
    IsNonEmpty (andUncomp (n := n) (s := s) c a t) := by
  unfold andUncomp
  refine ⟨startsStrongBarrier_castStraight _ _ ?_,
          endsStrongBarrier_castStraight _ _ ?_,
          isNonEmpty_castStraight _ _ ?_⟩
  · dsimp only [CatProg.noT, mkAndUncompProg, ECDSAAdd.Baselines.normalizeProgram,
      ECDSAAdd.Baselines.normalizeInstr, WEX.literalT, List.map, Bridge.translate, Bridge.TInstr.step]
    trivial
  · simp only [CatProg.noT, mkAndUncompProg, ECDSAAdd.Baselines.normalizeProgram,
      ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.Baselines.normalizeCorrection,
      WEX.literalT, List.map, Bridge.translate, Bridge.TInstr.step, Bridge.corrsCircuit,
      List.flatMap_nil, List.flatMap_cons, List.append_nil, Bridge.recordGates,
      NaiveChallenge.castFinish, EndsStrongBarrier]
    by_cases hca : c = a
    · simp [hca, Bridge.corrCircuit, pauliZ, Bridge.recordGates, EndsStrongBarrier, IsStrongBarrierGate]
    · simp [hca, Bridge.corrCircuit, controlledZ, Bridge.recordGates, EndsStrongBarrier, IsStrongBarrierGate]
  · dsimp only [CatProg.noT, mkAndUncompProg, ECDSAAdd.Baselines.normalizeProgram,
      ECDSAAdd.Baselines.normalizeInstr, WEX.literalT, List.map, Bridge.translate, Bridge.TInstr.step]
    trivial

theorem split6_4_pointX_props :
    ∀ ch ∈ split6_4 pointX, 1 ≤ ch.2.length ∧ ch.2.length ≤ 5 ∧
      ch.1 < 1355 ∧ ch.1 ∉ ybTmp ∧ ch.1 ∉ ybCarry := by
  have hge1 : ∀ ch ∈ split6_4 pointX, 1 ≤ ch.2.length := by decide
  have hnotPool : ∀ w : Nat, 263 ≤ w → w < 519 → w ∉ cleanPool823 := by
    intro w h1 h2 hm
    simp only [cleanPool823, List.mem_append, List.mem_range'_1] at hm
    rcases hm with ((h | h) | h) | h <;> omega
  intro ch hch
  have hpr := split6_4_chunk_props pointX ch hch
  have hmemX : ch.1 ∈ pointX := by
    have h1 : 1 ≤ (ch.1 :: ch.2).count ch.1 := List.count_pos_iff.mpr List.mem_cons_self
    exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by omega) (hpr.2 ch.1))
  have hrange : 263 ≤ ch.1 ∧ ch.1 < 519 := by
    simp only [pointX, List.mem_range'_1] at hmemX
    dsimp only [Wire] at hmemX ⊢; omega
  have hnp : ch.1 ∉ cleanPool823 := hnotPool ch.1 hrange.1 hrange.2
  exact ⟨hge1 ch hch, hpr.1, Nat.lt_trans hrange.2 (by decide),
    fun hm => hnp (List.mem_of_mem_take hm),
    fun hm => hnp (List.mem_of_mem_drop (List.mem_of_mem_take hm))⟩

/-! ### Generic `CX`-Step, `clCXWord`, `unaryIterSome`, & `axisCat` Batched Lifting -/

theorem batchedEpr_gate_cx_le_add_one {n s e : Nat} (topo : DistTopology)
    (tg : TemplateGate n) (c t : Wire) (hslot : templateSlotGate tg = .CX c t)
    (u : Straight n s e)
    (hnoMix : ∀ i₁ v₁ g₁ tg₂ r, u ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r))
    (hstop : splitBurst topo c u = ([], u)) :
    batchedEpr topo (.gate tg u) ≤ 1 + batchedEpr topo u := by
  have hmx : headRemoteMixedCtrl topo (.gate tg u) = none := by
    cases u with
    | recordGate i₁ v₁ g₁ next₁ =>
      cases g₁ with
      | CX s₁ t₁ =>
        cases next₁ with
        | gate tg₂ next₂ => exact absurd rfl (hnoMix i₁ v₁ (.CX s₁ t₁) tg₂ next₂)
        | _ => rfl
      | _ => rfl
    | _ => rfl
  cases hb : burstStart topo (.gate tg u) with
  | none =>
    rw [batchedEpr_none_gate topo tg u hb, hslot]
    have hc := gateEprCost_cx_le topo c t
    omega
  | some ctrl =>
    rw [batchedEpr_some topo (.gate tg u) ctrl hb]
    simp only [burstStart, hmx, headRemoteCxCtrl, hslot] at hb
    split_ifs at hb with hcond
    cases hb
    have hcx : isCxStep topo c (templateSlotGate tg) = some t := by
      simp [isCxStep, hslot, hcond.1, hcond.2.1, hcond.2.2.1]
    have hsp : splitBurst topo c (.gate tg u) = ([.cx (.template tg) c t], u) := by
      cases u with
      | recordGate i₁ v₁ g₁ next₁ =>
        cases g₁ with
        | CX s₁ t₁ =>
          cases next₁ with
          | gate tg₂ next₂ => exact absurd rfl (hnoMix i₁ v₁ (.CX s₁ t₁) tg₂ next₂)
          | _ => simp only [splitBurst, hcx, hstop]
        | _ => simp only [splitBurst, hcx, hstop]
      | _ => simp only [splitBurst, hcx, hstop]
    rw [hsp]
    dsimp only
    have hq : (burstQpus topo c ([.cx (.template tg) c t] : List (BurstItem n s))).length ≤ 1 := by
      have h1 := burstQpus_cons_le_add_one topo c (.cx (.template tg) c t : BurstItem n s) List.nil
      have h0 : (burstQpus topo c (List.nil : List (BurstItem n s))).length = 0 := rfl
      omega
    omega

theorem clCXWord_burst {n s : Nat} (topo : DistTopology)
    (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s)
    (hctrl : ctrl < topo.dataLimit) (hws : ∀ w ∈ ws, w < topo.dataLimit ∧ w ≠ ctrl) :
    ∃ items : List (BurstItem n s),
      (∀ it ∈ items, BurstItemValid topo ctrl it) ∧
      clCXWord (n := n) ctrl ws v = reconstructBurst items .done := by
  induction ws with
  | nil => exact ⟨[], (fun _ h => nomatch h), rfl⟩
  | cons w ws ih =>
    have hw := hws w List.mem_cons_self
    obtain ⟨items, hval, hprog⟩ := ih (fun i => v i.succ) (fun u hu => hws u (List.mem_cons_of_mem _ hu))
    refine ⟨.cx (.record (v 0) true (.CX ctrl w)) ctrl w :: items, ?_, ?_⟩
    · intro it hit
      rcases List.mem_cons.mp hit with rfl | hm
      · exact ⟨rfl, rfl, hw.2.symm, hctrl, hw.1⟩
      · exact hval it hm
    · simp only [clCXWord, reconstructBurst, hprog]

theorem apply_clCXWord_noMix_and_stop {n₁ n₂ s : Nat} (topo : DistTopology)
    (T : StraightTransform n₁ n₂) (ctrl c' : Wire) (hne : c' ≠ ctrl)
    (ws : List Wire) (v : ClVec ws.length s) :
    (∀ i₁ v₁ g₁ tg₂ r, T.apply (clCXWord (n := n₁) ctrl ws v) ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) ∧
    splitBurst topo c' (T.apply (clCXWord (n := n₁) ctrl ws v)) = ([], T.apply (clCXWord (n := n₁) ctrl ws v)) := by
  cases ws with
  | nil =>
    simp only [clCXWord, T.apply_done]
    exact ⟨(fun _ _ _ _ _ h => by cases h),
      splitBurst_eq_nil_of_startsBarrier topo c' .done (by simp [StartsBarrier])⟩
  | cons w ws =>
    simp only [clCXWord]
    rw [T.apply_recordGate_nonP (v 0) true (.CX ctrl w) _ (by intro _ _ _ h; cases h)]
    refine ⟨?_, ?_⟩
    · intro i₁ v₁ g₁ tg₂ r h
      simp only [Straight.recordGate.injEq] at h
      rcases h with ⟨_, _, _, htail⟩
      cases ws with
      | nil =>
        have h1 : T.apply (clCXWord (n := n₁) ctrl List.nil (fun i => v i.succ)) = .done := T.apply_done
        rw [h1] at htail
        cases htail
      | cons w' ws' =>
        have h1 : T.apply (clCXWord (n := n₁) ctrl (w' :: ws') (fun i => v i.succ)) =
            .recordGate (v 1) true (.CX ctrl w') (T.apply (clCXWord ctrl ws' _)) :=
          T.apply_recordGate_nonP (v 1) true (.CX ctrl w') _ (by intro _ _ _ h'; cases h')
        rw [h1] at htail
        cases htail
    · rw [splitBurst_recordGate]
      have hcx : isCxStep topo c' (.CX ctrl w) = none := by
        simp [isCxStep, hne.symm]
      rw [hcx]

theorem batchedEpr_clCXWord_le {n₁ n₂ s : Nat} (topo : DistTopology)
    (T : StraightTransform n₁ n₂) (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s)
    (hctrl : ctrl < topo.dataLimit) (hws : ∀ w ∈ ws, w < topo.dataLimit ∧ w ≠ ctrl) :
    batchedEpr topo (T.apply (clCXWord (n := n₁) ctrl ws v)) ≤ topo.numQpus - 1 := by
  obtain ⟨items, hval, hprog⟩ := clCXWord_burst (n := n₁) topo ctrl ws v hctrl hws
  rw [hprog, T.apply_reconstructBurst topo ctrl items hval, T.apply_done]
  exact batchedEpr_reconstructBurst_done_le topo ctrl (items.map T.mapBurstItem)
    (T.mapBurstItem_valid topo ctrl items hval)

theorem compiledEpr_unaryIterSome_zeroLeaf_le {n s0 : Nat} (topo : DistTopology)
    (q y : Wire) (hqy : topo.owner q = topo.owner y)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, compiledEpr topo (leaf cur hle c idx) = 0) :
    ∀ (c : Wire) (addrs ancs : List Wire), ancs.length = addrs.length →
      ∀ (base s : Nat) (hle : s0 ≤ s),
      compiledEpr topo (unaryIterSome q y leaf c addrs ancs base s hle) ≤
        12 * (2 ^ addrs.length - 1) := by
  intro c addrs
  induction addrs generalizing c with
  | nil =>
    intro ancs _ base s hle
    simp [unaryIterSome, compiledEpr_castStraight, hleaf]
  | cons a rest ih =>
    intro ancs hlen base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs =>
      have hlen' : ancs.length = rest.length := by simp at hlen; exact hlen
      unfold unaryIterSome
      rw [compiledEpr_castStraight, compiledEpr_append, compiledEpr_append, compiledEpr_append]
      have h1 : compiledEpr topo (.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)) ≤ 10 := by
        simp only [compiledEpr, templateSlotGate, gateEprCost, Nat.zero_add]
        exact compiledEpr_andFwd_le topo q y hqy c a t
      have h2 := ih t ancs hlen' base (s + 1) (by omega)
      have h3 : compiledEpr topo (.gate (.literal (.X a)) (.gate (.literal (.CX c t))
          (unaryIterSome q y leaf t rest ancs (base + 2 ^ rest.length)
            (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)))) ≤ 1 + 12 * (2 ^ rest.length - 1) := by
        simp only [compiledEpr, templateSlotGate]
        have hx0 : gateEprCost topo (.X a) = 0 := rfl
        have hcx := gateEprCost_cx_le topo c t
        have hrec := ih t ancs hlen' (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
        omega
      have h4 := compiledEpr_andUncomp_le (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) topo c a t
      have hp : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, pow_succ']
      omega

theorem unaryIterSome_barriers {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur) :
    ∀ (c : Wire) (a : Wire) (rest : List Wire) (t : Wire) (ancs : List Wire)
      (base s : Nat) (hle : s0 ≤ s),
      StartsStrongBarrier (unaryIterSome q y leaf c (a :: rest) (t :: ancs) base s hle) ∧
      EndsStrongBarrier (unaryIterSome q y leaf c (a :: rest) (t :: ancs) base s hle) ∧
      IsNonEmpty (unaryIterSome q y leaf c (a :: rest) (t :: ancs) base s hle) := by
  intro c a rest t ancs base s hle
  unfold unaryIterSome
  have hu := andUncomp_barriers (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t
  refine ⟨startsStrongBarrier_castStraight _ _
            (startsStrongBarrier_append _ _
              (startsStrongBarrier_append _ _
                (startsStrongBarrier_append _ _ trivial trivial)
                (isNonEmpty_append_left _ _ trivial))
              (isNonEmpty_append_left _ _ (isNonEmpty_append_left _ _ trivial))),
          endsStrongBarrier_castStraight _ _ (endsStrongBarrier_append _ _ hu.2.1 hu.2.2),
          isNonEmpty_castStraight _ _ (isNonEmpty_append_right _ _ hu.2.2)⟩

theorem batchedEpr_unaryIterSome_clCXWord_le {n₁ n₂ s0 : Nat} (topo : DistTopology)
    (q y : Wire) (hqy : topo.owner q = topo.owner y) (T : StraightTransform n₁ n₂)
    (tmp : List Wire) (htmp_lt : ∀ w ∈ tmp, w < topo.dataLimit) (cnt : Nat)
    (tbl : ∀ v, v < cnt → ClVec tmp.length s0) :
    ∀ (c : Wire) (addrs ancs : List Wire), ancs.length = addrs.length →
      c < topo.dataLimit → c ∉ tmp →
      (∀ w ∈ ancs, w < topo.dataLimit) → (∀ w ∈ ancs, w ∉ tmp) →
      (c :: ancs).Nodup →
      ∀ (base s : Nat) (hle : s0 ≤ s),
      batchedEpr topo (T.apply (unaryIterSome (n := n₁) q y
        (fun _ hle' ctrl idx =>
          if hidx : idx < cnt then clCXWord ctrl tmp (castVec hle' (tbl idx hidx)) else .done)
        c addrs ancs base s hle)) ≤
        (topo.numQpus - 1) * 2 ^ addrs.length + 12 * (2 ^ addrs.length - 1) := by
  intro c addrs
  induction addrs generalizing c with
  | nil =>
    intro ancs _ hc_lt hc_not _ _ _ base s hle
    unfold unaryIterSome
    rw [T.apply_castStraight, batchedEpr_castStraight]
    simp only [List.length_nil, pow_zero, Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    split_ifs with hidx
    · exact batchedEpr_clCXWord_le topo T c tmp _ hc_lt (fun w hw => ⟨htmp_lt w hw, fun he => hc_not (he ▸ hw)⟩)
    · rw [T.apply_done, batchedEpr_done]; omega
  | cons a rest ih =>
    intro ancs hlen hc_lt hc_not hancs_lt hancs_not hnd base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs =>
      have hlen' : ancs.length = rest.length := by simp at hlen; exact hlen
      have hct : c ≠ t := fun he => (List.nodup_cons.mp hnd).1 (he ▸ List.mem_cons_self)
      have hnd' : (t :: ancs).Nodup := (List.nodup_cons.mp hnd).2
      have ht_lt : t < topo.dataLimit := hancs_lt t List.mem_cons_self
      have ht_not : t ∉ tmp := hancs_not t List.mem_cons_self
      have hancs_lt' : ∀ w ∈ ancs, w < topo.dataLimit := fun w hw => hancs_lt w (List.mem_cons_of_mem _ hw)
      have hancs_not' : ∀ w ∈ ancs, w ∉ tmp := fun w hw => hancs_not w (List.mem_cons_of_mem _ hw)
      unfold unaryIterSome
      rw [T.apply_castStraight, batchedEpr_castStraight]
      let p1 := Straight.gate (n := n₁) (start := s) (.literal (.X a)) (andFwd q y c a t)
      let p2 := unaryIterSome (n := n₁) q y
        (fun cur hle' ctrl idx =>
          if hidx : idx < cnt then clCXWord ctrl tmp (castVec hle' (tbl idx hidx)) else .done)
        t rest ancs base (s + 1) (by omega)
      let subR := unaryIterSome (n := n₁) q y
        (fun cur hle' ctrl idx =>
          if hidx : idx < cnt then clCXWord ctrl tmp (castVec hle' (tbl idx hidx)) else .done)
        t rest ancs (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
      let p3 := Straight.gate (n := n₁) (.literal (.X a)) (.gate (.literal (.CX c t)) subR)
      let p4 := andUncomp (n := n₁) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t
      change batchedEpr topo (T.apply (((p1.append p2).append p3).append p4)) ≤ _
      have hp1_eb : EndsStrongBarrier p1 :=
        endsStrongBarrier_gate_of _ _ (andFwd_endsStrongBarrier q y c a t).1 (andFwd_endsStrongBarrier q y c a t).2
      have hp3_sb : StartsStrongBarrier p3 := trivial
      have hp4_sb : StartsStrongBarrier p4 := (andUncomp_barriers c a t).1
      rw [T.batchedEpr_append_of_startsStrong topo _ p4 hp4_sb,
          T.batchedEpr_append_of_startsStrong topo _ p3 hp3_sb,
          T.batchedEpr_append_of_endsStrong topo p1 p2 hp1_eb]
      have h1 : batchedEpr topo (T.apply p1) ≤ 10 := by
        refine (T.batchedEpr_le_compiledEpr topo p1).trans ?_
        simp only [p1, compiledEpr, templateSlotGate, gateEprCost, Nat.zero_add]
        exact compiledEpr_andFwd_le topo q y hqy c a t
      have h2 : batchedEpr topo (T.apply p2) ≤ (topo.numQpus - 1) * 2 ^ rest.length + 12 * (2 ^ rest.length - 1) :=
        ih t ancs hlen' ht_lt ht_not hancs_lt' hancs_not' hnd' base (s + 1) (by omega)
      have h4 : batchedEpr topo (T.apply p4) ≤ 1 :=
        (T.batchedEpr_le_compiledEpr topo p4).trans (compiledEpr_andUncomp_le topo c a t)
      have hsubR_b : batchedEpr topo (T.apply subR) ≤
          (topo.numQpus - 1) * 2 ^ rest.length + 12 * (2 ^ rest.length - 1) :=
        ih t ancs hlen' ht_lt ht_not hancs_lt' hancs_not' hnd'
          (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
      have hsubR_props :
          (∀ i₁ v₁ g₁ tg₂ r, T.apply subR ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) ∧
          splitBurst topo c (T.apply subR) = ([], T.apply subR) := by
        cases rest with
        | nil =>
          dsimp only [subR]
          unfold unaryIterSome
          rw [T.apply_castStraight]
          have hcs_eq : ∀ {s' e₁ e₂ : Nat} (h : e₁ = e₂) (u : Straight n₂ s' e₁),
              (∀ i₁ v₁ g₁ tg₂ r, u ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) →
              splitBurst topo c u = ([], u) →
              (∀ i₁ v₁ g₁ tg₂ r, castStraight h u ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) ∧
              splitBurst topo c (castStraight h u) = ([], castStraight h u) := by
            rintro _ _ _ rfl _ h1 h2; exact ⟨h1, h2⟩
          apply hcs_eq
          · split_ifs
            · exact (apply_clCXWord_noMix_and_stop topo T t c hct tmp _).1
            · rw [T.apply_done]; intro _ _ _ _ _ h; cases h
          · split_ifs
            · exact (apply_clCXWord_noMix_and_stop topo T t c hct tmp _).2
            · rw [T.apply_done]; exact splitBurst_eq_nil_of_startsBarrier topo c .done trivial
        | cons a' rest' =>
          cases ancs with
          | nil => simp at hlen'
          | cons t' ancs' =>
            have hsb : StartsStrongBarrier subR :=
              (unaryIterSome_barriers q y _ t a' rest' t' ancs' _ _ _).1
            have hsb2 : StartsBarrier (T.apply subR) := T.startsBarrier_of_strong subR hsb
            refine ⟨?_, splitBurst_eq_nil_of_startsBarrier topo c (T.apply subR) hsb2⟩
            dsimp only [subR]
            unfold unaryIterSome
            rw [T.apply_castStraight]
            have hcs_gate : ∀ {s' e₁ e₂ : Nat} (h : e₁ = e₂) (u : Straight n₂ s' e₁),
                (∀ i₁ v₁ g₁ tg₂ r, u ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) →
                ∀ i₁ v₁ g₁ tg₂ r, castStraight h u ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r) := by
              rintro _ _ _ rfl _ hu; exact hu
            apply hcs_gate
            simp only [Straight.append]
            rw [T.apply_gate_nonP (.literal (.X a')) _ (by intro _ _ _ h; cases h)]
            intro _ _ _ _ _ h; cases h
      have h3 : batchedEpr topo (T.apply p3) ≤ 1 + batchedEpr topo (T.apply subR) := by
        have hp3_eq : p3 = (Straight.gate (.literal (.X a)) .done).append (.gate (.literal (.CX c t)) subR) := rfl
        rw [hp3_eq, T.batchedEpr_append_of_endsStrong topo (.gate (.literal (.X a)) .done) _
            (by simp [EndsStrongBarrier, IsStrongBarrierGate, templateSlotGate])]
        have hx0 : batchedEpr topo (T.apply (Straight.gate (n := n₁) (start := s + 1 + 2 * (2 ^ rest.length - 1))
            (.literal (.X a)) .done)) = 0 :=
          Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans (by rfl))
        rw [hx0, Nat.zero_add,
            T.apply_gate_nonP (.literal (.CX c t)) subR (by intro _ _ _ h; cases h)]
        exact batchedEpr_gate_cx_le_add_one topo (T.mapTG (.literal (.CX c t))) c t
          (by rw [T.mapTG_slot]; rfl) (T.apply subR) hsubR_props.1 hsubR_props.2
      have hp : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, pow_succ']
      have hmul : (topo.numQpus - 1) * (2 * 2 ^ rest.length) =
          (topo.numQpus - 1) * 2 ^ rest.length + (topo.numQpus - 1) * 2 ^ rest.length := by
        rw [Nat.two_mul, Nat.mul_add]
      rw [hmul]
      omega

theorem batchedEpr_axisCat_le {n₁ n₂ : Nat} (topo : DistTopology) (T : StraightTransform n₁ n₂)
    (y : Wire) (ws : List (Single.Window n₁)) (bounds : List Nat)
    (hrel : List.Forall₂ (fun w b => ∀ start, batchedEpr topo (T.apply (w.program start)) ≤ b) ws bounds)
    (hne_w : ∀ w ∈ ws, w.wires ≠ []) :
    ∀ (start : Nat) (prior : List (Fin start)),
      batchedEpr topo (T.apply (CatAxis.axisCat y ws start prior)) ≤
        bounds.sum + 2 * (ws.map (fun w => w.wires.length)).sum := by
  induction hrel with
  | nil => intro _ _; simp [CatAxis.axisCat, T.apply_done, batchedEpr_done]
  | @cons w b ws bs hhd _ ih =>
    intro start prior
    unfold CatAxis.axisCat
    rw [T.apply_castFinish, batchedEpr_castFinish]
    have hw_ne : w.wires ≠ [] := hne_w w List.mem_cons_self
    have hpre_eq : ∀ (ws' : List Wire) {s e : Nat} (p : Straight n₁ s e),
        prepareOuterBank ws' p = (prepareOuterBank ws' .done).append p := by
      intro ws' s e p
      induction ws' with
      | nil => rfl
      | cons u us ihu =>
        simp only [prepareOuterBank, List.foldr_cons, Straight.append]
        exact congrArg (Straight.gate _) ihu
    have hpre_eb : ∀ (ws' : List Wire), EndsStrongBarrier (prepareOuterBank (n := n₁) (s := start) ws' .done) := by
      intro ws'
      induction ws' with
      | nil => trivial
      | cons u us ihu =>
        cases us with
        | nil => trivial
        | cons u' us' =>
          simp only [prepareOuterBank, List.foldr_cons, EndsStrongBarrier]
          exact ihu
    have hfou_res := endsStrongBarrier_fourierCompiled n₁ y .inverse w.wires (start + w.count) (bankPrior w.count prior)
    have hfou_eb := hfou_res.1
    have hfou_ne := hfou_res.2 hw_ne
    have hfou_sb : StartsStrongBarrier (ConditionalCatalyst.compile y
        (fourierProgram n₁ .inverse w.wires (start + w.count) (bankPrior w.count prior))) := by
      cases hw' : w.wires with
      | nil => trivial
      | cons u us =>
        unfold fourierProgram
        rw [conditionalCatalyst_castFinish]
        apply startsStrongBarrier_castFinish
        cases bankPrior w.count prior with
        | nil => simp [feedbackProgram, ConditionalCatalyst.compile, StartsStrongBarrier]
        | cons i is =>
          simp only [feedbackProgram, ConditionalCatalyst.compile, ConditionalCatalyst.replacement,
            ConditionalCatalyst.inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint, Gate.adjoint,
            List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil, List.map_append,
            List.map_cons, List.map_nil, ConditionalCatalyst.recordLiterals, List.foldr,
            StartsStrongBarrier, IsStrongBarrierGate]
    rw [T.batchedEpr_append_of_startsStrong topo _ _
          (startsStrongBarrier_append _ _ (startsStrongBarrier_castFinish _ _ hfou_sb) (isNonEmpty_castFinish _ _ hfou_ne)),
        T.batchedEpr_append_of_endsStrong topo _ _ (endsStrongBarrier_castFinish _ _ hfou_eb),
        T.apply_castFinish, batchedEpr_castFinish,
        hpre_eq w.wires.reverse,
        T.batchedEpr_append_of_endsStrong topo _ _ (hpre_eb w.wires.reverse)]
    simp only [List.sum_cons, List.map_cons]
    have hpre0 : batchedEpr topo (T.apply (prepareOuterBank (n := n₁) (s := start) w.wires.reverse .done)) = 0 :=
      Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo _).trans
        (by rw [compiledEpr_prepareOuterBank]; rfl))
    have hw := hhd start
    have hf := (T.batchedEpr_le_compiledEpr topo _).trans
      (compiledEpr_fourierCompiled_le n₁ topo y .inverse w.wires (start + w.count) (bankPrior w.count prior))
    have hrest := ih (fun x hx => hne_w x (List.mem_cons_of_mem _ hx))
      (start + w.count + w.wires.length) (Single.nextPrior w.count w.wires.length prior)
    omega

end

end ShorECDLP.Entrant.BatchedLifting
