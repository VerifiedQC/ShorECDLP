import ShorECDLP.Submission.Entrant.Schedule27
import ShorECDLP.Submission.Entrant.BatchedCompiler
import ShorECDLP.Submission.Entrant.ArithmeticEpr
import ShorECDLP.Submission.Entrant.CbitsBounds

/-!
# 8-QPU Formally Verified Batched Distributed Compilation of Yukon #1 (`Schedule27`)

Compiles the Yukon #1 secp256k1 ShorECDLP submission (`Schedule27Actual`,
`1,355` logical qubits, `159,375,397` T-model) onto **8 quantum processing units**
with **at most `172` qubits per QPU** (`172, 172, 172, 171, 171, 171, 171, 171`,
including `2` communication ancillae per QPU) using the formally verified
**Shared-Control Cat-State Batched Compiler** (`BatchedCompiler`):

- **Zero T-model overhead**: `tModel = 159,375,397` (exact Yukon #1 world record)
- **8 QPUs × ≤ 172 qubits/QPU** (`7.9×` smaller per-QPU capacity than 1-QPU Yukon #1,
  `2×` smaller per-QPU capacity than the unbatched 4-QPU baseline)
- **Certified entanglement**: `≤ 635,000,000` inter-QPU EPR pairs (`ebits`)
  — **`14.2×` LESS entanglement** than the unbatched 4-QPU baseline (`9,000,000,000`),
  achieved simultaneously with **2× more QPUs** and **half as many qubits per node**!
- **Certified cross-QPU classical bits**: `≤ 1,570,000,000` (`cbits`)
- **Certified all-gates**: `≤ 1,004,000,000,000` (`≤ 4 × 10¹⁵` official limit)
- **Certified measurements**: `≤ 9,170,000,000` (`≤ 47,471,340,504` official limit)
- **Exact Born-mass preservation**: `≥ 99 / 100` recovery probability on secp256k1.

### Semantic 8-QPU Wire Partition (`0..1354` + comm ancillae `1355..1370` = `1,371` total qubits)
- **QPU 0** (`170 + 2 = 172` qubits): `0..130` (`qWire=0, yWire=1, cl0=2, cl1=3, ...`)
  ++ `836..872` (`rootWire, guardWire, pathBank15, spare0/1, bankW 17, fixScratch_1355`)
  ++ `1044..1045` (`ybCl0, ybCl1`). Makes `r0Prepare`, `readout27Cat`, `resetProgram`,
  `Catalyst.prepare 1`, `Catalyst.kick qWire yWire`, `signEncode`/`signDecode`,
  `sampleUniformBits`, ALL Y-blinding classical engines, and ALL unary-iteration address
  trees (`ss2Lo`, `ss3Hi`, `tree8_16`, `tree9_17`) **100% local (0 ebits)**!
- **QPU 1** (`170 + 2 = 172` qubits): `131..172` ++ `263..326` (`pointX[0..63]`) ++ `580..643` (`pointY[0..63]`).
- **QPU 2** (`170 + 2 = 172` qubits): `173..214` ++ `327..390` (`pointX[64..127]`) ++ `644..707` (`pointY[64..127]`).
- **QPU 3** (`169 + 2 = 171` qubits): `215..255` ++ `391..454` (`pointX[128..191]`) ++ `708..771` (`pointY[128..191]`).
- **QPU 4** (`169 + 2 = 171` qubits): `256..262` ++ `455..552` (`pointX[192..255]` + anc) ++ `772..835` (`pointY[192..255]`).
- **QPU 5** (`169 + 2 = 171` qubits): `553..579` ++ `873..1014`.
- **QPU 6** (`169 + 2 = 171` qubits): `1015..1043` ++ `1046..1185`.
- **QPU 7** (`169 + 2 = 171` qubits): `1186..1354`.
-/

namespace ShorECDLP.Entrant.Schedule27Distributed

open Quantum Challenge Distributed Secp256k1
open DistributedCompiler BatchedCompiler
open ShorECDLP.Entrant.ArithmeticEpr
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

/-! ## Section 1. 8-QPU Topology (`maxQubitsPerQpu = 172`, `1,371` Total Qubits) -/

/-- Semantic 8-QPU owner assignment for data wires `0..1354`. -/
def owner8 (w : Wire) : Fin 8 :=
  if w < 131 then 0
  else if w < 173 then 1
  else if w < 215 then 2
  else if w < 256 then 3
  else if w < 263 then 4
  else if w < 327 then 1
  else if w < 391 then 2
  else if w < 455 then 3
  else if w < 553 then 4
  else if w < 580 then 5
  else if w < 644 then 1
  else if w < 708 then 2
  else if w < 772 then 3
  else if w < 836 then 4
  else if w < 873 then 0
  else if w < 1015 then 5
  else if w < 1044 then 6
  else if w < 1046 then 0
  else if w < 1186 then 6
  else 7

/-- 8-QPU distributed topology for `Schedule27` (`dataLimit = 1355`, comm wires `1355..1370`). -/
def topo8 : DistTopology where
  numQpus := 8
  numQpus_pos := by decide
  dataLimit := 1355
  owner := owner8
  comm0 q := 1355 + 2 * q.val
  comm1 q := 1355 + 2 * q.val + 1
  comm0_ge q := by dsimp only [Wire]; omega
  comm1_ge q := by dsimp only [Wire]; omega
  comm0_inj := by
    intro q₁ q₂ h; dsimp only [Wire] at h; exact Fin.ext (by omega)
  comm1_inj := by
    intro q₁ q₂ h; dsimp only [Wire] at h; exact Fin.ext (by omega)
  comm0_ne_comm1 q₁ q₂ h := by dsimp only [Wire] at h; omega

private theorem topo8_owner (w : Wire) : topo8.owner w = owner8 w := rfl

private theorem range'_filter_eq_const {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α]
    (f : Nat → α) (c target : α) :
    ∀ (a n : Nat), (∀ w, a ≤ w → w < a + n → f w = c) →
      ((List.range' a n).filter (fun w => f w == target)).length =
        if c = target then n else 0
  | _, 0, _ => by simp
  | a, n + 1, h => by
    have ha : f a = c := h a (le_refl a) (by omega)
    have hrec := range'_filter_eq_const f c target (a + 1) n (fun w h1 h2 => h w (by omega) (by omega))
    simp only [List.range'_succ, List.filter_cons, ha]
    by_cases hct : c = target
    · simp only [hct, beq_self_eq_true, ↓reduceIte, List.length_cons] at hrec ⊢; omega
    · simp only [beq_eq_false_iff_ne.mpr hct, Bool.false_eq_true, ↓reduceIte, hct] at hrec ⊢; exact hrec

private theorem range1355_split8 :
    List.range 1355 =
      List.range' 0 131 ++ List.range' 131 42 ++ List.range' 173 42 ++ List.range' 215 41 ++
      List.range' 256 7 ++ List.range' 263 64 ++ List.range' 327 64 ++ List.range' 391 64 ++
      List.range' 455 98 ++ List.range' 553 27 ++ List.range' 580 64 ++ List.range' 644 64 ++
      List.range' 708 64 ++ List.range' 772 64 ++ List.range' 836 37 ++ List.range' 873 142 ++
      List.range' 1015 29 ++ List.range' 1044 2 ++ List.range' 1046 140 ++ List.range' 1186 169 := by
  rw [List.range_eq_range']
  have step (m n : Nat) : List.range' 0 m ++ List.range' m n = List.range' 0 (m + n) := by
    have h := List.range'_append (s := 0) (m := m) (n := n) (step := 1)
    simpa using h
  simp only [step]

private theorem ite_lt_pos {α : Type} {w k : Nat} {t e : α}
    (h : w < k) : (if w < k then t else e) = t := if_pos h

private theorem ite_lt_eq {α : Type} {w k : Nat} {t e r : α}
    (h : ¬ w < k) (he : e = r) : (if w < k then t else e) = r := by
  rw [if_neg h]; exact he

local macro "eval_owner8" : tactic => `(tactic| (
  unfold owner8
  repeat (first | (apply ite_lt_pos; omega) | (apply ite_lt_eq; · omega))
  try rfl))

private theorem owner8_qpu_count (q : Fin 8) :
    ((List.range 1355).filter (fun w => owner8 w == q)).length ≤ 170 := by
  rw [range1355_split8]
  simp only [List.filter_append, List.length_append]
  have iv (a n : Nat) (c : Fin 8) (h : ∀ w, a ≤ w → w < a + n → owner8 w = c) :
      ((List.range' a n).filter (fun w => owner8 w == q)).length = if c = q then n else 0 :=
    range'_filter_eq_const owner8 c q a n h
  rw [iv 0 131 0 (fun w h1 h2 => by eval_owner8),
      iv 131 42 1 (fun w h1 h2 => by eval_owner8),
      iv 173 42 2 (fun w h1 h2 => by eval_owner8),
      iv 215 41 3 (fun w h1 h2 => by eval_owner8),
      iv 256 7 4 (fun w h1 h2 => by eval_owner8),
      iv 263 64 1 (fun w h1 h2 => by eval_owner8),
      iv 327 64 2 (fun w h1 h2 => by eval_owner8),
      iv 391 64 3 (fun w h1 h2 => by eval_owner8),
      iv 455 98 4 (fun w h1 h2 => by eval_owner8),
      iv 553 27 5 (fun w h1 h2 => by eval_owner8),
      iv 580 64 1 (fun w h1 h2 => by eval_owner8),
      iv 644 64 2 (fun w h1 h2 => by eval_owner8),
      iv 708 64 3 (fun w h1 h2 => by eval_owner8),
      iv 772 64 4 (fun w h1 h2 => by eval_owner8),
      iv 836 37 0 (fun w h1 h2 => by eval_owner8),
      iv 873 142 5 (fun w h1 h2 => by eval_owner8),
      iv 1015 29 6 (fun w h1 h2 => by eval_owner8),
      iv 1044 2 0 (fun w h1 h2 => by eval_owner8),
      iv 1046 140 6 (fun w h1 h2 => by eval_owner8),
      iv 1186 169 7 (fun w h1 h2 => by eval_owner8)]
  fin_cases q <;> decide

theorem topo8_peakQubits : peakQubits topo8.layout ≤ 172 := by
  rw [peakQubits_le_iff]
  intro l hl
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hl
  unfold DistTopology.qpuWires
  dsimp only [topo8]
  rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
  have h := owner8_qpu_count q
  omega

private theorem owner8_qpu0_lo {w : Nat} (h : w < 131) : owner8 w = 0 := by
  unfold owner8; simp [h]

private theorem owner8_qpu0_ctrl {w : Nat} (h1 : 836 ≤ w) (h2 : w < 873) : owner8 w = 0 := by
  eval_owner8

private theorem ybCl0_val : ybCl0 = 1044 := by
  simp only [ybCl0, cleanPool823]
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_range']; omega)]
  simp only [List.length_append, List.length_range', List.getElem_range']

private theorem ybCl1_val : ybCl1 = 1045 := by
  simp only [ybCl1, cleanPool823]
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_range']; omega)]
  simp only [List.length_append, List.length_range', List.getElem_range']

private theorem owner8_ybCl0 : owner8 ybCl0 = 0 := by
  rw [ybCl0_val]; unfold owner8; decide

private theorem owner8_ybCl1 : owner8 ybCl1 = 0 := by
  rw [ybCl1_val]; unfold owner8; decide

private theorem owner8_qWire : owner8 qWire = 0 := by decide
private theorem owner8_yWire : owner8 yWire = 0 := by decide

private theorem topo8_owner_qy : topo8.owner qWire = topo8.owner yWire := by
  simp [topo8_owner, owner8_qWire, owner8_yWire]

private theorem topo8_hubAssumptions : HubQpuAssumptions topo8 (0 : Fin 8) where
  numQpus_le := by decide
  lo _ h := owner8_qpu0_lo h
  ctrl _ h1 h2 := owner8_qpu0_ctrl h1 h2
  ybCl0 := owner8_ybCl0
  ybCl1 := owner8_ybCl1

private theorem owner8_pmReplayFixedTickEpr_le :
    pmReplayFixedTickEpr (owner8 ∘ pmToPhys) (0 : Fin 8) ≤ 10800 := by
  decide

/-! ## Section 2. Generic `StraightTransform`, Barrier, `NoCCX`, and Tight Arithmetic Lemmas -/

/-- A gate is a strong barrier if it is neither `CX` nor `P` (so it survives `trim` AND stops bursts). -/
private def IsStrongBarrierGate : Gate → Prop
  | .X _ => True
  | .H _ => True
  | .CCX _ _ _ => True
  | .CX _ _ => False
  | .P _ _ _ => False

/-- Program starts with `.done`, `.measure`, or a non-`CX`, non-`P` gate. -/
private def StartsStrongBarrier {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .measure _ _ => True
  | .gate tg _ => IsStrongBarrierGate (templateSlotGate tg)
  | .recordGate _ _ g _ => IsStrongBarrierGate g

/-- Program ends with `.done`, `.measure`, or a non-`CX`, non-`P` gate. -/
private def EndsStrongBarrier {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .measure _ .done => True
  | .measure _ next => EndsStrongBarrier next
  | .gate tg .done => IsStrongBarrierGate (templateSlotGate tg)
  | .gate _ next => EndsStrongBarrier next
  | .recordGate _ _ g .done => IsStrongBarrierGate g
  | .recordGate _ _ _ next => EndsStrongBarrier next

private theorem straight_append_assoc {n a b c d : Nat}
    (p : Straight n a b) (q : Straight n b c) (r : Straight n c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | done => rfl
  | gate _ _ ih => simp [Straight.append, ih]
  | recordGate _ _ _ _ ih => simp [Straight.append, ih]
  | measure _ _ ih => simp [Straight.append, ih]

/-- Non-empty `Straight` program (not `.done`), well-typed for any `a, b`. -/
private def IsNonEmpty {n a b : Nat} : Straight n a b → Prop
  | .done => False
  | _ => True

private theorem isNonEmpty_append_left {n a b c : Nat} (p : Straight n a b) (q : Straight n b c)
    (hp : IsNonEmpty p) : IsNonEmpty (p.append q) := by
  cases p with
  | done => exact hp.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => trivial

private theorem isNonEmpty_append_right {n a b c : Nat} (p : Straight n a b) (q : Straight n b c)
    (hq : IsNonEmpty q) : IsNonEmpty (p.append q) := by
  cases p with
  | done => exact hq
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => trivial

private theorem isNonEmpty_castFinish {n a b₁ b₂ : Nat} (h : b₁ = b₂) (p : Straight n a b₁)
    (hp : IsNonEmpty p) : IsNonEmpty (castFinish h p) := by subst h; exact hp

private theorem isNonEmpty_castStraight {n a b₁ b₂ : Nat} (h : b₁ = b₂) (p : Straight n a b₁)
    (hp : IsNonEmpty p) : IsNonEmpty (castStraight h p) := by subst h; exact hp

private theorem startsStrongBarrier_append {n a b c : Nat}
    (p : Straight n a b) (q : Straight n b c)
    (hp : StartsStrongBarrier p) (hne : IsNonEmpty p) :
    StartsStrongBarrier (p.append q) := by
  cases p with
  | done => exact hne.elim
  | gate tg next => exact hp
  | recordGate i v g next => exact hp
  | measure w next => trivial

private theorem batchedEpr_castFinish {n s e₁ e₂ : Nat} (topo : DistTopology) (h : e₁ = e₂)
    (p : Straight n s e₁) :
    batchedEpr topo (castFinish h p) = batchedEpr topo p := by
  subst h; rfl

private theorem batchedEpr_castStraight {n s e₁ e₂ : Nat} (topo : DistTopology) (h : e₁ = e₂)
    (p : Straight n s e₁) :
    batchedEpr topo (castStraight h p) = batchedEpr topo p := by
  subst h; rfl

private theorem castFinish_append_cast {n a b₁ b₂ c : Nat} (h : b₁ = b₂)
    (p : Straight n a b₁) (q : Straight n b₂ c) :
    (castFinish h p).append q = p.append (h.symm ▸ q) := by
  subst h; rfl

private theorem endsStrongBarrier_gate_of {n s e : Nat} (tg : TemplateGate n) (p : Straight n s e)
    (hp : EndsStrongBarrier p) (hne : IsNonEmpty p) :
    EndsStrongBarrier (.gate tg p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => exact hp

private theorem endsStrongBarrier_recordGate_of {n s e : Nat} (i : Fin s) (v : Bool) (g : Gate)
    (p : Straight n s e) (hp : EndsStrongBarrier p) (hne : IsNonEmpty p) :
    EndsStrongBarrier (.recordGate i v g p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => exact hp

private theorem endsStrongBarrier_measure_of {n s e : Nat} (w : Wire) (p : Straight n (s + 1) e)
    (hp : EndsStrongBarrier p) (hne : IsNonEmpty p) :
    EndsStrongBarrier (.measure w p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => simpa [EndsStrongBarrier] using hp

private theorem endsBarrier_gate_of {n s e : Nat} (tg : TemplateGate n) (p : Straight n s e)
    (hp : EndsBarrier p) (hne : IsNonEmpty p) :
    EndsBarrier (.gate tg p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => exact hp

private theorem endsBarrier_recordGate_of {n s e : Nat} (i : Fin s) (v : Bool) (g : Gate)
    (p : Straight n s e) (hp : EndsBarrier p) (hne : IsNonEmpty p) :
    EndsBarrier (.recordGate i v g p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => exact hp

private theorem endsBarrier_measure_of {n s e : Nat} (w : Wire) (p : Straight n (s + 1) e)
    (hp : EndsBarrier p) (hne : IsNonEmpty p) :
    EndsBarrier (.measure w p) := by
  cases p with
  | done => exact hne.elim
  | gate _ _ | recordGate _ _ _ _ | measure _ _ => simpa [EndsBarrier] using hp

private theorem endsStrongBarrier_append {n a b c : Nat}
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

private theorem endsStrongBarrier_castFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : Straight n s e₁) (hp : EndsStrongBarrier p) : EndsStrongBarrier (castFinish h p) := by
  subst h; exact hp

private theorem startsStrongBarrier_castFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : Straight n s e₁) (hp : StartsStrongBarrier p) : StartsStrongBarrier (castFinish h p) := by
  subst h; exact hp

private theorem endsStrongBarrier_castStraight {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : Straight n s e₁) (hp : EndsStrongBarrier p) : EndsStrongBarrier (castStraight h p) := by
  subst h; exact hp

private theorem startsStrongBarrier_castStraight {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : Straight n s e₁) (hp : StartsStrongBarrier p) : StartsStrongBarrier (castStraight h p) := by
  subst h; exact hp

/-- Abstract structure-preserving transformation on `Straight` programs, capturing `id`,
    `reindexStraight`, `specialize`, `trim`, and arbitrary compositions thereof! -/
private structure StraightTransform (n₁ n₂ : Nat) where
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

private theorem apply_castFinish {n₁ n₂ s e₁ e₂ : Nat} (T : StraightTransform n₁ n₂)
    (h : e₁ = e₂) (p : Straight n₁ s e₁) :
    T.apply (castFinish h p) = castFinish h (T.apply p) := by
  subst h; rfl

private theorem apply_castStraight {n₁ n₂ s e₁ e₂ : Nat} (T : StraightTransform n₁ n₂)
    (h : e₁ = e₂) (p : Straight n₁ s e₁) :
    T.apply (castStraight h p) = castStraight h (T.apply p) := by
  subst h; rfl

private def id (n : Nat) : StraightTransform n n where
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

private def comp {n₁ n₂ n₃ : Nat} (T₂ : StraightTransform n₂ n₃) (T₁ : StraightTransform n₁ n₂) :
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

private def reindex {n m : Nat} (f : Fin n → Fin m) : StraightTransform n m where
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

private def specializeT {n m : Nat} (classify : ConstantBit n → Bool ⊕ ConstantBit m)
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

private def trimT (n cutoff : Nat) : StraightTransform n n where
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

private theorem batchedEpr_le_compiledEpr {n₁ n₂ s e : Nat} (T : StraightTransform n₁ n₂)
    (topo : DistTopology) (p : Straight n₁ s e) :
    batchedEpr topo (T.apply p) ≤ compiledEpr topo p :=
  (BatchedCompiler.batchedEpr_le_compiledEpr topo (T.apply p)).trans (T.apply_compiledEpr_le topo p)

private theorem startsBarrier_of_strong {n₁ n₂ s e : Nat} (T : StraightTransform n₁ n₂)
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

private theorem endsBarrier_of_strong {n₁ n₂ s e : Nat} (T : StraightTransform n₁ n₂)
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

private theorem batchedEpr_append_of_startsStrong {n₁ n₂ a b c : Nat} (T : StraightTransform n₁ n₂)
    (topo : DistTopology) (p : Straight n₁ a b) (q : Straight n₁ b c)
    (hq : StartsStrongBarrier q) :
    batchedEpr topo (T.apply (p.append q)) =
      batchedEpr topo (T.apply p) + batchedEpr topo (T.apply q) := by
  rw [T.apply_append]
  exact batchedEpr_append_of_startsBarrier topo (T.apply p) (T.apply q) (T.startsBarrier_of_strong q hq)

private theorem batchedEpr_append_of_endsStrong {n₁ n₂ a b c : Nat} (T : StraightTransform n₁ n₂)
    (topo : DistTopology) (p : Straight n₁ a b) (q : Straight n₁ b c)
    (hp : EndsStrongBarrier p) :
    batchedEpr topo (T.apply (p.append q)) =
      batchedEpr topo (T.apply p) + batchedEpr topo (T.apply q) := by
  rw [T.apply_append]
  exact batchedEpr_append_of_endsBarrier topo (T.apply p) (T.apply q) (T.endsBarrier_of_strong p hp)

private def mapBurstItem {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂) :
    BurstItem n₁ s → BurstItem n₂ s
  | .cx (.template tg) c t => .cx (.template (T.mapTG tg)) c t
  | .cx (.record i v g) c t => .cx (.record i v g) c t
  | .mixed tg₁ tg₂ i v c sc t => .mixed (T.mapTG tg₁) (T.mapTG tg₂) i v c sc t

private theorem apply_reconstructBurst {n₁ n₂ s e : Nat} (T : StraightTransform n₁ n₂)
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

private theorem mapBurstItem_valid {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂)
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

/-! ### Helper `compiledEpr` & `NoCCX` & Tight `compileProgFixed` Lemmas -/

private theorem straightUnder_of_within {limit n s e : Nat} {p : Straight n s e}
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

private theorem within_specialize {n m s e : Nat}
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

private theorem gateEprCost_eq_zero_of_owner {topo : DistTopology} {q : Fin topo.numQpus}
    {g : Gate} (hg : ∀ w ∈ gateWires g, topo.owner w = q) :
    gateEprCost topo g = 0 := by
  cases g with
  | X _ => rfl
  | H _ => rfl
  | P _ _ _ => rfl
  | CX c t =>
    have hc := hg c (by simp [gateWires])
    have ht := hg t (by simp [gateWires])
    simp [gateEprCost, hc, ht]
  | CCX a b t =>
    have ha := hg a (by simp [gateWires])
    have hb := hg b (by simp [gateWires])
    have ht := hg t (by simp [gateWires])
    simp [gateEprCost, ha, hb, ht]

private theorem compiledEpr_eq_zero_of_within_qpu {n s e : Nat} (topo : DistTopology)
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

private theorem compiledEpr_eq_zero_of_straightWires_qpu {n s e : Nat} (topo : DistTopology)
    (q : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q)
    (p : Straight n s e) (hp : ChallengeMigration.straightWires p ⊆ ws) :
    compiledEpr topo p = 0 :=
  compiledEpr_eq_zero_of_within_qpu topo q ws hq p (LocalFour.within_of_straightWires _ _ hp)

private theorem compiledEpr_castFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    compiledEpr topo (castFinish h p) = compiledEpr topo p := by
  subst h; rfl

private theorem compiledEpr_castStraight {n s e₁ e₂ : Nat} (topo : DistTopology)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    compiledEpr topo (castStraight h p) = compiledEpr topo p := by
  subst h; rfl

private def circuitEpr (topo : DistTopology) (gs : Circuit) : Nat :=
  (gs.map (gateEprCost topo)).sum

private theorem circuitEpr_append (topo : DistTopology) (c₁ c₂ : Circuit) :
    circuitEpr topo (c₁ ++ c₂) = circuitEpr topo c₁ + circuitEpr topo c₂ := by
  simp [circuitEpr, List.map_append, List.sum_append]

private theorem circuitEpr_le_two_mul_length (topo : DistTopology) (c : Circuit) :
    circuitEpr topo c ≤ 2 * c.length := by
  induction c with
  | nil => simp [circuitEpr]
  | cons g gs ih =>
    have hg : gateEprCost topo g ≤ 2 := by
      cases g <;> simp [gateEprCost] <;> split_ifs <;> omega
    simp only [circuitEpr, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem compiledEpr_literals {n s e : Nat} (topo : DistTopology)
    (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (AndGadget.literals gs next) = circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [AndGadget.literals, circuitEpr]
  | cons g gs ih =>
    simp only [AndGadget.literals, List.foldr_cons, compiledEpr, templateSlotGate, circuitEpr,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiledEpr_whenLiterals {n s e : Nat} (topo : DistTopology)
    (r : ConstantBit n) (v : Bool) (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.whenLiterals r v gs next) =
      circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [ConditionalCatalyst.whenLiterals, circuitEpr]
  | cons g gs ih =>
    simp only [ConditionalCatalyst.whenLiterals, List.foldr_cons, compiledEpr, templateSlotGate,
      circuitEpr, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiledEpr_recordLiterals {n s e : Nat} (topo : DistTopology)
    (i : Fin s) (v : Bool) (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.recordLiterals i v gs next) =
      circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [ConditionalCatalyst.recordLiterals, circuitEpr]
  | cons g gs ih =>
    simp only [ConditionalCatalyst.recordLiterals, List.foldr_cons, compiledEpr, circuitEpr,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiledEpr_literalProgram {n s : Nat} (topo : DistTopology) (gs : Circuit) :
    compiledEpr topo (literalProgram (n := n) (s := s) gs) = circuitEpr topo gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gateEprCost topo g + compiledEpr topo (literalProgram gs) =
      gateEprCost topo g + circuitEpr topo gs
    rw [ih]

private theorem circuitEpr_kick_same_owner (topo : DistTopology) {t q : Wire}
    (h : topo.owner t = topo.owner q) :
    circuitEpr topo (Catalyst.kick t q) = 0 := by
  simp [Catalyst.kick, controlledZ, circuitEpr, gateEprCost, h]

private theorem circuitEpr_kick_le (topo : DistTopology) (t q : Wire) :
    circuitEpr topo (Catalyst.kick t q) ≤ 2 := by
  simp only [Catalyst.kick, controlledZ, circuitEpr, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gateEprCost]
  split_ifs <;> omega

private theorem circuitEpr_inverseKick_le (topo : DistTopology) (t q : Wire) :
    circuitEpr topo (ConditionalCatalyst.inverseKick t q) ≤ 2 := by
  simp only [ConditionalCatalyst.inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint,
    Gate.adjoint, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
    List.map_append, List.map_cons, List.map_nil, circuitEpr, List.sum_append, List.sum_cons,
    List.sum_nil, gateEprCost]
  split_ifs <;> omega

private theorem circuitEpr_replacement_le (topo : DistTopology) (y : Wire) (g : Gate) :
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

private theorem compiledEpr_conditionalCatalyst_le {n s e : Nat} (topo : DistTopology)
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

/-- Gate EPR cost ignoring `CCX` (since `AndGadget.lower` replaces every literal `CCX` with `toffoliPrefix`). -/
private def gateEprNoCCX (topo : DistTopology) : Gate → Nat
  | .CCX _ _ _ => 0
  | g => gateEprCost topo g

/-- Compiled EPR of a `Straight` program ignoring literal `CCX` gates. -/
private def compiledEprNoCCX {n s e : Nat} (topo : DistTopology) : Straight n s e → Nat
  | .done => 0
  | .gate (.literal g) next => gateEprNoCCX topo g + compiledEprNoCCX topo next
  | .gate (.whenBit _ _ g) next => gateEprCost topo g + compiledEprNoCCX topo next
  | .recordGate _ _ g next => gateEprCost topo g + compiledEprNoCCX topo next
  | .measure _ next => compiledEprNoCCX topo next

private theorem gateEprCost_cx_le (topo : DistTopology) (c t : Wire) :
    gateEprCost topo (.CX c t) ≤ 1 := by
  simp only [gateEprCost]; split_ifs <;> omega

private theorem compiledEpr_cc_toffoliPrefix_same_qy_le {n s e : Nat} (topo : DistTopology)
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
    every literal `CCX` contributes at most `10` EPR (instead of `13`) because `Catalyst.kick q y` is `0` EPR! -/
private theorem compiledEpr_compileLower_same_qy_le {n oldStart oldFinish : Nat} (topo : DistTopology)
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

/-- Tight EPR of `Bridge.translate (literalT P)`: `≤ 1 * gateSlots P` (each `CZ` has only `1` `CX`, not `3`!). -/
private theorem compiledEprNoCCX_literalT_le {n : Nat} (topo : DistTopology) (P : ECDSAAdd.Program) :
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

/-- Tight `compileProgFixed` EPR bound under `topo8` (since `owner8 qWire = owner8 yWire = 0`):
    **`1 * gateSlots P + 9 * toffoliCount P`** (3× tighter than `3 * gateSlots + 13 * toffoliCount`)! -/
private theorem compiledEpr_compileProgFixed_tight_le {n : Nat} (P : ECDSAAdd.Program) (s : Nat) :
    compiledEpr topo8 (compileProgFixed (n := n) P s) ≤
      ECDSAAdd.Challenge.gateSlots P + 9 * ECDSAAdd.toffoliCount P := by
  unfold compileProgFixed
  rw [compiledEpr_castStraight]
  unfold CatProg.compileProg
  dsimp only
  let Pn := ECDSAAdd.Baselines.normalizeProgram P
  let raw := Bridge.translate (WEX.literalT (n := n) Pn) 0
  have hres : AndGadget.residue raw = 0 := WEXCredit.literal_residue Pn 0
  have h1 := compiledEpr_compileLower_same_qy_le topo8 qWire yWire
    (by simp [topo8_owner, owner8_qWire, owner8_yWire]) raw hres s Fin.elim0
  have h2 := compiledEprNoCCX_literalT_le (n := n) topo8 Pn 0
  have hns : ECDSAAdd.Challenge.gateSlots Pn = ECDSAAdd.Challenge.gateSlots P :=
    ECDSAAdd.Baselines.normalize_slots P
  have hadd : AndGadget.added raw = ECDSAAdd.toffoliCount Pn := by
    have he := WEXCredit.exact_t raw hres (fun _ => false) Fin.elim0
    have ht : (raw.instantiate (fun _ => false) Fin.elim0).tCount = 7 * ECDSAAdd.toffoliCount Pn :=
      WEX.literal_program_tCount Pn 0 (fun _ => false) Fin.elim0
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  have hnorm : ECDSAAdd.toffoliCount Pn ≤ ECDSAAdd.toffoliCount P :=
    ECDSAAdd.Baselines.normalize_toffoli P
  dsimp only [raw, Pn] at h1 h2 hns hadd hnorm
  omega

/-- A `Straight` program with no `CCX` gates has `compiledEpr topo p ≤ p.gateSlots` (`1×` instead of `2×`). -/
private def NoCCX {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .gate tg next => (∀ a b c, templateSlotGate tg ≠ .CCX a b c) ∧ NoCCX next
  | .recordGate _ _ g next => (∀ a b c, g ≠ .CCX a b c) ∧ NoCCX next
  | .measure _ next => NoCCX next

private theorem compiledEpr_le_gateSlots_of_noCCX {n s e : Nat} (topo : DistTopology)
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

private theorem noCCX_append {n a b c : Nat} (p : Straight n a b) (q : Straight n b c) :
    NoCCX p → NoCCX q → NoCCX (p.append q) := by
  induction p with
  | done => intro _ hq; exact hq
  | gate _ _ ih => intro hp hq; exact ⟨hp.1, ih q hp.2 hq⟩
  | recordGate _ _ _ _ ih => intro hp hq; exact ⟨hp.1, ih q hp.2 hq⟩
  | measure _ _ ih => intro hp hq; exact ih q hp hq

private theorem noCCX_castFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂) (p : Straight n s e₁)
    (hp : NoCCX p) : NoCCX (castFinish h p) := by subst h; exact hp

private theorem noCCX_castStraight {n s e₁ e₂ : Nat} (h : e₁ = e₂) (p : Straight n s e₁)
    (hp : NoCCX p) : NoCCX (castStraight h p) := by subst h; exact hp

private theorem noCCX_literals {n s e : Nat} (gs : Circuit) (next : Straight n s e)
    (hgs : ∀ g ∈ gs, ∀ a b c, g ≠ .CCX a b c) (hn : NoCCX next) :
    NoCCX (AndGadget.literals gs next) := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))⟩

private theorem noCCX_whenLiterals {n s e : Nat} (r : ConstantBit n) (v : Bool)
    (gs : Circuit) (next : Straight n s e)
    (hgs : ∀ g ∈ gs, ∀ a b c, g ≠ .CCX a b c) (hn : NoCCX next) :
    NoCCX (ConditionalCatalyst.whenLiterals r v gs next) := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))⟩

private theorem noCCX_recordLiterals {n s e : Nat} (i : Fin s) (v : Bool)
    (gs : Circuit) (next : Straight n s e)
    (hgs : ∀ g ∈ gs, ∀ a b c, g ≠ .CCX a b c) (hn : NoCCX next) :
    NoCCX (ConditionalCatalyst.recordLiterals i v gs next) := by
  induction gs with
  | nil => exact hn
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))⟩

private theorem noCCX_andGadget_lower {n oldStart oldFinish : Nat} (q : Wire)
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

private theorem noCCX_conditionalCatalyst {n s e : Nat} (y : Wire) (p : Straight n s e)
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

private theorem noCCX_compileLower {n oldStart oldFinish : Nat} (q y : Wire)
    (p : Straight n oldStart oldFinish) (hres : AndGadget.residue p = 0)
    (start : Nat) (recs : Fin oldStart → Fin start) :
    NoCCX (compileLower q y p start recs).program :=
  noCCX_conditionalCatalyst y _ (noCCX_andGadget_lower q p hres start recs)

private theorem noCCX_compileProg {n start : Nat} (q y : Wire) (P : ECDSAAdd.Program) :
    NoCCX (CatProg.compileProg (n := n) (start := start) q y P).prog :=
  noCCX_compileLower q y _ (WEXCredit.literal_residue _ 0) start Fin.elim0

private theorem noCCX_clLoadWord {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    NoCCX (clLoadWord (n := n) ws v) := by
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨(by intro _ _ _ h; cases h), ih _⟩

private theorem noCCX_clCXWord {n s : Nat} (c : Wire) (ws : List Wire) (v : ClVec ws.length s) :
    NoCCX (clCXWord (n := n) c ws v) := by
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨(by intro _ _ _ h; cases h), ih _⟩

private theorem noCCX_clZGate {n s : Nat} (r : Fin s) (w : Wire) :
    NoCCX (clZGate (n := n) r w) :=
  ⟨(by intro _ _ _ h; cases h), (by intro _ _ _ h; cases h), (by intro _ _ _ h; cases h), trivial⟩

private theorem noCCX_sampleUniformBits {n : Nat} (w : Wire) (m : Nat) :
    ∀ s, NoCCX (sampleUniformBits (n := n) w m s) := by
  induction m with
  | zero => intro _; trivial
  | succ m ih =>
    intro s; unfold sampleUniformBits
    exact noCCX_castFinish _ _ (ih (s + 1))

private theorem noCCX_unaryIterSome {n s0 : Nat} (q y : Wire)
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

private theorem noCCX_unaryIterRoot {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, NoCCX (leaf cur hle c idx))
    (a : Wire) (rest ancs : List Wire) (s : Nat) (hle : s0 ≤ s) :
    NoCCX (unaryIterRoot q y leaf a rest ancs s hle) := by
  unfold unaryIterRoot
  apply noCCX_castStraight
  exact noCCX_append _ _ ⟨(by intro _ _ _ h; cases h), noCCX_unaryIterSome q y leaf hleaf a rest ancs 0 s hle⟩
    ⟨(by intro _ _ _ h; cases h), noCCX_unaryIterSome q y leaf hleaf a rest ancs (2 ^ rest.length) _ (by omega)⟩

/-! ### `compileLower` Commutation with `append` & Batched Unary-Tree Theorems -/

private theorem literals_append {n a b c : Nat} (gs : Circuit)
    (p : Straight n a b) (q : Straight n b c) :
    (AndGadget.literals gs p).append q = AndGadget.literals gs (p.append q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [AndGadget.literals, List.foldr_cons, Straight.append]; exact congrArg _ ih

private theorem whenLiterals_append {n a b c : Nat} (r : ConstantBit n) (v : Bool) (gs : Circuit)
    (p : Straight n a b) (q : Straight n b c) :
    (ConditionalCatalyst.whenLiterals r v gs p).append q =
      ConditionalCatalyst.whenLiterals r v gs (p.append q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [ConditionalCatalyst.whenLiterals, List.foldr_cons, Straight.append]; exact congrArg _ ih

private theorem recordLiterals_append {n a b c : Nat} (i : Fin a) (v : Bool) (gs : Circuit)
    (p : Straight n a b) (q : Straight n b c) :
    (ConditionalCatalyst.recordLiterals i v gs p).append q =
      ConditionalCatalyst.recordLiterals i v gs (p.append q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [ConditionalCatalyst.recordLiterals, List.foldr_cons, Straight.append]; exact congrArg _ ih

private theorem conditionalCatalyst_append {n a b c : Nat} (y : Wire)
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

private theorem toffoliPrefix_append {n a b c : Nat} (x y t q : Wire)
    (p : Straight n (a + 1) b) (r : Straight n b c) :
    (AndGadget.toffoliPrefix x y t q p).append r = AndGadget.toffoliPrefix x y t q (p.append r) := by
  unfold AndGadget.toffoliPrefix
  rw [literals_append]
  rfl

private theorem andGadget_lower_append {n a b c : Nat} (scratch : Wire)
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

private theorem conditionalCatalyst_castFinish {n s e₁ e₂ : Nat} (y : Wire)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    ConditionalCatalyst.compile y (castFinish h p) = castFinish h (ConditionalCatalyst.compile y p) := by
  subst h; rfl

private theorem compileLower_append {n a b c : Nat} (q y : Wire)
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

private theorem compileLower_castFinish {n a b₁ b₂ : Nat} (q y : Wire) (h : b₁ = b₂)
    (p : Straight n a b₁) (start : Nat) (recs : Fin a → Fin start) :
    ∃ hfin : (compileLower q y (castFinish h p) start recs).finish =
        (compileLower q y p start recs).finish,
      (compileLower q y (castFinish h p) start recs).program =
        castFinish hfin.symm (compileLower q y p start recs).program := by
  subst h; exact ⟨rfl, rfl⟩

private theorem compileLower_naiveCastFinish {n a b₁ b₂ : Nat} (q y : Wire) (h : b₁ = b₂)
    (p : Straight n a b₁) (start : Nat) (recs : Fin a → Fin start) :
    ∃ hfin : (compileLower q y (NaiveChallenge.castFinish h p) start recs).finish =
        (compileLower q y p start recs).finish,
      (compileLower q y (NaiveChallenge.castFinish h p) start recs).program =
        castFinish hfin.symm (compileLower q y p start recs).program := by
  subst h; exact ⟨rfl, rfl⟩

/-- `compileLower qWire yWire` on a `literalProgram (computeZeroAnd root bit path)` starts with `X bit`,
    ends with `X bit`, and has `0` EPR on `topo8` when `{root, bit, path} ⊆ QPU 0`! -/
private theorem compileLower_computeZeroAnd_props {n s : Nat} (root bit path : Wire)
    (hroot : owner8 root = 0) (hbit : owner8 bit = 0) (hpath : owner8 path = 0)
    (start : Nat) (recs : Fin s → Fin start) :
    let r := compileLower (n := n) qWire yWire (literalProgram (computeZeroAnd root bit path)) start recs
    StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧
    compiledEpr topo8 r.program = 0 := by
  simp only [computeZeroAnd, literalProgram, gateProgram, compileLower, AndGadget.lower,
    ConditionalCatalyst.compile, AndGadget.literals, List.map, List.foldr,
    ConditionalCatalyst.replacement, AndGadget.toffoliPrefix, AndGadget.andCompute,
    AndGadget.parityPhase, AndGadget.xorPhase, List.cons_append, List.nil_append,
    Catalyst.kick, controlledZ, StartsStrongBarrier, EndsStrongBarrier,
    IsStrongBarrierGate, templateSlotGate]
  refine ⟨trivial, trivial, ?_⟩
  simp [compiledEpr, ConditionalCatalyst.recordLiterals, List.foldr, templateSlotGate, gateEprCost,
    topo8_owner, hroot, hbit, hpath, owner8_qWire, owner8_yWire]

/-- `compileLower qWire yWire` on `literalProgram [.X w]` is `.gate (.literal (.X w)) .done`. -/
private theorem compileLower_litX {n s : Nat} (w : Wire) (start : Nat) (recs : Fin s → Fin start) :
    (compileLower (n := n) qWire yWire (literalProgram [.X w]) start recs).program =
      castFinish rfl (.gate (.literal (.X w)) .done) := rfl

private theorem compiledEpr_compileLower_litX {n s : Nat} (topo : DistTopology) (w : Wire)
    (start : Nat) (recs : Fin s → Fin start) :
    compiledEpr topo (compileLower (n := n) qWire yWire (literalProgram [.X w]) start recs).program = 0 :=
  rfl

/-- `compileLower qWire yWire` on `literalProgram [.CX a b]` is `.gate (.literal (.CX a b)) .done`. -/
private theorem compileLower_litCX {n s : Nat} (a b : Wire) (start : Nat) (recs : Fin s → Fin start) :
    (compileLower (n := n) qWire yWire (literalProgram [.CX a b]) start recs).program =
      castFinish rfl (.gate (.literal (.CX a b)) .done) := rfl

/-- `compileLower qWire yWire` on `andEraseProgram` starts with `.measure` and has `0` EPR on QPU 0! -/
private theorem compileLower_andErase_props {n s : Nat} (a b t : Wire)
    (ha : owner8 a = 0) (hb : owner8 b = 0) (_ht : owner8 t = 0)
    (start : Nat) (recs : Fin s → Fin start) :
    let r := compileLower (n := n) qWire yWire (andEraseProgram n s a b t) start recs
    StartsStrongBarrier r.program ∧ compiledEpr topo8 r.program = 0 := by
  dsimp only [andEraseProgram, recordGates, controlledZ, compileLower, AndGadget.lower,
    ConditionalCatalyst.compile, ConditionalCatalyst.recordLiterals, List.foldr,
    ConditionalCatalyst.replacement]
  refine ⟨trivial, ?_⟩
  simp [compiledEpr, gateEprCost, topo8_owner, ha, hb]

/-- `compileLower qWire yWire` on `gateProgram (portLeaf ports addr ctrl)` is a pure valid `CX` burst
    of template gates! -/
private theorem compileLower_portLeaf_burst {n s : Nat} (ports : List (WEX.LookupPort n))
    (addr : Nat) (ctrl : Wire) (hctrl : ctrl < 1355)
    (hports : ∀ p ∈ ports, p.target < 1355 ∧ p.target ≠ ctrl)
    (start : Nat) (recs : Fin s → Fin start) :
    ∃ items : List (BurstItem n start),
      (∀ it ∈ items, BurstItemValid topo8 ctrl it) ∧
      (∀ it ∈ items, ∃ tg c t, it = .cx (.template tg) c t) ∧
      ∃ hfin : (compileLower qWire yWire (gateProgram (WEX.portLeaf ports addr ctrl)) start recs).finish = start,
        (compileLower qWire yWire (gateProgram (WEX.portLeaf ports addr ctrl)) start recs).program =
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
    · change (compileLower qWire yWire
        (.gate (.whenBit (p.ref addr) p.value (.CX ctrl p.target)) (gateProgram (WEX.portLeaf ps addr ctrl)))
        start recs).program = _
      unfold compileLower at hprog ⊢
      dsimp only [AndGadget.lower, ConditionalCatalyst.compile, ConditionalCatalyst.replacement,
        ConditionalCatalyst.whenLiterals, List.foldr] at hprog ⊢
      rw [hprog]
      have hcf : ∀ {e₁ e₂ : Nat} (h : e₁ = e₂) (tg' : TemplateGate n) (u : Straight n start e₁),
          Straight.gate tg' (castFinish h u) = castFinish h (Straight.gate tg' u) := by rintro _ _ rfl _ _; rfl
      exact hcf hf.symm _ _

private theorem straight_append_done {n a b : Nat} (p : Straight n a b) :
    p.append .done = p := by
  induction p with
  | done => rfl
  | gate _ _ ih => simp [Straight.append, ih]
  | recordGate _ _ _ _ ih => simp [Straight.append, ih]
  | measure _ _ ih => simp [Straight.append, ih]

private theorem lookupProgram_append {n₁ : Nat} (ops₁ ops₂ : List (LookupOp n₁)) :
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

/-- Batched EPR bound for `compileLower qWire yWire` on a `unaryLookupOps (portLeaf ports)` tree
    under ANY `T : StraightTransform` and ANY non-`recordGate` continuation `tail`! -/
private theorem batchedEpr_compileLower_unaryLookup_aux {n₁ n₂ : Nat} (T : StraightTransform n₁ n₂)
    (ports : List (WEX.LookupPort n₁)) (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hl : tree.Layout root paths)
    (hroot_lt : root < 1355) (hroot : owner8 root = 0)
    (hpaths_lt : ∀ w ∈ paths, w < 1355) (hpaths : ∀ w ∈ paths, owner8 w = 0)
    (hidx : ∀ w ∈ tree.indexWires, owner8 w = 0)
    (hports_lt : ∀ p ∈ ports, p.target < 1355)
    (hdisj : ∀ p ∈ ports, p.target ≠ root ∧ p.target ∉ paths) :
    ∀ {e : Nat} (s start : Nat) (recs : Fin s → Fin start)
      (tail : Straight n₁ (compileLower qWire yWire
        (lookupProgram n₁ (unaryLookupOps (WEX.portLeaf ports) tree root paths) s) start recs).finish e),
      (∀ i v g r, T.apply tail ≠ .recordGate i v g r) →
      (splitBurst topo8 root (T.apply tail) = ([], T.apply tail)) →
      batchedEpr topo8 (T.apply ((compileLower qWire yWire
        (lookupProgram n₁ (unaryLookupOps (WEX.portLeaf ports) tree root paths) s) start recs).program.append tail)) ≤
      7 * tree.leaves + batchedEpr topo8 (T.apply tail) ∧
      (∀ i v g r, T.apply ((compileLower qWire yWire
        (lookupProgram n₁ (unaryLookupOps (WEX.portLeaf ports) tree root paths) s) start recs).program.append tail) ≠
        .recordGate i v g r) := by
  induction hl with
  | leaf label root paths _ =>
    intro e s start recs tail htail_notrec htail_stop
    revert tail htail_notrec htail_stop
    simp only [unaryLookupOps, lookupProgram, UnaryActionTree.leaves, Nat.mul_one]
    rw [straight_append_done]
    intro tail htail_notrec htail_stop
    obtain ⟨items, hval, htm, hfin, hprog⟩ := compileLower_portLeaf_burst ports label root hroot_lt
      (fun p hp => ⟨hports_lt p hp, (hdisj p hp).1⟩) start recs
    rw [hprog, castFinish_append_cast, ← reconstructBurst_append,
        T.apply_reconstructBurst topo8 root items hval]
    have htr_epr : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        batchedEpr topo8 (T.apply (h ▸ u)) = batchedEpr topo8 (T.apply u) := by rintro _ _ rfl _; rfl
    have htr_stop : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        splitBurst topo8 root (T.apply u) = ([], T.apply u) →
        splitBurst topo8 root (T.apply (h ▸ u)) = ([], T.apply (h ▸ u)) := by rintro _ _ rfl _ hs; exact hs
    have htr_nr : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        (∀ i v g r, T.apply u ≠ .recordGate i v g r) →
        (∀ i v g r, T.apply (h ▸ u) ≠ .recordGate i v g r) := by rintro _ _ rfl _ hn; exact hn
    have hbm := batchedEpr_reconstructBurst_le_of_stop topo8 root (items.map T.mapBurstItem)
      (T.mapBurstItem_valid topo8 root items hval) (T.apply (hfin.symm.symm ▸ tail))
      (htr_stop hfin.symm.symm tail htail_stop) (htr_nr hfin.symm.symm tail htail_notrec)
    have hnq : topo8.numQpus - 1 = 7 := rfl
    rw [hnq, htr_epr hfin.symm.symm tail] at hbm
    refine ⟨hbm, ?_⟩
    cases items with
    | nil => exact htr_nr hfin.symm.symm tail htail_notrec
    | cons it rest =>
      obtain ⟨tg, c, t, rfl⟩ := htm it List.mem_cons_self
      simp [List.map_cons, StraightTransform.mapBurstItem, reconstructBurst]
  | node bit root path zero one rest hnd _ _ ihz iho =>
    intro e s start recs tail htail_notrec _
    have hbit : owner8 bit = 0 := hidx bit (by simp [UnaryActionTree.indexWires])
    have hpath_lt : path < 1355 := hpaths_lt path List.mem_cons_self
    have hpath : owner8 path = 0 := hpaths path List.mem_cons_self
    have hrest_lt : ∀ w ∈ rest, w < 1355 := fun w hw => hpaths_lt w (List.mem_cons_of_mem _ hw)
    have hrest : ∀ w ∈ rest, owner8 w = 0 := fun w hw => hpaths w (List.mem_cons_of_mem _ hw)
    have hidxZ : ∀ w ∈ zero.indexWires, owner8 w = 0 := fun w hw => hidx w (by simp [UnaryActionTree.indexWires, hw])
    have hidxO : ∀ w ∈ one.indexWires, owner8 w = 0 := fun w hw => hidx w (by simp [UnaryActionTree.indexWires, hw])
    have hdisjP : ∀ p ∈ ports, p.target ≠ path ∧ p.target ∉ rest := fun p hp => by
      have hnp := (hdisj p hp).2
      exact ⟨fun h => hnp (h ▸ List.mem_cons_self), fun h => hnp (List.mem_cons_of_mem _ h)⟩
    have hrp_ne : root ≠ path := by
      have h1 := (List.nodup_cons.mp hnd).1
      intro h; exact h1 (h ▸ List.mem_append_right _ List.mem_cons_self)
    -- Split `unaryLookupOps` cleanly into `A ++ (Z ++ (C1 ++ (O ++ (C2 ++ E))))`
    have hops_eq : unaryLookupOps (WEX.portLeaf ports) (.node bit zero one) root (path :: rest) =
        [ordinaryOp (computeZeroAnd root bit path)] ++
        (unaryLookupOps (WEX.portLeaf ports) zero path rest ++
          ([ordinaryOp [.CX root path]] ++
            (unaryLookupOps (WEX.portLeaf ports) one path rest ++
              ([ordinaryOp [.CX root path]] ++
                [ordinaryOp [.X bit], .erase root bit path, ordinaryOp [.X bit]])))) := by
      simp [unaryLookupOps, List.append_assoc]
    -- Helper: split `compileLower (lookupProgram (l₁ ++ l₂))` appended to `t`
    have hsplit : ∀ {e' : Nat} (l₁ l₂ : List (LookupOp n₁)) (s₀ st₀ : Nat) (rc₀ : Fin s₀ → Fin st₀)
        (t : Straight n₁ (compileLower qWire yWire (lookupProgram n₁ (l₁ ++ l₂) s₀) st₀ rc₀).finish e'),
        ∃ (r1 : Lowered n₁ (s₀ + lookupMeasurements l₁) st₀)
          (r2 : Lowered n₁ (s₀ + lookupMeasurements l₁ + lookupMeasurements l₂) r1.finish)
          (hf : (compileLower qWire yWire (lookupProgram n₁ (l₁ ++ l₂) s₀) st₀ rc₀).finish = r2.finish),
          r1 = compileLower qWire yWire (lookupProgram n₁ l₁ s₀) st₀ rc₀ ∧
          r2 = compileLower qWire yWire (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁)) r1.finish r1.records ∧
          (compileLower qWire yWire (lookupProgram n₁ (l₁ ++ l₂) s₀) st₀ rc₀).program.append t =
            r1.program.append (r2.program.append (hf ▸ t)) := by
      intro e' l₁ l₂ s₀ st₀ rc₀ t
      have hlp := lookupProgram_append l₁ l₂ s₀
      have hlen_eq : s₀ + lookupMeasurements l₁ + lookupMeasurements l₂ = s₀ + lookupMeasurements (l₁ ++ l₂) := by
        rw [lookupMeasurements_append]; omega
      obtain ⟨hf1, hp1⟩ := compileLower_castFinish qWire yWire hlen_eq
        ((lookupProgram n₁ l₁ s₀).append (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁))) st₀ rc₀
      obtain ⟨hf2, hp2⟩ := compileLower_append qWire yWire
        (lookupProgram n₁ l₁ s₀) (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁)) st₀ rc₀
      have hEq1 : compileLower qWire yWire (lookupProgram n₁ (l₁ ++ l₂) s₀) st₀ rc₀ =
          compileLower qWire yWire (castFinish hlen_eq
            ((lookupProgram n₁ l₁ s₀).append (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁)))) st₀ rc₀ := by
        rw [hlp]
      refine ⟨compileLower qWire yWire (lookupProgram n₁ l₁ s₀) st₀ rc₀,
              compileLower qWire yWire (lookupProgram n₁ l₂ (s₀ + lookupMeasurements l₁))
                (compileLower qWire yWire (lookupProgram n₁ l₁ s₀) st₀ rc₀).finish
                (compileLower qWire yWire (lookupProgram n₁ l₁ s₀) st₀ rc₀).records,
              (congrArg Lowered.finish hEq1).trans (hf1.trans hf2), rfl, rfl, ?_⟩
      generalize_proofs hcomb
      revert hcomb t
      rw [hEq1]
      intro t hcomb
      rw [hp1, hp2, castFinish_append_cast, castFinish_append_cast, straight_append_assoc]
      have hcast_eq : ∀ {b₀ b₁ b₂ : Nat} (h1 : b₀ = b₁) (h2 : b₁ = b₂) (h12 : b₀ = b₂)
          (u : Straight n₁ b₀ e'), h2 ▸ (h1 ▸ u) = h12 ▸ u := by rintro _ _ _ rfl rfl _ _; rfl
      rw [hcast_eq _ _ hcomb t]
    -- Helper for `ordinaryOp gs`
    have hord_eq : ∀ (gs : Circuit) (s₀ : Nat),
        lookupProgram n₁ ([ordinaryOp gs]) s₀ = literalProgram gs := by
      intro gs s₀
      simp only [lookupProgram, ordinaryOp, straight_append_done]
      rfl
    -- Apply `hsplit` 5 times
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
        batchedEpr topo8 (T.apply (h ▸ u)) = batchedEpr topo8 (T.apply u) := by rintro _ _ rfl _; rfl
    have hrec_nr : ∀ {b₁ b₂ : Nat} (h : b₁ = b₂) (u : Straight n₁ b₁ e),
        (∀ i v g r, T.apply u ≠ .recordGate i v g r) →
        (∀ i v g r, T.apply (h ▸ u) ≠ .recordGate i v g r) := by rintro _ _ rfl _ hn; exact hn
    have htail'_epr : batchedEpr topo8 (T.apply tail') = batchedEpr topo8 (T.apply tail) := by
      simp only [tail', hrec_epr]
    -- Step 1: Analyze `rE` (`[X bit, erase root bit path, X bit]`)
    have hrE_props : StartsStrongBarrier rE.program ∧ EndsStrongBarrier rE.program ∧
        compiledEpr topo8 rE.program = 0 := by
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
      obtain ⟨hfc, hpc⟩ := compileLower_castFinish qWire yWire _ _ rC2.finish rC2.records
      rw [hpc]
      obtain ⟨hfa1, hpa1⟩ := compileLower_append qWire yWire (literalProgram [.X bit])
        ((andEraseProgram n₁ _ root bit path).append (literalProgram [.X bit])) rC2.finish rC2.records
      rw [hpa1]
      obtain ⟨hfa2, hpa2⟩ := compileLower_append qWire yWire (andEraseProgram n₁ _ root bit path)
        (literalProgram [.X bit]) _ _
      rw [hpa2]
      have hX1 := compileLower_litX (n := n₁) bit rC2.finish rC2.records
      have hEr : ∀ {s' st'} (rc' : Fin s' → Fin st'),
          compiledEpr topo8 (compileLower (n := n₁) qWire yWire (andEraseProgram n₁ s' root bit path) st' rc').program = 0 :=
        fun rc' => (compileLower_andErase_props (n := n₁) root bit path hroot hbit hpath _ rc').2
      have hX2 : ∀ {s' st'} (rc' : Fin s' → Fin st'),
          (compileLower (n := n₁) qWire yWire (literalProgram [.X bit]) st' rc').program =
            .gate (.literal (.X bit)) .done :=
        fun rc' => compileLower_litX (n := n₁) bit _ rc'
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
    have hE_epr : batchedEpr topo8 (T.apply (rE.program.append tail')) = batchedEpr topo8 (T.apply tail) := by
      rw [T.batchedEpr_append_of_endsStrong topo8 rE.program tail' hrE_props.2.1, htail'_epr]
      have h0 := (T.batchedEpr_le_compiledEpr topo8 rE.program).trans hrE_props.2.2.le
      omega
    have hE_notrec : ∀ i v g r, T.apply (rE.program.append tail') ≠ .recordGate i v g r := by
      cases hrE
      simp only [lookupProgram, ordinaryOp, gateProgram, List.map, Straight.append, compileLower,
        AndGadget.lower, ConditionalCatalyst.compile, AndGadget.literals, List.foldr,
        ConditionalCatalyst.replacement]
      rw [T.apply_gate_nonP (.literal (.X bit)) _ (by intro _ _ _ h; cases h)]
      intro _ _ _ _ h; cases h
    -- Step 2: `rC2` is `.gate (.literal (.CX root path)) .done`!
    obtain ⟨hfc2, hpc2⟩ : ∃ h : rC2.finish = rO.finish,
        rC2.program = castFinish h.symm (.gate (.literal (.CX root path)) .done) := by
      rw [hrC2]; exact ⟨rfl, rfl⟩
    have hC2_eq : T.apply (rC2.program.append (rE.program.append tail')) =
        .gate (T.mapTG (.literal (.CX root path))) (T.apply (hfc2.symm.symm ▸ (rE.program.append tail'))) := by
      rw [hpc2, castFinish_append_cast, Straight.append, Straight.append,
          T.apply_gate_nonP (.literal (.CX root path)) _ (by intro _ _ _ h; cases h)]
    have hC2_epr : batchedEpr topo8 (T.apply (rC2.program.append (rE.program.append tail'))) =
        batchedEpr topo8 (T.apply tail) := by
      rw [hC2_eq, batchedEpr_local_gate_cx topo8 _ root path (by rw [T.mapTG_slot]; rfl)
          (by simp [topo8_owner, hroot, hpath]) _ (hrec_nr hfc2.symm.symm _ hE_notrec),
          hrec_epr, hE_epr]
    have hC2_notrec : ∀ i v g r, T.apply (rC2.program.append (rE.program.append tail')) ≠ .recordGate i v g r := by
      rw [hC2_eq]; intro _ _ _ _ h; cases h
    have hC2_stop : splitBurst topo8 path (T.apply (rC2.program.append (rE.program.append tail'))) =
        ([], T.apply (rC2.program.append (rE.program.append tail'))) := by
      rw [hC2_eq]
      exact splitBurst_eq_nil_of_gate_cx_ne topo8 path _ root path (by rw [T.mapTG_slot]; rfl) hrp_ne _
    -- Step 3: Apply IH `iho` on `rO`!
    have hO_res := iho hpath_lt hpath hrest_lt hrest hidxO hdisjP
      _ rC1.finish rC1.records (hrO ▸ (rC2.program.append (rE.program.append tail')))
      (by cases hrO; exact hC2_notrec) (by cases hrO; exact hC2_stop)
    have hO_epr : batchedEpr topo8 (T.apply (rO.program.append (rC2.program.append (rE.program.append tail')))) ≤
        7 * one.leaves + batchedEpr topo8 (T.apply tail) := by
      cases hrO; rw [hC2_epr] at hO_res; exact hO_res.1
    have hO_notrec : ∀ i v g r,
        T.apply (rO.program.append (rC2.program.append (rE.program.append tail'))) ≠ .recordGate i v g r := by
      cases hrO; exact hO_res.2
    -- Step 4: `rC1` is `.gate (.literal (.CX root path)) .done`!
    obtain ⟨hfc1, hpc1⟩ : ∃ h : rC1.finish = rZ.finish,
        rC1.program = castFinish h.symm (.gate (.literal (.CX root path)) .done) := by
      rw [hrC1]; exact ⟨rfl, rfl⟩
    have hC1_eq : T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))) =
        .gate (T.mapTG (.literal (.CX root path)))
          (T.apply (hfc1.symm.symm ▸ (rO.program.append (rC2.program.append (rE.program.append tail'))))) := by
      rw [hpc1, castFinish_append_cast, Straight.append, Straight.append,
          T.apply_gate_nonP (.literal (.CX root path)) _ (by intro _ _ _ h; cases h)]
    have hC1_epr : batchedEpr topo8 (T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) ≤
        7 * one.leaves + batchedEpr topo8 (T.apply tail) := by
      rw [hC1_eq, batchedEpr_local_gate_cx topo8 _ root path (by rw [T.mapTG_slot]; rfl)
          (by simp [topo8_owner, hroot, hpath]) _ (hrec_nr hfc1.symm.symm _ hO_notrec), hrec_epr]
      exact hO_epr
    have hC1_notrec : ∀ i v g r,
        T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))) ≠ .recordGate i v g r := by
      rw [hC1_eq]; intro _ _ _ _ h; cases h
    have hC1_stop : splitBurst topo8 path (T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) =
        ([], T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) := by
      rw [hC1_eq]
      exact splitBurst_eq_nil_of_gate_cx_ne topo8 path _ root path (by rw [T.mapTG_slot]; rfl) hrp_ne _
    -- Step 5: Apply IH `ihz` on `rZ`!
    have hZ_res := ihz hpath_lt hpath hrest_lt hrest hidxZ hdisjP
      _ rA.finish rA.records
      (hrZ ▸ (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))))
      (by cases hrZ; exact hC1_notrec) (by cases hrZ; exact hC1_stop)
    have hZ_epr : batchedEpr topo8 (T.apply (rZ.program.append (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))))) ≤
        7 * (zero.leaves + one.leaves) + batchedEpr topo8 (T.apply tail) := by
      cases hrZ; dsimp only at hZ_res; omega
    -- Step 6: `rA` is `compileLower (computeZeroAnd root bit path)` (`EndsStrongBarrier` + `0` EPR + starts with `X bit`)!
    have hrA_props : StartsStrongBarrier rA.program ∧ EndsStrongBarrier rA.program ∧
        compiledEpr topo8 rA.program = 0 := by
      rw [hrA, hord_eq]
      exact compileLower_computeZeroAnd_props root bit path hroot hbit hpath start recs
    rw [T.batchedEpr_append_of_endsStrong topo8 rA.program _ hrA_props.2.1]
    have hA0 := (T.batchedEpr_le_compiledEpr topo8 rA.program).trans hrA_props.2.2.le
    refine ⟨by simp only [UnaryActionTree.leaves]; omega, ?_⟩
    cases hrA
    simp only [lookupProgram, ordinaryOp, computeZeroAnd, gateProgram, Straight.append, compileLower,
      AndGadget.lower, ConditionalCatalyst.compile, AndGadget.literals, List.map, List.foldr,
      ConditionalCatalyst.replacement]
    rw [T.apply_gate_nonP (.literal (.X bit)) _ (by intro _ _ _ h; cases h)]
    intro _ _ _ _ h; cases h

/-- Top-level batched EPR bound for `compileLower qWire yWire (lookupProgram (portOps ...))`! -/
private theorem batchedEpr_compileLower_portOps_le {n₁ n₂ : Nat} (T : StraightTransform n₁ n₂)
    (ports : List (WEX.LookupPort n₁)) (bits paths : List Wire) (root : Wire)
    (hl : bits.length ≤ paths.length) (hnd : (root :: bits ++ paths).Nodup)
    (hroot_lt : root < 1355) (hroot : owner8 root = 0)
    (hpaths_lt : ∀ w ∈ paths, w < 1355) (hpaths : ∀ w ∈ paths, owner8 w = 0)
    (hbits : ∀ w ∈ bits, owner8 w = 0)
    (hports_lt : ∀ p ∈ ports, p.target < 1355)
    (hdisj : ∀ p ∈ ports, p.target ≠ root ∧ p.target ∉ paths)
    (s start : Nat) (recs : Fin s → Fin start) :
    batchedEpr topo8 (T.apply (compileLower qWire yWire
      (lookupProgram n₁ (WEX.portOps ports bits paths root) s) start recs).program) ≤
      7 * 2 ^ bits.length := by
  have hlay := tableAddressTree_layout bits paths root 0 1 hl hnd
  have hidx : ∀ w ∈ (tableAddressTree bits 0 1).indexWires, owner8 w = 0 := fun w hw =>
    hbits w ((tableAddressTree_mem_index bits 0 1 w).mp hw)
  have hres := batchedEpr_compileLower_unaryLookup_aux T ports (tableAddressTree bits 0 1) root paths
    hlay hroot_lt hroot hpaths_lt hpaths hidx hports_lt hdisj s start recs .done
    (by rw [T.apply_done]; intro _ _ _ _ h; cases h)
    (by rw [T.apply_done]; exact splitBurst_eq_nil_of_startsBarrier topo8 root .done trivial)
  rw [straight_append_done, T.apply_done, batchedEpr_done, Nat.add_zero] at hres
  have hlv := MeasuredClear.addressTree_leaves bits 0 1
  rw [hlv] at hres
  exact hres.1

/-- `compileLower` on `lookupProgram (portOps ...)` ends with a strong barrier whenever `bits ≠ []`. -/
private theorem endsStrongBarrier_compileLower_portOps {n : Nat}
    (ports : List (WEX.LookupPort n)) (b : Wire) (bs : List Wire) (p0 : Wire) (ps : List Wire)
    (root s start : Nat) (recs : Fin s → Fin start) :
    EndsStrongBarrier (compileLower qWire yWire
      (lookupProgram n (WEX.portOps ports (b :: bs) (p0 :: ps) root) s) start recs).program ∧
    IsNonEmpty (compileLower qWire yWire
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
  obtain ⟨hf1, hp1⟩ := compileLower_castFinish qWire yWire hlen _ start recs
  obtain ⟨hf2, hp2⟩ := compileLower_append qWire yWire _ _ start recs
  rw [hp1, hp2]
  have hX : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      EndsStrongBarrier (compileLower qWire yWire (lookupProgram n ([ordinaryOp [.X b]]) s') st' rc').program ∧
      IsNonEmpty (compileLower qWire yWire (lookupProgram n ([ordinaryOp [.X b]]) s') st' rc').program :=
    fun _ => ⟨trivial, trivial⟩
  refine ⟨?_, ?_⟩
  · apply endsStrongBarrier_castFinish; apply endsStrongBarrier_castFinish
    exact endsStrongBarrier_append _ _ (hX _).1 (hX _).2
  · apply isNonEmpty_castFinish; apply isNonEmpty_castFinish
    exact isNonEmpty_append_right _ _ (hX _).2

/-! ### Batched `recordLookupProgram` (`rawFixup16` & `rawFixup17`) -/

/-- `compileLower qWire yWire` on `recordLeaf` is a pure valid `mixedCX` burst! -/
private theorem compileLower_recordLeaf_burst {n base : Nat}
    (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (row control start : Nat) (hb : base ≤ start)
    (hctrl_lt : control < 1355) (hctrl : owner8 control = 0)
    (hscr_lt : scratch < 1355) (hscr : owner8 scratch = 0)
    (hcs : control ≠ scratch)
    (hports : ∀ p ∈ ports, p.target < 1355 ∧ p.target ≠ control ∧ p.target ≠ scratch)
    (st : Nat) (recs : Fin start → Fin st) :
    ∃ items : List (BurstItem n st),
      (∀ it ∈ items, BurstItemValid topo8 control it) ∧
      (∀ it ∈ items, ∃ tg₁ tg₂ i v c sc t, it = .mixed tg₁ tg₂ i v c sc t) ∧
      ∃ hfin : (compileLower qWire yWire (MeasuredClear.recordLeaf ports scratch row control start hb) st recs).finish = st,
        (compileLower qWire yWire (MeasuredClear.recordLeaf ports scratch row control start hb) st recs).program =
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
          hctrl_lt, hscr_lt, hp.1, by simp [topo8_owner, hscr, hctrl]⟩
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

private theorem recordLookupProgram_append {n₁ base : Nat}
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

/-- Batched EPR bound for `compileLower qWire yWire` on a `recordLookupProgram` (`rawFixup16/17`)!
    Each of the 256 leaves costs `≤ 7` EPR (total **`≤ 1,792` EPR** instead of `680,000,000` EPR!!). -/
private theorem batchedEpr_compileLower_recordLookup_aux {n₁ n₂ base : Nat}
    (T : StraightTransform n₁ n₂)
    (ports : List (MeasuredClear.RecordPort n₁ base)) (scratch : Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hl : tree.Layout root paths)
    (hscr_lt : scratch < 1355) (hscr : owner8 scratch = 0)
    (hroot_lt : root < 1355) (hroot : owner8 root = 0) (hroot_scr : root ≠ scratch)
    (hpaths_lt : ∀ w ∈ paths, w < 1355) (hpaths : ∀ w ∈ paths, owner8 w = 0)
    (hpaths_scr : ∀ w ∈ paths, w ≠ scratch)
    (hidx : ∀ w ∈ tree.indexWires, owner8 w = 0)
    (hports_lt : ∀ p ∈ ports, p.target < 1355)
    (hdisj : ∀ p ∈ ports, p.target ≠ root ∧ p.target ≠ scratch ∧ p.target ∉ paths) :
    ∀ {e : Nat} (s : Nat) (hb : base ≤ s) (start : Nat) (recs : Fin s → Fin start)
      (tail : Straight n₁ (compileLower qWire yWire
        (MeasuredClear.recordLookupProgram ports scratch
          (MeasuredClear.recordUnaryOps tree root paths) s hb) start recs).finish e),
      (∀ i v g r, T.apply tail ≠ .recordGate i v g r) →
      (splitBurst topo8 root (T.apply tail) = ([], T.apply tail)) →
      batchedEpr topo8 (T.apply ((compileLower qWire yWire
        (MeasuredClear.recordLookupProgram ports scratch
          (MeasuredClear.recordUnaryOps tree root paths) s hb) start recs).program.append tail)) ≤
      7 * tree.leaves + batchedEpr topo8 (T.apply tail) ∧
      (∀ i v g r, T.apply ((compileLower qWire yWire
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
    obtain ⟨items, hval, hmx, hfin, hprog⟩ := compileLower_recordLeaf_burst ports scratch row root s hb
      hroot_lt hroot hscr_lt hscr hroot_scr
      (fun p hp => ⟨hports_lt p hp, (hdisj p hp).1, (hdisj p hp).2.1⟩) start recs
    rw [hprog, castFinish_append_cast, ← reconstructBurst_append,
        T.apply_reconstructBurst topo8 root items hval]
    have htr_epr : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        batchedEpr topo8 (T.apply (h ▸ u)) = batchedEpr topo8 (T.apply u) := by rintro _ _ rfl _; rfl
    have htr_stop : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        splitBurst topo8 root (T.apply u) = ([], T.apply u) →
        splitBurst topo8 root (T.apply (h ▸ u)) = ([], T.apply (h ▸ u)) := by rintro _ _ rfl _ hs; exact hs
    have htr_nr : ∀ {a b : Nat} (h : a = b) (u : Straight n₁ a e),
        (∀ i v g r, T.apply u ≠ .recordGate i v g r) →
        (∀ i v g r, T.apply (h ▸ u) ≠ .recordGate i v g r) := by rintro _ _ rfl _ hn; exact hn
    have hbm := batchedEpr_reconstructBurst_le_of_stop topo8 root (items.map T.mapBurstItem)
      (T.mapBurstItem_valid topo8 root items hval) (T.apply (hfin.symm.symm ▸ tail))
      (htr_stop hfin.symm.symm tail htail_stop) (htr_nr hfin.symm.symm tail htail_notrec)
    have hnq : topo8.numQpus - 1 = 7 := rfl
    rw [hnq, htr_epr hfin.symm.symm tail] at hbm
    refine ⟨hbm, ?_⟩
    cases items with
    | nil => exact htr_nr hfin.symm.symm tail htail_notrec
    | cons it rest =>
      obtain ⟨tg₁, tg₂, i, v, c, sc, t, rfl⟩ := hmx it List.mem_cons_self
      simp [List.map_cons, StraightTransform.mapBurstItem, reconstructBurst]
  | node bit root path zero one rest hnd _ _ ihz iho =>
    intro e s hb start recs tail htail_notrec _
    have hbit : owner8 bit = 0 := hidx bit (by simp [UnaryActionTree.indexWires])
    have hpath_lt : path < 1355 := hpaths_lt path List.mem_cons_self
    have hpath : owner8 path = 0 := hpaths path List.mem_cons_self
    have hpath_scr : path ≠ scratch := hpaths_scr path List.mem_cons_self
    have hrest_lt : ∀ w ∈ rest, w < 1355 := fun w hw => hpaths_lt w (List.mem_cons_of_mem _ hw)
    have hrest : ∀ w ∈ rest, owner8 w = 0 := fun w hw => hpaths w (List.mem_cons_of_mem _ hw)
    have hrest_scr : ∀ w ∈ rest, w ≠ scratch := fun w hw => hpaths_scr w (List.mem_cons_of_mem _ hw)
    have hidxZ : ∀ w ∈ zero.indexWires, owner8 w = 0 := fun w hw => hidx w (by simp [UnaryActionTree.indexWires, hw])
    have hidxO : ∀ w ∈ one.indexWires, owner8 w = 0 := fun w hw => hidx w (by simp [UnaryActionTree.indexWires, hw])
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
        (t : Straight n₁ (compileLower qWire yWire
          (MeasuredClear.recordLookupProgram ports scratch (l₁ ++ l₂) s₀ hb₀) st₀ rc₀).finish e'),
        ∃ (r1 : Lowered n₁ (s₀ + MeasuredClear.recordMeasurements l₁) st₀)
          (r2 : Lowered n₁ (s₀ + MeasuredClear.recordMeasurements l₁ + MeasuredClear.recordMeasurements l₂) r1.finish)
          (hf : (compileLower qWire yWire
            (MeasuredClear.recordLookupProgram ports scratch (l₁ ++ l₂) s₀ hb₀) st₀ rc₀).finish = r2.finish),
          r1 = compileLower qWire yWire (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀) st₀ rc₀ ∧
          r2 = compileLower qWire yWire
            (MeasuredClear.recordLookupProgram ports scratch l₂
              (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _)))
            r1.finish r1.records ∧
          (compileLower qWire yWire
            (MeasuredClear.recordLookupProgram ports scratch (l₁ ++ l₂) s₀ hb₀) st₀ rc₀).program.append t =
            r1.program.append (r2.program.append (hf ▸ t)) := by
      intro e' l₁ l₂ s₀ hb₀ st₀ rc₀ t
      have hlp := recordLookupProgram_append ports scratch l₁ l₂ s₀ hb₀
      have hlen_eq : s₀ + MeasuredClear.recordMeasurements l₁ + MeasuredClear.recordMeasurements l₂ =
          s₀ + MeasuredClear.recordMeasurements (l₁ ++ l₂) := by
        rw [MeasuredClear.recordMeasurements_append]; omega
      obtain ⟨hf1, hp1⟩ := compileLower_castFinish qWire yWire hlen_eq
        ((MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀).append
          (MeasuredClear.recordLookupProgram ports scratch l₂
            (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _)))) st₀ rc₀
      obtain ⟨hf2, hp2⟩ := compileLower_append qWire yWire
        (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀)
        (MeasuredClear.recordLookupProgram ports scratch l₂
          (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _))) st₀ rc₀
      have hEq1 : compileLower qWire yWire (MeasuredClear.recordLookupProgram ports scratch (l₁ ++ l₂) s₀ hb₀) st₀ rc₀ =
          compileLower qWire yWire (castFinish hlen_eq
            ((MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀).append
              (MeasuredClear.recordLookupProgram ports scratch l₂
                (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _))))) st₀ rc₀ := by
        rw [hlp]
      refine ⟨compileLower qWire yWire (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀) st₀ rc₀,
              compileLower qWire yWire
                (MeasuredClear.recordLookupProgram ports scratch l₂
                  (s₀ + MeasuredClear.recordMeasurements l₁) (hb₀.trans (Nat.le_add_right _ _)))
                (compileLower qWire yWire (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀) st₀ rc₀).finish
                (compileLower qWire yWire (MeasuredClear.recordLookupProgram ports scratch l₁ s₀ hb₀) st₀ rc₀).records,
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
        batchedEpr topo8 (T.apply (h ▸ u)) = batchedEpr topo8 (T.apply u) := by rintro _ _ rfl _; rfl
    have hrec_nr : ∀ {b₁ b₂ : Nat} (h : b₁ = b₂) (u : Straight n₁ b₁ e),
        (∀ i v g r, T.apply u ≠ .recordGate i v g r) →
        (∀ i v g r, T.apply (h ▸ u) ≠ .recordGate i v g r) := by rintro _ _ rfl _ hn; exact hn
    have htail'_epr : batchedEpr topo8 (T.apply tail') = batchedEpr topo8 (T.apply tail) := by
      simp only [tail', hrec_epr]
    -- Step 1: `rE`
    have hrE_props : EndsStrongBarrier rE.program ∧ compiledEpr topo8 rE.program = 0 := by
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
      obtain ⟨hfc, hpc⟩ := compileLower_castFinish qWire yWire _ _ rC2.finish rC2.records
      rw [hpc]
      obtain ⟨hfa1, hpa1⟩ := compileLower_append qWire yWire (literalProgram [.X bit])
        ((andEraseProgram n₁ _ root bit path).append (literalProgram [.X bit])) rC2.finish rC2.records
      rw [hpa1]
      obtain ⟨hfa2, hpa2⟩ := compileLower_append qWire yWire (andEraseProgram n₁ _ root bit path)
        (literalProgram [.X bit]) _ _
      rw [hpa2]
      have hX1 := compileLower_litX (n := n₁) bit rC2.finish rC2.records
      have hEr : ∀ {s' st'} (rc' : Fin s' → Fin st'),
          compiledEpr topo8 (compileLower (n := n₁) qWire yWire (andEraseProgram n₁ s' root bit path) st' rc').program = 0 :=
        fun rc' => (compileLower_andErase_props (n := n₁) root bit path hroot hbit hpath _ rc').2
      have hX2 : ∀ {s' st'} (rc' : Fin s' → Fin st'),
          (compileLower (n := n₁) qWire yWire (literalProgram [.X bit]) st' rc').program =
            .gate (.literal (.X bit)) .done :=
        fun rc' => compileLower_litX (n := n₁) bit _ rc'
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
    have hE_epr : batchedEpr topo8 (T.apply (rE.program.append tail')) = batchedEpr topo8 (T.apply tail) := by
      rw [T.batchedEpr_append_of_endsStrong topo8 rE.program tail' hrE_props.1, htail'_epr]
      have h0 := (T.batchedEpr_le_compiledEpr topo8 rE.program).trans hrE_props.2.le
      omega
    have hE_notrec : ∀ i v g r, T.apply (rE.program.append tail') ≠ .recordGate i v g r := by
      cases hrE
      simp only [MeasuredClear.recordLookupProgram, literalProgram, gateProgram, List.map,
        Straight.append, compileLower, AndGadget.lower, ConditionalCatalyst.compile,
        AndGadget.literals, List.foldr, ConditionalCatalyst.replacement]
      rw [T.apply_gate_nonP (.literal (.X bit)) _ (by intro _ _ _ h; cases h)]
      intro _ _ _ _ h; cases h
    -- Step 2: `rC2`
    obtain ⟨hfc2, hpc2⟩ : ∃ h : rC2.finish = rO.finish,
        rC2.program = castFinish h.symm (.gate (.literal (.CX root path)) .done) := by
      rw [hrC2]; exact ⟨rfl, rfl⟩
    have hC2_eq : T.apply (rC2.program.append (rE.program.append tail')) =
        .gate (T.mapTG (.literal (.CX root path))) (T.apply (hfc2.symm.symm ▸ (rE.program.append tail'))) := by
      rw [hpc2, castFinish_append_cast, Straight.append, Straight.append,
          T.apply_gate_nonP (.literal (.CX root path)) _ (by intro _ _ _ h; cases h)]
    have hC2_epr : batchedEpr topo8 (T.apply (rC2.program.append (rE.program.append tail'))) =
        batchedEpr topo8 (T.apply tail) := by
      rw [hC2_eq, batchedEpr_local_gate_cx topo8 _ root path (by rw [T.mapTG_slot]; rfl)
          (by simp [topo8_owner, hroot, hpath]) _ (hrec_nr hfc2.symm.symm _ hE_notrec),
          hrec_epr, hE_epr]
    have hC2_notrec : ∀ i v g r, T.apply (rC2.program.append (rE.program.append tail')) ≠ .recordGate i v g r := by
      rw [hC2_eq]; intro _ _ _ _ h; cases h
    have hC2_stop : splitBurst topo8 path (T.apply (rC2.program.append (rE.program.append tail'))) =
        ([], T.apply (rC2.program.append (rE.program.append tail'))) := by
      rw [hC2_eq]
      exact splitBurst_eq_nil_of_gate_cx_ne topo8 path _ root path (by rw [T.mapTG_slot]; rfl) hrp_ne _
    -- Step 3: `iho`
    have hO_res := iho hpath_lt hpath hpath_scr hrest_lt hrest hrest_scr hidxO hdisjP
      _ _ rC1.finish rC1.records (hrO ▸ (rC2.program.append (rE.program.append tail')))
      (by cases hrO; exact hC2_notrec) (by cases hrO; exact hC2_stop)
    have hO_epr : batchedEpr topo8 (T.apply (rO.program.append (rC2.program.append (rE.program.append tail')))) ≤
        7 * one.leaves + batchedEpr topo8 (T.apply tail) := by
      cases hrO; rw [hC2_epr] at hO_res; exact hO_res.1
    have hO_notrec : ∀ i v g r,
        T.apply (rO.program.append (rC2.program.append (rE.program.append tail'))) ≠ .recordGate i v g r := by
      cases hrO; exact hO_res.2
    -- Step 4: `rC1`
    obtain ⟨hfc1, hpc1⟩ : ∃ h : rC1.finish = rZ.finish,
        rC1.program = castFinish h.symm (.gate (.literal (.CX root path)) .done) := by
      rw [hrC1]; exact ⟨rfl, rfl⟩
    have hC1_eq : T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))) =
        .gate (T.mapTG (.literal (.CX root path)))
          (T.apply (hfc1.symm.symm ▸ (rO.program.append (rC2.program.append (rE.program.append tail'))))) := by
      rw [hpc1, castFinish_append_cast, Straight.append, Straight.append,
          T.apply_gate_nonP (.literal (.CX root path)) _ (by intro _ _ _ h; cases h)]
    have hC1_epr : batchedEpr topo8 (T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) ≤
        7 * one.leaves + batchedEpr topo8 (T.apply tail) := by
      rw [hC1_eq, batchedEpr_local_gate_cx topo8 _ root path (by rw [T.mapTG_slot]; rfl)
          (by simp [topo8_owner, hroot, hpath]) _ (hrec_nr hfc1.symm.symm _ hO_notrec), hrec_epr]
      exact hO_epr
    have hC1_notrec : ∀ i v g r,
        T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))) ≠ .recordGate i v g r := by
      rw [hC1_eq]; intro _ _ _ _ h; cases h
    have hC1_stop : splitBurst topo8 path (T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) =
        ([], T.apply (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail'))))) := by
      rw [hC1_eq]
      exact splitBurst_eq_nil_of_gate_cx_ne topo8 path _ root path (by rw [T.mapTG_slot]; rfl) hrp_ne _
    -- Step 5: `ihz`
    have hZ_res := ihz hpath_lt hpath hpath_scr hrest_lt hrest hrest_scr hidxZ hdisjP
      _ _ rA.finish rA.records
      (hrZ ▸ (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))))
      (by cases hrZ; exact hC1_notrec) (by cases hrZ; exact hC1_stop)
    have hZ_epr : batchedEpr topo8 (T.apply (rZ.program.append (rC1.program.append (rO.program.append (rC2.program.append (rE.program.append tail')))))) ≤
        7 * (zero.leaves + one.leaves) + batchedEpr topo8 (T.apply tail) := by
      cases hrZ; dsimp only at hZ_res; omega
    -- Step 6: `rA`
    have hrA_props : StartsStrongBarrier rA.program ∧ EndsStrongBarrier rA.program ∧
        compiledEpr topo8 rA.program = 0 := by
      rw [hrA, hgates_eq]
      exact compileLower_computeZeroAnd_props root bit path hroot hbit hpath start recs
    rw [T.batchedEpr_append_of_endsStrong topo8 rA.program _ hrA_props.2.1]
    have hA0 := (T.batchedEpr_le_compiledEpr topo8 rA.program).trans hrA_props.2.2.le
    refine ⟨by simp only [UnaryActionTree.leaves]; omega, ?_⟩
    cases hrA
    simp only [MeasuredClear.recordLookupProgram, computeZeroAnd, literalProgram, gateProgram, List.map,
      Straight.append, compileLower, AndGadget.lower, ConditionalCatalyst.compile, AndGadget.literals,
      List.foldr, ConditionalCatalyst.replacement]
    rw [T.apply_gate_nonP (.literal (.X bit)) _ (by intro _ _ _ h; cases h)]
    intro _ _ _ _ h; cases h

private theorem batchedEpr_compileLower_recordLookup_le {n₁ n₂ base : Nat}
    (T : StraightTransform n₁ n₂)
    (ports : List (MeasuredClear.RecordPort n₁ base)) (scratch : Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hl : tree.Layout root paths)
    (hscr_lt : scratch < 1355) (hscr : owner8 scratch = 0)
    (hroot_lt : root < 1355) (hroot : owner8 root = 0) (hroot_scr : root ≠ scratch)
    (hpaths_lt : ∀ w ∈ paths, w < 1355) (hpaths : ∀ w ∈ paths, owner8 w = 0)
    (hpaths_scr : ∀ w ∈ paths, w ≠ scratch)
    (hidx : ∀ w ∈ tree.indexWires, owner8 w = 0)
    (hports_lt : ∀ p ∈ ports, p.target < 1355)
    (hdisj : ∀ p ∈ ports, p.target ≠ root ∧ p.target ≠ scratch ∧ p.target ∉ paths)
    (s : Nat) (hb : base ≤ s) (start : Nat) (recs : Fin s → Fin start) :
    batchedEpr topo8 (T.apply (compileLower qWire yWire
      (MeasuredClear.recordLookupProgram ports scratch
        (MeasuredClear.recordUnaryOps tree root paths) s hb) start recs).program) ≤
      7 * tree.leaves := by
  have hres := batchedEpr_compileLower_recordLookup_aux T ports scratch tree root paths hl
    hscr_lt hscr hroot_lt hroot hroot_scr hpaths_lt hpaths hpaths_scr hidx hports_lt hdisj
    s hb start recs .done
    (by rw [T.apply_done]; intro _ _ _ _ h; cases h)
    (by rw [T.apply_done]; exact splitBurst_eq_nil_of_startsBarrier topo8 root .done trivial)
  rw [straight_append_done, T.apply_done, batchedEpr_done, Nat.add_zero] at hres
  exact hres.1

/-! ### Simple `compiledEpr` Zero & Fourier Helpers -/

private theorem compiledEpr_xMeasureReg {n : Nat} (topo : DistTopology) (ws : List Wire) :
    ∀ s, compiledEpr topo (xMeasureReg (n := n) ws s) = 0 := by
  induction ws with
  | nil => intro _; rfl
  | cons w ws ih => intro s; simp only [xMeasureReg, compiledEpr_castStraight, compiledEpr]; exact ih (s + 1)

private theorem startsStrongBarrier_xMeasureReg {n : Nat} (ws : List Wire) :
    ∀ s, StartsStrongBarrier (xMeasureReg (n := n) ws s) := by
  cases ws with
  | nil => intro _; trivial
  | cons w ws => intro s; unfold xMeasureReg; apply startsStrongBarrier_castStraight; trivial

private theorem endsStrongBarrier_xMeasureReg {n : Nat} (ws : List Wire) (hne : ws ≠ []) :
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

private theorem compiledEpr_clLoadWord {n s : Nat} (topo : DistTopology)
    (ws : List Wire) (v : ClVec ws.length s) :
    compiledEpr topo (clLoadWord (n := n) ws v) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [clLoadWord, compiledEpr, gateEprCost, Nat.zero_add]; exact ih _

private theorem compiledEpr_sampleUniformBits {n : Nat} (topo : DistTopology)
    (w : Wire) (m : Nat) :
    ∀ s, compiledEpr topo (sampleUniformBits (n := n) w m s) = 0 := by
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro s
    simp only [sampleUniformBits, compiledEpr_castFinish, compiledEpr, templateSlotGate,
      gateEprCost, Nat.zero_add]
    exact ih (s + 1)

private theorem startsStrongBarrier_sampleUniformBits {n : Nat} (w : Wire) (m s : Nat) :
    StartsStrongBarrier (sampleUniformBits (n := n) w m s) := by
  cases m with
  | zero => trivial
  | succ m => unfold sampleUniformBits; trivial

private theorem endsStrongBarrier_sampleUniformBits {n : Nat} (w : Wire) (m : Nat) (hm : 0 < m) :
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

private theorem compiledEpr_resetProgram (n start : Nat) (topo : DistTopology) (ws : List Wire) :
    compiledEpr topo (resetProgram n start ws) = 0 := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp only [resetProgram, compiledEpr_castFinish, compiledEpr]; exact ih (start + 1)

private theorem startsStrongBarrier_resetProgram (n start : Nat) (ws : List Wire) :
    StartsStrongBarrier (resetProgram n start ws) := by
  cases ws with
  | nil => trivial
  | cons w ws => unfold resetProgram; apply startsStrongBarrier_castFinish; trivial

private theorem compiledEpr_prepareOuterBank {n s e : Nat} (topo : DistTopology)
    (ws : List Wire) (next : Straight n s e) :
    compiledEpr topo (prepareOuterBank ws next) = compiledEpr topo next := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [prepareOuterBank, List.foldr_cons, compiledEpr, templateSlotGate, gateEprCost,
      Nat.zero_add]
    exact ih

private theorem startsStrongBarrier_prepareOuterBank {n s e : Nat}
    (ws : List Wire) (next : Straight n s e) (h : ws = [] → StartsStrongBarrier next) :
    StartsStrongBarrier (prepareOuterBank ws next) := by
  cases ws with
  | nil => exact h rfl
  | cons w ws => trivial

private theorem compiledEpr_feedbackProgram {n s e : Nat} (topo : DistTopology)
    (dir : PhaseDir) (w : Wire) (indices : List (Fin s)) (k : Nat) (next : Straight n s e) :
    compiledEpr topo (feedbackProgram dir w indices k next) = compiledEpr topo next := by
  induction indices generalizing k with
  | nil => rfl
  | cons i is ih =>
    simp only [feedbackProgram, compiledEpr, gateEprCost, Nat.zero_add]; exact ih (k + 1)

private theorem phaseTwos_feedbackProgram_le {n s e : Nat}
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

private theorem compiledEpr_fourierProgram_compiled (n : Nat) (topo : DistTopology)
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

private theorem endsStrongBarrier_fourierCompiled (n : Nat) (y : Wire) (dir : PhaseDir) (ws : List Wire) :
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

private theorem compileLower_mapH_props {n s : Nat} (ws : List Wire) (hne : ws ≠ [])
    (start : Nat) (recs : Fin s → Fin start) :
    let r := compileLower (n := n) qWire yWire (literalProgram (ws.map Gate.H)) start recs
    StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧ IsNonEmpty r.program ∧ compiledEpr topo8 r.program = 0 := by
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

private theorem compileLower_adjMapH_props {n s : Nat} (ws : List Wire) (hne : ws ≠ [])
    (start : Nat) (recs : Fin s → Fin start) :
    let r := compileLower (n := n) qWire yWire (literalProgram (Circuit.adjoint (ws.map Gate.H))) start recs
    StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧ IsNonEmpty r.program ∧ compiledEpr topo8 r.program = 0 := by
  have hrev : Circuit.adjoint (ws.map Gate.H) = ws.reverse.map Gate.H := by
    simp [Circuit.adjoint, List.map_reverse, List.map_map, Function.comp_def, Gate.adjoint]
  rw [hrev]
  exact compileLower_mapH_props ws.reverse (by simp [hne]) start recs

private theorem topo8_owner_eq : topo8.owner = owner8 := rfl
private theorem topo8_owner_qWire : topo8.owner qWire = (0 : Fin 8) := owner8_qWire

private theorem compiledEpr_andFwd_le {n s : Nat} (c a t : Wire) :
    compiledEpr topo8 (andFwd (n := n) (s := s) qWire yWire c a t) ≤ 10 := by
  unfold andFwd
  split_ifs with hca
  · simp [compiledEpr]
  · rw [compiledEpr_castStraight, compiledEpr_compileProg_eq topo8 qWire yWire topo8_owner_qy,
        topo8_owner_qWire, topo8_owner_eq]
    simp only [mkAndFwdProg, progEpr_cons, progEpr_nil, Nat.add_zero]
    exact instrEpr_ccx_le owner8 (0 : Fin 8) c a t

private theorem andFwd_endsStrongBarrier {n s : Nat} (c a t : Wire) :
    EndsStrongBarrier (andFwd (n := n) (s := s) qWire yWire c a t) ∧
    IsNonEmpty (andFwd (n := n) (s := s) qWire yWire c a t) := by
  unfold andFwd
  split_ifs with hca
  · exact ⟨trivial, trivial⟩
  · have hnorm : ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t) = [.CCX c a t] := by
      simp [mkAndFwdProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, hca]
    have hgen : ∀ (P : ECDSAAdd.Program), P = [.CCX c a t] →
        EndsStrongBarrier (compileLower (n := n) qWire yWire (Bridge.translate (WEX.literalT P) 0) s Fin.elim0).program ∧
        IsNonEmpty (compileLower (n := n) qWire yWire (Bridge.translate (WEX.literalT P) 0) s Fin.elim0).program := by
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

private theorem compiledEpr_andUncomp_le {n s : Nat} (c a t : Wire) :
    compiledEpr topo8 (andUncomp (n := n) (s := s) c a t) ≤ 1 := by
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
    exact gateEprCost_cx_le topo8 c a

private theorem andUncomp_barriers {n s : Nat} (c a t : Wire) :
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

private theorem split6_4_pointX_props :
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

/-! ## Section 3. Component Batched Entanglement Bounds for `Schedule27` under `topo8` -/

attribute [local irreducible]
  Single.axis Single.fixedEntry CatAxis.axisCat
  Readout5.suffix5 Readout6.suffix6 resetProgram
  ConditionalCatalyst.compile AndGadget.lower AndGadget.added AndGadget.residue compileLower
  r0Prepare r0Compute r0TotalLen r0ComputeLen
  signedBodyCore1355 signedBodyDet1355 bodyDet1355 bodyCoreLen bodyDetLen sampleUniformBits
  loadRSubClear256 loadRSubLen ss2Compiled ss3Compiled ss2Fin ss3Fin rows1355 compileProgFixed compileProgLen
  SS2R.swapNet SS3R.swapNet SS2R.selPorts SS3R.selPorts Bridge.translate WEX.literalT
  MeasuredClear.hotPrepare8 MeasuredClear.hotPrepare9
  MeasuredClear.eraseNetwork signEncode signDecode
  rawFixup16 compiledFixup16 rawFixup17 compiledFixup17 tree8_16 tree9_17 fixupBackend
  yBlindDivPre yBlindMulPost yBlindOneChunk yBlindChunksLoop yBlindExactRSub yBlindAddConst
  exactRSubMeas exactRSubProg winAddMeas chunkStepLen chunksTotalLen yBlindDivPreLen yBlindMulPostLen split6_4
  clQromLoad clQromClear winAddProg clChunkTableP clMul2PowModP clNegModP clDotTableP
  pmDivPhys pmMulPhys lowQSquare lowQXRSub lowQYRSub lowQCondNegY
  progEpr exactRSub windowedModAdd
  rawEntry27Cat fullProgram27Cat program27Cat readout27Cat entryTrim18 specializeEntry27
  leftHeadCatWin27 rightHeadCatWin27 bodyCatWin27
  Schedule27Actual.entry Schedule27Actual.layout
  BatchedCompiler.compileBatchedEntry BatchedCompiler.remapBatchedLayout

private theorem entry27_straightCrossCbits_le :
    straightCrossCbits topo8 Fin.elim0 Schedule27Actual.entry.program ≤ 300000000 :=
  straightCrossCbits_entry27_le topo8 (0 : Fin 8) topo8_hubAssumptions

private theorem compiledEpr_pmDivPhys_le {n : Nat} (s : Nat) :
    compiledEpr topo8 (compileProgFixed (n := n) pmDivPhys s) ≤ 9740000 := by
  rw [compiledEpr_compileProgFixed_eq topo8 pmDivPhys s topo8_owner_qy, topo8_owner_qWire, topo8_owner_eq]
  have h1 := progEpr_pmDivPhys_le owner8 (0 : Fin 8)
  have h2 := owner8_pmReplayFixedTickEpr_le
  omega

private theorem compiledEpr_pmMulPhys_le {n : Nat} (s : Nat) :
    compiledEpr topo8 (compileProgFixed (n := n) pmMulPhys s) ≤ 9740000 := by
  rw [compiledEpr_compileProgFixed_eq topo8 pmMulPhys s topo8_owner_qy, topo8_owner_qWire, topo8_owner_eq]
  have h1 := progEpr_pmMulPhys_le owner8 (0 : Fin 8)
  have h2 := owner8_pmReplayFixedTickEpr_le
  omega

private theorem compiledEpr_lowQSquare_le {n : Nat} (s : Nat) :
    compiledEpr topo8 (compileProgFixed (n := n) lowQSquare s) ≤ 1950000 := by
  rw [compiledEpr_compileProgFixed_eq topo8 lowQSquare s topo8_owner_qy, topo8_owner_qWire, topo8_owner_eq]
  exact progEpr_lowQSquare_le owner8 (0 : Fin 8)

private theorem compiledEpr_lowQCondNegY_le {n : Nat} (ctrl : Wire) (s : Nat) :
    compiledEpr topo8 (compileProgFixed (n := n) (lowQCondNegY ctrl) s) ≤ 5400 := by
  rw [compiledEpr_compileProgFixed_eq topo8 (lowQCondNegY ctrl) s topo8_owner_qy, topo8_owner_qWire, topo8_owner_eq]
  exact progEpr_lowQCondNegY_le owner8 (0 : Fin 8) ctrl

private theorem compiledEpr_lowQXRSub_le {n : Nat} (s : Nat) :
    compiledEpr topo8 (compileProgFixed (n := n) lowQXRSub s) ≤ 12900 := by
  rw [compiledEpr_compileProgFixed_eq topo8 lowQXRSub s topo8_owner_qy, topo8_owner_qWire, topo8_owner_eq]
  exact progEpr_lowQXRSub_le owner8 (0 : Fin 8)

private theorem compiledEpr_lowQYRSub_le {n : Nat} (s : Nat) :
    compiledEpr topo8 (compileProgFixed (n := n) lowQYRSub s) ≤ 12900 := by
  rw [compiledEpr_compileProgFixed_eq topo8 lowQYRSub s topo8_owner_qy, topo8_owner_qWire, topo8_owner_eq]
  exact progEpr_lowQYRSub_le owner8 (0 : Fin 8)

private theorem compiledEpr_r0Prepare {n : Nat} (start : Nat) :
    compiledEpr topo8 (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) = 0 := by
  unfold r0Prepare
  rw [compiledEpr_castStraight, compiledEpr_append, compiledEpr_append, compiledEpr_append]
  rw [compiledEpr_sampleUniformBits, compiledEpr_clLoadWord, compiledEpr_clLoadWord]
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) 2 3 (by decide) (start + 256)
    (slotVec 256 start 0 1 (start + 256) (fun i => by omega))).exists_eval
  have hcomp : compiledEpr topo8 (r0Compute (n := n) 2 3 (start + 256)
      (slotVec 256 start 0 1 (start + 256) (fun i => by omega))) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo8 (0 : Fin 8) ([2, 3])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> decide)
      _ hsd.wires
  omega

private theorem startsStrongBarrier_r0Prepare {n : Nat} (start : Nat) :
    StartsStrongBarrier (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) ∧
    IsNonEmpty (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) := by
  unfold r0Prepare
  have hne := (endsStrongBarrier_sampleUniformBits (n := n) 2 256 (by decide) start).2
  refine ⟨startsStrongBarrier_castStraight _ _
    (startsStrongBarrier_append _ _
      (startsStrongBarrier_append _ _ (startsStrongBarrier_sampleUniformBits 2 256 start) hne)
      (isNonEmpty_append_left _ _ hne)),
    isNonEmpty_castStraight _ _ (isNonEmpty_append_left _ _ (isNonEmpty_append_left _ _ hne))⟩

private theorem compiledEpr_readout27Cat :
    compiledEpr topo8 readout27Cat = 0 := by
  have hw : Within ([0, 1]) readout27Cat := by
    apply within_of_instantiate readout27Cat ([0, 1])
    intro read h
    unfold readout27Cat readoutL27 readoutR27
    rw [castFinish_instantiate]
    apply outer_append_support _ _ read h ([0, 1])
    · rw [castFinish_instantiate]; exact Readout5.suffix5_support _ _ _ _ read h
    · intro h1; rw [castFinish_instantiate]; exact Readout6.suffix6_support _ _ _ _ read h1
  exact compiledEpr_eq_zero_of_within_qpu topo8 (0 : Fin 8) ([0, 1])
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide)
    readout27Cat hw

/-- Batched EPR bound for `ss2Compiled`: `≤ 123,000` (`k=16`) or `≤ 238,000` (`k=17`) — **110× reduction**! -/
private theorem batchedEpr_ss2Compiled_le {n₂ : Nat} {k : Nat} (hk : k = 16 ∨ k = 17)
    (T : StraightTransform (2 ^ k) n₂) (field : PointField) (s : Nat) :
    batchedEpr topo8 (T.apply (ss2Compiled hk field s)) ≤
      if k = 16 then 123000 else 238000 := by
  unfold ss2Compiled
  rw [T.apply_castStraight, batchedEpr_castStraight]
  have hg := ss2Lo_geo hk field
  unfold SS2R.loadProg
  obtain ⟨hfc, hpc⟩ := compileLower_castFinish qWire yWire _ _ s Fin.elim0
  rw [hpc, T.apply_castFinish, batchedEpr_castFinish]
  obtain ⟨hfa, hpa⟩ := compileLower_append qWire yWire _ _ s Fin.elim0
  rw [hpa, T.apply_castFinish, batchedEpr_castFinish]
  -- Left part is `compileLower (WEX.compile selBits selPaths root [.lookup (some guard) selPorts] 0)`
  have hcomp_eq : WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root
      (ss2Lo k field).selCode 0 =
      NaiveChallenge.castFinish (by simp [SS2R.selCode, WEX.codeRecords, WEX.lookupRoot])
        (lookupProgram (2 ^ k) (WEX.portOps (ss2Lo k field).selPorts (ss2Lo k field).selBits
          (ss2Lo k field).selPaths (ss2Lo k field).guard) 0) := by
    simp [SS2R.selCode, WEX.compile, WEX.lookupRoot, straight_append_done]
  have hselLen : (ss2Lo k field).selBits.length = k - 2 := by
    rcases hk with rfl | rfl <;> simp [ss2Lo, bitsW_len]
  -- Show `selBits` is non-empty (`b :: bs`) and `selPaths` is non-empty (`p0 :: ps`) for `EndsStrongBarrier`!
  have hsel_bits : ∃ b bs, (ss2Lo k field).selBits = b :: bs := by
    rcases h : (ss2Lo k field).selBits with _ | ⟨b, bs⟩
    · simp [h] at hselLen; rcases hk with rfl | rfl <;> omega
    · exact ⟨b, bs, rfl⟩
  have hsel_paths : ∃ p0 ps, (ss2Lo k field).selPaths = p0 :: ps := by
    have hplen := hg.selLen
    rcases h : (ss2Lo k field).selPaths with _ | ⟨p0, ps⟩
    · simp [h] at hplen; rcases hk with rfl | rfl <;> omega
    · exact ⟨p0, ps, rfl⟩
  obtain ⟨b, bs, hbs⟩ := hsel_bits
  obtain ⟨p0, ps, hps⟩ := hsel_paths
  have heb_left : EndsStrongBarrier (compileLower qWire yWire
      (WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root
        (ss2Lo k field).selCode 0) s Fin.elim0).program := by
    rw [hcomp_eq]
    obtain ⟨hf0, hp0⟩ := compileLower_naiveCastFinish qWire yWire _ _ s Fin.elim0
    rw [hp0]; apply endsStrongBarrier_castFinish
    rw [hbs, hps]
    exact (endsStrongBarrier_compileLower_portOps _ b bs p0 ps _ 0 s Fin.elim0).1
  rw [T.batchedEpr_append_of_endsStrong topo8 _ _ heb_left]
  -- Bound left part (`lookupProgram (portOps ...)`) by `7 * 2 ^ (k - 2)`!
  have hleft_le : batchedEpr topo8 (T.apply (compileLower qWire yWire
      (WEX.compile (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root
        (ss2Lo k field).selCode 0) s Fin.elim0).program) ≤ 7 * 2 ^ (k - 2) := by
    rw [hcomp_eq]
    obtain ⟨hf0, hp0⟩ := compileLower_naiveCastFinish qWire yWire _ _ s Fin.elim0
    rw [hp0, T.apply_castFinish, batchedEpr_castFinish]
    have hselBits_qpu0 : ∀ w ∈ (ss2Lo k field).selBits, owner8 w = 0 := by
      intro w hw
      have hsub : w ∈ bankW k := by
        have h1 : w ∈ (ss2Lo k field).bits := by rw [hg.bitsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
        rcases hk with rfl | rfl <;> (simp only [ss2Lo, bitsW, bankW, List.mem_range'_1] at h1 ⊢; omega)
      rw [bankW, List.mem_range'_1] at hsub
      rcases hk with rfl | rfl <;> exact owner8_qpu0_ctrl (by omega) (by omega)
    have hselPaths_lt : ∀ w ∈ (ss2Lo k field).selPaths, w < 1355 := by
      intro w hw
      have h1 := hg.pathsSub w hw
      simp only [ss2Lo, pathBank15, List.mem_range'_1] at h1
      dsimp only [Wire] at h1 ⊢; omega
    have hselPaths_qpu0 : ∀ w ∈ (ss2Lo k field).selPaths, owner8 w = 0 := by
      intro w hw
      have h1 := hg.pathsSub w hw
      simp only [ss2Lo, pathBank15, List.mem_range'_1] at h1
      exact owner8_qpu0_ctrl (by omega) (by omega)
    have hports_lt : ∀ p ∈ (ss2Lo k field).selPorts, p.target < 1355 := by
      intro p hp
      have hm : p.target ∈ WEX.portTargets (ss2Lo k field).selPorts := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [SS2R.selPorts_targets _ hg] at hm
      have hcd : p.target ∈ cleanData806 := by
        rcases List.mem_append.mp hm with hm1 | hm2
        · have : p.target ∈ cWordLo := by
            simp only [ss2Lo, fieldPorts_targets] at hm1
            exact hm1
          simp only [cWordLo, cWord] at this
          exact List.mem_of_mem_take (List.mem_of_mem_take this)
        · simp only [SS2R.garb, ss2Lo, List.mem_append] at hm2
          rcases hm2 with (hm2 | hm2) | hm2
          · exact List.mem_of_mem_drop (List.mem_of_mem_take hm2)
          · exact List.mem_of_mem_drop (List.mem_of_mem_take hm2)
          · exact List.mem_of_mem_drop (List.mem_of_mem_take hm2)
      simp only [cleanData806, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hcd
      dsimp only [Wire] at hcd ⊢
      rcases hcd with ((h | h) | (h | h)) | h <;> omega
    have hdisj : ∀ p ∈ (ss2Lo k field).selPorts,
        p.target ≠ (ss2Lo k field).guard ∧ p.target ∉ (ss2Lo k field).selPaths := by
      intro p hp
      have hm : p.target ∈ WEX.portTargets (ss2Lo k field).selPorts := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [SS2R.selPorts_targets _ hg] at hm
      refine ⟨fun heq => hg.selDisj (by simp [heq]) hm,
              fun hmp => hg.selDisj (by simp [hmp]) hm⟩
    have hbd := batchedEpr_compileLower_portOps_le T (ss2Lo k field).selPorts
      (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).guard
      hg.selLen.ge hg.selNodup
      (by simp [ss2Lo, guardWire]) (by simp [ss2Lo, guardWire]; exact owner8_qpu0_ctrl (by decide) (by decide))
      hselPaths_lt hselPaths_qpu0 hselBits_qpu0 hports_lt hdisj 0 s Fin.elim0
    rwa [hselLen] at hbd
  -- Bound right part (`swapNet`) by `≤ 8000` using `compiledEpr_compileLower_same_qy_le`!
  refine (Nat.add_le_add hleft_le (show batchedEpr topo8 _ ≤ 8000 from ?_)).trans ?_
  · refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    unfold WEX.literalFixed
    obtain ⟨hfc', hpc'⟩ := compileLower_naiveCastFinish qWire yWire _ _ _ _
    rw [hpc', compiledEpr_castFinish]
    set k0 := 0 + WEX.codeRecords (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root (ss2Lo k field).selCode
    have hres : AndGadget.residue (Bridge.translate (WEX.literalT (n := 2 ^ k) (ss2Lo k field).swapNet) k0) = 0 :=
      WEXCredit.literal_residue _ k0
    refine (compiledEpr_compileLower_same_qy_le topo8 qWire yWire
      (by simp [topo8_owner, owner8_qWire, owner8_yWire]) _ hres _ _).trans ?_
    have h2 := compiledEprNoCCX_literalT_le (n := 2 ^ k) topo8 (ss2Lo k field).swapNet k0
    have hadd : AndGadget.added (Bridge.translate (WEX.literalT (n := 2 ^ k) (ss2Lo k field).swapNet) k0) =
        ECDSAAdd.toffoliCount (ss2Lo k field).swapNet := by
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := WEX.literal_program_tCount (n := 2 ^ k) (ss2Lo k field).swapNet k0 (fun _ => false) (fun _ => false)
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
    have htoff : ECDSAAdd.toffoliCount (ss2Lo k field).swapNet = 3 * 196 := by
      have h := SS2R.swapNet_toff _ hg
      have hl : (ss2Lo k field).ports.length = 196 := by simp [ss2Lo, fieldPorts_length, cWordLo_len]
      omega
    have hsl : ECDSAAdd.Challenge.gateSlots (ss2Lo k field).swapNet ≤ 3 * 3 * 196 := by
      have h := SS2R.swapNet_slots _ hg
      have hl : (ss2Lo k field).ports.length = 196 := by simp [ss2Lo, fieldPorts_length, cWordLo_len]
      omega
    omega
  · rcases hk with rfl | rfl <;> decide

/-- Batched EPR bound for `ss3Compiled`: `≤ 63,000` (`k=16`) or `≤ 121,000` (`k=17`) — **68× reduction**! -/
private theorem batchedEpr_ss3Compiled_le {n₂ : Nat} {k : Nat} (hk : k = 16 ∨ k = 17)
    (T : StraightTransform (2 ^ k) n₂) (field : PointField) (s : Nat) :
    batchedEpr topo8 (T.apply (ss3Compiled hk field s)) ≤
      if k = 16 then 63000 else 121000 := by
  unfold ss3Compiled
  rw [T.apply_castStraight, batchedEpr_castStraight]
  have hg := ss3Hi_geo hk field
  unfold SS3R.loadProg
  obtain ⟨hfc, hpc⟩ := compileLower_castFinish qWire yWire _ _ s Fin.elim0
  rw [hpc, T.apply_castFinish, batchedEpr_castFinish]
  obtain ⟨hfa, hpa⟩ := compileLower_append qWire yWire _ _ s Fin.elim0
  rw [hpa, T.apply_castFinish, batchedEpr_castFinish]
  have hcomp_eq : WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root
      (ss3Hi k field).selCode 0 =
      NaiveChallenge.castFinish (by simp [SS3R.selCode, WEX.codeRecords, WEX.lookupRoot])
        (lookupProgram (2 ^ k) (WEX.portOps (ss3Hi k field).selPorts (ss3Hi k field).selBits
          (ss3Hi k field).selPaths (ss3Hi k field).guard) 0) := by
    simp [SS3R.selCode, WEX.compile, WEX.lookupRoot, straight_append_done]
  have hselLen : (ss3Hi k field).selBits.length = k - 3 := by
    rcases hk with rfl | rfl <;> simp [ss3Hi, bitsW_len]
  have hsel_bits : ∃ b bs, (ss3Hi k field).selBits = b :: bs := by
    rcases h : (ss3Hi k field).selBits with _ | ⟨b, bs⟩
    · simp [h] at hselLen; rcases hk with rfl | rfl <;> omega
    · exact ⟨b, bs, rfl⟩
  have hsel_paths : ∃ p0 ps, (ss3Hi k field).selPaths = p0 :: ps := by
    have hplen := hg.selLen
    rcases h : (ss3Hi k field).selPaths with _ | ⟨p0, ps⟩
    · simp [h] at hplen; rcases hk with rfl | rfl <;> omega
    · exact ⟨p0, ps, rfl⟩
  obtain ⟨b, bs, hbs⟩ := hsel_bits
  obtain ⟨p0, ps, hps⟩ := hsel_paths
  have heb_left : EndsStrongBarrier (compileLower qWire yWire
      (WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root
        (ss3Hi k field).selCode 0) s Fin.elim0).program := by
    rw [hcomp_eq]
    obtain ⟨hf0, hp0⟩ := compileLower_naiveCastFinish qWire yWire _ _ s Fin.elim0
    rw [hp0]; apply endsStrongBarrier_castFinish
    rw [hbs, hps]
    exact (endsStrongBarrier_compileLower_portOps _ b bs p0 ps _ 0 s Fin.elim0).1
  rw [T.batchedEpr_append_of_endsStrong topo8 _ _ heb_left]
  have hleft_le : batchedEpr topo8 (T.apply (compileLower qWire yWire
      (WEX.compile (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root
        (ss3Hi k field).selCode 0) s Fin.elim0).program) ≤ 7 * 2 ^ (k - 3) := by
    rw [hcomp_eq]
    obtain ⟨hf0, hp0⟩ := compileLower_naiveCastFinish qWire yWire _ _ s Fin.elim0
    rw [hp0, T.apply_castFinish, batchedEpr_castFinish]
    have hselBits_qpu0 : ∀ w ∈ (ss3Hi k field).selBits, owner8 w = 0 := by
      intro w hw
      have hsub : w ∈ bankW k := by
        have h1 : w ∈ (ss3Hi k field).bits := by
          rw [hg.bitsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
        rcases hk with rfl | rfl <;> (simp only [ss3Hi, bitsW, bankW, List.mem_range'_1] at h1 ⊢; omega)
      rw [bankW, List.mem_range'_1] at hsub
      rcases hk with rfl | rfl <;> exact owner8_qpu0_ctrl (by omega) (by omega)
    have hselPaths_lt : ∀ w ∈ (ss3Hi k field).selPaths, w < 1355 := by
      intro w hw
      have h1 := hg.pathsSub w hw
      simp only [ss3Hi, pathBank15, List.mem_range'_1] at h1
      dsimp only [Wire] at h1 ⊢; omega
    have hselPaths_qpu0 : ∀ w ∈ (ss3Hi k field).selPaths, owner8 w = 0 := by
      intro w hw
      have h1 := hg.pathsSub w hw
      simp only [ss3Hi, pathBank15, List.mem_range'_1] at h1
      exact owner8_qpu0_ctrl (by omega) (by omega)
    have hports_lt : ∀ p ∈ (ss3Hi k field).selPorts, p.target < 1355 := by
      intro p hp
      have hm : p.target ∈ WEX.portTargets (ss3Hi k field).selPorts := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [SS3R.selPorts_targets _ hg] at hm
      have hcd : p.target ∈ cleanData806 := by
        rcases List.mem_append.mp hm with hm1 | hm2
        · have : p.target ∈ cWordHi := by
            simp only [ss3Hi, fieldPorts_targets] at hm1
            exact hm1
          simp only [cWordHi, cWord] at this
          exact List.mem_of_mem_take (List.mem_of_mem_drop this)
        · simp only [SS3R.garb, ss3Hi, List.mem_append] at hm2
          rcases hm2 with ((((((hm2 | hm2) | hm2) | hm2) | hm2) | hm2) | hm2) <;>
            exact List.mem_of_mem_drop (List.mem_of_mem_take hm2)
      simp only [cleanData806, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hcd
      dsimp only [Wire] at hcd ⊢
      rcases hcd with ((h | h) | (h | h)) | h <;> omega
    have hdisj : ∀ p ∈ (ss3Hi k field).selPorts,
        p.target ≠ (ss3Hi k field).guard ∧ p.target ∉ (ss3Hi k field).selPaths := by
      intro p hp
      have hm : p.target ∈ WEX.portTargets (ss3Hi k field).selPorts := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [SS3R.selPorts_targets _ hg] at hm
      refine ⟨fun heq => hg.selDisj (by simp [heq]) hm,
              fun hmp => hg.selDisj (by simp [hmp]) hm⟩
    have hbd := batchedEpr_compileLower_portOps_le T (ss3Hi k field).selPorts
      (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).guard
      hg.selLen.ge hg.selNodup
      (by simp [ss3Hi, guardWire]) (by simp [ss3Hi, guardWire]; exact owner8_qpu0_ctrl (by decide) (by decide))
      hselPaths_lt hselPaths_qpu0 hselBits_qpu0 hports_lt hdisj 0 s Fin.elim0
    rwa [hselLen] at hbd
  refine (Nat.add_le_add hleft_le (show batchedEpr topo8 _ ≤ 5200 from ?_)).trans ?_
  · refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    unfold WEX.literalFixed
    obtain ⟨hfc', hpc'⟩ := compileLower_naiveCastFinish qWire yWire _ _ _ _
    rw [hpc', compiledEpr_castFinish]
    set k0 := 0 + WEX.codeRecords (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root (ss3Hi k field).selCode
    have hres : AndGadget.residue (Bridge.translate (WEX.literalT (n := 2 ^ k) (ss3Hi k field).swapNet) k0) = 0 :=
      WEXCredit.literal_residue _ k0
    refine (compiledEpr_compileLower_same_qy_le topo8 qWire yWire
      (by simp [topo8_owner, owner8_qWire, owner8_yWire]) _ hres _ _).trans ?_
    have h2 := compiledEprNoCCX_literalT_le (n := 2 ^ k) topo8 (ss3Hi k field).swapNet k0
    have hadd : AndGadget.added (Bridge.translate (WEX.literalT (n := 2 ^ k) (ss3Hi k field).swapNet) k0) =
        ECDSAAdd.toffoliCount (ss3Hi k field).swapNet := by
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := WEX.literal_program_tCount (n := 2 ^ k) (ss3Hi k field).swapNet k0 (fun _ => false) (fun _ => false)
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
    have htoff : ECDSAAdd.toffoliCount (ss3Hi k field).swapNet = 7 * 60 := by
      have h := SS3R.swapNet_toff _ hg
      have hl : (ss3Hi k field).ports.length = 60 := by simp [ss3Hi, fieldPorts_length, cWordHi_len]
      omega
    have hsl : ECDSAAdd.Challenge.gateSlots (ss3Hi k field).swapNet ≤ 3 * 7 * 60 := by
      have h := SS3R.swapNet_slots _ hg
      have hl : (ss3Hi k field).ports.length = 60 := by simp [ss3Hi, fieldPorts_length, cWordHi_len]
      omega
    omega
  · rcases hk with rfl | rfl <;> decide

private theorem ss2Lo_garb_ne (k : Nat) (field : PointField) : (ss2Lo k field).garb ≠ [] := by
  intro h; have hl := congrArg List.length h; simp [SS2R.garb, ss2Lo, cleanData806_len] at hl

attribute [local irreducible] ss2Lo ss3Hi xMeasureReg cWord

private theorem loadRSubClear256_barriers {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (rsubProg : ECDSAAdd.Program) (s : Nat) :
    StartsStrongBarrier (loadRSubClear256 hk field rsubProg s) ∧
    EndsStrongBarrier (loadRSubClear256 hk field rsubProg s) ∧
    IsNonEmpty (loadRSubClear256 hk field rsubProg s) := by
  unfold loadRSubClear256
  have hcne_all : ∀ s', EndsStrongBarrier (xMeasureReg (n := 2 ^ k) cWord s') ∧
      IsNonEmpty (xMeasureReg (n := 2 ^ k) cWord s') := fun s' =>
    endsStrongBarrier_xMeasureReg (n := 2 ^ k) cWord
      (by intro h; have := cWord_len; simp [h] at this) s'
  refine ⟨startsStrongBarrier_castStraight _ _ trivial, ?_, isNonEmpty_castStraight _ _ trivial⟩
  apply endsStrongBarrier_castStraight
  apply endsStrongBarrier_append
  · apply endsStrongBarrier_castStraight; exact (hcne_all _).1
  · apply isNonEmpty_castStraight; exact (hcne_all _).2

/-- Batched EPR bound for `loadRSubClear256`: `≤ 200,000` (`k=16`) / `≤ 373,000` (`k=17`) — **95× reduction**! -/
private theorem batchedEpr_loadRSubClear256_le {n₂ : Nat} {k : Nat} (hk : k = 16 ∨ k = 17)
    (T : StraightTransform (2 ^ k) n₂) (field : PointField) (rsubProg : ECDSAAdd.Program)
    (hr : rsubProg = lowQXRSub ∨ rsubProg = lowQYRSub) (s : Nat) :
    batchedEpr topo8 (T.apply (loadRSubClear256 hk field rsubProg s)) ≤
      if k = 16 then 200000 else 373000 := by
  unfold loadRSubClear256
  rw [T.apply_castStraight, batchedEpr_castStraight]
  have htog_eb : ∀ s', EndsStrongBarrier
      (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X rootWire))
        (.gate (.literal (.X guardWire)) .done)) := fun _ => trivial
  have htog_sb : ∀ s', StartsStrongBarrier
      (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X rootWire))
        (.gate (.literal (.X guardWire)) .done)) := fun _ => trivial
  have htog_ne : ∀ s', IsNonEmpty
      (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X rootWire))
        (.gate (.literal (.X guardWire)) .done)) := fun _ => trivial
  have hxm2_res := endsStrongBarrier_xMeasureReg (n := 2 ^ k) (ss2Lo k field).garb
    (ss2Lo_garb_ne k field) (s + ss2Fin k)
  rw [T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_castStraight _ _ (startsStrongBarrier_xMeasureReg cWord _)),
      T.batchedEpr_append_of_endsStrong topo8 _ _ (endsStrongBarrier_append _ _ (htog_eb _) (htog_ne _)),
      T.batchedEpr_append_of_startsStrong topo8 _ _ (htog_sb _),
      T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_castStraight _ _ (startsStrongBarrier_xMeasureReg _ _)),
      T.batchedEpr_append_of_endsStrong topo8 _ _ (endsStrongBarrier_append _ _
        (endsStrongBarrier_castStraight _ _ hxm2_res.1) (isNonEmpty_castStraight _ _ hxm2_res.2)),
      T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_castStraight _ _ (startsStrongBarrier_xMeasureReg _ _)),
      T.batchedEpr_append_of_endsStrong topo8 _ _ (htog_eb _)]
  have hss2 := batchedEpr_ss2Compiled_le hk T field s
  have hss3 := batchedEpr_ss3Compiled_le hk T field (s + ss2Fin k + 588)
  have hcp : batchedEpr topo8 (T.apply (compileProgFixed (n := 2 ^ k) rsubProg
      (s + ss2Fin k + 588 + ss3Fin k + 420))) ≤ 12900 := by
    refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    rcases hr with rfl | rfl
    · exact compiledEpr_lowQXRSub_le _
    · exact compiledEpr_lowQYRSub_le _
  have ht0 : ∀ s', batchedEpr topo8 (T.apply (Straight.gate (n := 2 ^ k) (start := s')
      (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done))) = 0 := fun s' =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (by rfl))
  have hxm0 : ∀ {e'} (ws : List Wire) s' (hc : s' + ws.length = e'),
      batchedEpr topo8 (T.apply (castStraight hc (xMeasureReg (n := 2 ^ k) ws s'))) = 0 := fun ws s' hc =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans
      (by rw [compiledEpr_castStraight, compiledEpr_xMeasureReg]))
  rw [ht0, ht0, hxm0, hxm0, hxm0]
  rcases hk with rfl | rfl
  · simp only [↓reduceIte] at hss2 hss3 ⊢; omega
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceIte] at hss2 hss3 ⊢; omega

/-! ### Tight Partition-Aware & Batched Bounds for Y-Blinding (`420K` instead of `5.2M` — **12.4× reduction**!) -/

private theorem clLoadWord_barriers {n s : Nat} (ws : List Wire) (hne : ws ≠ [])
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

private theorem ybTmp_ne_nil : ybTmp ≠ [] := by
  intro h; have hl := ybTmp_len; simp [h] at hl

private theorem compiledEpr_yBlindExactRSub_le {n s : Nat} (kVec : ClVec 256 s) :
    compiledEpr topo8 (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ≤ 12900 := by
  unfold yBlindExactRSub exactRSubProg
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_clLoadWord, compiledEpr_clLoadWord,
      compiledEpr_castStraight, compiledEpr_compileProg_eq topo8 qWire yWire topo8_owner_qy,
      topo8_owner_qWire, topo8_owner_eq]
  have h1 := progEpr_exactRSub_le owner8 (0 : Fin 8)
    (rsubLayout ybTmp pointY ybCarry ybCout ybCin ybZpad)
    ⟨ybTmp_len, pointY_len, ybCarry_len⟩
  omega

private theorem yBlindExactRSub_barriers {n s : Nat} (kVec : ClVec 256 s) :
    StartsStrongBarrier (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ∧
    EndsStrongBarrier (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ∧
    IsNonEmpty (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) := by
  unfold yBlindExactRSub
  have h1 := clLoadWord_barriers (n := n) ybTmp ybTmp_ne_nil (vec256ToTmp ybTmp_len kVec)
  have h2 := clLoadWord_barriers (n := n) ybTmp ybTmp_ne_nil
    (castVec (show s ≤ s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad by omega)
      (vec256ToTmp ybTmp_len kVec))
  exact ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ h1.1 h1.2.2)
           (isNonEmpty_append_left _ _ h1.2.2),
         endsStrongBarrier_append _ _ h2.2.1 h2.2.2,
         isNonEmpty_append_right _ _ h2.2.2⟩

private theorem compiledEpr_winAddProg_le {n s : Nat} :
    compiledEpr topo8 (winAddProg (n := n) (s := s) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad) ≤ 7100 := by
  unfold winAddProg
  rw [compiledEpr_castStraight, compiledEpr_compileProg_eq topo8 qWire yWire topo8_owner_qy,
      topo8_owner_qWire, topo8_owner_eq]
  exact progEpr_windowedModAdd_le owner8 (0 : Fin 8) ybTmp pointY ybCarry ybCout ybCin ybZpad
    ybTmp_len pointY_len ybCarry_len

private theorem compiledEpr_yBlindAddConst_le {n s : Nat} (kVec : ClVec ybTmp.length s) :
    compiledEpr topo8 (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ≤ 7100 := by
  unfold yBlindAddConst
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_clLoadWord, compiledEpr_clLoadWord]
  have h := compiledEpr_winAddProg_le (n := n) (s := s)
  omega

private theorem yBlindAddConst_barriers {n s : Nat} (kVec : ClVec ybTmp.length s) :
    StartsStrongBarrier (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ∧
    EndsStrongBarrier (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ∧
    IsNonEmpty (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) := by
  unfold yBlindAddConst
  have h1 := clLoadWord_barriers (n := n) ybTmp ybTmp_ne_nil kVec
  have h2 := clLoadWord_barriers (n := n) ybTmp ybTmp_ne_nil
    (castVec (show s ≤ s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad by omega) kVec)
  exact ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ h1.1 h1.2.2)
           (isNonEmpty_append_left _ _ h1.2.2),
         endsStrongBarrier_append _ _ h2.2.1 h2.2.2,
         isNonEmpty_append_right _ _ h2.2.2⟩

private theorem compiledEpr_unaryIterSome_zeroLeaf_le {n s0 : Nat}
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, compiledEpr topo8 (leaf cur hle c idx) = 0) :
    ∀ (c : Wire) (addrs ancs : List Wire), ancs.length = addrs.length →
      ∀ (base s : Nat) (hle : s0 ≤ s),
      compiledEpr topo8 (unaryIterSome qWire yWire leaf c addrs ancs base s hle) ≤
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
      have h1 : compiledEpr topo8 (.gate (.literal (.X a)) (andFwd (n := n) (s := s) qWire yWire c a t)) ≤ 10 := by
        simp only [compiledEpr, templateSlotGate, gateEprCost, Nat.zero_add]
        exact compiledEpr_andFwd_le c a t
      have h2 := ih t ancs hlen' base (s + 1) (by omega)
      have h3 : compiledEpr topo8 (.gate (.literal (.X a)) (.gate (.literal (.CX c t))
          (unaryIterSome qWire yWire leaf t rest ancs (base + 2 ^ rest.length)
            (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)))) ≤ 1 + 12 * (2 ^ rest.length - 1) := by
        simp only [compiledEpr, templateSlotGate]
        have hx0 : gateEprCost topo8 (.X a) = 0 := rfl
        have hcx := gateEprCost_cx_le topo8 c t
        have hrec := ih t ancs hlen' (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
        omega
      have h4 := compiledEpr_andUncomp_le (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t
      have hp : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, pow_succ']
      omega

private theorem compiledEpr_clQromClear_le {n s : Nat} (a : Wire) (rest : List Wire)
    (hr : rest.length ≤ 5)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec ybTmp.length s) :
    compiledEpr topo8 (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest
      (ybCarry.take rest.length) ybTmp tbl) ≤ 744 := by
  unfold clQromClear
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_xMeasureReg]
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) (s + ybTmp.length)
    (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec ybTmp.length s 0 1 (s + ybTmp.length) (fun i => by omega))).exists_eval
  have hdot : compiledEpr topo8 (clDotTableP (n := n) ybCl0 ybCl1 (2 ^ (rest.length + 1))
      (s + ybTmp.length) (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec ybTmp.length s 0 1 (s + ybTmp.length) (fun i => by omega))) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo8 (0 : Fin 8) ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact owner8_ybCl0
        · exact owner8_ybCl1)
      _ hsd.wires
  have hlen : (ybCarry.take rest.length).length = rest.length := by
    rw [List.length_take, ybCarry_len]; omega
  unfold unaryIterRoot
  rw [compiledEpr_castStraight, compiledEpr_append]
  have hleaf0 : ∀ (cur : Nat) (hle : s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) ≤ cur)
      (ctrl : Wire) (idx : Nat),
      compiledEpr topo8 (if hidx : idx < 2 ^ (rest.length + 1) then
        clZGate (n := n) (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ (rest.length + 1))
          (s + ybTmp.length) idx hidx)) ctrl
      else .done) = 0 := by
    intro cur hle ctrl idx
    split_ifs
    · simp [clZGate, compiledEpr, gateEprCost]
    · rfl
  have hL := compiledEpr_unaryIterSome_zeroLeaf_le _ hleaf0 a rest (ybCarry.take rest.length) hlen 0
    (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1)) le_rfl
  have hR := compiledEpr_unaryIterSome_zeroLeaf_le _ hleaf0 a rest (ybCarry.take rest.length) hlen
    (2 ^ rest.length)
    (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) + 2 * (2 ^ rest.length - 1))
    (by omega)
  have hpow : 2 ^ rest.length ≤ 32 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (by decide)
  simp only [compiledEpr, templateSlotGate, gateEprCost, Nat.zero_add] at hL hR ⊢
  omega

private theorem batchedEpr_gate_cx_le_add_one {n s e : Nat} (topo : DistTopology)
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

private theorem clCXWord_burst {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s)
    (hctrl : ctrl < 1355) (hws : ∀ w ∈ ws, w < 1355 ∧ w ≠ ctrl) :
    ∃ items : List (BurstItem n s),
      (∀ it ∈ items, BurstItemValid topo8 ctrl it) ∧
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

private theorem apply_clCXWord_noMix_and_stop {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂)
    (ctrl c' : Wire) (hne : c' ≠ ctrl) (ws : List Wire) (v : ClVec ws.length s) :
    (∀ i₁ v₁ g₁ tg₂ r, T.apply (clCXWord (n := n₁) ctrl ws v) ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) ∧
    splitBurst topo8 c' (T.apply (clCXWord (n := n₁) ctrl ws v)) = ([], T.apply (clCXWord (n := n₁) ctrl ws v)) := by
  cases ws with
  | nil =>
    simp only [clCXWord, T.apply_done]
    exact ⟨(fun _ _ _ _ _ h => by cases h),
      splitBurst_eq_nil_of_startsBarrier topo8 c' .done (by simp [StartsBarrier])⟩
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
      have hcx : isCxStep topo8 c' (.CX ctrl w) = none := by
        simp [isCxStep, hne.symm]
      rw [hcx]

private theorem batchedEpr_clCXWord_le {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂)
    (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s)
    (hctrl : ctrl < 1355) (hws : ∀ w ∈ ws, w < 1355 ∧ w ≠ ctrl) :
    batchedEpr topo8 (T.apply (clCXWord (n := n₁) ctrl ws v)) ≤ 7 := by
  obtain ⟨items, hval, hprog⟩ := clCXWord_burst (n := n₁) ctrl ws v hctrl hws
  rw [hprog, T.apply_reconstructBurst topo8 ctrl items hval, T.apply_done]
  have h := batchedEpr_reconstructBurst_done_le topo8 ctrl (items.map T.mapBurstItem)
    (T.mapBurstItem_valid topo8 ctrl items hval)
  have hnq : topo8.numQpus - 1 = 7 := rfl
  rwa [hnq] at h

private theorem unaryIterSome_clQromLoad_barriers {n s0 : Nat}
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur) :
    ∀ (c : Wire) (a : Wire) (rest : List Wire) (t : Wire) (ancs : List Wire)
      (base s : Nat) (hle : s0 ≤ s),
      StartsStrongBarrier (unaryIterSome qWire yWire leaf c (a :: rest) (t :: ancs) base s hle) ∧
      EndsStrongBarrier (unaryIterSome qWire yWire leaf c (a :: rest) (t :: ancs) base s hle) ∧
      IsNonEmpty (unaryIterSome qWire yWire leaf c (a :: rest) (t :: ancs) base s hle) := by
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

private theorem clQromLoad_barriers {n s : Nat} (a : Wire) (rest ancs tmp : List Wire)
    (hr : 1 ≤ rest.length) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    StartsStrongBarrier (clQromLoad (n := n) qWire yWire a rest ancs tmp tbl) ∧
    EndsStrongBarrier (clQromLoad (n := n) qWire yWire a rest ancs tmp tbl) ∧
    IsNonEmpty (clQromLoad (n := n) qWire yWire a rest ancs tmp tbl) := by
  cases rest with
  | nil => simp at hr
  | cons a' rest' =>
    cases ancs with
    | nil => simp at hlen
    | cons t' ancs' =>
      unfold clQromLoad unaryIterRoot
      have hbR := unaryIterSome_clQromLoad_barriers (n := n)
        (fun cur hle ctrl idx =>
          if hidx : idx < 2 ^ ((a' :: rest').length + 1) then
            clCXWord ctrl tmp (castVec hle (tbl idx hidx))
          else .done)
        a a' rest' t' ancs' (2 ^ (a' :: rest').length) (s + 2 * (2 ^ (a' :: rest').length - 1)) (by omega)
      refine ⟨startsStrongBarrier_castStraight _ _ (startsStrongBarrier_append _ _ trivial trivial),
              endsStrongBarrier_castStraight _ _
                (endsStrongBarrier_append _ _ (endsStrongBarrier_gate_of _ _ hbR.2.1 hbR.2.2) trivial),
              isNonEmpty_castStraight _ _ (isNonEmpty_append_left _ _ trivial)⟩

private theorem clQromClear_barriers {n s : Nat} (a : Wire) (rest ancs : List Wire)
    (hr : 1 ≤ rest.length) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec ybTmp.length s) :
    StartsStrongBarrier (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest ancs ybTmp tbl) ∧
    EndsStrongBarrier (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest ancs ybTmp tbl) ∧
    IsNonEmpty (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest ancs ybTmp tbl) := by
  cases rest with
  | nil => simp at hr
  | cons a' rest' =>
    cases ancs with
    | nil => simp at hlen
    | cons t' ancs' =>
      unfold clQromClear
      have hxm_sb := startsStrongBarrier_xMeasureReg (n := n) ybTmp s
      have hxm_ne := (endsStrongBarrier_xMeasureReg (n := n) ybTmp ybTmp_ne_nil s).2
      have hu_end : EndsStrongBarrier (unaryIterRoot (n := n) qWire yWire
          (fun cur hle ctrl idx =>
            if hidx : idx < 2 ^ ((a' :: rest').length + 1) then
              clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ ((a' :: rest').length + 1))
                (s + ybTmp.length) idx hidx)) ctrl
            else .done)
          a (a' :: rest') (t' :: ancs')
          (s + ybTmp.length + 2 ^ ((a' :: rest').length + 1) * (2 * ybTmp.length + 1)) le_rfl) ∧
          IsNonEmpty (unaryIterRoot (n := n) qWire yWire
          (fun cur hle ctrl idx =>
            if hidx : idx < 2 ^ ((a' :: rest').length + 1) then
              clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ ((a' :: rest').length + 1))
                (s + ybTmp.length) idx hidx)) ctrl
            else .done)
          a (a' :: rest') (t' :: ancs')
          (s + ybTmp.length + 2 ^ ((a' :: rest').length + 1) * (2 * ybTmp.length + 1)) le_rfl) := by
        unfold unaryIterRoot
        have hbR := unaryIterSome_clQromLoad_barriers (n := n)
          (fun cur hle ctrl idx =>
            if hidx : idx < 2 ^ ((a' :: rest').length + 1) then
              clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ ((a' :: rest').length + 1))
                (s + ybTmp.length) idx hidx)) ctrl
            else .done)
          a a' rest' t' ancs' (2 ^ (a' :: rest').length)
          (s + ybTmp.length + 2 ^ ((a' :: rest').length + 1) * (2 * ybTmp.length + 1) +
            2 * (2 ^ (a' :: rest').length - 1)) (by omega)
        exact ⟨endsStrongBarrier_castStraight _ _
                (endsStrongBarrier_append _ _ (endsStrongBarrier_gate_of _ _ hbR.2.1 hbR.2.2) trivial),
               isNonEmpty_castStraight _ _ (isNonEmpty_append_left _ _ trivial)⟩
      exact ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ hxm_sb hxm_ne)
               (isNonEmpty_append_left _ _ hxm_ne),
             endsStrongBarrier_append _ _ hu_end.1 hu_end.2,
             isNonEmpty_append_right _ _ hu_end.2⟩

private theorem batchedEpr_unaryIterSome_clCXWord_le {n₁ n₂ s0 : Nat} (T : StraightTransform n₁ n₂)
    (tmp : List Wire) (htmp_lt : ∀ w ∈ tmp, w < 1355) (cnt : Nat)
    (tbl : ∀ v, v < cnt → ClVec tmp.length s0) :
    ∀ (c : Wire) (addrs ancs : List Wire), ancs.length = addrs.length →
      c < 1355 → c ∉ tmp →
      (∀ w ∈ ancs, w < 1355) → (∀ w ∈ ancs, w ∉ tmp) →
      (c :: ancs).Nodup →
      ∀ (base s : Nat) (hle : s0 ≤ s),
      batchedEpr topo8 (T.apply (unaryIterSome (n := n₁) qWire yWire
        (fun _ hle' ctrl idx =>
          if hidx : idx < cnt then clCXWord ctrl tmp (castVec hle' (tbl idx hidx)) else .done)
        c addrs ancs base s hle)) ≤
        7 * 2 ^ addrs.length + 12 * (2 ^ addrs.length - 1) := by
  intro c addrs
  induction addrs generalizing c with
  | nil =>
    intro ancs _ hc_lt hc_not _ _ _ base s hle
    unfold unaryIterSome
    rw [T.apply_castStraight, batchedEpr_castStraight]
    simp only [List.length_nil, pow_zero, Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    split_ifs with hidx
    · exact batchedEpr_clCXWord_le T c tmp _ hc_lt (fun w hw => ⟨htmp_lt w hw, fun he => hc_not (he ▸ hw)⟩)
    · rw [T.apply_done, batchedEpr_done]; omega
  | cons a rest ih =>
    intro ancs hlen hc_lt hc_not hancs_lt hancs_not hnd base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs =>
      have hlen' : ancs.length = rest.length := by simp at hlen; exact hlen
      have hct : c ≠ t := fun he => (List.nodup_cons.mp hnd).1 (he ▸ List.mem_cons_self)
      have hnd' : (t :: ancs).Nodup := (List.nodup_cons.mp hnd).2
      have ht_lt : t < 1355 := hancs_lt t List.mem_cons_self
      have ht_not : t ∉ tmp := hancs_not t List.mem_cons_self
      have hancs_lt' : ∀ w ∈ ancs, w < 1355 := fun w hw => hancs_lt w (List.mem_cons_of_mem _ hw)
      have hancs_not' : ∀ w ∈ ancs, w ∉ tmp := fun w hw => hancs_not w (List.mem_cons_of_mem _ hw)
      unfold unaryIterSome
      rw [T.apply_castStraight, batchedEpr_castStraight]
      let p1 := Straight.gate (n := n₁) (start := s) (.literal (.X a)) (andFwd qWire yWire c a t)
      let p2 := unaryIterSome (n := n₁) qWire yWire
        (fun cur hle' ctrl idx =>
          if hidx : idx < cnt then clCXWord ctrl tmp (castVec hle' (tbl idx hidx)) else .done)
        t rest ancs base (s + 1) (by omega)
      let subR := unaryIterSome (n := n₁) qWire yWire
        (fun cur hle' ctrl idx =>
          if hidx : idx < cnt then clCXWord ctrl tmp (castVec hle' (tbl idx hidx)) else .done)
        t rest ancs (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
      let p3 := Straight.gate (n := n₁) (.literal (.X a)) (.gate (.literal (.CX c t)) subR)
      let p4 := andUncomp (n := n₁) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t
      change batchedEpr topo8 (T.apply (((p1.append p2).append p3).append p4)) ≤ _
      have hp1_eb : EndsStrongBarrier p1 :=
        endsStrongBarrier_gate_of _ _ (andFwd_endsStrongBarrier c a t).1 (andFwd_endsStrongBarrier c a t).2
      have hp3_sb : StartsStrongBarrier p3 := trivial
      have hp4_sb : StartsStrongBarrier p4 := (andUncomp_barriers c a t).1
      rw [T.batchedEpr_append_of_startsStrong topo8 _ p4 hp4_sb,
          T.batchedEpr_append_of_startsStrong topo8 _ p3 hp3_sb,
          T.batchedEpr_append_of_endsStrong topo8 p1 p2 hp1_eb]
      have h1 : batchedEpr topo8 (T.apply p1) ≤ 10 := by
        refine (T.batchedEpr_le_compiledEpr topo8 p1).trans ?_
        simp only [p1, compiledEpr, templateSlotGate, gateEprCost, Nat.zero_add]
        exact compiledEpr_andFwd_le c a t
      have h2 : batchedEpr topo8 (T.apply p2) ≤ 7 * 2 ^ rest.length + 12 * (2 ^ rest.length - 1) :=
        ih t ancs hlen' ht_lt ht_not hancs_lt' hancs_not' hnd' base (s + 1) (by omega)
      have h4 : batchedEpr topo8 (T.apply p4) ≤ 1 :=
        (T.batchedEpr_le_compiledEpr topo8 p4).trans (compiledEpr_andUncomp_le c a t)
      -- Bound `p3 = X a ; CX c t ; subR`:
      have hsubR_b : batchedEpr topo8 (T.apply subR) ≤ 7 * 2 ^ rest.length + 12 * (2 ^ rest.length - 1) :=
        ih t ancs hlen' ht_lt ht_not hancs_lt' hancs_not' hnd'
          (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
      have hsubR_props :
          (∀ i₁ v₁ g₁ tg₂ r, T.apply subR ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) ∧
          splitBurst topo8 c (T.apply subR) = ([], T.apply subR) := by
        cases rest with
        | nil =>
          dsimp only [subR]
          unfold unaryIterSome
          rw [T.apply_castStraight]
          have hcs_eq : ∀ {s' e₁ e₂ : Nat} (h : e₁ = e₂) (u : Straight n₂ s' e₁),
              (∀ i₁ v₁ g₁ tg₂ r, u ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) →
              splitBurst topo8 c u = ([], u) →
              (∀ i₁ v₁ g₁ tg₂ r, castStraight h u ≠ .recordGate i₁ v₁ g₁ (.gate tg₂ r)) ∧
              splitBurst topo8 c (castStraight h u) = ([], castStraight h u) := by
            rintro _ _ _ rfl _ h1 h2; exact ⟨h1, h2⟩
          apply hcs_eq
          · split_ifs
            · exact (apply_clCXWord_noMix_and_stop T t c hct tmp _).1
            · rw [T.apply_done]; intro _ _ _ _ _ h; cases h
          · split_ifs
            · exact (apply_clCXWord_noMix_and_stop T t c hct tmp _).2
            · rw [T.apply_done]; exact splitBurst_eq_nil_of_startsBarrier topo8 c .done trivial
        | cons a' rest' =>
          cases ancs with
          | nil => simp at hlen'
          | cons t' ancs' =>
            have hsb : StartsStrongBarrier subR :=
              (unaryIterSome_clQromLoad_barriers _ t a' rest' t' ancs' _ _ _).1
            have hsb2 : StartsBarrier (T.apply subR) := T.startsBarrier_of_strong subR hsb
            refine ⟨?_, splitBurst_eq_nil_of_startsBarrier topo8 c (T.apply subR) hsb2⟩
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
      have h3 : batchedEpr topo8 (T.apply p3) ≤ 1 + batchedEpr topo8 (T.apply subR) := by
        have hp3_eq : p3 = (Straight.gate (.literal (.X a)) .done).append (.gate (.literal (.CX c t)) subR) := rfl
        rw [hp3_eq, T.batchedEpr_append_of_endsStrong topo8 (.gate (.literal (.X a)) .done) _
            (by simp [EndsStrongBarrier, IsStrongBarrierGate, templateSlotGate])]
        have hx0 : batchedEpr topo8 (T.apply (Straight.gate (n := n₁) (start := s + 1 + 2 * (2 ^ rest.length - 1))
            (.literal (.X a)) .done)) = 0 :=
          Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (by rfl))
        rw [hx0, Nat.zero_add,
            T.apply_gate_nonP (.literal (.CX c t)) subR (by intro _ _ _ h; cases h)]
        exact batchedEpr_gate_cx_le_add_one topo8 (T.mapTG (.literal (.CX c t))) c t
          (by rw [T.mapTG_slot]; rfl) (T.apply subR) hsubR_props.1 hsubR_props.2
      have hp : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, pow_succ']
      omega

private theorem batchedEpr_clQromLoad_le {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂)
    (a : Wire) (rest : List Wire) (hr : rest.length ≤ 5)
    (ha_lt : a < 1355) (ha_not : a ∉ ybTmp) (ha_not_car : a ∉ ybCarry.take rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec ybTmp.length s) :
    batchedEpr topo8 (T.apply (clQromLoad (n := n₁) qWire yWire a rest
      (ybCarry.take rest.length) ybTmp tbl)) ≤ 1200 := by
  have hpool_lt : ∀ w ∈ cleanPool823, w < 1355 := by
    intro w hw
    simp only [cleanPool823, List.mem_append, List.mem_range'_1] at hw
    dsimp only [Wire] at hw ⊢
    rcases hw with ((h | h) | h) | h <;> omega
  have htmp_lt : ∀ w ∈ ybTmp, w < 1355 := fun w hw => hpool_lt w (List.mem_of_mem_take hw)
  have hancs_lt : ∀ w ∈ ybCarry.take rest.length, w < 1355 := fun w hw =>
    hpool_lt w (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hw)))
  have hdisj_tmp_car : ∀ w ∈ ybCarry, w ∉ ybTmp := by
    have hnd := yb_nodup
    have hcnt := List.nodup_iff_count.mp hnd
    intro w hw hwt
    have hc := hcnt w
    have h1 : 1 ≤ ybTmp.count w := List.count_pos_iff.mpr hwt
    have h2 : 1 ≤ ybCarry.count w := List.count_pos_iff.mpr hw
    simp only [List.count_cons, List.count_append] at hc
    omega
  have hancs_not : ∀ w ∈ ybCarry.take rest.length, w ∉ ybTmp := fun w hw =>
    hdisj_tmp_car w (List.mem_of_mem_take hw)
  have hcar_nd : (ybCarry.take rest.length).Nodup := by
    have hnd := yb_nodup
    have hcar : ybCarry.Nodup := by
      have h1 : (pointX ++ ybTmp ++ pointY ++ ybCarry).Nodup :=
        (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
          (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
            (List.nodup_cons.mp hnd).2).2).2).2).2).2).2
      exact (List.nodup_append.mp h1).2.1
    exact hcar.sublist (List.take_sublist _ _)
  have hnd : (a :: ybCarry.take rest.length).Nodup := List.nodup_cons.mpr ⟨ha_not_car, hcar_nd⟩
  have hlen : (ybCarry.take rest.length).length = rest.length := by
    rw [List.length_take, ybCarry_len]; omega
  unfold clQromLoad unaryIterRoot
  rw [T.apply_castStraight, batchedEpr_castStraight]
  rw [T.batchedEpr_append_of_startsStrong topo8 _ _ (by trivial)]
  have hx_split : ∀ {e' s' : Nat} (u : Straight n₁ s' e'),
      batchedEpr topo8 (T.apply (.gate (.literal (.X a)) u)) = batchedEpr topo8 (T.apply u) := by
    intro e' s' u
    have heq : Straight.gate (n := n₁) (.literal (.X a)) u =
        (Straight.gate (.literal (.X a)) .done).append u := rfl
    rw [heq, T.batchedEpr_append_of_endsStrong topo8 (.gate (.literal (.X a)) .done) u trivial]
    have hx0 : batchedEpr topo8 (T.apply (Straight.gate (n := n₁) (start := s') (.literal (.X a)) .done)) = 0 :=
      Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (by rfl))
    rw [hx0, Nat.zero_add]
  rw [hx_split, hx_split]
  have hL := batchedEpr_unaryIterSome_clCXWord_le T ybTmp htmp_lt (2 ^ (rest.length + 1)) tbl
    a rest (ybCarry.take rest.length) hlen ha_lt ha_not hancs_lt hancs_not hnd 0 s le_rfl
  have hR := batchedEpr_unaryIterSome_clCXWord_le T ybTmp htmp_lt (2 ^ (rest.length + 1)) tbl
    a rest (ybCarry.take rest.length) hlen ha_lt ha_not hancs_lt hancs_not hnd
    (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)
  have hpow : 2 ^ rest.length ≤ 32 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (by decide)
  omega

private theorem batchedEpr_yBlindChunksLoop_wrap_le {n₁ n₂ : Nat} (T : StraightTransform n₁ n₂)
    (chunks : List (Wire × List Wire))
    (hch : ∀ ch ∈ chunks, 1 ≤ ch.2.length ∧ ch.2.length ≤ 5 ∧
      ch.1 < 1355 ∧ ch.1 ∉ ybTmp ∧ ch.1 ∉ ybCarry) :
    ∀ {s0 s e : Nat} (pref : Straight n₁ s0 s), compiledEpr topo8 pref = 0 →
      ∀ (base : ClVec 256 s)
      (suff : Straight n₁ (s + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad chunks) e),
      compiledEpr topo8 suff = 0 →
      batchedEpr topo8 (T.apply ((pref.append (yBlindChunksLoop (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW
        ybTmp pointY ybCarry ybCout ybCin ybZpad chunks s base)).append suff)) ≤
        9100 * chunks.length := by
  have hcl_qpu : ∀ w ∈ ([ybCl0, ybCl1] : List Wire), topo8.owner w = (0 : Fin 8) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact owner8_ybCl0
    · exact owner8_ybCl1
  induction chunks with
  | nil =>
    intro s0 s e pref hpref base suff hsuff
    unfold yBlindChunksLoop
    have hcs_app : ∀ {a b c₁ c₂ d : Nat} (h : c₁ = c₂) (p : Straight n₁ a b)
        (q : Straight n₁ b c₁) (r : Straight n₁ c₂ d),
        (p.append (castStraight h q)).append r = (p.append q).append (h ▸ r) := by
      rintro _ _ _ _ _ rfl _ _ _; rfl
    rw [hcs_app, straight_append_done]
    refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    rw [compiledEpr_append, hpref, Nat.zero_add]
    have htr : ∀ {c₁ c₂ : Nat} (h : c₁ = c₂) (r : Straight n₁ c₂ e),
        compiledEpr topo8 (h ▸ r) = compiledEpr topo8 r := by rintro _ _ rfl _; rfl
    rw [htr (by unfold chunksTotalLen; simp) suff, hsuff]; simp
  | cons ch cs ih =>
    intro s0 s e pref hpref base suff hsuff
    rcases ch with ⟨a, rest⟩
    have hca := hch (a, rest) List.mem_cons_self
    dsimp only at hca
    have hlen : (ybCarry.take rest.length).length = rest.length := by
      rw [List.length_take, ybCarry_len]; omega
    unfold yBlindChunksLoop
    dsimp only
    have hcs_loop : ∀ {a' b' c₁ c₂ d' : Nat} (h : c₁ = c₂) (p : Straight n₁ a' b')
        (q : Straight n₁ b' c₁) (r : Straight n₁ c₂ d'),
        (p.append (castStraight h q)).append r = (p.append q).append (h ▸ r) := by
      rintro _ _ _ _ _ rfl _ _ _; rfl
    rw [hcs_loop]
    have hlen_cons : s + chunkStepLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length +
        chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad cs =
      s + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad ((a, rest) :: cs) := by
      rw [show chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad ((a, rest) :: cs) =
        chunkStepLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length +
        chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad cs by rw [chunksTotalLen]]
      omega
    set suff' := hlen_cons ▸ suff
    have hsuff' : compiledEpr topo8 suff' = 0 := by
      have htr : ∀ {c₁ c₂ : Nat} (h : c₁ = c₂) (r : Straight n₁ c₂ e),
          compiledEpr topo8 (h ▸ r) = compiledEpr topo8 r := by rintro _ _ rfl _; rfl
      exact (htr hlen_cons suff).trans hsuff
    unfold yBlindOneChunk
    dsimp only
    -- Peel `castStraight` out of `yBlindOneChunk`
    have hcs_mid : ∀ {a' b' c₁ c₂ d' e' : Nat} (h : c₁ = c₂) (u : Straight n₁ a' b')
        (v : Straight n₁ b' c₁) (w : Straight n₁ c₂ d') (z : Straight n₁ d' e'),
        (u.append ((castStraight h v).append w)).append z =
          (u.append v).append ((h ▸ w).append z) := by
      rintro _ _ _ _ _ _ rfl u v w z
      dsimp only [castStraight]
      rw [← straight_append_assoc u v w, straight_append_assoc (u.append v) w z]
    rw [hcs_mid]
    let s1 := s + 256 + 3589 * 2 ^ (rest.length + 1)
    let s2 := s1 + 4 * (2 ^ rest.length - 1)
    let s3 := s2 + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s4 := s3 + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) + 4 * (2 ^ rest.length - 1)
    set p1 := clChunkTableP (n := n₁) ybCl0 ybCl1 (2 ^ (rest.length + 1)) s base
    set p2 := clQromLoad (n := n₁) qWire yWire a rest (ybCarry.take rest.length) ybTmp
      (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)
    set p3 := winAddProg (n := n₁) (s := s2) qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
    set p4 := clQromClear (n := n₁) (s := s3) qWire yWire ybCl0 ybCl1 a rest (ybCarry.take rest.length) ybTmp
      (fun v hv => castVec (show s1 ≤ s3 by omega)
        (fun i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))
    set p5 := clMul2PowModP (n := n₁) ybCl0 ybCl1 (rest.length + 1) s4 (castVec (show s ≤ s4 by omega) base)
    -- Reassociate `((pref ++ ((((p1 ++ p2) ++ p3) ++ p4) ++ p5)) ++ (restLoop ++ suff'))`
    -- into `((pref ++ p1) ++ ((p2 ++ p3) ++ p4)) ++ ((p5 ++ restLoop) ++ suff')`!
    rw [← straight_append_assoc pref ((((p1.append p2).append p3).append p4)) p5,
        straight_append_assoc (pref.append (((p1.append p2).append p3).append p4)) p5 _,
        ← straight_append_assoc p5 _ suff']
    have hp4b : StartsStrongBarrier p4 ∧ EndsStrongBarrier p4 ∧ IsNonEmpty p4 :=
      clQromClear_barriers (n := n₁) a rest (ybCarry.take rest.length) hca.1 hlen _
    have hp2b : StartsStrongBarrier p2 ∧ EndsStrongBarrier p2 ∧ IsNonEmpty p2 :=
      clQromLoad_barriers (n := n₁) a rest (ybCarry.take rest.length) ybTmp hca.1 hlen _
    -- Split off `(p5 ++ restLoop) ++ suff'` using `EndsStrongBarrier p4`!
    rw [T.batchedEpr_append_of_endsStrong topo8 _ _
          (endsStrongBarrier_append _ _ (endsStrongBarrier_append _ _ hp4b.2.1 hp4b.2.2)
            (isNonEmpty_append_right _ _ hp4b.2.2))]
    -- Bound the right tail `(p5 ++ restLoop) ++ suff'` via IH!
    obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n₁) ybCl0 ybCl1 ybCl0_ne_ybCl1
      (rest.length + 1) s4 (castVec (show s ≤ s4 by omega) base)).exists_eval
    have hp5_epr : compiledEpr topo8 p5 = 0 :=
      compiledEpr_eq_zero_of_straightWires_qpu topo8 (0 : Fin 8) ([ybCl0, ybCl1]) hcl_qpu _ hsd5.wires
    have hstep_eq : s4 + 3589 * (rest.length + 1) =
        s + chunkStepLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length := by
      unfold chunkStepLen; dsimp only [s4, s3, s2, s1]; ring
    have hcast_eq : ∀ {a' c₁ c₂ d' : Nat} (h : c₁ = c₂) (u : Straight n₁ a' c₁)
        (q : Straight n₁ c₂ d') (v : Straight n₁ d' e),
        batchedEpr topo8 (T.apply ((u.append (h.symm ▸ q)).append v)) =
          batchedEpr topo8 (T.apply (((castStraight h u).append q).append v)) := by
      rintro _ _ _ _ rfl _ _ _; rfl
    rw [hcast_eq hstep_eq]
    have htail := ih (fun c' hc' => hch c' (List.mem_cons_of_mem _ hc'))
      (castStraight hstep_eq p5) (by rw [compiledEpr_castStraight]; exact hp5_epr)
      (yBlindOneChunkBaseOut ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length s base)
      suff' hsuff'
    -- Now split left `pref ++ (((p1 ++ p2) ++ p3) ++ p4)` at `p4`, `p3`, `p2`!
    rw [← straight_append_assoc pref ((p1.append p2).append p3) p4,
        ← straight_append_assoc pref (p1.append p2) p3,
        ← straight_append_assoc pref p1 p2,
        T.batchedEpr_append_of_startsStrong topo8 _ p4 hp4b.1,
        T.batchedEpr_append_of_endsStrong topo8 _ p3 (endsStrongBarrier_append _ _ hp2b.2.1 hp2b.2.2),
        T.batchedEpr_append_of_startsStrong topo8 _ p2 hp2b.1]
    obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n₁) ybCl0 ybCl1 ybCl0_ne_ybCl1
      (2 ^ (rest.length + 1)) s base).exists_eval
    have hp1_epr : compiledEpr topo8 p1 = 0 :=
      compiledEpr_eq_zero_of_straightWires_qpu topo8 (0 : Fin 8) ([ybCl0, ybCl1]) hcl_qpu _ hsd1.wires
    have hpref1 : batchedEpr topo8 (T.apply (pref.append p1)) = 0 :=
      Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans
        (by rw [compiledEpr_append, hpref, hp1_epr]))
    have hp2_b : batchedEpr topo8 (T.apply p2) ≤ 1200 :=
      batchedEpr_clQromLoad_le T a rest hca.2.1 hca.2.2.1 hca.2.2.2.1
        (fun hm => hca.2.2.2.2 (List.mem_of_mem_take hm)) _
    have hp3_b : batchedEpr topo8 (T.apply p3) ≤ 7100 :=
      (T.batchedEpr_le_compiledEpr topo8 p3).trans compiledEpr_winAddProg_le
    have hp4_b : batchedEpr topo8 (T.apply p4) ≤ 744 :=
      (T.batchedEpr_le_compiledEpr topo8 p4).trans (compiledEpr_clQromClear_le a rest hca.2.1 _)
    simp only [List.length_cons]
    omega

private theorem batchedEpr_yBlindDivPre_le {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂)
    (kVec k0Vec : ClVec 256 s) :
    batchedEpr topo8 (T.apply (yBlindDivPre (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec)) ≤ 420000 := by
  unfold yBlindDivPre
  rw [T.apply_castStraight, batchedEpr_castStraight]
  let s1 := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s2 := s1 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have hb1 := yBlindExactRSub_barriers (n := n₁) k0Vec
  have hb4 := yBlindAddConst_barriers (n := n₁) (vec256ToTmp ybTmp_len (clNegModPOut s2))
  rw [T.batchedEpr_append_of_startsStrong topo8 _ _ hb4.1,
      straight_append_assoc,
      T.batchedEpr_append_of_endsStrong topo8 _ _ hb1.2.1]
  have h1 : batchedEpr topo8 (T.apply (yBlindExactRSub (n := n₁) qWire yWire ybTmp pointY ybCarry
      ybCout ybCin ybZpad ybTmp_len k0Vec)) ≤ 12900 :=
    (T.batchedEpr_le_compiledEpr topo8 _).trans (compiledEpr_yBlindExactRSub_le k0Vec)
  have h4 : batchedEpr topo8 (T.apply (yBlindAddConst (n := n₁) qWire yWire ybFK ybFW ybTmp pointY
      ybCarry ybCout ybCin ybZpad (vec256ToTmp ybTmp_len (clNegModPOut s2)))) ≤ 7100 :=
    (T.batchedEpr_le_compiledEpr topo8 _).trans (compiledEpr_yBlindAddConst_le _)
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n₁) ybCl0 ybCl1 ybCl0_ne_ybCl1 s2
    (castVec (show s ≤ s2 by omega) k0Vec)).exists_eval
  have h3 : compiledEpr topo8 (clNegModP (n := n₁) ybCl0 ybCl1 s2 (castVec (show s ≤ s2 by omega) k0Vec)) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo8 (0 : Fin 8) ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact owner8_ybCl0
        · exact owner8_ybCl1)
      _ hsd3.wires
  have h23 := batchedEpr_yBlindChunksLoop_wrap_le T (split6_4 pointX) split6_4_pointX_props
    (.done : Straight n₁ s1 s1) rfl (castVec (show s ≤ s1 by omega) kVec)
    (clNegModP (n := n₁) ybCl0 ybCl1 s2 (castVec (show s ≤ s2 by omega) k0Vec)) h3
  have hlen : (split6_4 pointX).length ≤ 43 := split6_4_length_le pointX
  have h23' : batchedEpr topo8 (T.apply ((yBlindChunksLoop (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW
      ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX) s1 (castVec (show s ≤ s1 by omega) kVec)).append
      (clNegModP (n := n₁) ybCl0 ybCl1 s2 (castVec (show s ≤ s2 by omega) k0Vec)))) ≤ 9100 * 43 :=
    h23.trans (Nat.mul_le_mul_left 9100 hlen)
  dsimp only [s1, s2] at h23' h4 ⊢
  omega

private theorem yBlindDivPre_endsStrongBarrier {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    EndsStrongBarrier (yBlindDivPre (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) := by
  unfold yBlindDivPre
  let s1 := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s2 := s1 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have hb4 := yBlindAddConst_barriers (n := n) (vec256ToTmp ybTmp_len (clNegModPOut s2))
  exact endsStrongBarrier_castStraight _ _ (endsStrongBarrier_append _ _ hb4.2.1 hb4.2.2)

private theorem batchedEpr_yBlindMulPost_le {n₁ n₂ s : Nat} (T : StraightTransform n₁ n₂)
    (kVec k0Vec : ClVec 256 s) :
    batchedEpr topo8 (T.apply (yBlindMulPost (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec)) ≤ 420000 := by
  unfold yBlindMulPost
  rw [T.apply_castStraight, batchedEpr_castStraight]
  let s1 := s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s2 := s1 + 3330
  let s3 := s2 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have hb1 := yBlindAddConst_barriers (n := n₁) (vec256ToTmp ybTmp_len k0Vec)
  have hb4 := yBlindExactRSub_barriers (n := n₁) (castVec (show s ≤ s3 by omega) k0Vec)
  rw [T.batchedEpr_append_of_startsStrong topo8 _ _ hb4.1,
      straight_append_assoc,
      T.batchedEpr_append_of_endsStrong topo8 _ _ hb1.2.1]
  have h1 : batchedEpr topo8 (T.apply (yBlindAddConst (n := n₁) qWire yWire ybFK ybFW ybTmp pointY
      ybCarry ybCout ybCin ybZpad (vec256ToTmp ybTmp_len k0Vec))) ≤ 7100 :=
    (T.batchedEpr_le_compiledEpr topo8 _).trans (compiledEpr_yBlindAddConst_le _)
  have h4 : batchedEpr topo8 (T.apply (yBlindExactRSub (n := n₁) qWire yWire ybTmp pointY ybCarry
      ybCout ybCin ybZpad ybTmp_len (castVec (show s ≤ s3 by omega) k0Vec))) ≤ 12900 :=
    (T.batchedEpr_le_compiledEpr topo8 _).trans (compiledEpr_yBlindExactRSub_le _)
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n₁) ybCl0 ybCl1 ybCl0_ne_ybCl1 s1
    (castVec (show s ≤ s1 by omega) kVec)).exists_eval
  have h2 : compiledEpr topo8 (clNegModP (n := n₁) ybCl0 ybCl1 s1 (castVec (show s ≤ s1 by omega) kVec)) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo8 (0 : Fin 8) ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact owner8_ybCl0
        · exact owner8_ybCl1)
      _ hsd2.wires
  have h23 := batchedEpr_yBlindChunksLoop_wrap_le T (split6_4 pointX) split6_4_pointX_props
    (clNegModP (n := n₁) ybCl0 ybCl1 s1 (castVec (show s ≤ s1 by omega) kVec)) h2
    (clNegModPOut s1) (.done : Straight n₁ s3 s3) rfl
  rw [straight_append_done] at h23
  have hlen : (split6_4 pointX).length ≤ 43 := split6_4_length_le pointX
  have h23' : batchedEpr topo8 (T.apply ((clNegModP (n := n₁) ybCl0 ybCl1 s1 (castVec (show s ≤ s1 by omega) kVec)).append
      (yBlindChunksLoop (n := n₁) qWire yWire ybCl0 ybCl1 ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
        (split6_4 pointX) s2 (clNegModPOut s1)))) ≤ 9100 * 43 :=
    h23.trans (Nat.mul_le_mul_left 9100 hlen)
  dsimp only [s1, s2, s3] at h23' h4 ⊢
  omega

private theorem yBlindMulPost_startsStrongBarrier {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    StartsStrongBarrier (yBlindMulPost (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) := by
  unfold yBlindMulPost
  have hb1 := yBlindAddConst_barriers (n := n) (vec256ToTmp ybTmp_len k0Vec)
  exact startsStrongBarrier_castStraight _ _
    (startsStrongBarrier_append _ _
      (startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ hb1.1 hb1.2.2)
        (isNonEmpty_append_left _ _ hb1.2.2))
      (isNonEmpty_append_left _ _ (isNonEmpty_append_left _ _ hb1.2.2)))

/-! ### Batched `compiledFixup16` & `compiledFixup17` (`680,000,000` → `30,000` EPR!!) -/

/-- Helper: bound `compileLower qWire yWire` of a 6-part `fixupProgram` (`hotPrepare`, `map H`,
    `recordLookup`, `adj (map H)`, `eraseNetwork ++ [X hot0]`) using batched bursts on `recordLookup`! -/
private theorem batchedEpr_fixupCore_le {n₁ n₂ cur : Nat} (T : StraightTransform n₁ n₂)
    (prep : Circuit) (hot0 : Wire) (hotBank : List Wire) (hhb_ne : hotBank ≠ [])
    (ports : List (MeasuredClear.RecordPort n₁ cur))
    (tree : UnaryActionTree) (paths : List Wire)
    (hl : tree.Layout rootWire paths)
    (hpaths_lt : ∀ w ∈ paths, w < 1355) (hpaths : ∀ w ∈ paths, owner8 w = 0)
    (hpaths_scr : ∀ w ∈ paths, w ≠ fixScratch_1355)
    (hidx : ∀ w ∈ tree.indexWires, owner8 w = 0)
    (hports_lt : ∀ p ∈ ports, p.target < 1355)
    (hdisj : ∀ p ∈ ports, p.target ≠ rootWire ∧ p.target ≠ fixScratch_1355 ∧ p.target ∉ paths)
    {eFin eFin2 : Nat} (hfin_eq : eFin = eFin2)
    (eraseProg : Straight n₁ (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree rootWire paths)) eFin)
    (hprep_res : AndGadget.residue (literalProgram (n := n₁) (s := cur) prep) = 0)
    (herase_res : AndGadget.residue eraseProg = 0)
    (hprep_len : prep.length ≤ 2000) (hprep_add : AndGadget.added (literalProgram (n := n₁) (s := cur) prep) ≤ 550)
    (herase_sl : eraseProg.gateSlots ≤ 6000) (herase_add : AndGadget.added eraseProg ≤ 550) :
    batchedEpr topo8 (T.apply (compileLower qWire yWire
      ((literalProgram (n := n₁) (s := cur) prep).append
        ((literalProgram (hotBank.map Gate.H)).append
          ((MeasuredClear.recordLookupProgram ports fixScratch_1355
              (MeasuredClear.recordUnaryOps tree rootWire paths) cur le_rfl).append
            ((literalProgram (Circuit.adjoint (hotBank.map Gate.H))).append
              (castFinish hfin_eq (eraseProg.append (literalProgram [.X hot0])))))))
      cur id).program) ≤ 21000 + 7 * tree.leaves := by
  have hMapH : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      let r := compileLower (n := n₁) qWire yWire (literalProgram (hotBank.map Gate.H)) st' rc'
      StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧ IsNonEmpty r.program ∧ compiledEpr topo8 r.program = 0 :=
    fun rc' => compileLower_mapH_props (n := n₁) hotBank hhb_ne _ rc'
  have hAdj : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      let r := compileLower (n := n₁) qWire yWire (literalProgram (Circuit.adjoint (hotBank.map Gate.H))) st' rc'
      StartsStrongBarrier r.program ∧ EndsStrongBarrier r.program ∧ IsNonEmpty r.program ∧ compiledEpr topo8 r.program = 0 :=
    fun rc' => compileLower_adjMapH_props (n := n₁) hotBank hhb_ne _ rc'
  obtain ⟨hf1, hp1⟩ := compileLower_append qWire yWire (literalProgram (n := n₁) (s := cur) prep) _ cur id
  rw [hp1, T.apply_castFinish, batchedEpr_castFinish]
  obtain ⟨hf2, hp2⟩ := compileLower_append qWire yWire (literalProgram (hotBank.map Gate.H)) _ _ _
  rw [hp2,
      T.batchedEpr_append_of_startsStrong topo8 _ _
        (startsStrongBarrier_castFinish _ _ (startsStrongBarrier_append _ _ (hMapH _).1 (hMapH _).2.2.1)),
      T.apply_castFinish, batchedEpr_castFinish,
      T.batchedEpr_append_of_endsStrong topo8 _ _ (hMapH _).2.1]
  obtain ⟨hf3, hp3⟩ := compileLower_append qWire yWire
    (MeasuredClear.recordLookupProgram ports fixScratch_1355
      (MeasuredClear.recordUnaryOps tree rootWire paths) cur le_rfl) _ _ _
  rw [hp3, T.apply_castFinish, batchedEpr_castFinish]
  obtain ⟨hf4, hp4⟩ := compileLower_append qWire yWire (literalProgram (Circuit.adjoint (hotBank.map Gate.H))) _ _ _
  rw [hp4,
      T.batchedEpr_append_of_startsStrong topo8 _ _
        (startsStrongBarrier_castFinish _ _ (startsStrongBarrier_append _ _ (hAdj _).1 (hAdj _).2.2.1)),
      T.apply_castFinish, batchedEpr_castFinish,
      T.batchedEpr_append_of_endsStrong topo8 _ _ (hAdj _).2.1]
  -- Zero out `mapH` and `adjMapH`
  have hMapH0 : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      batchedEpr topo8 (T.apply (compileLower (n := n₁) qWire yWire
        (literalProgram (hotBank.map Gate.H)) st' rc').program) = 0 := fun rc' =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (hMapH rc').2.2.2.le)
  have hAdj0 : ∀ {s' st'} (rc' : Fin s' → Fin st'),
      batchedEpr topo8 (T.apply (compileLower (n := n₁) qWire yWire
        (literalProgram (Circuit.adjoint (hotBank.map Gate.H))) st' rc').program) = 0 := fun rc' =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (hAdj rc').2.2.2.le)
  rw [hMapH0, hAdj0, Nat.zero_add, Nat.zero_add]
  -- Bound the 3 remaining pieces: `prep`, `recordLookup`, `eraseProg ++ [X hot0]`
  have hPrep : batchedEpr topo8 (T.apply (compileLower qWire yWire
      (literalProgram (n := n₁) (s := cur) prep) cur id).program) ≤ 9500 := by
    refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    have h1 := compiledEpr_compileLower_same_qy_le topo8 qWire yWire
      (by simp [topo8_owner, owner8_qWire, owner8_yWire]) _ hprep_res cur id
    have hno : compiledEprNoCCX topo8 (literalProgram (n := n₁) (s := cur) prep) ≤ 2 * prep.length := by
      have hgen : ∀ (c : Circuit), compiledEprNoCCX topo8 (literalProgram (n := n₁) (s := cur) c) ≤ 2 * c.length := by
        intro c; induction c with
        | nil => simp [literalProgram, gateProgram, compiledEprNoCCX]
        | cons g gs ih =>
          have hg : gateEprNoCCX topo8 g ≤ 1 := by
            cases g with
            | CX a b => exact gateEprCost_cx_le topo8 a b
            | _ => simp [gateEprNoCCX, gateEprCost]
          simp only [literalProgram, gateProgram, List.map, compiledEprNoCCX, List.length_cons] at ih ⊢; omega
      exact hgen prep
    omega
  have hLook : ∀ st' rc', batchedEpr topo8 (T.apply (compileLower qWire yWire
      (MeasuredClear.recordLookupProgram ports fixScratch_1355
        (MeasuredClear.recordUnaryOps tree rootWire paths) cur le_rfl) st' rc').program) ≤ 7 * tree.leaves :=
    fun st' rc' => batchedEpr_compileLower_recordLookup_le T ports fixScratch_1355 tree rootWire paths hl
      (by decide) (by dsimp only [fixScratch_1355, spare1]; exact owner8_qpu0_ctrl (by decide) (by decide))
      (by decide) (by dsimp only [rootWire]; exact owner8_qpu0_ctrl (by decide) (by decide)) (by decide)
      hpaths_lt hpaths hpaths_scr hidx hports_lt hdisj cur le_rfl st' rc'
  have hErase : ∀ st' rc', batchedEpr topo8 (T.apply (compileLower qWire yWire
      (castFinish hfin_eq (eraseProg.append (literalProgram [.X hot0]))) st' rc').program) ≤ 11500 := by
    intro st' rc'
    refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    obtain ⟨hfc, hpc⟩ := compileLower_castFinish qWire yWire hfin_eq _ st' rc'
    rw [hpc, compiledEpr_castFinish]
    obtain ⟨hfa, hpa⟩ := compileLower_append qWire yWire eraseProg (literalProgram [.X hot0]) st' rc'
    rw [hpa, compiledEpr_castFinish, compiledEpr_append]
    have hX0 : ∀ {s' st''} (rc'' : Fin s' → Fin st''),
        compiledEpr topo8 (compileLower (n := n₁) qWire yWire (literalProgram [.X hot0]) st'' rc'').program = 0 :=
      fun rc'' => compiledEpr_compileLower_litX topo8 hot0 _ rc''
    rw [hX0, Nat.add_zero]
    have h1 := compiledEpr_compileLower_same_qy_le topo8 qWire yWire
      (by simp [topo8_owner, owner8_qWire, owner8_yWire]) eraseProg herase_res st' rc'
    have hno : compiledEprNoCCX topo8 eraseProg ≤ eraseProg.gateSlots := by
      have hgen : ∀ {s' e' : Nat} (p : Straight n₁ s' e'), AndGadget.residue p = 0 →
          compiledEprNoCCX topo8 p ≤ p.gateSlots := by
        intro s' e' p
        induction p with
        | done => intro _; exact le_rfl
        | gate tg next ih =>
          intro hr
          cases tg with
          | literal g =>
            simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hr
            have hg : gateEprNoCCX topo8 g ≤ 1 := by
              cases g with
              | CX a b => exact gateEprCost_cx_le topo8 a b
              | _ => simp [gateEprNoCCX, gateEprCost]
            have hrec := ih hr.2
            simp only [compiledEprNoCCX, Straight.gateSlots]; omega
          | whenBit r v g =>
            simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hr
            have hg : gateEprCost topo8 g ≤ 1 := by
              cases g with
              | CCX _ _ _ => simp [tCost] at hr
              | CX a b => exact gateEprCost_cx_le topo8 a b
              | _ => simp [gateEprCost]
            have hrec := ih hr.2
            simp only [compiledEprNoCCX, Straight.gateSlots]; omega
        | recordGate i v g next ih =>
          intro hr
          simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hr
          have hg : gateEprCost topo8 g ≤ 1 := by
            cases g with
            | CCX _ _ _ => simp [tCost] at hr
            | CX a b => exact gateEprCost_cx_le topo8 a b
            | _ => simp [gateEprCost]
          have hrec := ih hr.2
          simp only [compiledEprNoCCX, Straight.gateSlots]; omega
        | measure _ next ih =>
          intro hr
          simp only [AndGadget.residue] at hr
          exact ih hr
      exact hgen eraseProg herase_res
    omega
  exact (Nat.add_le_add hPrep (Nat.add_le_add (hLook _ _) (hErase _ _))).trans (by omega)

private theorem compiledFixup16_barriers (data : List (MeasuredClear.ClearPort (2 ^ 16)))
    (cur : Nat) (rs : List (Fin cur)) :
    StartsStrongBarrier (compiledFixup16 data cur rs).prog ∧
    EndsStrongBarrier (compiledFixup16 data cur rs).prog := by
  unfold compiledFixup16
  dsimp only [CatProg.append, CatProg.lit, literalProgram]
  refine ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ trivial trivial)
            (isNonEmpty_append_left _ _ trivial),
          endsStrongBarrier_append _ _ trivial trivial⟩

private theorem compiledFixup17_barriers (data : List (MeasuredClear.ClearPort (2 ^ 17)))
    (cur : Nat) (rs : List (Fin cur)) :
    StartsStrongBarrier (compiledFixup17 data cur rs).prog ∧
    EndsStrongBarrier (compiledFixup17 data cur rs).prog := by
  unfold compiledFixup17
  dsimp only [CatProg.append, CatProg.lit, literalProgram]
  refine ⟨startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ trivial trivial)
            (isNonEmpty_append_left _ _ trivial),
          endsStrongBarrier_append _ _ trivial trivial⟩

private theorem batchedEpr_compiledFixup16_le {n₂ : Nat} (T : StraightTransform (2 ^ 16) n₂)
    (data : List (MeasuredClear.ClearPort (2 ^ 16))) (cur : Nat) (rs : List (Fin cur)) :
    batchedEpr topo8 (T.apply (compiledFixup16 data cur rs).prog) ≤ 25000 := by
  unfold compiledFixup16
  dsimp only [CatProg.append, CatProg.lit, literalProgram, gateProgram, List.map]
  rw [T.batchedEpr_append_of_startsStrong topo8 _ (.gate (.literal (.X rootWire)) .done) (by trivial),
      T.batchedEpr_append_of_endsStrong topo8 (.gate (.literal (.X rootWire)) .done) _ (by trivial)]
  have hx0 : ∀ s', batchedEpr topo8 (T.apply (Straight.gate (n := 2 ^ 16) (start := s')
      (.literal (.X rootWire)) .done)) = 0 := fun _ =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (by rfl))
  rw [hx0, hx0, Nat.zero_add, Nat.add_zero]
  unfold rawFixup16 MeasuredClear.fixupProgram8
  have hlay : tree8_16.Layout rootWire fixPaths8_1355 := by
    unfold tree8_16; exact tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
  have hlv : tree8_16.leaves = 256 := by
    unfold tree8_16; simpa [high8_16] using MeasuredClear.addressTree_leaves high8_16 0 1
  refine (batchedEpr_fixupCore_le T
    (MeasuredClear.hotPrepare8 low8_1355 hot8_1355) (hot8_1355 0) (MeasuredClear.hotBank8 hot8_1355)
    (by intro h; have := congrArg List.length h; rw [MeasuredClear.hotBank8, List.length_ofFn] at this; exact absurd this (by decide))
    (MeasuredClear.phasePorts8 hot8_1355 (data.zip rs)) tree8_16 fixPaths8_1355 hlay
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths8_1355, List.mem_range'_1] at hw; omega)
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths8_1355, List.mem_range'_1] at hw; exact owner8_qpu0_ctrl (by omega) (by omega))
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths8_1355, List.mem_range'_1] at hw; dsimp only [fixScratch_1355, spare1]; omega)
    (fun w hw => by
      unfold tree8_16 at hw
      have h1 := (tableAddressTree_mem_index high8_16 0 1 w).mp hw
      dsimp only [Wire] at *
      simp only [high8_16, List.mem_range'_1] at h1
      exact owner8_qpu0_ctrl (by omega) (by omega))
    (fun p hp => by
      simp only [MeasuredClear.phasePorts8, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨_, _, i, rfl⟩ := hp; have := i.isLt; dsimp only [hot8_1355, Wire]; omega)
    (fun p hp => by
      simp only [MeasuredClear.phasePorts8, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨_, _, i, rfl⟩ := hp; have := i.isLt
      refine ⟨by dsimp only [hot8_1355, rootWire, Wire]; omega,
              by dsimp only [hot8_1355, fixScratch_1355, spare1, Wire]; omega,
              fun hm => by simp only [fixPaths8_1355, List.mem_range'_1, hot8_1355] at hm; omega⟩)
    _
    (MeasuredClear.eraseNetwork (2 ^ 16) (MeasuredClear.hotNetwork8 low8_1355 hot8_1355) _)
    (AndGadget.residue_literal_HPFree _ (MeasuredClear.hotPrepare_hp8 low8_1355 hot8_1355))
    (MeasuredClear.eraseNetwork_residue _ _ _)
    (by have := MeasuredClear.hotPrepare_length8 low8_1355 hot8_1355; omega)
    (by
      have hres := AndGadget.residue_literal_HPFree (n := 2 ^ 16) (s := cur) _ (MeasuredClear.hotPrepare_hp8 low8_1355 hot8_1355)
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := MeasuredClear.hotPrepare_tCount8 low8_1355 hot8_1355
      simp only [ChallengeMigration.literalProgram_tCount] at he
      omega)
    (by
      rw [MeasuredClear.eraseNetwork_slots, MeasuredClear.hotNetwork_length8]; omega)
    (by
      have hres := MeasuredClear.eraseNetwork_residue (2 ^ 16) (MeasuredClear.hotNetwork8 low8_1355 hot8_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := MeasuredClear.eraseNetwork_tCount (2 ^ 16) (MeasuredClear.hotNetwork8 low8_1355 hot8_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355))
        (fun _ => false) (fun _ => false)
      omega)).trans (by rw [hlv]; omega)

/-- Batched EPR bound for `compiledFixup17`: **`≤ 25,000` EPR** (down from **`680,000,000`** — **27,000× reduction**!!). -/
private theorem batchedEpr_compiledFixup17_le {n₂ : Nat} (T : StraightTransform (2 ^ 17) n₂)
    (data : List (MeasuredClear.ClearPort (2 ^ 17))) (cur : Nat) (rs : List (Fin cur)) :
    batchedEpr topo8 (T.apply (compiledFixup17 data cur rs).prog) ≤ 25000 := by
  unfold compiledFixup17
  dsimp only [CatProg.append, CatProg.lit, literalProgram, gateProgram, List.map]
  rw [T.batchedEpr_append_of_startsStrong topo8 _ (.gate (.literal (.X rootWire)) .done) (by trivial),
      T.batchedEpr_append_of_endsStrong topo8 (.gate (.literal (.X rootWire)) .done) _ (by trivial)]
  have hx0 : ∀ s', batchedEpr topo8 (T.apply (Straight.gate (n := 2 ^ 17) (start := s')
      (.literal (.X rootWire)) .done)) = 0 := fun _ =>
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (by rfl))
  rw [hx0, hx0, Nat.zero_add, Nat.add_zero]
  unfold rawFixup17 MeasuredClear.fixupProgram9
  have hlay : tree9_17.Layout rootWire fixPaths9_1355 := by
    unfold tree9_17; exact tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
  have hlv : tree9_17.leaves = 256 := by
    unfold tree9_17; simpa [high9_17] using MeasuredClear.addressTree_leaves high9_17 0 1
  refine (batchedEpr_fixupCore_le T
    (MeasuredClear.hotPrepare9 low9_1355 hot9_1355) (hot9_1355 0) (MeasuredClear.hotBank9 hot9_1355)
    (by intro h; have := congrArg List.length h; rw [MeasuredClear.hotBank9, List.length_ofFn] at this; exact absurd this (by decide))
    (MeasuredClear.phasePorts9 hot9_1355 (data.zip rs)) tree9_17 fixPaths9_1355 hlay
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths9_1355, List.mem_range'_1] at hw; omega)
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths9_1355, List.mem_range'_1] at hw; exact owner8_qpu0_ctrl (by omega) (by omega))
    (fun w hw => by dsimp only [Wire] at *; simp only [fixPaths9_1355, List.mem_range'_1] at hw; dsimp only [fixScratch_1355, spare1]; omega)
    (fun w hw => by
      unfold tree9_17 at hw
      have h1 := (tableAddressTree_mem_index high9_17 0 1 w).mp hw
      dsimp only [Wire] at *
      simp only [high9_17, List.mem_range'_1] at h1
      exact owner8_qpu0_ctrl (by omega) (by omega))
    (fun p hp => by
      simp only [MeasuredClear.phasePorts9, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨_, _, i, rfl⟩ := hp; have := i.isLt; dsimp only [hot9_1355, Wire]; split_ifs <;> omega)
    (fun p hp => by
      simp only [MeasuredClear.phasePorts9, List.mem_flatMap, List.mem_ofFn] at hp
      obtain ⟨_, _, i, rfl⟩ := hp; have := i.isLt
      refine ⟨by dsimp only [hot9_1355, rootWire, Wire]; split_ifs <;> omega,
              by dsimp only [hot9_1355, fixScratch_1355, spare1, Wire]; split_ifs <;> omega,
              fun hm => by simp only [fixPaths9_1355, List.mem_range'_1, hot9_1355] at hm; split_ifs at hm <;> omega⟩)
    _
    (MeasuredClear.eraseNetwork (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355) _)
    (AndGadget.residue_literal_HPFree _ (MeasuredClear.hotPrepare_hp9 low9_1355 hot9_1355))
    (MeasuredClear.eraseNetwork_residue _ _ _)
    (by have := MeasuredClear.hotPrepare_length9 low9_1355 hot9_1355; omega)
    (by
      have hres := AndGadget.residue_literal_HPFree (n := 2 ^ 17) (s := cur) _ (MeasuredClear.hotPrepare_hp9 low9_1355 hot9_1355)
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := MeasuredClear.hotPrepare_tCount9 low9_1355 hot9_1355
      simp only [ChallengeMigration.literalProgram_tCount] at he
      omega)
    (by
      rw [MeasuredClear.eraseNetwork_slots, MeasuredClear.hotNetwork_length9]; omega)
    (by
      have hres := MeasuredClear.eraseNetwork_residue (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))
      have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
      have ht := MeasuredClear.eraseNetwork_tCount (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))
        (fun _ => false) (fun _ => false)
      omega)).trans (by rw [hlv]; omega)

private theorem batchedEpr_fixupBackend_le {n₂ : Nat} (k : Nat) (hk : k = 16 ∨ k = 17)
    (T : StraightTransform (2 ^ k) n₂) (cur : Nat) (rs : List (Fin cur)) :
    batchedEpr topo8 (T.apply ((fixupBackend k hk).prog cur rs).prog) ≤ 25000 := by
  unfold fixupBackend
  rcases hk with rfl | rfl
  · simp only [↓reduceDIte]; exact batchedEpr_compiledFixup16_le T _ cur rs
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceDIte]; exact batchedEpr_compiledFixup17_le T _ cur rs

private theorem fixupBackend_barriers (k : Nat) (hk : k = 16 ∨ k = 17)
    (cur : Nat) (rs : List (Fin cur)) :
    StartsStrongBarrier ((fixupBackend k hk).prog cur rs).prog ∧
    EndsStrongBarrier ((fixupBackend k hk).prog cur rs).prog := by
  unfold fixupBackend
  rcases hk with rfl | rfl
  · simp only [↓reduceDIte]; exact compiledFixup16_barriers _ cur rs
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceDIte]; exact compiledFixup17_barriers _ cur rs

/-! ### Full Window & Full 27-Window Program Batched EPR Bounds (`≤ 635M` EPR!) -/

private theorem circuitEpr_eq_zero_of_wires_qpu (q : Fin 8) (S : List Wire)
    (hS : ∀ w ∈ S, owner8 w = q) (c : Circuit) (hc : circuitWires c ⊆ S) :
    circuitEpr topo8 c = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [circuitEpr, List.map_cons, List.sum_cons]
    have hg : gateEprCost topo8 g = 0 :=
      gateEprCost_eq_zero_of_owner (topo := topo8) (q := q) (fun w hw => by
        rw [topo8_owner]
        exact hS w (hc (List.mem_flatMap.mpr ⟨g, List.mem_cons_self, hw⟩)))
    rw [hg, Nat.zero_add]
    exact ih (fun w hw => hc (by
      rcases List.mem_flatMap.mp hw with ⟨g', hg', hw'⟩
      exact List.mem_flatMap.mpr ⟨g', List.mem_cons_of_mem _ hg', hw'⟩))

/-- Batched EPR bound per full window (`signedBodyCore1355`):
    - `k = 16`: **`≤ 23,350,000`** (down from `243,000,000` — **10.4× reduction**!)
    - `k = 17`: **`≤ 24,200,000`** (down from `1,012,000,000` — **41.8× reduction**!) -/
private theorem batchedEpr_signedBodyCore1355_le {n₂ : Nat} (k : Nat) (hk : k = 16 ∨ k = 17)
    (T : StraightTransform (2 ^ k) n₂) (start : Nat) :
    batchedEpr topo8 (T.apply (signedBodyCore1355 k hk start)) ≤
      if k = 16 then 23350000 else 24200000 := by
  unfold signedBodyCore1355 signedBodyDet1355
  rw [T.apply_castFinish, batchedEpr_castFinish]
  -- `sampleUniformBits ybCl0 1024` ends with a strong barrier (`.measure`)!
  have hsb_eb := (endsStrongBarrier_sampleUniformBits (n := 2 ^ k) ybCl0 1024 (by decide) start).1
  rw [T.batchedEpr_append_of_endsStrong topo8 _ _ hsb_eb]
  have hsamp0 : batchedEpr topo8 (T.apply (sampleUniformBits (n := 2 ^ k) ybCl0 1024 start)) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans
      (compiledEpr_sampleUniformBits topo8 ybCl0 1024 start).le)
  rw [hsamp0, Nat.zero_add]
  unfold bodyDet1355
  dsimp only
  -- Peel `signDecode` off the right cleanly since `p15` ends with `X (signW k)` (`EndsStrongBarrier`)!
  have hcs_app_r : ∀ {a b c d : Nat} (h : c = d) (u : Straight (2 ^ k) a b) (v : Straight (2 ^ k) b c),
      u.append (castStraight h v) = castStraight h (u.append v) := by rintro _ _ _ _ rfl _ _; rfl
  have hp15_eb : ∀ s', EndsStrongBarrier
      (((Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).append
        (compileProgFixed (lowQCondNegY (signW k)) s')).append (.gate (.literal (.X (signW k))) .done)) := fun _ =>
    endsStrongBarrier_append _ (.gate (.literal (.X (signW k))) .done) trivial trivial
  have hp15_ne_all : ∀ s', IsNonEmpty
      (((Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).append
        (compileProgFixed (lowQCondNegY (signW k)) s')).append (.gate (.literal (.X (signW k))) .done)) := fun _ =>
    isNonEmpty_append_right _ (.gate (.literal (.X (signW k))) .done) trivial
  rw [T.batchedEpr_append_of_endsStrong topo8 _ _
        (endsStrongBarrier_append _ _
          (endsStrongBarrier_castStraight _ _ (endsStrongBarrier_append _ _ (hp15_eb _) (hp15_ne_all _)))
          (isNonEmpty_castStraight _ _ (isNonEmpty_append_right _ _ (hp15_ne_all _)))),
      hcs_app_r, T.apply_castStraight, batchedEpr_castStraight]
  -- Now re-associate at every barrier (`p2, p3, p4, p6, p8, p9, p11, p12, p13, p14, p15`)!
  set p1 := compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) (start + 1024)
  set p2 := loadRSubClear256 hk .x lowQXRSub (start + 1024 + compileProgLen (lowQCondNegY (signW k)))
  set p3 := loadRSubClear256 hk .y lowQYRSub _
  set p4 := yBlindDivPre (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len _ _
  set p5 := compileProgFixed (n := 2 ^ k) pmDivPhys _
  set p6 := yBlindExactRSub (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len _
  set p7 := compileProgFixed (n := 2 ^ k) lowQSquare _
  set p8 := loadRSubClear256 hk .tripleX lowQXRSub _
  set p9 := yBlindExactRSub (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len _
  set p10 := compileProgFixed (n := 2 ^ k) pmMulPhys _
  set p11 := yBlindMulPost (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len _ _
  set p12 := loadRSubClear256 hk .x lowQXRSub _
  set p13 := loadRSubClear256 hk .y lowQYRSub _
  set p14 := castStraight ((fixupBackend k hk).finish_eq _ _) ((fixupBackend k hk).prog _ _).prog
  set p15 := ((Straight.gate (n := 2 ^ k) (.literal (.X (signW k))) .done).append
      (compileProgFixed (lowQCondNegY (signW k)) _)).append (.gate (.literal (.X (signW k))) .done)
  set pEnc := literalProgram (n := 2 ^ k) (s := start + 1024) (signEncode k)
  repeat rw [← straight_append_assoc pEnc]
  -- `p15` starts with `.X (signW k)` (`StartsStrongBarrier`), and `p2, p3, p8, p12, p13, p14` have BOTH barriers!
  have hp2b : StartsStrongBarrier p2 ∧ EndsStrongBarrier p2 ∧ IsNonEmpty p2 :=
    loadRSubClear256_barriers hk .x lowQXRSub _
  have hp3b : StartsStrongBarrier p3 ∧ EndsStrongBarrier p3 ∧ IsNonEmpty p3 :=
    loadRSubClear256_barriers hk .y lowQYRSub _
  have hp8b : StartsStrongBarrier p8 ∧ EndsStrongBarrier p8 ∧ IsNonEmpty p8 :=
    loadRSubClear256_barriers hk .tripleX lowQXRSub _
  have hp12b : StartsStrongBarrier p12 ∧ EndsStrongBarrier p12 ∧ IsNonEmpty p12 :=
    loadRSubClear256_barriers hk .x lowQXRSub _
  have hp13b : StartsStrongBarrier p13 ∧ EndsStrongBarrier p13 ∧ IsNonEmpty p13 :=
    loadRSubClear256_barriers hk .y lowQYRSub _
  have hp14b : StartsStrongBarrier p14 ∧ EndsStrongBarrier p14 :=
    ⟨startsStrongBarrier_castStraight _ _ (fixupBackend_barriers k hk _ _).1,
     endsStrongBarrier_castStraight _ _ (fixupBackend_barriers k hk _ _).2⟩
  have hp15_sb : StartsStrongBarrier p15 :=
    startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ trivial trivial)
      (isNonEmpty_append_left _ _ trivial)
  -- Peel `p15`, `p14`, `p13`, `p12` off the right
  rw [T.batchedEpr_append_of_startsStrong topo8 _ p15 hp15_sb,
      T.batchedEpr_append_of_startsStrong topo8 _ p14 hp14b.1,
      T.batchedEpr_append_of_startsStrong topo8 _ p13 hp13b.1,
      T.batchedEpr_append_of_startsStrong topo8 _ p12 hp12b.1]
  -- Group `p9 ++ p10 ++ p11` and peel off `p8` (`EndsStrongBarrier p8`)
  rw [straight_append_assoc _ p9 p10, straight_append_assoc _ (p9.append p10) p11,
      T.batchedEpr_append_of_endsStrong topo8 _ _ (endsStrongBarrier_append _ p8 hp8b.2.1 hp8b.2.2)]
  rw [T.batchedEpr_append_of_startsStrong topo8 _ p8 hp8b.1]
  -- Group `p4 ++ p5 ++ p6 ++ p7` and peel off `p3` (`EndsStrongBarrier p3`)
  rw [straight_append_assoc _ p4 p5, straight_append_assoc _ (p4.append p5) p6,
      straight_append_assoc _ ((p4.append p5).append p6) p7,
      T.batchedEpr_append_of_endsStrong topo8 _ _ (endsStrongBarrier_append _ p3 hp3b.2.1 hp3b.2.2)]
  rw [T.batchedEpr_append_of_startsStrong topo8 _ p3 hp3b.1,
      T.batchedEpr_append_of_startsStrong topo8 (pEnc.append p1) p2 hp2b.1]
  -- Now bound every single piece!
  have hbank : ∀ w ∈ bankW k, owner8 w = (0 : Fin 8) := fun w hw => by
    rw [bankW, List.mem_range'_1] at hw
    rcases hk with rfl | rfl <;> exact owner8_qpu0_ctrl (by omega) (by omega)
  have hEnc0 : compiledEpr topo8 pEnc = 0 := by
    rw [compiledEpr_literalProgram]
    exact circuitEpr_eq_zero_of_wires_qpu (0 : Fin 8) (bankW k) hbank (signEncode k) (signEncode_wires k)
  have hDec0 : batchedEpr topo8 (T.apply (literalProgram (n := 2 ^ k)
      (s := start + 1024 + bodyDetLen k hk) (signDecode k))) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans
      (by rw [compiledEpr_literalProgram]; exact (circuitEpr_eq_zero_of_wires_qpu (0 : Fin 8) (bankW k) hbank (signDecode k) (signDecode_wires k)).le))
  have hNeg_le : ∀ s', compiledEpr topo8 (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s') ≤ 5400 :=
    fun s' => compiledEpr_lowQCondNegY_le (signW k) s'
  have hp1_b : batchedEpr topo8 (T.apply (pEnc.append p1)) ≤ 5400 := by
    refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    rw [compiledEpr_append, hEnc0, Nat.zero_add]; exact hNeg_le _
  have hp15_b : batchedEpr topo8 (T.apply p15) ≤ 5400 := by
    refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    dsimp only [p15]
    rw [compiledEpr_append, compiledEpr_append]
    have hx0 : ∀ s', compiledEpr topo8 (Straight.gate (n := 2 ^ k) (start := s')
        (.literal (.X (signW k))) .done) = 0 := fun _ => rfl
    rw [hx0, hx0, Nat.zero_add, Nat.add_zero]; exact hNeg_le _
  have hp2_b : batchedEpr topo8 (T.apply p2) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le hk T .x lowQXRSub (.inl rfl) _
  have hp3_b : batchedEpr topo8 (T.apply p3) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le hk T .y lowQYRSub (.inr rfl) _
  have hp8_b : batchedEpr topo8 (T.apply p8) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le hk T .tripleX lowQXRSub (.inl rfl) _
  have hp12_b : batchedEpr topo8 (T.apply p12) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le hk T .x lowQXRSub (.inl rfl) _
  have hp13_b : batchedEpr topo8 (T.apply p13) ≤ if k = 16 then 200000 else 373000 :=
    batchedEpr_loadRSubClear256_le hk T .y lowQYRSub (.inr rfl) _
  have hp14_b : batchedEpr topo8 (T.apply p14) ≤ 25000 := by
    dsimp only [p14]; rw [T.apply_castStraight, batchedEpr_castStraight]
    exact batchedEpr_fixupBackend_le k hk T _ _
  have hp4567_b : batchedEpr topo8 (T.apply (((p4.append p5).append p6).append p7)) ≤ 12122900 := by
    have hp4_eb : EndsStrongBarrier p4 := yBlindDivPre_endsStrongBarrier _ _
    have hp6_b : StartsStrongBarrier p6 ∧ EndsStrongBarrier p6 ∧ IsNonEmpty p6 :=
      yBlindExactRSub_barriers _
    rw [T.batchedEpr_append_of_endsStrong topo8 _ p7 (endsStrongBarrier_append _ p6 hp6_b.2.1 hp6_b.2.2),
        T.batchedEpr_append_of_startsStrong topo8 _ p6 hp6_b.1,
        T.batchedEpr_append_of_endsStrong topo8 p4 p5 hp4_eb]
    have h4 : batchedEpr topo8 (T.apply p4) ≤ 420000 := batchedEpr_yBlindDivPre_le T _ _
    have h5 : batchedEpr topo8 (T.apply p5) ≤ 9740000 :=
      (T.batchedEpr_le_compiledEpr topo8 p5).trans (compiledEpr_pmDivPhys_le _)
    have h6 : batchedEpr topo8 (T.apply p6) ≤ 12900 :=
      (T.batchedEpr_le_compiledEpr topo8 p6).trans (compiledEpr_yBlindExactRSub_le _)
    have h7 : batchedEpr topo8 (T.apply p7) ≤ 1950000 :=
      (T.batchedEpr_le_compiledEpr topo8 p7).trans (compiledEpr_lowQSquare_le _)
    omega
  have hp91011_b : batchedEpr topo8 (T.apply ((p9.append p10).append p11)) ≤ 10172900 := by
    have hp9_b : StartsStrongBarrier p9 ∧ EndsStrongBarrier p9 ∧ IsNonEmpty p9 :=
      yBlindExactRSub_barriers _
    have hp11_sb : StartsStrongBarrier p11 := yBlindMulPost_startsStrongBarrier _ _
    rw [T.batchedEpr_append_of_startsStrong topo8 _ p11 hp11_sb,
        T.batchedEpr_append_of_endsStrong topo8 p9 p10 hp9_b.2.1]
    have h9 : batchedEpr topo8 (T.apply p9) ≤ 12900 :=
      (T.batchedEpr_le_compiledEpr topo8 p9).trans (compiledEpr_yBlindExactRSub_le _)
    have h10 : batchedEpr topo8 (T.apply p10) ≤ 9740000 :=
      (T.batchedEpr_le_compiledEpr topo8 p10).trans (compiledEpr_pmMulPhys_le _)
    have h11 : batchedEpr topo8 (T.apply p11) ≤ 420000 := batchedEpr_yBlindMulPost_le T _ _
    omega
  rcases hk with rfl | rfl
  · simp only [↓reduceIte] at hp2_b hp3_b hp8_b hp12_b hp13_b ⊢; omega
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceIte] at hp2_b hp3_b hp8_b hp12_b hp13_b ⊢; omega

private theorem batchedEpr_bodyCatWin27_le {n₂ : Nat} (T : StraightTransform 1966080 n₂)
    (d : Digit27) (start : Nat) :
    batchedEpr topo8 (T.apply ((bodyCatWin27 d).program start)) ≤
      if d.k = 16 then 23350000 else 24200000 := by
  unfold bodyCatWin27
  dsimp only
  rw [T.apply_castFinish, batchedEpr_castFinish]
  exact batchedEpr_signedBodyCore1355_le d.k d.hk (T.comp (StraightTransform.reindex _)) start

private theorem batchedEpr_axisCat_le {n₁ n₂ : Nat} (T : StraightTransform n₁ n₂)
    (y : Wire) (ws : List (Single.Window n₁)) (bounds : List Nat)
    (hrel : List.Forall₂ (fun w b => ∀ start, batchedEpr topo8 (T.apply (w.program start)) ≤ b) ws bounds)
    (hne_w : ∀ w ∈ ws, w.wires ≠ []) :
    ∀ (start : Nat) (prior : List (Fin start)),
      batchedEpr topo8 (T.apply (CatAxis.axisCat y ws start prior)) ≤
        bounds.sum + 2 * (ws.map (fun w => w.wires.length)).sum := by
  induction hrel with
  | nil => intro _ _; simp [CatAxis.axisCat, T.apply_done, batchedEpr_done]
  | @cons w b ws bs hhd _ ih =>
    intro start prior
    unfold CatAxis.axisCat
    rw [T.apply_castFinish, batchedEpr_castFinish]
    -- `prepareOuterBank w.wires` starts with `H` (`w.wires ≠ []`), and `fourierProgram` ends with strong barrier!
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
    -- `fourierProgram n₁ .inverse` ALWAYS starts with a strong barrier (`.measure` if `prior = []`,
    -- or `.recordGate i true (.H y)` from `inverseKick` if `prior = i :: is`)!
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
    rw [T.batchedEpr_append_of_startsStrong topo8 _ _
          (startsStrongBarrier_append _ _ (startsStrongBarrier_castFinish _ _ hfou_sb) (isNonEmpty_castFinish _ _ hfou_ne)),
        T.batchedEpr_append_of_endsStrong topo8 _ _ (endsStrongBarrier_castFinish _ _ hfou_eb),
        T.apply_castFinish, batchedEpr_castFinish,
        hpre_eq w.wires.reverse,
        T.batchedEpr_append_of_endsStrong topo8 _ _ (hpre_eb w.wires.reverse)]
    simp only [List.sum_cons, List.map_cons]
    have hpre0 : batchedEpr topo8 (T.apply (prepareOuterBank (n := n₁) (s := start) w.wires.reverse .done)) = 0 :=
      Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans
        (by rw [compiledEpr_prepareOuterBank]; rfl))
    have hw := hhd start
    have hf := (T.batchedEpr_le_compiledEpr topo8 _).trans
      (compiledEpr_fourierProgram_compiled n₁ topo8 y .inverse w.wires (start + w.count) (bankPrior w.count prior))
    have hrest := ih (fun x hx => hne_w x (List.mem_cons_of_mem _ hx))
      (start + w.count + w.wires.length) (Single.nextPrior w.count w.wires.length prior)
    omega

private theorem batchedEpr_leftHeadCatWin27_le {n₂ : Nat} (T : StraightTransform 1966080 n₂) (s : Nat) :
    batchedEpr topo8 (T.apply (leftHeadCatWin27.program s)) ≤ 23350500 := by
  unfold leftHeadCatWin27 bodyCatWin27; dsimp only
  have hre : ∀ {n m a b : Nat} (f : Fin n → Fin m) (p : Straight n a b),
      StartsStrongBarrier p → StartsStrongBarrier (reindexStraight f p) := by
    intro n m a b f p hp
    cases p with
    | done => trivial
    | measure _ _ => trivial
    | recordGate _ _ _ _ => exact hp
    | gate tg _ => cases tg <;> exact hp
  have hst : StartsStrongBarrier (signedBodyCore1355 leftHeadDigit27.k leftHeadDigit27.hk s) := by
    unfold signedBodyCore1355
    apply startsStrongBarrier_castFinish
    exact startsStrongBarrier_append _ _ (startsStrongBarrier_sampleUniformBits ybCl0 1024 s)
      (endsStrongBarrier_sampleUniformBits ybCl0 1024 (by decide) s).2
  rw [T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_castFinish _ _ (hre _ _ hst)),
      T.apply_castFinish, batchedEpr_castFinish]
  have hsine : batchedEpr topo8 (T.apply (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)))) ≤ 500 := by
    refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    have h1 := compiledEpr_conditionalCatalyst_le topo8 1
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h2 := compiledEpr_le_two_mul_gateSlots topo8
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h3 := ConditionalCatalyst.phaseTwos_le_slots
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h4 : (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)).gateSlots = 100 := by
      rw [ChallengeMigration.literalProgram_slots, SineCircuit.sineFromPlus_length top10Bank top10Bank_length]
    omega
  have hb := batchedEpr_signedBodyCore1355_le leftHeadDigit27.k leftHeadDigit27.hk
    (T.comp (StraightTransform.reindex (row27 leftHeadDigit27))) s
  have hdk : leftHeadDigit27.k = 16 := rfl
  rw [if_pos hdk] at hb
  exact (Nat.add_le_add hsine hb).trans (by decide)

private theorem batchedEpr_rightHeadCatWin27_le {n₂ : Nat} (T : StraightTransform 1966080 n₂) (s : Nat) :
    batchedEpr topo8 (T.apply (rightHeadCatWin27.program s)) ≤ 23350500 := by
  unfold rightHeadCatWin27 bodyCatWin27; dsimp only
  have hre : ∀ {n m a b : Nat} (f : Fin n → Fin m) (p : Straight n a b),
      StartsStrongBarrier p → StartsStrongBarrier (reindexStraight f p) := by
    intro n m a b f p hp
    cases p with
    | done => trivial
    | measure _ _ => trivial
    | recordGate _ _ _ _ => exact hp
    | gate tg _ => cases tg <;> exact hp
  have hst : StartsStrongBarrier (signedBodyCore1355 rightHeadDigit27.k rightHeadDigit27.hk s) := by
    unfold signedBodyCore1355
    apply startsStrongBarrier_castFinish
    exact startsStrongBarrier_append _ _ (startsStrongBarrier_sampleUniformBits ybCl0 1024 s)
      (endsStrongBarrier_sampleUniformBits ybCl0 1024 (by decide) s).2
  rw [T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_castFinish _ _ (hre _ _ hst)),
      T.apply_castFinish, batchedEpr_castFinish]
  have hsine : batchedEpr topo8 (T.apply (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)))) ≤ 500 := by
    refine (T.batchedEpr_le_compiledEpr topo8 _).trans ?_
    have h1 := compiledEpr_conditionalCatalyst_le topo8 1
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h2 := compiledEpr_le_two_mul_gateSlots topo8
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h3 := ConditionalCatalyst.phaseTwos_le_slots
      (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
    have h4 : (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)).gateSlots = 100 := by
      rw [ChallengeMigration.literalProgram_slots, SineCircuit.sineFromPlus_length top10Bank top10Bank_length]
    omega
  have hb := batchedEpr_signedBodyCore1355_le rightHeadDigit27.k rightHeadDigit27.hk
    (T.comp (StraightTransform.reindex (row27 rightHeadDigit27))) s
  have hdk : rightHeadDigit27.k = 16 := rfl
  rw [if_pos hdk] at hb
  exact (Nat.add_le_add hsine hb).trans (by decide)

private def leftBounds27 : List Nat :=
  23350500 :: (List.replicate 13 23350000 ++ [24200000])

private def rightBounds27 : List Nat :=
  23350500 :: (List.replicate 9 23350000 ++ List.replicate 2 24200000)

private theorem leftWins27Cat_epr_rel {n₂ : Nat} (T : StraightTransform 1966080 n₂) :
    List.Forall₂ (fun w b => ∀ s, batchedEpr topo8 (T.apply (w.program s)) ≤ b)
      leftWins27Cat leftBounds27 := by
  refine .cons (batchedEpr_leftHeadCatWin27_le T) ?_
  have hmap : List.replicate 13 23350000 ++ [24200000] =
      leftTailDigits27.map (fun d => if d.k = 16 then 23350000 else 24200000) := by
    simp [leftTailDigits27, List.ofFn_succ, List.replicate, Digit27.k]
  change List.Forall₂ _ (leftTailDigits27.map bodyCatWin27) (List.replicate 13 23350000 ++ [24200000])
  rw [hmap]
  induction leftTailDigits27 with
  | nil => exact .nil
  | cons d ds ih => exact .cons (batchedEpr_bodyCatWin27_le T d) ih

private theorem rightWins27Cat_epr_rel {n₂ : Nat} (T : StraightTransform 1966080 n₂) :
    List.Forall₂ (fun w b => ∀ s, batchedEpr topo8 (T.apply (w.program s)) ≤ b)
      rightWins27Cat rightBounds27 := by
  refine .cons (batchedEpr_rightHeadCatWin27_le T) ?_
  have hmap : List.replicate 9 23350000 ++ List.replicate 2 24200000 =
      rightTailDigits27.map (fun d => if d.k = 16 then 23350000 else 24200000) := by
    simp [rightTailDigits27, List.ofFn_succ, List.replicate, Digit27.k]
  change List.Forall₂ _ (rightTailDigits27.map bodyCatWin27)
    (List.replicate 9 23350000 ++ List.replicate 2 24200000)
  rw [hmap]
  induction rightTailDigits27 with
  | nil => exact .nil
  | cons d ds ih => exact .cons (batchedEpr_bodyCatWin27_le T d) ih

private theorem leftWins27Cat_wires_ne : ∀ w ∈ leftWins27Cat, w.wires ≠ [] := by
  intro w hw
  have hmeta := leftWins27Cat_meta
  have hmem : (w.count, w.wires.length) ∈ leftMeta27Cat := by
    rw [← hmeta]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  intro he
  rw [he, List.length_nil] at hmem
  simp [leftMeta27Cat, List.mem_append, List.mem_replicate] at hmem

private theorem rightWins27Cat_wires_ne : ∀ w ∈ rightWins27Cat, w.wires ≠ [] := by
  intro w hw
  have hmeta := rightWins27Cat_meta
  have hmem : (w.count, w.wires.length) ∈ rightMeta27Cat := by
    rw [← hmeta]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  intro he
  rw [he, List.length_nil] at hmem
  simp [rightMeta27Cat, List.mem_append, List.mem_replicate] at hmem

private theorem batchedEpr_leftWins27Cat_le {n₂ : Nat} (T : StraightTransform 1966080 n₂)
    (start : Nat) (prior : List (Fin start)) :
    batchedEpr topo8 (T.apply (CatAxis.axisCat 1 leftWins27Cat start prior)) ≤ 352000000 := by
  have h1 := batchedEpr_axisCat_le T 1 leftWins27Cat leftBounds27 (leftWins27Cat_epr_rel T)
    leftWins27Cat_wires_ne start prior
  have hsum : leftBounds27.sum = 351100500 := by decide
  have hw : (leftWins27Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) leftWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, leftMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
    omega
  rw [hsum, hw] at h1
  exact h1.trans (by decide)

private theorem batchedEpr_rightWins27Cat_le {n₂ : Nat} (T : StraightTransform 1966080 n₂)
    (start : Nat) (prior : List (Fin start)) :
    batchedEpr topo8 (T.apply (CatAxis.axisCat 1 rightWins27Cat start prior)) ≤ 283000000 := by
  have h1 := batchedEpr_axisCat_le T 1 rightWins27Cat rightBounds27 (rightWins27Cat_epr_rel T)
    rightWins27Cat_wires_ne start prior
  have hsum : rightBounds27.sum = 281900500 := by decide
  have hw : (rightWins27Cat.map (fun w => w.wires.length)).sum = 206 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) rightWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, rightMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  rw [hsum, hw] at h1
  exact h1.trans (by decide)

private theorem startsStrongBarrier_axisCat {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (hne : ∀ w ∈ ws, w.wires ≠ []) (start : Nat) (prior : List (Fin start)) :
    StartsStrongBarrier (CatAxis.axisCat y ws start prior) := by
  cases ws with
  | nil => unfold CatAxis.axisCat; trivial
  | cons w ws =>
    unfold CatAxis.axisCat
    apply startsStrongBarrier_castFinish
    have hw_ne : w.wires.reverse ≠ [] := by simp [hne w List.mem_cons_self]
    cases h : w.wires.reverse with
    | nil => exact absurd h hw_ne
    | cons u us =>
      simp only [prepareOuterBank, List.foldr_cons, Straight.append]
      trivial

private theorem endsStrongBarrier_axisCat {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (hne : ∀ w ∈ ws, w.wires ≠ []) :
    ∀ (start : Nat) (prior : List (Fin start)),
      EndsStrongBarrier (CatAxis.axisCat y ws start prior) ∧
      (ws ≠ [] → IsNonEmpty (CatAxis.axisCat y ws start prior)) := by
  induction ws with
  | nil => intro _ _; unfold CatAxis.axisCat; exact ⟨trivial, fun h => absurd rfl h⟩
  | cons w ws ih =>
    intro start prior
    unfold CatAxis.axisCat
    have hw_ne := hne w List.mem_cons_self
    cases ws with
    | nil =>
      unfold CatAxis.axisCat
      dsimp only
      rw [straight_append_done]
      have hfou := endsStrongBarrier_fourierCompiled n y .inverse w.wires (start + w.count) (bankPrior w.count prior)
      refine ⟨endsStrongBarrier_castFinish _ _ (endsStrongBarrier_append _ _
                (endsStrongBarrier_castFinish _ _ hfou.1) (isNonEmpty_castFinish _ _ (hfou.2 hw_ne))),
              fun _ => isNonEmpty_castFinish _ _ (isNonEmpty_append_right _ _
                (isNonEmpty_castFinish _ _ (hfou.2 hw_ne)))⟩
    | cons w' ws' =>
      have hih := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (start + w.count + w.wires.length) (Single.nextPrior w.count w.wires.length prior)
      have hne' := hih.2 (by simp)
      refine ⟨endsStrongBarrier_castFinish _ _
                (endsStrongBarrier_append _ _
                  (endsStrongBarrier_append _ _ hih.1 hne')
                  (isNonEmpty_append_right _ _ hne')),
              fun _ => isNonEmpty_castFinish _ _
                (isNonEmpty_append_right _ _ (isNonEmpty_append_right _ _ hne'))⟩

private theorem batchedEpr_fullProgram27Cat_le {n₂ : Nat} (T : StraightTransform 1966080 n₂) :
    batchedEpr topo8 (T.apply fullProgram27Cat) ≤ 635000000 := by
  unfold fullProgram27Cat program27Cat
  have hprep_eq : ∀ {s e : Nat} (p : Straight 1966080 s e),
      AndGadget.literals (Catalyst.prepare 1) p = (literalProgram (Catalyst.prepare 1)).append p := by
    intro s e p
    have h : ∀ (gs : Circuit), AndGadget.literals gs p = (literalProgram gs).append p := by
      intro gs; induction gs with
      | nil => rfl
      | cons g gs ih =>
        simp only [AndGadget.literals, literalProgram, gateProgram, List.map, List.foldr, Straight.append]
        exact congrArg (Straight.gate _) ih
    exact h _
  have hres_eb : ∀ (s : Nat), EndsStrongBarrier (resetProgram 1966080 s resetWires1355) ∧
      IsNonEmpty (resetProgram 1966080 s resetWires1355) := by
    intro s
    have hne_rw : resetWires1355 ≠ [] := by decide
    have hgen : ∀ (ws : List Wire), ws ≠ [] → ∀ s',
        EndsStrongBarrier (resetProgram 1966080 s' ws) ∧ IsNonEmpty (resetProgram 1966080 s' ws) := by
      intro ws
      induction ws with
      | nil => intro h; exact absurd rfl h
      | cons w ws ih =>
        intro _ s'
        unfold resetProgram
        cases ws with
        | nil =>
          refine ⟨endsStrongBarrier_castFinish _ _ ?_, isNonEmpty_castFinish _ _ trivial⟩
          simp [resetProgram, EndsStrongBarrier]
        | cons w' ws' =>
          have hrec := ih (by simp) (s' + 1)
          exact ⟨endsStrongBarrier_castFinish _ _ (endsStrongBarrier_measure_of w _ hrec.1 hrec.2),
            isNonEmpty_castFinish _ _ trivial⟩
    exact hgen resetWires1355 hne_rw s
  have hr0_res := startsStrongBarrier_r0Prepare (n := 1966080) 0
  rw [T.batchedEpr_append_of_endsStrong topo8 _ _ (by
        rw [hprep_eq]
        exact endsStrongBarrier_append _ _
          (endsStrongBarrier_castFinish _ _ (endsStrongBarrier_append _ _ (hres_eb _).1 (hres_eb _).2))
          (isNonEmpty_castFinish _ _ (isNonEmpty_append_right _ _ (hres_eb _).2))),
      hprep_eq,
      T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_castFinish _ _
        (startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _ (startsStrongBarrier_append _ _
          hr0_res.1 hr0_res.2)
          (isNonEmpty_append_left _ _ hr0_res.2))
          (isNonEmpty_append_left _ _ (isNonEmpty_append_left _ _ hr0_res.2)))),
      T.apply_castFinish, batchedEpr_castFinish,
      T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_resetProgram _ _ _),
      T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_axisCat 1 rightWins27Cat rightWins27Cat_wires_ne _ List.nil),
      T.batchedEpr_append_of_startsStrong topo8 _ _ (startsStrongBarrier_axisCat 1 leftWins27Cat leftWins27Cat_wires_ne _ List.nil)]
  have hprep0 : batchedEpr topo8 (T.apply (literalProgram (n := 1966080) (s := 0) (Catalyst.prepare 1))) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans
      (by rw [compiledEpr_literalProgram]; decide))
  have hr0 : batchedEpr topo8 (T.apply (r0Prepare (n := 1966080) 2 3 pointX pointY pointX_len pointY_len 0)) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (compiledEpr_r0Prepare 0).le)
  have hres0 : batchedEpr topo8 (T.apply (resetProgram 1966080
      (0 + r0TotalLen + Single.axisCount leftWins27Cat + Single.axisCount rightWins27Cat) resetWires1355)) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans (compiledEpr_resetProgram _ _ topo8 _).le)
  have hread0 : batchedEpr topo8 (T.apply readout27Cat) = 0 :=
    Nat.eq_zero_of_le_zero ((T.batchedEpr_le_compiledEpr topo8 _).trans compiledEpr_readout27Cat.le)
  have hL := batchedEpr_leftWins27Cat_le T (0 + r0TotalLen) List.nil
  have hR := batchedEpr_rightWins27Cat_le T (0 + r0TotalLen + Single.axisCount leftWins27Cat) List.nil
  omega

private theorem batchedEpr_entry27_le :
    batchedEpr topo8 Schedule27Actual.entry.program ≤ 635000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  exact batchedEpr_fullProgram27Cat_le
    ((StraightTransform.reindex _).comp
      ((StraightTransform.specializeT _ _).comp
        ((StraightTransform.reindex _).comp
          ((StraightTransform.trimT _ 21).comp
            (StraightTransform.reindex _)))))

private theorem entry27_straightUnder :
    StraightUnder 1355 Schedule27Actual.entry.program := by
  apply straightUnder_of_within
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram
  dsimp only
  apply Width16Actual.within_reindex
  apply within_specialize
  apply Width16Actual.within_reindex
  unfold entryTrim18
  dsimp only
  exact Trim18.trim18_within rawEntry27Cat.program (List.range 1355) source27Cat_within

private theorem entry27_gateSlots_le :
    Schedule27Actual.entry.program.gateSlots ≤ 1000000000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram
  dsimp only
  rw [reindexStraight_gateSlots, specialize_slots, reindexStraight_gateSlots]
  unfold entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  refine (Trim18.trim18_slots _).trans ?_
  rw [reindexStraight_gateSlots]
  exact full27Cat_slots

private theorem entry27_finalCursor_le :
    Schedule27Actual.entry.finalCursor ≤ 7900000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry entryTrim18
  dsimp only
  exact source27Cat_cursor_le

/-! ## Section 3b. Realistic Phase-Synthesis Bounds (`StraightPhaseLe 21` & `StraightPhase4Slots ≤ 9,800`) -/

private theorem straightPhaseLe_trim {n s e : Nat} (K : Nat) (p : Straight n s e) :
    StraightPhaseLe K (trim K p) := by
  induction p with
  | done => trivial
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [trim]
      split_ifs with h
      · exact ih
      · refine ⟨fun d k t hg => ?_, ih⟩
        subst hg; simp [largePhase] at h; omega
    | whenBit r v g =>
      simp only [trim]
      split_ifs with h
      · exact ih
      · refine ⟨fun d k t hg => ?_, ih⟩
        subst hg; simp [largePhase] at h; omega
  | recordGate i v g next ih =>
    simp only [trim]
    split_ifs with h
    · exact ih
    · refine ⟨fun d k t hg => ?_, ih⟩
      subst hg; simp [largePhase] at h; omega
  | measure w next ih => exact ih

private theorem straightPhaseLe_reindex {K n m s e : Nat} (f : Fin n → Fin m)
    (p : Straight n s e) (h : StraightPhaseLe K p) :
    StraightPhaseLe K (reindexStraight f p) := by
  induction p with
  | done => trivial
  | gate tg next ih =>
    have hslot : templateSlotGate (reindexGate f tg) = templateSlotGate tg := by cases tg <;> rfl
    exact ⟨fun d k t hg => h.1 d k t (hslot ▸ hg), ih h.2⟩
  | recordGate _ _ _ next ih => exact ⟨h.1, ih h.2⟩
  | measure _ next ih => exact ih h

private theorem straightPhaseLe_specialize {K n m s e : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) (h : StraightPhaseLe K p) :
    StraightPhaseLe K (specialize classify zero p) := by
  induction p with
  | done => trivial
  | gate tg next ih =>
    have hslot : templateSlotGate (specializeGate classify zero tg) = templateSlotGate tg :=
      (StraightTransform.specializeT classify zero).mapTG_slot tg
    exact ⟨fun d k t hg => h.1 d k t (hslot ▸ hg), ih h.2⟩
  | recordGate _ _ _ next ih => exact ⟨h.1, ih h.2⟩
  | measure _ next ih => exact ih h

private theorem entry27_straightPhaseLe :
    StraightPhaseLe 21 Schedule27Actual.entry.program := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  exact straightPhaseLe_reindex _ _
    (straightPhaseLe_specialize _ _ _
      (straightPhaseLe_reindex _ _
        (straightPhaseLe_trim 21 _)))

private theorem straightPhase4Slots_eq_removed3 {n s e : Nat} (p : Straight n s e) :
    StraightPhase4Slots p = removed 3 p := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [StraightPhase4Slots, templateSlotGate, removed, ih]
      cases g with
      | P d k t => simp only [largePhase]; by_cases h : 4 ≤ k <;> simp [h, show (3 < k) ↔ (4 ≤ k) by omega]
      | _ => rfl
    | whenBit r v g =>
      simp only [StraightPhase4Slots, templateSlotGate, removed, ih]
      cases g with
      | P d k t => simp only [largePhase]; by_cases h : 4 ≤ k <;> simp [h, show (3 < k) ↔ (4 ≤ k) by omega]
      | _ => rfl
  | recordGate i v g next ih =>
    simp only [StraightPhase4Slots, removed, ih]
    cases g with
    | P d k t => simp only [largePhase]; by_cases h : 4 ≤ k <;> simp [h, show (3 < k) ↔ (4 ≤ k) by omega]
    | _ => rfl
  | measure w next ih => exact ih

private theorem removed_castStraight {n s e₁ e₂ : Nat} (c : Nat) (h : e₁ = e₂)
    (p : Straight n s e₁) : removed c (castStraight h p) = removed c p := by
  subst h; rfl

private theorem removed_reindex {n m s e : Nat} (c : Nat) (f : Fin n → Fin m)
    (p : Straight n s e) : removed c (reindexStraight f p) = removed c p := by
  induction p with
  | done => rfl
  | gate tg next ih => cases tg <;> simp [reindexStraight, reindexGate, removed, ih]
  | recordGate _ _ _ next ih => simp [reindexStraight, removed, ih]
  | measure _ next ih => exact ih

private theorem removed_specialize {n m s e : Nat} (c : Nat)
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) : removed c (specialize classify zero p) = removed c p := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g => simp [specialize, specializeGate, removed, ih]
    | whenBit r v g =>
      simp only [specialize, specializeGate]
      cases classify r with
      | inl b => by_cases hbv : b = v <;> simp [hbv, removed, ih]
      | inr r' => simp [removed, ih]
  | recordGate _ _ _ next ih => simp [specialize, removed, ih]
  | measure _ next ih => exact ih

private theorem removed_trim_le {n s e : Nat} (c cutoff : Nat) (p : Straight n s e) :
    removed c (trim cutoff p) ≤ removed c p := by
  induction p with
  | done => exact le_rfl
  | gate tg next ih =>
    cases tg with
    | literal g => simp only [trim]; split_ifs <;> simp [removed] <;> omega
    | whenBit r v g => simp only [trim]; split_ifs <;> simp [removed] <;> omega
  | recordGate i v g next ih =>
    simp only [trim]; split_ifs <;> simp [removed] <;> omega
  | measure _ next ih => exact ih

private theorem removed_le_gateSlots {n s e : Nat} (c : Nat) (p : Straight n s e) :
    removed c p ≤ p.gateSlots := by
  induction p with
  | done => exact le_rfl
  | gate tg next ih =>
    cases tg with
    | literal g => simp only [removed, Straight.gateSlots]; cases largePhase c g <;> simp <;> omega
    | whenBit r v g => simp only [removed, Straight.gateSlots]; cases largePhase c g <;> simp <;> omega
  | recordGate i v g next ih =>
    simp only [removed, Straight.gateSlots]; cases largePhase c g <;> simp <;> omega
  | measure _ next ih => exact ih

private theorem removed_zero_of_residue {n s e : Nat} (c : Nat) (p : Straight n s e)
    (hz : AndGadget.residue p = 0) : removed c p = 0 := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hz
      have hlp : largePhase c g = false := by cases g <;> simp [primitivePhaseCost, largePhase] at hz ⊢
      simp [removed, hlp, ih hz.2]
    | whenBit r v g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hz
      have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at hz ⊢
      simp [removed, hlp, ih hz.2]
  | recordGate i v g next ih =>
    simp only [AndGadget.residue, Nat.add_eq_zero_iff] at hz
    have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at hz ⊢
    simp [removed, hlp, ih hz.2]
  | measure _ next ih =>
    simp only [AndGadget.residue] at hz
    exact ih hz

private theorem removed_zero_of_tCount_zero {n s e : Nat} (c : Nat) (p : Straight n s e)
    (ht : ∀ read h, (p.instantiate read h).tCount = 0) : removed c p = 0 := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      have h0 := ht (fun _ => false) (fun _ => false)
      simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
        ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.add_eq_zero_iff] at h0
      have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at h0 ⊢
      have hnext : ∀ read h, (next.instantiate read h).tCount = 0 := fun read h => by
        have h1 := ht read h
        simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
          Nat.add_eq_zero_iff] at h1
        exact h1.2
      simp [removed, hlp, ih hnext]
    | whenBit r v g =>
      have h0 := ht (fun _ => v) (fun _ => false)
      simp only [Straight.instantiate, TemplateGate.instantiate, ↓reduceIte, AdaptiveCircuit.tCount,
        ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, Nat.add_eq_zero_iff] at h0
      have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at h0 ⊢
      have hnext : ∀ read h, (next.instantiate read h).tCount = 0 := fun read h => by
        have h1 := ht read h
        simp only [Straight.instantiate, AdaptiveCircuit.tCount, Nat.add_eq_zero_iff] at h1
        exact h1.2
      simp [removed, hlp, ih hnext]
  | recordGate i v g next ih =>
    have h0 := ht (fun _ => false) (fun _ => v)
    simp only [Straight.instantiate, ↓reduceIte, AdaptiveCircuit.tCount,
      ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.add_eq_zero_iff] at h0
    have hlp : largePhase c g = false := by cases g <;> simp [tCost, largePhase] at h0 ⊢
    have hnext : ∀ read h, (next.instantiate read h).tCount = 0 := fun read h => by
      have h1 := ht read h
      simp only [Straight.instantiate, AdaptiveCircuit.tCount, Nat.add_eq_zero_iff] at h1
      exact h1.2
    simp [removed, hlp, ih hnext]
  | measure w next ih =>
    apply ih
    intro read h'
    have hm := ht read (fun i => h' i.castSucc)
    simp only [Straight.instantiate, AdaptiveCircuit.tCount] at hm
    have h0 : (next.instantiate read (Fin.lastCases false (fun i => h' i.castSucc))).tCount = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.le_max_left _ _).trans hm.le)
    have h1 : (next.instantiate read (Fin.lastCases true (fun i => h' i.castSucc))).tCount = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.le_max_right _ _).trans hm.le)
    have heq : h' = Fin.lastCases (h' (Fin.last _)) (fun i => h' i.castSucc) := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i; simp
    rw [heq]
    cases h' (Fin.last _)
    · exact h0
    · exact h1

private theorem compileLower_removed3 {n s e : Nat} (q y : Wire) (p : Straight n s e)
    (start : Nat) (recs : Fin s → Fin start) :
    removed 3 (compileLower q y p start recs).program = removed 3 p := by
  rw [compileLower, LocalFour.removed_compile 3 (by decide), LocalFour.removed_lower 3 (by decide)]

private theorem compileProg_removed3 {n s : Nat} (q y : Wire) (P : ECDSAAdd.Program) :
    removed 3 (CatProg.compileProg (n := n) (start := s) q y P).prog = 0 := by
  rw [CatProg.compileProg, compileLower_removed3]
  exact removed_zero_of_residue 3 _ (WEXCredit.literal_residue _ _)

private theorem compileProgFixed_removed3 {n : Nat} (P : ECDSAAdd.Program) (s : Nat) :
    removed 3 (compileProgFixed (n := n) P s) = 0 := by
  unfold compileProgFixed
  rw [removed_castStraight, compileProg_removed3]

private theorem ss2Compiled_removed3 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    removed 3 (ss2Compiled hk field s) = 0 := by
  unfold ss2Compiled
  rw [removed_castStraight, compileLower_removed3]
  exact removed_zero_of_residue 3 _ ((ss2Lo k field).loadProg_residue 0)

private theorem ss3Compiled_removed3 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    removed 3 (ss3Compiled hk field s) = 0 := by
  unfold ss3Compiled
  rw [removed_castStraight, compileLower_removed3]
  exact removed_zero_of_residue 3 _ ((ss3Hi k field).loadProg_residue 0)

private theorem loadRSubClear256_removed3 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (rsubProg : ECDSAAdd.Program) (s : Nat) :
    removed 3 (loadRSubClear256 hk field rsubProg s) = 0 := by
  unfold loadRSubClear256
  simp only [removed_castStraight, YBlindingQrom.straight_append_removed,
    ss2Compiled_removed3, ss3Compiled_removed3, YBlindingQrom.xMeasureReg_removed,
    compileProgFixed_removed3]
  rfl

private theorem yBlindExactRSub_removed3 {n s : Nat} (kVec : ClVec 256 s) :
    removed 3 (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) = 0 := by
  unfold yBlindExactRSub exactRSubProg
  simp only [YBlindingQrom.straight_append_removed, YBlindingQrom.clLoadWord_removed,
    removed_castStraight, compileProg_removed3]

private theorem yBlindAddConst_removed3 {n s : Nat} (v : ClVec ybTmp.length s) :
    removed 3 (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
      v) = 0 := by
  unfold yBlindAddConst winAddProg
  simp only [YBlindingQrom.straight_append_removed, YBlindingQrom.clLoadWord_removed,
    removed_castStraight, compileProg_removed3]

private theorem unaryIterSome_removed3 {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, removed 3 (leaf cur hle c idx) = 0) :
    ∀ (c : Wire) (addrs ancs : List Wire) (base s : Nat) (hle : s0 ≤ s),
      removed 3 (unaryIterSome q y leaf c addrs ancs base s hle) = 0 := by
  intro c addrs
  induction addrs generalizing c with
  | nil => intro _ _ _ _; rw [unaryIterSome, removed_castStraight]; exact hleaf _ _ _ _
  | cons a rest ih =>
    intro ancs base s hle
    cases ancs with
    | nil => exact YBlinding.sampleUniformBits_removed 3 c _ s
    | cons t ancs =>
      unfold unaryIterSome
      rw [removed_castStraight, YBlindingQrom.straight_append_removed,
        YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed]
      have h1 : removed 3 (.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)) = 0 := by
        simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add]
        unfold andFwd
        split_ifs
        · rfl
        · rw [removed_castStraight, compileProg_removed3]
      have h2 := ih t ancs base (s + 1) (by omega)
      have h3 : removed 3 (.gate (.literal (.X a)) (.gate (.literal (.CX c t))
          (unaryIterSome q y leaf t rest ancs (base + 2 ^ rest.length)
            (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)))) = 0 := by
        simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add]
        exact ih t ancs (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
      have h4 : removed 3 (andUncomp (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t) = 0 := by
        unfold andUncomp CatProg.noT
        rw [removed_castStraight]
        exact removed_zero_of_residue 3 _ (WEXCredit.literal_residue _ _)
      omega

private theorem unaryIterRoot_removed3 {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf : ∀ cur hle c idx, removed 3 (leaf cur hle c idx) = 0)
    (a : Wire) (rest ancs : List Wire) (s : Nat) (hle : s0 ≤ s) :
    removed 3 (unaryIterRoot q y leaf a rest ancs s hle) = 0 := by
  unfold unaryIterRoot
  rw [removed_castStraight, YBlindingQrom.straight_append_removed]
  simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add]
  rw [unaryIterSome_removed3 q y leaf hleaf a rest ancs 0 s hle,
    unaryIterSome_removed3 q y leaf hleaf a rest ancs (2 ^ rest.length) _ (by omega)]

private theorem clQromLoad_removed3 {n s : Nat} (a : Wire) (rest ancs target : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec target.length s) :
    removed 3 (clQromLoad (n := n) qWire yWire a rest ancs target tbl) = 0 := by
  unfold clQromLoad
  exact unaryIterRoot_removed3 qWire yWire _ (fun _ _ _ _ => by
    split_ifs
    · exact YBlindingQrom.clCXWord_removed 3 _ _ _
    · rfl) _ _ _ _ _

private theorem clQromClear_removed3 {n s : Nat} (a : Wire) (rest ancs target : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec target.length s) :
    removed 3 (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest ancs target tbl) = 0 := by
  unfold clQromClear
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.xMeasureReg_removed]
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) (s + target.length)
    (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec target.length s 0 1 (s + target.length) (fun i => by omega))).exists_eval
  have hdot : removed 3 (clDotTableP (n := n) ybCl0 ybCl1 (2 ^ (rest.length + 1))
      (s + target.length) (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec target.length s 0 1 (s + target.length) (fun i => by omega))) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd.t0
  have hu := unaryIterRoot_removed3 (n := n) qWire yWire
    (fun cur hle ctrl idx =>
      if hidx : idx < 2 ^ (rest.length + 1) then
        clZGate (Fin.castLE hle (clDotTableSlot target.length (2 ^ (rest.length + 1))
          (s + target.length) idx hidx)) ctrl
      else .done)
    (fun _ _ _ _ => by dsimp only; split_ifs <;> rfl)
    a rest ancs (s + target.length + 2 ^ (rest.length + 1) * (2 * target.length + 1)) le_rfl
  omega

private theorem yBlindOneChunk_removed3 {n s : Nat} (a : Wire) (rest : List Wire)
    (base : ClVec 256 s) :
    removed 3 (yBlindOneChunk (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW a rest
      ybTmp pointY ybCarry ybCout ybCin ybZpad base) = 0 := by
  unfold yBlindOneChunk
  rw [removed_castStraight, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed]
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) s base).exists_eval
  have hp1 : removed 3 (clChunkTableP (n := n) ybCl0 ybCl1 (2 ^ (rest.length + 1)) s base) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd1.t0
  have hp2 := clQromLoad_removed3 (n := n) a rest (ybCarry.take rest.length) ybTmp
    (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)
  have hp3 : removed 3 (winAddProg (n := n)
      (s := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1))
      qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad) = 0 := by
    unfold winAddProg; rw [removed_castStraight, compileProg_removed3]
  let s3 := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1) +
    winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  have hp4 := clQromClear_removed3 (n := n) (s := s3) a rest (ybCarry.take rest.length) ybTmp
    (fun v hv => castVec (show s + 256 + 3589 * 2 ^ (rest.length + 1) ≤ s3 by omega)
      (fun i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))
  let s4 := s3 + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) + 4 * (2 ^ rest.length - 1)
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (rest.length + 1) s4 (castVec (show s ≤ s4 by omega) base)).exists_eval
  have hp5 : removed 3 (clMul2PowModP (n := n) ybCl0 ybCl1 (rest.length + 1) s4
      (castVec (show s ≤ s4 by omega) base)) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd5.t0
  dsimp only [s3, s4] at hp4 hp5 ⊢
  omega

private theorem yBlindChunksLoop_removed3 {n : Nat} (chunks : List (Wire × List Wire)) :
    ∀ (s : Nat) (base : ClVec 256 s),
      removed 3 (yBlindChunksLoop (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW
        ybTmp pointY ybCarry ybCout ybCin ybZpad chunks s base) = 0 := by
  induction chunks with
  | nil => intro _ _; simp [yBlindChunksLoop, removed_castStraight, removed]
  | cons ch cs ih =>
    intro s base
    rcases ch with ⟨a, rest⟩
    simp only [yBlindChunksLoop, removed_castStraight, YBlindingQrom.straight_append_removed]
    rw [yBlindOneChunk_removed3, ih]

private theorem yBlindDivPre_removed3 {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    removed 3 (yBlindDivPre (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) = 0 := by
  unfold yBlindDivPre
  rw [removed_castStraight, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    yBlindExactRSub_removed3, yBlindChunksLoop_removed3, yBlindAddConst_removed3]
  let s1 := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s2 := s1 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1 s2
    (castVec (by omega) k0Vec)).exists_eval
  have h3 : removed 3 (clNegModP (n := n) ybCl0 ybCl1 s2 (castVec (by omega) k0Vec)) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd3.t0
  dsimp only [s1, s2] at h3 ⊢
  omega

private theorem yBlindMulPost_removed3 {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    removed 3 (yBlindMulPost (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) = 0 := by
  unfold yBlindMulPost
  rw [removed_castStraight, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    yBlindAddConst_removed3, yBlindChunksLoop_removed3, yBlindExactRSub_removed3]
  let s1 := s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1 s1
    (castVec (by omega) kVec)).exists_eval
  have h2 : removed 3 (clNegModP (n := n) ybCl0 ybCl1 s1 (castVec (by omega) kVec)) = 0 :=
    removed_zero_of_tCount_zero 3 _ hsd2.t0
  dsimp only [s1] at h2 ⊢
  omega

private theorem fixupBackend_removed3 (k : Nat) (hk : k = 16 ∨ k = 17)
    (cur : Nat) (rs : List (Fin cur)) :
    removed 3 ((fixupBackend k hk).prog cur rs).prog = 0 := by
  rcases hk with rfl | rfl
  · unfold fixupBackend fixupSpec16 compiledFixup16 rawFixup16
    dsimp only [CatProg.append]
    rw [LocalFour.removed_append, LocalFour.removed_append,
      CatProg.lit_removed, CatProg.lit_removed]
    have hcl : removed 3 (compileLower qWire yWire
        (MeasuredClear.fixupProgram8 (allClearPorts 16) rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355)
        cur id).program = 0 :=
      (compileLower_removed3 _ _ _ _ _).trans
        (removed_zero_of_residue 3 _ (MeasuredClear.fixupProgram_residue8 _ _ _ _ _ _ _ _))
    dsimp only [CatProg.lit]
    rw [hcl]; simp [largePhase]
  · unfold fixupBackend fixupSpec17 compiledFixup17 rawFixup17
    dsimp only [CatProg.append]
    rw [LocalFour.removed_append, LocalFour.removed_append,
      CatProg.lit_removed, CatProg.lit_removed]
    have hcl : removed 3 (compileLower qWire yWire
        (MeasuredClear.fixupProgram9 (allClearPorts 17) rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355)
        cur id).program = 0 :=
      (compileLower_removed3 _ _ _ _ _).trans
        (removed_zero_of_residue 3 _ (MeasuredClear.fixupProgram_residue9 _ _ _ _ _ _ _ _))
    dsimp only [CatProg.lit]
    rw [hcl]; simp [largePhase]

private theorem signedBodyCore1355_removed3 (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    removed 3 (signedBodyCore1355 k hk start) = 0 := by
  unfold signedBodyCore1355 signedBodyDet1355 bodyDet1355
  rw [LocalFour.removed_castFinish, YBlindingQrom.straight_append_removed,
    YBlinding.sampleUniformBits_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed]
  have hE : removed 3 (literalProgram (n := 2 ^ k) (s := start + 1024) (signEncode k)) = 0 :=
    removed_zero_of_tCount_zero 3 _ (fun read h => by rw [ChallengeMigration.literalProgram_tCount, signEncode_tCount])
  have hD : removed 3 (literalProgram (n := 2 ^ k) (s := start + 1024 + bodyDetLen k hk) (signDecode k)) = 0 :=
    removed_zero_of_tCount_zero 3 _ (fun read h => by rw [ChallengeMigration.literalProgram_tCount, signDecode_tCount])
  rw [hE, hD, removed_castStraight]
  simp only [YBlindingQrom.straight_append_removed, removed_castStraight,
    compileProgFixed_removed3, loadRSubClear256_removed3, yBlindDivPre_removed3,
    yBlindExactRSub_removed3, yBlindMulPost_removed3, fixupBackend_removed3]
  rfl

private theorem removed3_trim21_feedbackProgram {n s e : Nat} (dir : PhaseDir) (w : Wire)
    (indices : List (Fin s)) (k : Nat) (next : Straight n s e) :
    removed 3 (trim 21 (feedbackProgram dir w indices k next)) ≤
      (22 - max k 4) + removed 3 (trim 21 next) := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram]
  | cons i is ih =>
    simp only [feedbackProgram, trim]
    have hrec := ih (k + 1)
    by_cases h21 : 21 < k
    · have hlp : largePhase 21 (.P dir k w) = true := by simp [largePhase, h21]
      rw [hlp]; simp only [↓reduceIte]; omega
    · have hlp : largePhase 21 (.P dir k w) = false := by simp [largePhase, h21]
      rw [hlp]; simp only [Bool.false_eq_true, ↓reduceIte, removed, largePhase]
      by_cases h4 : 3 < k
      · simp [h4]; omega
      · simp [h4]; omega

private theorem removed3_trim21_fourierProgram (n : Nat) (dir : PhaseDir)
    (ws : List Wire) (start : Nat) (prior : List (Fin start)) :
    removed 3 (trim 21 (fourierProgram n dir ws start prior)) ≤ 18 * ws.length := by
  induction ws generalizing start with
  | nil => simp [fourierProgram, trim, removed]
  | cons w ws ih =>
    simp only [fourierProgram, CatAxis.trim18_castFinish, LocalFour.removed_castFinish, List.length_cons]
    have h1 := removed3_trim21_feedbackProgram dir w prior 2
      (.measure w (fourierProgram n dir ws (start + 1) (Fin.last start :: prior.map Fin.castSucc)))
    have h2 := ih (start + 1) (Fin.last start :: prior.map Fin.castSucc)
    simp only [trim, removed] at h1
    omega

private theorem removed3_prepareOuterBank {n s e : Nat} (ws : List Wire) (p : Straight n s e) :
    removed 3 (prepareOuterBank ws p) = removed 3 p := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change removed 3 (.gate (.literal (.H w)) (prepareOuterBank ws p)) = removed 3 p
    simp [removed, largePhase, ih]

private theorem removed3_trim21_axisCat {n : Nat} (ws : List (Single.Window n))
    (B : Single.Window n → Nat)
    (hB : ∀ w ∈ ws, ∀ s, removed 3 (trim 21 (w.program s)) ≤ B w)
    (start : Nat) (prior : List (Fin start)) :
    removed 3 (trim 21 (CatAxis.axisCat 1 ws start prior)) ≤
      (ws.map B).sum + 18 * (ws.map (fun w => w.wires.length)).sum := by
  induction ws generalizing start with
  | nil => simp [CatAxis.axisCat, trim, removed]
  | cons w ws ih =>
    simp only [CatAxis.axisCat, CatAxis.trim18_castFinish, LocalFour.removed_castFinish,
      CatAxis.trim18_append, LocalFour.removed_append, CatAxis.trim18_prepareOuterBank,
      removed3_prepareOuterBank, CatAxis.trim18_compile, LocalFour.removed_compile 3 (by decide),
      List.map_cons, List.sum_cons]
    have hw := hB w List.mem_cons_self start
    have hf := removed3_trim21_fourierProgram n .inverse w.wires (start + w.count) (bankPrior w.count prior)
    have hrest := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      (start + w.count + w.wires.length) (Single.nextPrior w.count w.wires.length prior)
    omega

private theorem bodyCatWin27_removed3 (d : Digit27) (start : Nat) :
    removed 3 (trim 21 ((bodyCatWin27 d).program start)) ≤ 0 := by
  refine (removed_trim_le 3 21 _).trans ?_
  unfold bodyCatWin27; dsimp only
  rw [LocalFour.removed_castFinish, removed_reindex, signedBodyCore1355_removed3]

private theorem sinePrefix_removed3 (start : Nat) :
    removed 3 (ConditionalCatalyst.compile 1
      (literalProgram (n := 1966080) (s := start) (SineCircuit.sineFromPlus top10Bank))) ≤ 100 := by
  rw [LocalFour.removed_compile 3 (by decide)]
  refine (removed_le_gateSlots 3 _).trans ?_
  rw [ChallengeMigration.literalProgram_slots, SineCircuit.sineFromPlus_length top10Bank top10Bank_length]

private theorem entry27_straightPhase4Slots_le :
    StraightPhase4Slots Schedule27Actual.entry.program ≤ 9800 := by
  rw [straightPhase4Slots_eq_removed3]
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  rw [removed_reindex, removed_specialize, removed_reindex, Schedule27.trim18_reindex, removed_reindex]
  unfold fullProgram27Cat program27Cat
  have hprep_nf : ∀ g ∈ Catalyst.prepare 1, largePhase 21 g = false := by decide
  rw [CatAxis.trim18_append, CatAxis.trim18_literals_false _ _ hprep_nf,
    LocalFour.removed_append, LocalFour.removed_literals,
    CatAxis.trim18_castFinish, LocalFour.removed_castFinish,
    CatAxis.trim18_append, CatAxis.trim18_append, CatAxis.trim18_append,
    LocalFour.removed_append, LocalFour.removed_append, LocalFour.removed_append]
  have hprep0 : ((Catalyst.prepare 1).map (fun g => (largePhase 3 g).toNat)).sum = 0 := by decide
  have hr0 : removed 3 (trim 21 (r0Prepare (n := 1966080) 2 3 pointX pointY pointX_len pointY_len 0)) ≤ 0 :=
    (removed_trim_le 3 21 _).trans
      (le_of_eq (removed_zero_of_tCount_zero 3 _
        (r0Prepare_tCount 2 3 (by decide) pointX pointY pointX_len pointY_len 0)))
  have hres : removed 3 (trim 21 (resetProgram 1966080
      (0 + r0TotalLen + Single.axisCount leftWins27Cat + Single.axisCount rightWins27Cat) resetWires1355)) ≤ 0 := by
    refine (removed_trim_le 3 21 _).trans (le_of_eq (removed_zero_of_residue 3 _ ?_))
    have hz : ∀ (n start : Nat) (ws : List Wire), AndGadget.residue (resetProgram n start ws) = 0 := by
      intro n start ws; induction ws generalizing start with
      | nil => simp [resetProgram, AndGadget.residue]
      | cons w ws ih => simpa [resetProgram, AndGadget.residue_cast, AndGadget.residue] using ih (start + 1)
    exact hz _ _ _
  have hro : removed 3 (trim 21 readout27Cat) ≤ 0 := by
    refine (removed_trim_le 3 21 _).trans (le_of_eq (removed_zero_of_residue 3 _ ?_))
    simp only [readout27Cat, readoutL27, readoutR27, AndGadget.residue_cast, AndGadget.residue_append,
      Readout5.residue_suffix5, Readout6.residue_suffix6]
  have hsum0 : ∀ {α : Type} (l : List α), (l.map (fun _ => (0 : Nat))).sum = 0 := fun l => by
    induction l <;> simp [*]
  have hL : removed 3 (trim 21 (CatAxis.axisCat 1 leftWins27Cat (0 + r0TotalLen) List.nil)) ≤
      100 + 18 * (leftWins27Cat.map (fun w => w.wires.length)).sum := by
    unfold leftWins27Cat
    simp only [CatAxis.axisCat, CatAxis.trim18_castFinish, LocalFour.removed_castFinish,
      CatAxis.trim18_append, LocalFour.removed_append, CatAxis.trim18_prepareOuterBank,
      removed3_prepareOuterBank, CatAxis.trim18_compile, LocalFour.removed_compile 3 (by decide),
      List.map_cons, List.sum_cons]
    have hhead : removed 3 (trim 21 (leftHeadCatWin27.program (0 + r0TotalLen))) ≤ 100 := by
      unfold leftHeadCatWin27 bodyCatWin27; dsimp only
      refine (removed_trim_le 3 21 _).trans ?_
      rw [LocalFour.removed_append, LocalFour.removed_castFinish, removed_reindex,
        signedBodyCore1355_removed3]
      have h1 := sinePrefix_removed3 (0 + r0TotalLen)
      omega
    have hf := removed3_trim21_fourierProgram 1966080 .inverse leftHeadCatWin27.wires
      (0 + r0TotalLen + leftHeadCatWin27.count) (bankPrior leftHeadCatWin27.count List.nil)
    have htail := removed3_trim21_axisCat (leftTailDigits27.map bodyCatWin27) (fun _ => 0)
      (fun w hw s => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact bodyCatWin27_removed3 d s)
      (0 + r0TotalLen + leftHeadCatWin27.count + leftHeadCatWin27.wires.length)
      (Single.nextPrior leftHeadCatWin27.count leftHeadCatWin27.wires.length List.nil)
    rw [hsum0] at htail
    omega
  have hR : removed 3 (trim 21 (CatAxis.axisCat 1 rightWins27Cat
      (0 + r0TotalLen + Single.axisCount leftWins27Cat) List.nil)) ≤
      100 + 18 * (rightWins27Cat.map (fun w => w.wires.length)).sum := by
    unfold rightWins27Cat
    simp only [CatAxis.axisCat, CatAxis.trim18_castFinish, LocalFour.removed_castFinish,
      CatAxis.trim18_append, LocalFour.removed_append, CatAxis.trim18_prepareOuterBank,
      removed3_prepareOuterBank, CatAxis.trim18_compile, LocalFour.removed_compile 3 (by decide),
      List.map_cons, List.sum_cons]
    have hhead : removed 3 (trim 21 (rightHeadCatWin27.program
        (0 + r0TotalLen + Single.axisCount leftWins27Cat))) ≤ 100 := by
      unfold rightHeadCatWin27 bodyCatWin27; dsimp only
      refine (removed_trim_le 3 21 _).trans ?_
      rw [LocalFour.removed_append, LocalFour.removed_castFinish, removed_reindex,
        signedBodyCore1355_removed3]
      have h1 := sinePrefix_removed3 (0 + r0TotalLen + Single.axisCount leftWins27Cat)
      omega
    have hf := removed3_trim21_fourierProgram 1966080 .inverse rightHeadCatWin27.wires
      (0 + r0TotalLen + Single.axisCount leftWins27Cat + rightHeadCatWin27.count)
      (bankPrior rightHeadCatWin27.count List.nil)
    have htail := removed3_trim21_axisCat (rightTailDigits27.map bodyCatWin27) (fun _ => 0)
      (fun w hw s => by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw; exact bodyCatWin27_removed3 d s)
      (0 + r0TotalLen + Single.axisCount leftWins27Cat + rightHeadCatWin27.count + rightHeadCatWin27.wires.length)
      (Single.nextPrior rightHeadCatWin27.count rightHeadCatWin27.wires.length List.nil)
    rw [hsum0] at htail
    omega
  have hLw : (leftWins27Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) leftWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, leftMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
    omega
  have hRw : (rightWins27Cat.map (fun w => w.wires.length)).sum = 206 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) rightWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, rightMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  rw [hLw] at hL; rw [hRw] at hR
  omega

/-! ## Section 4. Final 8-QPU Batched Distributed Entry, Layout, Bounds, and Certificates -/

section FinalCert

/-- The 8-QPU batched distributed secp256k1 Shor submission (`172` qubits/QPU, `159,375,397` T-model,
`2` dedicated communication ports/QPU, `.allToAll` optical switch). -/
def entry : DistributedEntry :=
  compileBatchedEntry topo8 Schedule27Actual.entry

/-- Remapped classical post-processing layout preserving all 14 trial positions. -/
def layout : DecodeLayout :=
  remapBatchedLayout topo8 Schedule27Actual.entry Schedule27Actual.layout

/-- Certified realistic distributed resource bounds:
- `tModel = 159,375,397` (exact Yukon #1 world record, 0 T-overhead)
- `realisticTModel = 160,000,000` (Clifford-free + Ross–Selinger `3k` synthesis, within `0.4%` of `tModel`!)
- `allGates = 1,004,000,000,000`
- `entanglement = 635,000,000` inter-QPU EPR pairs (`14.2×` less than 4-QPU unbatched!)
- `crossQpuCbits = 1,570,000,000` distinct cross-QPU classical bits
- `numQpus = 8`
- `totalQubits = 1,371` (`1,355` data + `16` dedicated communication port qubits)
- `maxQubitsPerQpu = 172` (`172, 172, 172, 171, 171, 171, 171, 171` — qualifies for **Track M** `≤ 200`!)
- `maxCommQubitsPerQpu = 2` (qualifies for **Track M** `≤ 8`!)
- `measurements = 9,170,000,000` (`≤ 47,471,340,504` official limit) -/
def bounds : DistributedBounds :=
  ⟨159375397, 160000000, 1004000000000, 635000000, 1570000000, 8, 1371, 172, 2, 9170000000⟩

/-- End-to-end formally verified **Track M** (`≤ 200` qubits/QPU, `≤ 8` comm ports/QPU)
distributed certificate for 8-QPU batched `Schedule27` on secp256k1. -/
theorem trackMediumCertificate :
    DistributedCertificate trackMediumLimits layout entry bounds := by
  exact compileBatchedEntry_certificate topo8 trackMediumLimits
    Schedule27Actual.entry Schedule27Actual.layout Schedule27Actual.bounds
    Schedule27Actual.certificate
    entry27_straightUnder
    21 9800
    entry27_straightPhaseLe
    entry27_straightPhase4Slots_le
    172 635000000 1004000000000 9170000000 160000000 1570000000
    topo8_peakQubits
    batchedEpr_entry27_le
    (by have := entry27_gateSlots_le; omega)
    (by have := entry27_finalCursor_le; omega)
    (by decide)
    (by have := entry27_straightCrossCbits_le; omega)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)

/-- End-to-end formally verified distributed certificate for 8-QPU batched `Schedule27`
under `officialDistributedLimits` (lifted directly from `trackMediumCertificate`). -/
theorem certificate :
    DistributedCertificate officialDistributedLimits layout entry bounds :=
  trackMediumCertificate.weakenLimits
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end FinalCert

end
end ShorECDLP.Entrant.Schedule27Distributed
