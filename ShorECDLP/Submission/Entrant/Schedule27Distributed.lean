import ShorECDLP.Submission.Entrant.Schedule27BatchedEpr

/-!
# 8-QPU Formally Verified Batched Distributed Compilation of Yukon #1 (`Schedule27`)

Thin, fast-compiling concrete 8-QPU partition module instantiating the partition-generic
`Schedule27BatchedEpr.schedule27_certificate_of_hub` theorem onto **8 quantum processing units**
with **at most `172` qubits per QPU** (`172, 172, 172, 171, 171, 171, 171, 171`, including `2`
dedicated communication ancillae per QPU):

- **Zero T-model overhead**: `tModel = 159,375,397` (exact Yukon #1 world record)
- **Realistic T-model**: `≤ 160,000,000` (Clifford-free + Ross–Selinger `3k` synthesis, `< 0.4%`)
- **8 QPUs × ≤ 172 qubits/QPU** (`1,371` total physical qubits; qualifies for **Track M** `≤ 200`)
- **Certified entanglement**: `≤ 635,000,000` inter-QPU EPR pairs (`ebits`)
- **Certified cross-QPU classical bits**: `≤ 1,570,000,000` (`cbits`)
- **Certified all-gates**: `≤ 1,004,000,000,000` (`≤ 4 × 10¹⁵` official limit)
- **Certified measurements**: `≤ 9,170,000,000` (`≤ 47,471,340,504` official limit)
- **Exact Born-mass preservation**: `≥ 99 / 100` recovery probability on secp256k1.
-/

namespace ShorECDLP.Entrant.Schedule27Distributed

open Quantum Challenge Distributed Secp256k1
open DistributedCompiler BatchedCompiler
open ShorECDLP.Entrant.ArithmeticEpr
open ShorECDLP.Entrant.CbitsBounds
open ShorECDLP.Entrant.Schedule27BatchedEpr
open ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.LowQPeripherals
open ShorECDLP.Entrant.PMFusedWalk

noncomputable section

set_option maxRecDepth 20000

attribute [local irreducible]
  Schedule27Actual.entry Schedule27Actual.layout
  BatchedCompiler.compileBatchedEntry BatchedCompiler.remapBatchedLayout

/-! ## Section 1. 8-QPU Semantic Wire Partition (`maxQubitsPerQpu = 172`, `1,371` Total Qubits) -/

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
  comm0_inj := by intro q₁ q₂ h; dsimp only [Wire] at h; exact Fin.ext (by omega)
  comm1_inj := by intro q₁ q₂ h; dsimp only [Wire] at h; exact Fin.ext (by omega)
  comm0_ne_comm1 q₁ q₂ h := by dsimp only [Wire] at h; omega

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
    simpa using List.range'_append (s := 0) (m := m) (n := n) (step := 1)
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

theorem topo8_peakQubits : peakQubits topo8.layout ≤ 172 := by
  rw [peakQubits_le_iff]
  intro l hl
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hl
  unfold DistTopology.qpuWires; dsimp only [topo8]
  rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
  have hcnt : ((List.range 1355).filter (fun w => owner8 w == q)).length ≤ 170 := by
    rw [range1355_split8]
    simp only [List.filter_append, List.length_append]
    have iv (a n : Nat) (c : Fin 8) (h : ∀ w, a ≤ w → w < a + n → owner8 w = c) :
        ((List.range' a n).filter (fun w => owner8 w == q)).length = if c = q then n else 0 :=
      range'_filter_eq_const owner8 c q a n h
    rw [iv 0 131 0 (fun w h1 h2 => by eval_owner8),
        iv 131 42 1 (fun w h1 h2 => by eval_owner8), iv 173 42 2 (fun w h1 h2 => by eval_owner8),
        iv 215 41 3 (fun w h1 h2 => by eval_owner8), iv 256 7 4 (fun w h1 h2 => by eval_owner8),
        iv 263 64 1 (fun w h1 h2 => by eval_owner8), iv 327 64 2 (fun w h1 h2 => by eval_owner8),
        iv 391 64 3 (fun w h1 h2 => by eval_owner8), iv 455 98 4 (fun w h1 h2 => by eval_owner8),
        iv 553 27 5 (fun w h1 h2 => by eval_owner8), iv 580 64 1 (fun w h1 h2 => by eval_owner8),
        iv 644 64 2 (fun w h1 h2 => by eval_owner8), iv 708 64 3 (fun w h1 h2 => by eval_owner8),
        iv 772 64 4 (fun w h1 h2 => by eval_owner8), iv 836 37 0 (fun w h1 h2 => by eval_owner8),
        iv 873 142 5 (fun w h1 h2 => by eval_owner8), iv 1015 29 6 (fun w h1 h2 => by eval_owner8),
        iv 1044 2 0 (fun w h1 h2 => by eval_owner8), iv 1046 140 6 (fun w h1 h2 => by eval_owner8),
        iv 1186 169 7 (fun w h1 h2 => by eval_owner8)]
    fin_cases q <;> decide
  omega

private theorem topo8_hubAssumptions : HubQpuAssumptions topo8 (0 : Fin 8) where
  numQpus_le := by decide
  lo _ h := by dsimp only [topo8]; unfold owner8; simp [h]
  ctrl _ h1 h2 := by dsimp only [topo8]; eval_owner8
  ybCl0 := by
    have hval : ybCl0 = 1044 := by
      simp only [ybCl0, cleanPool823]
      rw [List.getElem_append_right (by simp only [List.length_append, List.length_range']; omega)]
      simp only [List.length_append, List.length_range', List.getElem_range']
    dsimp only [topo8]; rw [hval]; unfold owner8; decide
  ybCl1 := by
    have hval : ybCl1 = 1045 := by
      simp only [ybCl1, cleanPool823]
      rw [List.getElem_append_right (by simp only [List.length_append, List.length_range']; omega)]
      simp only [List.length_append, List.length_range', List.getElem_range']
    dsimp only [topo8]; rw [hval]; unfold owner8; decide

private theorem owner8_pmReplayFixedTickEpr_le :
    pmReplayFixedTickEpr (topo8.owner ∘ pmToPhys) (0 : Fin 8) ≤ 10800 := by
  decide

/-! ## Section 2. Concrete 8-QPU Entry, Layout, Bounds, and Certificates -/

/-- The 8-QPU batched distributed secp256k1 Shor submission (`172` qubits/QPU, `159,375,397` T-model,
`2` dedicated communication ports/QPU, `.allToAll` optical switch). -/
def entry : DistributedEntry :=
  compileBatchedEntry topo8 Schedule27Actual.entry

/-- Remapped classical post-processing layout preserving all 14 trial positions. -/
def layout : DecodeLayout :=
  remapBatchedLayout topo8 Schedule27Actual.entry Schedule27Actual.layout

/-- Certified realistic distributed resource bounds (`Track M` and `officialDistributedLimits`). -/
def bounds : DistributedBounds :=
  ⟨159375397, 160000000, 1004000000000, 635000000, 1570000000, 8, 1371, 172, 2, 9170000000⟩

/-- End-to-end formally verified **Track M** (`≤ 200` qubits/QPU, `≤ 8` comm ports/QPU)
distributed certificate for 8-QPU batched `Schedule27` on secp256k1. -/
theorem trackMediumCertificate :
    DistributedCertificate trackMediumLimits layout entry bounds :=
  schedule27_certificate_of_hub topo8 (0 : Fin 8) trackMediumLimits
    topo8_hubAssumptions rfl
    172 10800 635000000 1004000000000 9170000000 1570000000
    topo8_peakQubits
    owner8_pmReplayFixedTickEpr_le
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- End-to-end formally verified distributed certificate for 8-QPU batched `Schedule27`
under `officialDistributedLimits` (lifted directly from `trackMediumCertificate`). -/
theorem certificate :
    DistributedCertificate officialDistributedLimits layout entry bounds :=
  trackMediumCertificate.weakenLimits
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end
end ShorECDLP.Entrant.Schedule27Distributed
