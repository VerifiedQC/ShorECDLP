import ShorECDLP.Submission.Entrant.MainBase
import ShorECDLP.Submission.Entrant.SkyMath
import ShorECDLP.Submission.Entrant.YBlinding
import ShorECDLP.Submission.Entrant.PMFusedWalk

set_option Elab.async false

section MergePart_LowQPeripherals
namespace ShorECDLP.Entrant.LowQPeripherals
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlindingEndToEnd
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] exactRSub

/-! ## Section 1. Physical `Q = 1,355` Wire Map (`List.range 1355`, `q = 0`, `y = 1`) -/

def qWire : Wire := 0
def yWire : Wire := 1
def pointX : List Wire := List.range' 263 256
def pointY : List Wire := List.range' 580 256
def rootWire : Wire := 836
def guardWire : Wire := 837
def pathBank15 : List Wire := List.range' 838 15
def spare0 : Wire := 853
def spare1 : Wire := 854
def bitsW (k : Nat) : List Wire := List.range' 855 k
def signW (k : Nat) : Wire := 855 + k
def bankW (k : Nat) : List Wire := List.range' 855 (k + 1)

/-- 806 clean data/garbage wires inside `List.range 1355`, disjoint from `{0,1}`, `pointX`, `pointY`,
    `rootWire`, `guardWire`, `pathBank15`, and `bankW 17` (`855..872`). -/
def cleanData806 : List Wire :=
  List.range' 2 261 ++ List.range' 519 61 ++ [853, 854] ++ List.range' 873 482

/-- Full 823 clean ancilla wires inside `List.range 1355`, disjoint from `{0,1}`, `pointX`, `pointY`,
    and `bankW 17` (`855..872`). Matches `PMFusedWalk` (`822 + 1 = 823`) tightly! -/
def cleanPool823 : List Wire :=
  List.range' 2 261 ++ List.range' 519 61 ++ List.range' 836 19 ++ List.range' 873 482

def support1355 : List Wire := List.range 1355

theorem pointX_len : pointX.length = 256 := List.length_range'
theorem pointY_len : pointY.length = 256 := List.length_range'
theorem pathBank15_len : pathBank15.length = 15 := List.length_range'
theorem bitsW_len (k : Nat) : (bitsW k).length = k := List.length_range'
theorem bankW_len (k : Nat) : (bankW k).length = k + 1 := List.length_range'

theorem cleanData806_len : cleanData806.length = 806 := by
  simp [cleanData806]

theorem cleanPool823_len : cleanPool823.length = 823 := by
  simp [cleanPool823]

theorem mem_cleanData806_iff (w : Nat) :
    w ∈ cleanData806 ↔ (2 ≤ w ∧ w < 263) ∨ (519 ≤ w ∧ w < 580) ∨ w = 853 ∨ w = 854 ∨ (873 ≤ w ∧ w < 1355) := by
  simp only [cleanData806, List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with (((h | h) | (h | h)) | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inr (Or.inl (by omega)))
    · exact Or.inl (Or.inr (Or.inr (by omega)))
    · exact Or.inr ⟨by omega, by omega⟩

theorem mem_cleanPool823_iff (w : Nat) :
    w ∈ cleanPool823 ↔ (2 ≤ w ∧ w < 263) ∨ (519 ≤ w ∧ w < 580) ∨ (836 ≤ w ∧ w < 855) ∨ (873 ≤ w ∧ w < 1355) := by
  simp only [cleanPool823, List.mem_append, List.mem_range'_1]
  constructor
  · intro h
    rcases h with ((h | h) | h) | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · intro h
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr ⟨by omega, by omega⟩

theorem cleanData806_sub_cleanPool823 : cleanData806 ⊆ cleanPool823 := by
  intro w hw
  rw [mem_cleanData806_iff] at hw
  rw [mem_cleanPool823_iff]
  rcases hw with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr h))

theorem cleanPool823_sub_1355 : cleanPool823 ⊆ support1355 := by
  intro w hw
  rw [mem_cleanPool823_iff] at hw
  rw [support1355, List.mem_range]
  rcases hw with h | h | h | h <;> omega

theorem cleanData806_sub_1355 : cleanData806 ⊆ support1355 :=
  cleanData806_sub_cleanPool823.trans cleanPool823_sub_1355

theorem pointX_sub_1355 : pointX ⊆ support1355 := by
  intro w hw; rw [pointX, List.mem_range'_1] at hw; rw [support1355, List.mem_range]; omega

theorem pointY_sub_1355 : pointY ⊆ support1355 := by
  intro w hw; rw [pointY, List.mem_range'_1] at hw; rw [support1355, List.mem_range]; omega

theorem bankW17_sub_1355 : bankW 17 ⊆ support1355 := by
  intro w hw; rw [bankW, List.mem_range'_1] at hw; rw [support1355, List.mem_range]; omega

private theorem nodup_append_disj {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩

theorem cleanPool823_nodup : cleanPool823.Nodup := by
  unfold cleanPool823
  refine nodup_append_disj (nodup_append_disj (nodup_append_disj List.nodup_range' List.nodup_range' ?_) List.nodup_range' ?_) List.nodup_range' ?_
  · intro w h1 h2; simp only [List.mem_range'_1] at h1 h2; omega
  · intro w h1 h2; simp only [List.mem_append, List.mem_range'_1] at h1 h2; omega
  · intro w h1 h2; simp only [List.mem_append, List.mem_range'_1] at h1 h2; omega

theorem cleanData806_nodup : cleanData806.Nodup := by
  unfold cleanData806
  refine nodup_append_disj (nodup_append_disj (nodup_append_disj List.nodup_range' List.nodup_range' ?_) (by decide) ?_) List.nodup_range' ?_
  · intro (w : Nat) h1 h2; simp only [List.mem_range'_1] at h1 h2; omega
  · intro (w : Nat) h1 h2; simp only [List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at h1 h2; rcases h1 with h1 | h1 <;> rcases h2 with rfl | rfl <;> omega
  · intro (w : Nat) h1 h2; simp only [List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at h1 h2; rcases h1 with (h1 | h1) | (rfl | rfl) <;> omega

theorem xyPool_nodup : (pointX ++ pointY ++ cleanPool823).Nodup := by
  refine nodup_append_disj (nodup_append_disj List.nodup_range' List.nodup_range' ?_) cleanPool823_nodup ?_
  · intro w h1 h2; simp only [pointX, pointY, List.mem_range'_1] at h1 h2; omega
  · intro w h1 h2; rw [mem_cleanPool823_iff] at h2
    simp only [pointX, pointY, List.mem_append, List.mem_range'_1] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega

theorem qy_not_mem_xyPool : qWire ∉ pointX ++ pointY ++ cleanPool823 ∧ yWire ∉ pointX ++ pointY ++ cleanPool823 := by
  constructor <;> (
    intro hm
    simp only [List.mem_append, pointX, pointY, List.mem_range'_1, mem_cleanPool823_iff, qWire, yWire] at hm
    rcases hm with (h | h) | (h | h | h | h) <;> omega)

/-- Cleanliness invariant outside `pointX`, `pointY`, and `bankW 17` (`855..872`). -/
def CleanOutside1355 (bs : BasisState) : Prop :=
  ∀ w : Nat, ¬(263 ≤ w ∧ w < 519) → ¬(580 ≤ w ∧ w < 836) → ¬(855 ≤ w ∧ w < 873) → bs w = false

theorem cleanOutside_cleanPool823 {bs : BasisState} (hcl : CleanOutside1355 bs) :
    ∀ w ∈ cleanPool823, bs w = false := fun w hw => by
  rw [mem_cleanPool823_iff] at hw
  exact hcl w (by rcases hw with h | h | h | h <;> omega) (by rcases hw with h | h | h | h <;> omega) (by rcases hw with h | h | h | h <;> omega)

theorem cleanOutside_cleanData806 {bs : BasisState} (hcl : CleanOutside1355 bs) :
    ∀ w ∈ cleanData806, bs w = false := fun w hw =>
  cleanOutside_cleanPool823 hcl w (cleanData806_sub_cleanPool823 hw)

theorem cleanOutside_qy {bs : BasisState} (hcl : CleanOutside1355 bs) :
    bs qWire = false ∧ bs yWire = false :=
  ⟨hcl 0 (by decide) (by decide) (by decide), hcl 1 (by decide) (by decide) (by decide)⟩

/-- Helper: extracting disjoint slices from a `Nodup` list via `List.take` / `List.drop`. -/
theorem slice_mem {α : Type*} (l : List α) (a b : Nat) {x : α} (hx : x ∈ (l.drop a).take b) : x ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem slice_nodup {α : Type*} {l : List α} (hnd : l.Nodup) (a b : Nat) : ((l.drop a).take b).Nodup :=
  (hnd.sublist (List.drop_sublist a l)).sublist (List.take_sublist b _)

theorem slice_disjoint {α : Type*} {l : List α} (hnd : l.Nodup) {a b c d : Nat} (hbc : a + b ≤ c) :
    ((l.drop a).take b).Disjoint ((l.drop c).take d) := by
  rw [List.disjoint_left]
  intro x h1 h2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem h2
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hi hj
  simp only [List.getElem_take, List.getElem_drop] at he
  have heq : a + i = c + j := (List.Nodup.getElem_inj_iff hnd).mp he.symm
  omega

theorem slice_elem_not_mem {α : Type*} {l : List α} (hnd : l.Nodup) {a b k : Nat} (hk : k < l.length)
    (hout : k < a ∨ a + b ≤ k) : l[k] ∉ (l.drop a).take b := by
  intro hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hi
  simp only [List.getElem_take, List.getElem_drop] at he
  have heq : a + i = k := (List.Nodup.getElem_inj_iff hnd).mp he
  omega

theorem getElem_ne_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : l[i] ≠ l[j] :=
  fun e => hne ((List.Nodup.getElem_inj_iff hnd).mp e)

/-! ## Section 2. Low-Q Arithmetic Subcircuits (`lowQNegX`, `lowQSquare`, `lowQXRSub`, `lowQYRSub`, `lowQCondNegY`) -/

/-- Dedicated 256-bit loaded-constant register (`cleanData806.take 256`). -/
def cWord : List Wire := cleanData806.take 256
def cWordLo : List Wire := cWord.take 196
def cWordHi : List Wire := cWord.drop 196

theorem cWord_len : cWord.length = 256 := by simp [cWord, cleanData806_len]
theorem cWordLo_len : cWordLo.length = 196 := by simp [cWordLo, cWord_len]
theorem cWordHi_len : cWordHi.length = 60 := by simp [cWordHi, cWord_len]
theorem cWord_split : cWordLo ++ cWordHi = cWord := List.take_append_drop 196 cWord

/-- Layout for `lowQXRSub`: computes `pointX ← (cWord - pointX) mod p` (`766` Tof, `767` Meas). -/
def xRSubLayout : MeasuredCanonicalModLayout where
  src := cWord
  out := pointX
  high := cleanData806[512]'(by rw [cleanData806_len]; decide)
  carry := (cleanData806.drop 256).take 256
  cin := cleanData806[513]'(by rw [cleanData806_len]; decide)
  flag := cleanData806[514]'(by rw [cleanData806_len]; decide)

/-- Layout for `lowQYRSub`: computes `pointY ← (cWord - pointY) mod p` (`766` Tof, `767` Meas). -/
def yRSubLayout : MeasuredCanonicalModLayout where
  src := cWord
  out := pointY
  high := cleanData806[512]'(by rw [cleanData806_len]; decide)
  carry := (cleanData806.drop 256).take 256
  cin := cleanData806[513]'(by rw [cleanData806_len]; decide)
  flag := cleanData806[514]'(by rw [cleanData806_len]; decide)

def lowQXRSub : ECDSAAdd.Program := exactRSub xRSubLayout SquareReduction.c
def lowQYRSub : ECDSAAdd.Program := exactRSub yRSubLayout SquareReduction.c

/-- Layout for `lowQNegX`: uses clean zero `cWord` to compute `pointX ← (-pointX) mod p` (`766` Tof, `767` Meas). -/
def lowQNegX : ECDSAAdd.Program := lowQXRSub

theorem xRSubLayout_widths : xRSubLayout.Widths 256 :=
  ⟨cWord_len, pointX_len, by simp [xRSubLayout, cleanData806_len]⟩

theorem yRSubLayout_widths : yRSubLayout.Widths 256 :=
  ⟨cWord_len, pointY_len, by simp [yRSubLayout, cleanData806_len]⟩

private theorem rsub_clean_nodup :
    (cWord ++ ((cleanData806.drop 256).take 256) ++
      [cleanData806[512]'(by rw [cleanData806_len]; decide),
       cleanData806[513]'(by rw [cleanData806_len]; decide),
       cleanData806[514]'(by rw [cleanData806_len]; decide)]).Nodup := by
  have hnd := cleanData806_nodup
  have h1 : cWord.Nodup := by simpa [cWord] using slice_nodup hnd 0 256
  have h2 : ((cleanData806.drop 256).take 256).Nodup := slice_nodup hnd 256 256
  have hd12 : cWord.Disjoint ((cleanData806.drop 256).take 256) := by
    simpa [cWord] using slice_disjoint hnd (a := 0) (b := 256) (c := 256) (d := 256) (by decide)
  have h12 : (cWord ++ (cleanData806.drop 256).take 256).Nodup :=
    List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => List.disjoint_left.mp hd12 ha (hab ▸ hb)⟩
  have h512_513 : cleanData806[512]'(by rw [cleanData806_len]; decide) ≠
      cleanData806[513]'(by rw [cleanData806_len]; decide) :=
    getElem_ne_of_nodup hnd _ _ (by decide)
  have h512_514 : cleanData806[512]'(by rw [cleanData806_len]; decide) ≠
      cleanData806[514]'(by rw [cleanData806_len]; decide) :=
    getElem_ne_of_nodup hnd _ _ (by decide)
  have h513_514 : cleanData806[513]'(by rw [cleanData806_len]; decide) ≠
      cleanData806[514]'(by rw [cleanData806_len]; decide) :=
    getElem_ne_of_nodup hnd _ _ (by decide)
  have h3 : ([cleanData806[512]'(by rw [cleanData806_len]; decide),
      cleanData806[513]'(by rw [cleanData806_len]; decide),
      cleanData806[514]'(by rw [cleanData806_len]; decide)]).Nodup := by
    simp [h512_513, h512_514, h513_514]
  refine nodup_append_disj h12 h3 (fun x hx hm => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases List.mem_append.mp hx with hx | hx
  · rcases hm with rfl | rfl | rfl
    · exact slice_elem_not_mem hnd (a := 0) (b := 256) (k := 512) _ (by decide) (by simpa [cWord] using hx)
    · exact slice_elem_not_mem hnd (a := 0) (b := 256) (k := 513) _ (by decide) (by simpa [cWord] using hx)
    · exact slice_elem_not_mem hnd (a := 0) (b := 256) (k := 514) _ (by decide) (by simpa [cWord] using hx)
  · rcases hm with rfl | rfl | rfl
    · exact slice_elem_not_mem hnd (a := 256) (b := 256) (k := 512) _ (by decide) hx
    · exact slice_elem_not_mem hnd (a := 256) (b := 256) (k := 513) _ (by decide) hx
    · exact slice_elem_not_mem hnd (a := 256) (b := 256) (k := 514) _ (by decide) hx

theorem xRSubLayout_nodup : xRSubLayout.wires.Nodup := by
  have hcl := rsub_clean_nodup
  have hcnt := List.nodup_iff_count.mp hcl
  have hpx : pointX.Nodup := List.nodup_range'
  have hcntX := List.nodup_iff_count.mp hpx
  have hdisj : ∀ w ∈ pointX, w ∉ cWord ++ (cleanData806.drop 256).take 256 ++
      [cleanData806[512]'(by rw [cleanData806_len]; decide),
       cleanData806[513]'(by rw [cleanData806_len]; decide),
       cleanData806[514]'(by rw [cleanData806_len]; decide)] := fun w hw hm => by
    have hcd : w ∈ cleanData806 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (h | h) | (rfl | rfl | rfl)
      · exact List.mem_of_mem_take h
      · exact slice_mem cleanData806 256 256 h
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
    rw [mem_cleanData806_iff] at hcd; rw [pointX, List.mem_range'_1] at hw
    rcases hcd with h | h | h | h | h <;> omega
  apply List.nodup_iff_count.mpr; intro w
  have h1 := hcnt w; have h2 := hcntX w
  by_cases hwx : w ∈ pointX
  · have hz := List.count_eq_zero.mpr (hdisj w hwx)
    simp only [MeasuredCanonicalModLayout.wires, xRSubLayout, List.count_append, List.count_cons, List.count_nil] at hz ⊢; omega
  · have hzx : pointX.count w = 0 := List.count_eq_zero.mpr hwx
    simp only [MeasuredCanonicalModLayout.wires, xRSubLayout, List.count_append, List.count_cons, List.count_nil, hzx] at h1 ⊢; omega

theorem yRSubLayout_nodup : yRSubLayout.wires.Nodup := by
  have hcl := rsub_clean_nodup
  have hcnt := List.nodup_iff_count.mp hcl
  have hpy : pointY.Nodup := List.nodup_range'
  have hcntY := List.nodup_iff_count.mp hpy
  have hdisj : ∀ w ∈ pointY, w ∉ cWord ++ (cleanData806.drop 256).take 256 ++
      [cleanData806[512]'(by rw [cleanData806_len]; decide),
       cleanData806[513]'(by rw [cleanData806_len]; decide),
       cleanData806[514]'(by rw [cleanData806_len]; decide)] := fun w hw hm => by
    have hcd : w ∈ cleanData806 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (h | h) | (rfl | rfl | rfl)
      · exact List.mem_of_mem_take h
      · exact slice_mem cleanData806 256 256 h
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
    rw [mem_cleanData806_iff] at hcd; rw [pointY, List.mem_range'_1] at hw
    rcases hcd with h | h | h | h | h <;> omega
  apply List.nodup_iff_count.mpr; intro w
  have h1 := hcnt w; have h2 := hcntY w
  by_cases hwy : w ∈ pointY
  · have hz := List.count_eq_zero.mpr (hdisj w hwy)
    simp only [MeasuredCanonicalModLayout.wires, yRSubLayout, List.count_append, List.count_cons, List.count_nil] at hz ⊢; omega
  · have hzy : pointY.count w = 0 := List.count_eq_zero.mpr hwy
    simp only [MeasuredCanonicalModLayout.wires, yRSubLayout, List.count_append, List.count_cons, List.count_nil, hzy] at h1 ⊢; omega

theorem lowQXRSub_counts : ECDSAAdd.toffoliCount lowQXRSub = 766 ∧ ECDSAAdd.measurementCount lowQXRSub = 767 :=
  exactRSub_counts xRSubLayout 256 SquareReduction.c xRSubLayout_widths (by decide)

theorem lowQYRSub_counts : ECDSAAdd.toffoliCount lowQYRSub = 766 ∧ ECDSAAdd.measurementCount lowQYRSub = 767 :=
  exactRSub_counts yRSubLayout 256 SquareReduction.c yRSubLayout_widths (by decide)

theorem lowQXRSub_slots : ECDSAAdd.Challenge.gateSlots lowQXRSub ≤ 16933 :=
  exactRSub_slots xRSubLayout 256 SquareReduction.c xRSubLayout_widths

theorem lowQYRSub_slots : ECDSAAdd.Challenge.gateSlots lowQYRSub ≤ 16933 :=
  exactRSub_slots yRSubLayout 256 SquareReduction.c yRSubLayout_widths

theorem lowQXRSub_physical : GatePhysical lowQXRSub :=
  exactRSub_physical xRSubLayout SquareReduction.c xRSubLayout_nodup

theorem lowQYRSub_physical : GatePhysical lowQYRSub :=
  exactRSub_physical yRSubLayout SquareReduction.c yRSubLayout_nodup

theorem lowQXRSub_wires : ECDSAAdd.wires lowQXRSub ⊆ (pointX ++ cleanPool823).toFinset := by
  intro w hw
  have h := exactRSub_wires xRSubLayout SquareReduction.c hw
  simp only [MeasuredCanonicalModLayout.wires, xRSubLayout, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with ((h | h) | h) | (rfl | rfl | rfl)
  · exact Or.inr (cleanData806_sub_cleanPool823 (List.mem_of_mem_take h))
  · exact Or.inl h
  · exact Or.inr (cleanData806_sub_cleanPool823 (slice_mem cleanData806 256 256 h))
  · exact Or.inr (cleanData806_sub_cleanPool823 (List.getElem_mem _))
  · exact Or.inr (cleanData806_sub_cleanPool823 (List.getElem_mem _))
  · exact Or.inr (cleanData806_sub_cleanPool823 (List.getElem_mem _))

theorem lowQYRSub_wires : ECDSAAdd.wires lowQYRSub ⊆ (pointY ++ cleanPool823).toFinset := by
  intro w hw
  have h := exactRSub_wires yRSubLayout SquareReduction.c hw
  simp only [MeasuredCanonicalModLayout.wires, yRSubLayout, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with ((h | h) | h) | (rfl | rfl | rfl)
  · exact Or.inr (cleanData806_sub_cleanPool823 (List.mem_of_mem_take h))
  · exact Or.inl h
  · exact Or.inr (cleanData806_sub_cleanPool823 (slice_mem cleanData806 256 256 h))
  · exact Or.inr (cleanData806_sub_cleanPool823 (List.getElem_mem _))
  · exact Or.inr (cleanData806_sub_cleanPool823 (List.getElem_mem _))
  · exact Or.inr (cleanData806_sub_cleanPool823 (List.getElem_mem _))

private theorem p_add_sqC : ECDSAAdd.p + SquareReduction.c = 2 ^ 256 := by
  norm_num [ECDSAAdd.p, SquareReduction.c]

theorem lowQXRSub_correct (A X : ECDSAAdd.Fp) (s : ECDSAAdd.State) (ms : List Bool)
    (ha : ECDSAAdd.regValue cWord s.basis = A.val)
    (hx : ECDSAAdd.regValue pointX s.basis = X.val)
    (hcl : ∀ w ∈ cleanData806, w ∉ cWord → s.basis w = false) :
    (ECDSAAdd.run lowQXRSub ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointX (ECDSAAdd.run lowQXRSub ms s).basis = (A - X).val ∧
    ∀ q, q ∉ pointX → (ECDSAAdd.run lowQXRSub ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨by decide⟩
  have hres := exactRSub_correct xRSubLayout 256 SquareReduction.c ECDSAAdd.p xRSubLayout_widths xRSubLayout_nodup
    (by decide) p_add_sqC (by norm_num [SquareReduction.c]) A.val X.val A.val_lt X.val_lt s ms ha hx
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData806_nodup (a := 0) (b := 256) (k := 512) _ (by decide)))
    (fun q hq => hcl q (slice_mem cleanData806 256 256 hq) (fun hc =>
      List.disjoint_left.mp (slice_disjoint cleanData806_nodup (a := 0) (b := 256) (c := 256) (d := 256) (by decide))
        (by simpa [cWord] using hc) hq))
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData806_nodup (a := 0) (b := 256) (k := 513) _ (by decide)))
  refine ⟨hres.1, ?_, hres.2.2⟩
  have hout : ECDSAAdd.regValue pointX (ECDSAAdd.run lowQXRSub ms s).basis = (A.val + ECDSAAdd.p - X.val) % ECDSAAdd.p := hres.2.1
  rw [hout]
  have hcast : ((A.val + ECDSAAdd.p - X.val : Nat) : ECDSAAdd.Fp) = A - X := by
    rw [Nat.cast_sub (by have := X.val_lt; omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [← hcast, ZMod.val_natCast]

theorem lowQYRSub_correct (A Y : ECDSAAdd.Fp) (s : ECDSAAdd.State) (ms : List Bool)
    (ha : ECDSAAdd.regValue cWord s.basis = A.val)
    (hy : ECDSAAdd.regValue pointY s.basis = Y.val)
    (hcl : ∀ w ∈ cleanData806, w ∉ cWord → s.basis w = false) :
    (ECDSAAdd.run lowQYRSub ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointY (ECDSAAdd.run lowQYRSub ms s).basis = (A - Y).val ∧
    ∀ q, q ∉ pointY → (ECDSAAdd.run lowQYRSub ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨by decide⟩
  have hres := exactRSub_correct yRSubLayout 256 SquareReduction.c ECDSAAdd.p yRSubLayout_widths yRSubLayout_nodup
    (by decide) p_add_sqC (by norm_num [SquareReduction.c]) A.val Y.val A.val_lt Y.val_lt s ms ha hy
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData806_nodup (a := 0) (b := 256) (k := 512) _ (by decide)))
    (fun q hq => hcl q (slice_mem cleanData806 256 256 hq) (fun hc =>
      List.disjoint_left.mp (slice_disjoint cleanData806_nodup (a := 0) (b := 256) (c := 256) (d := 256) (by decide))
        (by simpa [cWord] using hc) hq))
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData806_nodup (a := 0) (b := 256) (k := 513) _ (by decide)))
  refine ⟨hres.1, ?_, hres.2.2⟩
  have hout : ECDSAAdd.regValue pointY (ECDSAAdd.run lowQYRSub ms s).basis = (A.val + ECDSAAdd.p - Y.val) % ECDSAAdd.p := hres.2.1
  rw [hout]
  have hcast : ((A.val + ECDSAAdd.p - Y.val : Nat) : ECDSAAdd.Fp) = A - Y := by
    rw [Nat.cast_sub (by have := Y.val_lt; omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [← hcast, ZMod.val_natCast]

theorem lowQNegX_correct (X : ECDSAAdd.Fp) (s : ECDSAAdd.State) (ms : List Bool)
    (hx : ECDSAAdd.regValue pointX s.basis = X.val)
    (hcl : ∀ w ∈ cleanPool823, s.basis w = false) :
    (ECDSAAdd.run lowQNegX ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointX (ECDSAAdd.run lowQNegX ms s).basis = (-X).val ∧
    ∀ q, q ∉ pointX → (ECDSAAdd.run lowQNegX ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨by decide⟩
  have hc0 : ECDSAAdd.regValue cWord s.basis = (0 : ECDSAAdd.Fp).val := by
    rw [ZMod.val_zero]
    exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw => hcl w (cleanData806_sub_cleanPool823 (List.mem_of_mem_take hw)))
  simpa only [zero_sub] using lowQXRSub_correct 0 X s ms hc0 hx (fun w hw _ => hcl w (cleanData806_sub_cleanPool823 hw))

attribute [local irreducible] lowQXRSub lowQYRSub

/-! ### `lowQSquare`: `(X, Y) ↦ (X + Y^2, Y)` inside `pointX ∪ pointY ∪ cleanPool823` (`101,434` Tof, `100,916` Meas) -/

def sqCtrl : Wire := cleanPool823[775]'(by rw [cleanPool823_len]; decide)

def sqLayout : CuccaroStreamedSquareWideLayout where
  core := {
    y := pointY
    out := pointX
    product := cleanPool823.take 258
    pad := (cleanPool823.drop 258).take 128
    work := (cleanPool823.drop 386).take 256
    productHigh := cleanPool823[768]'(by rw [cleanPool823_len]; decide)
    outHigh := cleanPool823[769]'(by rw [cleanPool823_len]; decide)
    workHigh := cleanPool823[770]'(by rw [cleanPool823_len]; decide)
    cin := cleanPool823[771]'(by rw [cleanPool823_len]; decide)
    normFlag := cleanPool823[772]'(by rw [cleanPool823_len]; decide)
    modFlag := cleanPool823[773]'(by rw [cleanPool823_len]; decide)
    sumCarry := cleanPool823[774]'(by rw [cleanPool823_len]; decide)
  }
  overflowPad := (cleanPool823.drop 642).take 126

def lowQSquare : ECDSAAdd.Program :=
  lowQNegX ++ [ECDSAAdd.Instr.X sqCtrl] ++ sqLayout.measuredProgram sqCtrl ++ [ECDSAAdd.Instr.X sqCtrl] ++ lowQNegX

theorem sqLayout_widths : sqLayout.Widths :=
  ⟨⟨pointY_len, pointX_len, by simp [sqLayout, cleanPool823_len],
    by simp [sqLayout, cleanPool823_len], by simp [sqLayout, cleanPool823_len]⟩,
   by simp [sqLayout, cleanPool823_len]⟩

theorem sqLayout_ctrl_nodup : (sqCtrl :: sqLayout.wires).Nodup := by
  -- Every wire of `sqLayout` is either in `pointY`, `pointX`, or a distinct index `< 776` of `cleanPool823`!
  have hnd := cleanPool823_nodup
  have hxy := xyPool_nodup
  -- Build a `Nodup` list of the 776 clean wires in exact slice order:
  have hclean776 :
      (sqCtrl :: (cleanPool823.take 258) ++ ((cleanPool823.drop 258).take 128) ++
        ((cleanPool823.drop 386).take 256) ++ ((cleanPool823.drop 642).take 126) ++
        [cleanPool823[768]'(by rw [cleanPool823_len]; decide),
         cleanPool823[769]'(by rw [cleanPool823_len]; decide),
         cleanPool823[770]'(by rw [cleanPool823_len]; decide),
         cleanPool823[771]'(by rw [cleanPool823_len]; decide),
         cleanPool823[772]'(by rw [cleanPool823_len]; decide),
         cleanPool823[773]'(by rw [cleanPool823_len]; decide),
         cleanPool823[774]'(by rw [cleanPool823_len]; decide)]).Nodup := by
    have hcat :
        (cleanPool823.take 258) ++ ((cleanPool823.drop 258).take 128) ++
        ((cleanPool823.drop 386).take 256) ++ ((cleanPool823.drop 642).take 126) =
        cleanPool823.take 768 := by
      have h1 : (cleanPool823.take 258) ++ ((cleanPool823.drop 258).take 128) = cleanPool823.take 386 := by
        rw [← List.take_add]
      have h2 : (cleanPool823.take 386) ++ ((cleanPool823.drop 386).take 256) = cleanPool823.take 642 := by
        rw [← List.take_add]
      have h3 : (cleanPool823.take 642) ++ ((cleanPool823.drop 642).take 126) = cleanPool823.take 768 := by
        rw [← List.take_add]
      rw [h1, h2, h3]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append]
    change (sqCtrl :: ((cleanPool823.take 258) ++ ((cleanPool823.drop 258).take 128) ++
        ((cleanPool823.drop 386).take 256) ++ ((cleanPool823.drop 642).take 126)) ++
        [cleanPool823[768]'(by rw [cleanPool823_len]; decide),
         cleanPool823[769]'(by rw [cleanPool823_len]; decide),
         cleanPool823[770]'(by rw [cleanPool823_len]; decide),
         cleanPool823[771]'(by rw [cleanPool823_len]; decide),
         cleanPool823[772]'(by rw [cleanPool823_len]; decide),
         cleanPool823[773]'(by rw [cleanPool823_len]; decide),
         cleanPool823[774]'(by rw [cleanPool823_len]; decide)]).Nodup
    rw [hcat]
    have h768 : (cleanPool823.take 768).Nodup := hnd.sublist (List.take_sublist 768 _)
    have htail : (sqCtrl :: [cleanPool823[768]'(by rw [cleanPool823_len]; decide),
         cleanPool823[769]'(by rw [cleanPool823_len]; decide),
         cleanPool823[770]'(by rw [cleanPool823_len]; decide),
         cleanPool823[771]'(by rw [cleanPool823_len]; decide),
         cleanPool823[772]'(by rw [cleanPool823_len]; decide),
         cleanPool823[773]'(by rw [cleanPool823_len]; decide),
         cleanPool823[774]'(by rw [cleanPool823_len]; decide)]).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, sqCtrl, List.nodup_nil, and_true]
      refine ⟨⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              getElem_ne_of_nodup hnd _ _ (by decide)⟩
    have hdisj : ∀ w ∈ sqCtrl :: [cleanPool823[768]'(by rw [cleanPool823_len]; decide),
         cleanPool823[769]'(by rw [cleanPool823_len]; decide),
         cleanPool823[770]'(by rw [cleanPool823_len]; decide),
         cleanPool823[771]'(by rw [cleanPool823_len]; decide),
         cleanPool823[772]'(by rw [cleanPool823_len]; decide),
         cleanPool823[773]'(by rw [cleanPool823_len]; decide),
         cleanPool823[774]'(by rw [cleanPool823_len]; decide)], w ∉ cleanPool823.take 768 := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, sqCtrl] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact by simpa using slice_elem_not_mem hnd (a := 0) (b := 768) _ (by decide)
    have hcomb := nodup_append_disj htail h768 hdisj
    have hcnt := List.nodup_iff_count.mp hcomb
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hcnt_cl := List.nodup_iff_count.mp hclean776
  have hxy_nd : (pointY ++ pointX).Nodup := by
    have hcnt := List.nodup_iff_count.mp hxy
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_append] at this ⊢; omega
  have hcnt_xy := List.nodup_iff_count.mp hxy_nd
  have hdisj_xy : ∀ w ∈ pointY ++ pointX,
      w ∉ sqCtrl :: (cleanPool823.take 258) ++ ((cleanPool823.drop 258).take 128) ++
        ((cleanPool823.drop 386).take 256) ++ ((cleanPool823.drop 642).take 126) ++
        [cleanPool823[768]'(by rw [cleanPool823_len]; decide),
         cleanPool823[769]'(by rw [cleanPool823_len]; decide),
         cleanPool823[770]'(by rw [cleanPool823_len]; decide),
         cleanPool823[771]'(by rw [cleanPool823_len]; decide),
         cleanPool823[772]'(by rw [cleanPool823_len]; decide),
         cleanPool823[773]'(by rw [cleanPool823_len]; decide),
         cleanPool823[774]'(by rw [cleanPool823_len]; decide)] := fun w hw hm => by
    have hp : w ∈ cleanPool823 := by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, sqCtrl] at hm
      rcases hm with ((((rfl | h) | h) | h) | h) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact List.getElem_mem _
      · exact List.mem_of_mem_take h
      · exact slice_mem cleanPool823 258 128 h
      · exact slice_mem cleanPool823 386 256 h
      · exact slice_mem cleanPool823 642 126 h
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
    rw [mem_cleanPool823_iff] at hp
    simp only [List.mem_append, pointX, pointY, List.mem_range'_1] at hw
    rcases hw with hw | hw <;> rcases hp with hp | hp | hp | hp <;> omega
  apply List.nodup_iff_count.mpr; intro w
  have h1 := hcnt_cl w; have h2 := hcnt_xy w
  by_cases hw : w ∈ pointY ++ pointX
  · have hz := List.count_eq_zero.mpr (hdisj_xy w hw)
    simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, sqLayout,
      List.count_cons, List.count_append, List.count_nil] at hz h2 ⊢; omega
  · have hz := List.count_eq_zero.mpr hw
    simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, sqLayout,
      List.count_cons, List.count_append, List.count_nil] at hz h1 ⊢; omega

theorem lowQSquare_counts :
    ECDSAAdd.toffoliCount lowQSquare = 101434 ∧ ECDSAAdd.measurementCount lowQSquare = 100916 := by
  have hsq := sqLayout.measuredProgram_counts sqLayout_widths sqCtrl
  have hnx := lowQXRSub_counts
  have hx : ECDSAAdd.toffoliCount [ECDSAAdd.Instr.X sqCtrl] = 0 ∧ ECDSAAdd.measurementCount [ECDSAAdd.Instr.X sqCtrl] = 0 := ⟨rfl, rfl⟩
  rw [lowQSquare, lowQNegX]
  simp only [ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    hsq.1, hsq.2, hnx.1, hnx.2, hx.1, hx.2]
  exact ⟨trivial, trivial⟩

theorem lowQSquare_slots : ECDSAAdd.Challenge.gateSlots lowQSquare ≤ 5035000 := by
  have hsq := measuredProgram_gateSlots_le sqLayout sqLayout_widths sqCtrl
  have hnx := lowQXRSub_slots
  have hx : ECDSAAdd.Challenge.gateSlots [ECDSAAdd.Instr.X sqCtrl] = 1 := rfl
  simp only [lowQSquare, lowQNegX, ECDSAAdd.Challenge.gateSlots_append, hx]
  omega

theorem lowQSquare_physical : GatePhysical lowQSquare := by
  have hsq := sqLayout.measuredProgram_physical sqLayout_widths sqCtrl sqLayout_ctrl_nodup
  have hx : GatePhysical [ECDSAAdd.Instr.X sqCtrl] := fun i hi => by simp at hi; subst hi; trivial
  simp only [lowQSquare, lowQNegX, gatePhysical_append]
  exact ⟨⟨⟨⟨lowQXRSub_physical, hx⟩, hsq⟩, hx⟩, lowQXRSub_physical⟩

theorem lowQSquare_wires : ECDSAAdd.wires lowQSquare ⊆ (pointX ++ pointY ++ cleanPool823).toFinset := by
  have hnd : sqLayout.wires.Nodup := (List.nodup_cons.mp sqLayout_ctrl_nodup).2
  have hsq_w := sqLayout.measuredProgram_support sqLayout_widths hnd sqCtrl
  have hsq_sub : (sqCtrl :: sqLayout.wires).toFinset ⊆ (pointX ++ pointY ++ cleanPool823).toFinset := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_cons, CuccaroStreamedSquareWideLayout.wires,
      CuccaroStreamedSquareLayout.wires, sqLayout, List.mem_append, List.not_mem_nil, or_false, sqCtrl] at hw ⊢
    rcases hw with rfl | ((((((h | h) | h) | h) | h) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | h)
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (List.mem_of_mem_take h)
    · exact Or.inr (slice_mem cleanPool823 258 128 h)
    · exact Or.inr (slice_mem cleanPool823 386 256 h)
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inr (List.getElem_mem _)
    · exact Or.inr (slice_mem cleanPool823 642 126 h)
  have hnx_sub : ECDSAAdd.wires lowQNegX ⊆ (pointX ++ pointY ++ cleanPool823).toFinset := by
    intro w hw
    have h := lowQXRSub_wires hw
    simp only [List.mem_toFinset, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hx_sub : ECDSAAdd.wires [ECDSAAdd.Instr.X sqCtrl] ⊆ (pointX ++ pointY ++ cleanPool823).toFinset := by
    intro w hw; simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hw; subst hw
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.getElem_mem _))
  simp only [lowQSquare, ECDSAAdd.wires_append]
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
    hnx_sub hx_sub) (hsq_w.trans hsq_sub)) hx_sub) hnx_sub

private theorem sq_p_eq : SquareReduction.p = ECDSAAdd.p := by
  norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c, ECDSAAdd.p]

private theorem run_X_wire (a : Wire) (m : List Bool) (s : ECDSAAdd.State) :
    (ECDSAAdd.run [ECDSAAdd.Instr.X a] m s).phase = s.phase ∧
    (ECDSAAdd.run [ECDSAAdd.Instr.X a] m s).basis a = !s.basis a ∧
    ∀ q, q ≠ a → (ECDSAAdd.run [ECDSAAdd.Instr.X a] m s).basis q = s.basis q := by
  simp only [ECDSAAdd.run, ECDSAAdd.writeBit]
  exact ⟨trivial, by simp, fun q hq => by simp [hq]⟩

attribute [local irreducible] CuccaroStreamedSquareWideLayout.measuredProgram lowQNegX

theorem lowQSquare_correct (X Y : ECDSAAdd.Fp) (s : ECDSAAdd.State) (ms : List Bool)
    (hx : ECDSAAdd.regValue pointX s.basis = X.val)
    (hy : ECDSAAdd.regValue pointY s.basis = Y.val)
    (hcl : ∀ w ∈ cleanPool823, s.basis w = false) :
    (ECDSAAdd.run lowQSquare ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointX (ECDSAAdd.run lowQSquare ms s).basis = (X + Y * Y).val ∧
    ∀ q, q ∉ pointX → (ECDSAAdd.run lowQSquare ms s).basis q = s.basis q := by
  have hp_pos : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt hp_pos⟩
  have hsplit (p q : ECDSAAdd.Program) (r : List Bool) (st : ECDSAAdd.State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
    ⟨_, _, ECDSAAdd.run_append p q r st⟩
  have hpx_disj_py : ∀ w ∈ pointY, w ∉ pointX := fun w hw hx => by
    simp only [pointX, pointY, List.mem_range'_1] at hw hx; omega
  have hpx_disj_cl : ∀ w ∈ cleanPool823, w ∉ pointX := fun w hw hx => by
    rw [mem_cleanPool823_iff] at hw; rw [pointX, List.mem_range'_1] at hx
    rcases hw with hw | hw | hw | hw <;> omega
  have hctrl_ne_px : sqCtrl ∉ pointX := hpx_disj_cl sqCtrl (List.getElem_mem _)
  have hctrl_ne_py : sqCtrl ∉ pointY := fun hm => by
    have h1 := List.getElem_mem (l := cleanPool823) (n := 775) (by rw [cleanPool823_len]; decide)
    rw [mem_cleanPool823_iff] at h1; dsimp only [sqCtrl] at hm; rw [pointY, List.mem_range'_1] at hm
    rcases h1 with h1 | h1 | h1 | h1 <;> omega
  rw [lowQSquare]
  obtain ⟨m1234, m5, h'⟩ := hsplit _ _ ms s; rw [h']; clear h'
  obtain ⟨m123, m4, h'⟩ := hsplit _ _ m1234 s; rw [h']; clear h'
  obtain ⟨m12, m3, h'⟩ := hsplit _ _ m123 s; rw [h']; clear h'
  obtain ⟨m1, m2, h'⟩ := hsplit _ _ m12 s; rw [h']; clear h'
  have h1 := lowQNegX_correct X s m1 hx hcl
  obtain ⟨s1, hs1⟩ : ∃ st, ECDSAAdd.run lowQNegX m1 s = st := ⟨_, rfl⟩
  rw [hs1] at h1 ⊢
  have h2 := run_X_wire sqCtrl m2 s1
  obtain ⟨s2, hs2⟩ : ∃ st, ECDSAAdd.run [ECDSAAdd.Instr.X sqCtrl] m2 s1 = st := ⟨_, rfl⟩
  rw [hs2] at h2 ⊢
  have hs2_x : ECDSAAdd.regValue pointX s2.basis = (-X).val :=
    (ECDSAAdd.Arithmetic.regValue_congr pointX _ _ (fun q hq => h2.2.2 q (fun e => hctrl_ne_px (e ▸ hq)))).trans h1.2.1
  have hs2_y : ECDSAAdd.regValue pointY s2.basis = Y.val :=
    (ECDSAAdd.Arithmetic.regValue_congr pointY _ _ (fun q hq =>
      (h2.2.2 q (fun e => hctrl_ne_py (e ▸ hq))).trans (h1.2.2 q (hpx_disj_py q hq)))).trans hy
  have hs2_ctrl : s2.basis sqCtrl = true := by
    rw [h2.2.1, h1.2.2 sqCtrl hctrl_ne_px, hcl sqCtrl (List.getElem_mem _)]; rfl
  have hs2_cl (w : Wire) (hw : w ∈ cleanPool823) (hne : w ≠ sqCtrl) : s2.basis w = false :=
    (h2.2.2 w hne).trans ((h1.2.2 w (hpx_disj_cl w hw)).trans (hcl w hw))
  have hne_c (k : Nat) (hk : k < 775) : cleanPool823[k]'(by rw [cleanPool823_len]; omega) ≠ sqCtrl :=
    getElem_ne_of_nodup cleanPool823_nodup _ _ (by omega)
  have hne_sl (a b : Nat) (hab : a + b ≤ 775) (w : Wire) (hw : w ∈ (cleanPool823.drop a).take b) : w ≠ sqCtrl :=
    fun e => slice_elem_not_mem cleanPool823_nodup (a := a) (b := b) (k := 775) _ (by omega) (e ▸ hw)
  have hs2_prod : ECDSAAdd.regValue sqLayout.core.product s2.basis = 0 :=
    (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw => hs2_cl w (List.mem_of_mem_take hw)
      (hne_sl 0 258 (by decide) w (by simpa using hw)))
  have hs2_pc : sqLayout.PairClean s2.basis := {
    pad := (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw => by
      simp only [CuccaroStreamedSquareWideLayout.foldPad, sqLayout, List.mem_append] at hw
      rcases hw with hw | hw
      · exact hs2_cl w (slice_mem cleanPool823 258 128 hw) (hne_sl 258 128 (by decide) w hw)
      · exact hs2_cl w (slice_mem cleanPool823 642 126 hw) (hne_sl 642 126 (by decide) w hw))
    work := (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw =>
      hs2_cl w (slice_mem cleanPool823 386 256 hw) (hne_sl 386 256 (by decide) w hw))
    productHigh := hs2_cl _ (List.getElem_mem _) (hne_c 768 (by decide))
    outHigh := hs2_cl _ (List.getElem_mem _) (hne_c 769 (by decide))
    workHigh := hs2_cl _ (List.getElem_mem _) (hne_c 770 (by decide))
    cin := hs2_cl _ (List.getElem_mem _) (hne_c 771 (by decide))
    normFlag := hs2_cl _ (List.getElem_mem _) (hne_c 772 (by decide))
    modFlag := hs2_cl _ (List.getElem_mem _) (hne_c 773 (by decide))
  }
  have h3 := sqLayout.measuredProgram_correct sqLayout_widths sqCtrl sqLayout_ctrl_nodup Y.val (-X).val
    (by rw [sq_p_eq]; exact (-X).val_lt) s2 m3 hs2_y hs2_x hs2_prod
    (hs2_cl _ (List.getElem_mem _) (hne_c 774 (by decide))) hs2_pc
  obtain ⟨s3, hs3⟩ : ∃ st, ECDSAAdd.run (sqLayout.measuredProgram sqCtrl) m3 s2 = st := ⟨_, rfl⟩
  rw [hs3] at h3 ⊢
  have hsq_out : sqLayout.core.out = pointX := rfl
  have h3_out : ECDSAAdd.regValue pointX s3.basis =
      ((-X).val + SquareReduction.p - (if s2.basis sqCtrl = true then Y.val ^ 2 else 0) % SquareReduction.p) % SquareReduction.p := by
    rw [← hsq_out]; exact h3.2.1
  have h3_rest : ∀ q, q ∉ pointX → s3.basis q = s2.basis q := by
    rw [← hsq_out]; exact h3.2.2
  have h4 := run_X_wire sqCtrl m4 s3
  obtain ⟨s4, hs4⟩ : ∃ st, ECDSAAdd.run [ECDSAAdd.Instr.X sqCtrl] m4 s3 = st := ⟨_, rfl⟩
  rw [hs4] at h4 ⊢
  have hs4_out (q : Wire) (hq : q ∉ pointX) : s4.basis q = s.basis q := by
    by_cases hqc : q = sqCtrl
    · subst hqc; rw [h4.2.1, h3_rest sqCtrl hctrl_ne_px, hs2_ctrl, hcl sqCtrl (List.getElem_mem _)]; rfl
    · exact (h4.2.2 q hqc).trans ((h3_rest q hq).trans ((h2.2.2 q hqc).trans (h1.2.2 q hq)))
  have hs4_x : ECDSAAdd.regValue pointX s4.basis = (-X - Y * Y).val := by
    rw [ECDSAAdd.Arithmetic.regValue_congr pointX _ _ (fun q hq => h4.2.2 q (fun e => hctrl_ne_px (e ▸ hq))),
        h3_out, hs2_ctrl, if_pos rfl, sq_p_eq]
    have hlt : Y.val ^ 2 % ECDSAAdd.p < ECDSAAdd.p := Nat.mod_lt _ hp_pos
    have hcast : ((((-X).val + ECDSAAdd.p - Y.val ^ 2 % ECDSAAdd.p : Nat) : ECDSAAdd.Fp)) = -X - Y * Y := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val,
          ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, sq]; ring
    rw [← hcast, ZMod.val_natCast]
  have h5 := lowQNegX_correct (-X - Y * Y) s4 m5 hs4_x (fun w hw => (hs4_out w (hpx_disj_cl w hw)).trans (hcl w hw))
  refine ⟨h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1))), ?_, fun q hq => (h5.2.2 q hq).trans (hs4_out q hq)⟩
  rw [h5.2.1]; exact congrArg ZMod.val (by ring)

/-! ### `lowQCondNegY`: conditional modular negation of `pointY` on `ctrl` (`255` Tof, `255` Meas) -/

def negYLayout1355 : CompactRecoveryNegateLayout where
  word := pointY
  work := List.range' 2 256
  cin := 258
  zero := 259

def lowQCondNegY (ctrl : Wire) : ECDSAAdd.Program :=
  negYLayout1355.reflection ctrl (ECDSAAdd.p + 1)

theorem negYLayout1355_nodup {ctrl : Nat} (hctrl : 855 ≤ ctrl ∧ ctrl < 873) :
    (negYLayout1355.wires ctrl).Nodup := by
  simp only [CompactRecoveryNegateLayout.wires, negYLayout1355, pointY]
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, List.mem_range'_1, not_or]
  refine ⟨⟨show ctrl ≠ 258 by omega, show ctrl ≠ 259 by omega,
           by omega, by omega⟩,
          ⟨by decide, by omega, by omega⟩, ⟨by omega, by omega⟩,
          List.nodup_range', List.nodup_range', fun a ha b hb hab => by subst hab; omega⟩

theorem lowQCondNegY_counts (ctrl : Wire) :
    ECDSAAdd.toffoliCount (lowQCondNegY ctrl) = 255 ∧ ECDSAAdd.measurementCount (lowQCondNegY ctrl) = 255 := by
  have h := negYLayout1355.reflection_counts ctrl (ECDSAAdd.p + 1)
    (by simp [negYLayout1355, pointY_len]) (by simp [negYLayout1355, pointY_len])
  simpa [lowQCondNegY, negYLayout1355, pointY_len] using h

theorem lowQCondNegY_slots (ctrl : Wire) :
    ECDSAAdd.Challenge.gateSlots (lowQCondNegY ctrl) ≤ 25000 := by
  have h1 := ECDSAAdd.Baselines.maskedConstant_gateSlots_le ctrl negYLayout1355.word (2 ^ negYLayout1355.word.length - 1)
  have h2 := ECDSAAdd.Baselines.mappedConst_gateSlots_le (some ctrl) negYLayout1355.word negYLayout1355.carries negYLayout1355.cin (ECDSAAdd.p + 1)
  have hle : ECDSAAdd.Challenge.gateSlots (lowQCondNegY ctrl) ≤ 18 * negYLayout1355.word.length := by
    simp only [lowQCondNegY, CompactRecoveryNegateLayout.reflection, CompactRecoveryNegateLayout.complement,
      CompactRecoveryNegateLayout.add, ECDSAAdd.Challenge.gateSlots_append]
    omega
  have hl : negYLayout1355.word.length = 256 := pointY_len
  rw [hl] at hle; omega

attribute [local irreducible] CompactRecoveryNegateLayout.reflection

theorem lowQCondNegY_physical {ctrl : Wire} (hctrl : 855 ≤ ctrl ∧ ctrl < 873) :
    GatePhysical (lowQCondNegY ctrl) :=
  negYLayout1355.reflection_physical ctrl (ECDSAAdd.p + 1) (negYLayout1355_nodup hctrl)

theorem lowQCondNegY_wires {ctrl : Wire} (hctrl : 855 ≤ ctrl ∧ ctrl < 873) :
    ECDSAAdd.wires (lowQCondNegY ctrl) ⊆ (ctrl :: (pointY ++ cleanPool823)).toFinset := by
  intro w hw
  have h := negYLayout1355.reflection_support ctrl (ECDSAAdd.p + 1) hw
  simp only [CompactRecoveryNegateLayout.wires, negYLayout1355, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_range'_1] at h ⊢
  rcases h with rfl | rfl | rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ((mem_cleanPool823_iff 258).mpr (Or.inl ⟨by decide, by decide⟩)))
  · exact Or.inr (Or.inr ((mem_cleanPool823_iff 259).mpr (Or.inl ⟨by decide, by decide⟩)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((mem_cleanPool823_iff w).mpr (Or.inl ⟨by omega, by omega⟩)))

theorem lowQCondNegY_correct {ctrl : Wire} (hctrl : 855 ≤ ctrl ∧ ctrl < 873)
    (Y : ECDSAAdd.Fp) (hYnz : Y ≠ 0) (s : ECDSAAdd.State) (ms : List Bool)
    (hy : ECDSAAdd.regValue pointY s.basis = Y.val)
    (hcl : ∀ w ∈ cleanPool823, s.basis w = false) :
    (ECDSAAdd.run (lowQCondNegY ctrl) ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointY (ECDSAAdd.run (lowQCondNegY ctrl) ms s).basis = (if s.basis ctrl then -Y else Y).val ∧
    ∀ q, q ∉ pointY → (ECDSAAdd.run (lowQCondNegY ctrl) ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨by decide⟩
  have hYpos : 0 < Y.val := Nat.pos_of_ne_zero (fun h0 => hYnz (by rw [← ZMod.natCast_zmod_val Y, h0, Nat.cast_zero]))
  have hYlt : Y.val < ECDSAAdd.p + 1 := Nat.lt_succ_of_lt Y.val_lt
  have hres := negYLayout1355.reflection_correct ctrl (negYLayout1355_nodup hctrl)
    (by simp [negYLayout1355, pointY_len]) (by simp [negYLayout1355, pointY_len])
    (ECDSAAdd.p + 1) Y.val (by norm_num [ECDSAAdd.p, negYLayout1355, pointY_len]) hYlt s ms hy
    ((ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw => by
      simp only [negYLayout1355, List.mem_range'_1] at hw
      exact hcl w ((mem_cleanPool823_iff w).mpr (Or.inl ⟨by omega, by omega⟩))))
    (hcl 258 ((mem_cleanPool823_iff 258).mpr (Or.inl ⟨by decide, by decide⟩)))
    (hcl 259 ((mem_cleanPool823_iff 259).mpr (Or.inl ⟨by decide, by decide⟩)))
  refine ⟨hres.1, ?_, hres.2.2⟩
  have hout : ECDSAAdd.regValue pointY (ECDSAAdd.run (lowQCondNegY ctrl) ms s).basis =
      (if s.basis ctrl = true then (ECDSAAdd.p + 1) - 1 - Y.val else Y.val) := hres.2.1
  rw [hout]
  cases s.basis ctrl
  · rfl
  · simp only [↓reduceIte, Nat.add_sub_cancel]
    have hneg : (-Y).val = ECDSAAdd.p - Y.val := by
      have hcast : ((ECDSAAdd.p - Y.val : Nat) : ECDSAAdd.Fp) = -Y := by
        rw [Nat.cast_sub (le_of_lt Y.val_lt), ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    exact hneg.symm

/-! ## Section 3. Root-Explicit SelectSwap (`SS2R`, `SS3R`) & 256-bit `load256` (`3 * 2^(k-3) + 1,006` Tof) -/

open ShorECDLP.Entrant.WideBank8.Fast16 ShorECDLP.Entrant.WideBank8.Fast16.FastSite
open WEX

private theorem portTargets_app {n : Nat} (a b : List (LookupPort n)) :
    portTargets (a ++ b) = portTargets a ++ portTargets b := List.map_append

def clearData {n : Nat} (ps : List (LookupPort n)) : List (MeasuredClear.ClearPort n) :=
  ps.map fun p => ⟨p.ref, p.value, p.target⟩

@[simp] theorem clearData_targets {n : Nat} (ps : List (LookupPort n)) :
    (clearData ps).map MeasuredClear.ClearPort.target = portTargets ps := by
  simp [clearData, portTargets, List.map_map, Function.comp_def]

@[simp] theorem portMask_cons {n : Nat} (read : ConstantBit n → Bool) (p : LookupPort n) (ps : List (LookupPort n)) (a : Nat) :
    portMask read (p :: ps) a = if read (p.ref a) = p.value then p.target :: portMask read ps a else portMask read ps a := by
  by_cases h : read (p.ref a) = p.value <;> simp [portMask, portTargets, tableBitsMask, h]

theorem port_selected {n : Nat} (read : ConstantBit n → Bool) (ps : List (LookupPort n)) (a : Nat)
    (hn : (portTargets ps).Nodup) (p : LookupPort n) (hp : p ∈ ps) :
    decide (p.target ∈ portMask read ps a) = decide (read (p.ref a) = p.value) := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    have hnd : q.target ∉ portTargets qs ∧ (portTargets qs).Nodup := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hp with he | hp
    · subst p
      have hout : q.target ∉ portMask read qs a := fun h => hnd.1 (tableBitsMask_subset _ _ h)
      by_cases h : read (q.ref a) = q.value <;> simp [h, hout]
    · have hne : p.target ≠ q.target := by
        intro he; apply hnd.1; exact he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hi := ih hnd.2 hp
      by_cases h : read (q.ref a) = q.value <;> simpa [h, hne] using hi

/-- Root-explicit 2-bit SelectSwap load + swap gadget (4 banks: targets + `g1, g2, g3`). -/
structure SS2R (n : Nat) where
  root : Wire
  bits : List Wire
  paths : List Wire
  selBits : List Wire
  selPaths : List Wire
  guard : Wire
  ports : List (LookupPort n)
  g1 : List Wire
  g2 : List Wire
  g3 : List Wire

namespace SS2R
variable {n : Nat} (f : SS2R n)

def garb : List Wire := f.g1 ++ f.g2 ++ f.g3
def rowOf1 (a : Nat) : Nat := 4 * (a / 4) + (1 - a % 2)
def rowOf2 (a : Nat) : Nat := 4 * (a / 4) + 2 * (1 - a / 2 % 2) + a % 2
def rowOf3 (a : Nat) : Nat := 4 * (a / 4) + 3 - a % 2

def selPorts : List (LookupPort n) :=
  f.ports.map (fun p => ⟨fun h => p.ref (4 * h), p.value, p.target⟩) ++
  regPorts (fun h => 4 * h + 1) f.ports f.g1 ++
  regPorts (fun h => 4 * h + 2) f.ports f.g2 ++
  regPorts (fun h => 4 * h + 3) f.ports f.g3

def garbPorts : List (LookupPort n) :=
  regPorts rowOf1 f.ports f.g1 ++
  regPorts rowOf2 f.ports f.g2 ++
  regPorts rowOf3 f.ports f.g3

def swapNet : ECDSAAdd.Program :=
  swapLayer 855 (portTargets f.ports) f.g1 ++
  swapLayer 855 f.g2 f.g3 ++
  swapLayer 856 (portTargets f.ports) f.g2

def selCode : WCode n := [.lookup (some f.guard) f.selPorts]

def loadProg (start : Nat) : Straight n start (start + codeRecords f.selBits f.selPaths f.root f.selCode) :=
  castFinish (by omega)
    ((compile f.selBits f.selPaths f.root f.selCode start).append
      (literalFixed f.swapNet 0 ((literal_meas (n := n) _).trans (by
        simp [swapNet, ECDSAAdd.measurementCount_append, swapLayer_meas]))
        (start + codeRecords f.selBits f.selPaths f.root f.selCode)))

def loadSource (read : ConstantBit n → Bool) : AdaptiveCircuit :=
  (source read f.selBits f.selPaths f.root f.selCode).seq (literalSource f.swapNet)

structure Geo : Prop where
  bitsEq : f.bits = 855 :: 856 :: f.selBits
  pathsSub : ∀ w ∈ f.selPaths, w ∈ f.paths
  selLen : f.selPaths.length = f.selBits.length
  selNodup : (f.guard :: f.selBits ++ f.selPaths).Nodup
  selDisj : List.Disjoint (f.root :: f.guard :: f.selBits ++ f.selPaths) (portTargets f.ports ++ f.garb)
  len1 : f.g1.length = f.ports.length
  len2 : f.g2.length = f.ports.length
  len3 : f.g3.length = f.ports.length
  nodup : (portTargets f.ports ++ f.garb).Nodup
  n855 : (855 : Wire) ∉ portTargets f.ports ++ f.garb
  n856 : (856 : Wire) ∉ portTargets f.ports ++ f.garb

theorem selPorts_targets (hg : f.Geo) : portTargets f.selPorts = portTargets f.ports ++ f.garb := by
  have h1 := regPorts_targets (fun h => 4 * h + 1) f.ports f.g1 hg.len1
  have h2 := regPorts_targets (fun h => 4 * h + 2) f.ports f.g2 hg.len2
  have h3 := regPorts_targets (fun h => 4 * h + 3) f.ports f.g3 hg.len3
  simp only [selPorts, portTargets_app, h1, h2, h3, garb, List.append_assoc]
  congr 1; simp [portTargets, List.map_map, Function.comp_def]

theorem garbPorts_targets (hg : f.Geo) : portTargets f.garbPorts = f.garb := by
  simp only [garbPorts, portTargets_app, regPorts_targets rowOf1 f.ports f.g1 hg.len1,
    regPorts_targets rowOf2 f.ports f.g2 hg.len2, regPorts_targets rowOf3 f.ports f.g3 hg.len3, garb]

theorem selPorts_length (hg : f.Geo) : f.selPorts.length = 4 * f.ports.length := by
  have h := congrArg List.length (selPorts_targets f hg)
  simp only [portTargets, List.length_map, List.length_append, garb, hg.len1, hg.len2, hg.len3] at h; omega

theorem sel_placed (hg : f.Geo) : Placed f.selBits f.selPaths f.root (.lookup (some f.guard) f.selPorts) :=
  ⟨by simpa [lookupRoot] using hg.selNodup, by rw [selPorts_targets f hg]; exact hg.nodup,
   by rw [selPorts_targets f hg]; simpa [lookupRoot] using hg.selDisj⟩

theorem sel_layouts (hg : f.Geo) : LookupLayouts f.selBits f.selPaths f.root f.selCode := by
  refine ⟨hg.selLen.ge, fun c ps hm => ?_⟩
  simp only [selCode, List.mem_singleton, WInstr.lookup.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm; simpa [lookupRoot] using hg.selNodup

theorem swapNet_toff (hg : f.Geo) : ECDSAAdd.toffoliCount f.swapNet = 3 * f.ports.length := by
  have ht : (portTargets f.ports).length = f.ports.length := by simp [portTargets]
  simp only [swapNet, ECDSAAdd.toffoliCount_append, swapLayer_toff, ht, hg.len1, hg.len2, hg.len3, Nat.min_self]; omega

theorem swapNet_slots (hg : f.Geo) : ECDSAAdd.Challenge.gateSlots f.swapNet = 9 * f.ports.length := by
  have ht : (portTargets f.ports).length = f.ports.length := by simp [portTargets]
  simp only [swapNet, ECDSAAdd.Challenge.gateSlots_append, swapLayer_slots, ht, hg.len1, hg.len2, hg.len3, Nat.min_self]; omega

theorem swapNet_valid (hg : f.Geo) : ∀ i ∈ f.swapNet, ECDSAAdd.Challenge.instructionValid i := by
  have sub1 : List.Sublist (portTargets f.ports ++ f.g1) (portTargets f.ports ++ f.garb) :=
    ((List.sublist_append_left f.g1 f.g2).trans (List.sublist_append_left (f.g1 ++ f.g2) f.g3)).append_left _
  have sub2 : List.Sublist (f.g2 ++ f.g3) (portTargets f.ports ++ f.garb) := by
    have h23 : List.Sublist (f.g2 ++ f.g3) f.garb := by simp only [garb, List.append_assoc]; exact List.sublist_append_right f.g1 (f.g2 ++ f.g3)
    exact h23.trans (List.sublist_append_right _ _)
  have sub3 : List.Sublist (portTargets f.ports ++ f.g2) (portTargets f.ports ++ f.garb) :=
    ((List.sublist_append_right f.g1 f.g2).trans (List.sublist_append_left (f.g1 ++ f.g2) f.g3)).append_left _
  have hp1 := swapLayer_valid 855 _ _ (fun h => hg.n855 (sub1.subset h)) (hg.nodup.sublist sub1)
  have hp2 := swapLayer_valid 855 _ _ (fun h => hg.n855 (sub2.subset h)) (hg.nodup.sublist sub2)
  have hp3 := swapLayer_valid 856 _ _ (fun h => hg.n856 (sub3.subset h)) (hg.nodup.sublist sub3)
  intro i hi; simp only [swapNet, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact hp1 i hi
  · exact hp2 i hi
  · exact hp3 i hi

theorem loadProg_run (read : ConstantBit n → Bool) (start : Nat) (history : Fin start → Bool) :
    ((f.loadProg start).instantiate read history).run = (f.loadSource read).run := by
  rw [loadProg, castFinish_instantiate,
    append_run_fixed _ _ _ _ _ (fun h => literalFixed_run (n := n) _ _ _ _ read h),
    AdaptiveCircuit.run_seq, compile_run]
  simp only [loadSource, AdaptiveCircuit.run_seq]

theorem loadProg_tCount (read : ConstantBit n → Bool) (hg : f.Geo) (start : Nat) (history : Fin start → Bool) :
    ((f.loadProg start).instantiate read history).tCount =
      7 * (2 ^ f.selBits.length - 1 + 3 * f.ports.length) := by
  rw [loadProg, castFinish_instantiate,
    append_tCount_fixed _ _ _ _ _ (fun h => literalFixed_tCount (n := n) _ _ _ _ read h),
    compile_tCount read f.selBits f.selPaths f.root f.selCode (sel_layouts f hg), swapNet_toff f hg]
  simp only [selCode, literalToffolis, traversals, Nat.zero_add, Nat.one_mul]; ring

theorem loadProg_records (hg : f.Geo) :
    codeRecords f.selBits f.selPaths f.root f.selCode = 2 ^ f.selBits.length - 1 := by
  rw [codeRecords_eq _ _ _ _ (sel_layouts f hg)]; simp [selCode, literalRecords, traversals]

theorem loadProg_slots (hg : f.Geo) (start : Nat) :
    (f.loadProg start).gateSlots ≤ 2 ^ f.selBits.length * (4 * f.ports.length) + 10 * (2 ^ f.selBits.length - 1) +
      36 * f.ports.length := by
  rw [loadProg, castFinish_gateSlots, Straight.gateSlots_append,
    compile_slots _ _ _ _ (sel_layouts f hg), literalFixed_slots]
  have h1 : codeSlots f.selBits f.selCode = 2 ^ f.selBits.length * f.selPorts.length + 10 * (2 ^ f.selBits.length - 1) := by
    simp [selCode, codeSlots]
  have h2 := literal_slot_bound (n := n) f.swapNet
  rw [swapNet_slots f hg] at h2; rw [h1, selPorts_length f hg]; omega

theorem loadProg_wellFormed (hg : f.Geo) (start : Nat) : (f.loadProg start).WellFormed := by
  rw [loadProg, castFinish_wellFormed]
  refine straight_append_wellFormed _ _ ?_ (literalFixed_wellFormed _ _ _ (swapNet_valid f hg) _)
  exact pair_compile_wellFormed _ _ _ _ hg.selLen.ge
    (fun i hi => by simp only [selCode, List.mem_singleton] at hi; subst hi; exact placed_implies_pair _ _ _ _ (sel_placed f hg))
    (fun p hp => by simp [selCode] at hp) start

theorem loadProg_residue (start : Nat) : AndGadget.residue (f.loadProg start) = 0 := by
  rw [loadProg, AndGadget.residue_cast, AndGadget.residue_append, WEXCredit.compile_residue,
    literalFixed, WEXCredit.residue_naive_cast, WEXCredit.literal_residue]

theorem loadProg_support (hg : f.Geo) (S : List Wire)
    (hroot : f.root ∈ S) (hguard : f.guard ∈ S) (h855 : (855 : Wire) ∈ S) (h856 : (856 : Wire) ∈ S)
    (hbits : f.selBits ⊆ S) (hpaths : f.selPaths ⊆ S) (hreg : portTargets f.ports ++ f.garb ⊆ S)
    (start : Nat) : ChallengeMigration.straightWires (f.loadProg start) ⊆ S := by
  have hcf : ∀ {a b} (h : a = b) (p : Straight n start a),
      ChallengeMigration.straightWires (castFinish h p) = ChallengeMigration.straightWires p := by
    rintro a b rfl p; rfl
  rw [loadProg, hcf, straightWires_append]
  refine List.append_subset.mpr ⟨?_, ?_⟩
  · refine compile_support f.selBits f.selPaths f.root f.selCode S hroot hbits hpaths (fun p hp => by simp [selCode] at hp) ?_ start
    intro c ps hm; simp only [selCode, List.mem_singleton, WInstr.lookup.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
    exact ⟨fun q hq => by rw [Option.mem_def, Option.some_inj] at hq; exact hq ▸ hguard, by rw [selPorts_targets f hg]; exact hreg⟩
  · refine literalFixed_support _ _ _ S ?_ _
    intro w hw; simp only [swapNet, ECDSAAdd.wires_append, Finset.mem_union] at hw; simp only [List.mem_toFinset]
    rcases hw with (hw | hw) | hw
    · have h := swapLayer_wires 855 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h855
      · exact hreg (List.mem_append_left _ h)
      · exact hreg (List.mem_append_right _ (by simp [garb, h]))
    · have h := swapLayer_wires 855 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h855
      · exact hreg (List.mem_append_right _ (by simp [garb, h]))
      · exact hreg (List.mem_append_right _ (by simp [garb, h]))
    · have h := swapLayer_wires 856 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h856
      · exact hreg (List.mem_append_left _ h)
      · exact hreg (List.mem_append_right _ (by simp [garb, h]))

theorem load_state (read : ConstantBit n → Bool) (hg : f.Geo) (a : Nat) (st : ECDSAAdd.State)
    (hs : SimulationValid f.bits f.paths f.root a st)
    (hc : Clean (portTargets f.ports ++ f.garb) st.basis) :
    let s₂ := ECDSAAdd.run f.swapNet List.nil
      (ECDSAAdd.run ((specialize f.selCode (tableAddressValue f.selBits st.basis)).instantiate read) List.nil st)
    s₂.phase = st.phase ∧
    (∀ w, w ∉ portTargets f.ports → w ∉ f.garb → s₂.basis w = st.basis w) ∧
    (∀ q ∈ clearData f.garbPorts, s₂.basis q.target = (st.basis f.guard && decide (read (q.ref a) = q.value))) ∧
    clearRegister f.garb s₂.basis = tableXorState (portMask read f.ports a) (st.basis f.guard) st.basis := by
  intro s₂
  have hsel := selPorts_targets f hg
  have hselnd : (portTargets f.selPorts).Nodup := by rw [hsel]; exact hg.nodup
  have hguard : f.guard ∉ portTargets f.selPorts := by rw [hsel]; exact List.disjoint_left.mp hg.selDisj (by simp)
  have lt : (portTargets f.ports).length = f.ports.length := by simp [portTargets]
  have hnd_app := List.nodup_append.mp hg.nodup
  have hd : ∀ w ∈ f.garb, w ∉ portTargets f.ports := fun w hw hm => hnd_app.2.2 w hm w hw rfl
  have h' := List.nodup_append.mp hnd_app.2.1
  have h'' := List.nodup_append.mp h'.1
  have d1 : ∀ w ∈ f.g1, w ∉ portTargets f.ports := fun w hw => hd w (by simp [garb, hw])
  have d2 : ∀ w ∈ f.g2, w ∉ portTargets f.ports := fun w hw => hd w (by simp [garb, hw])
  have d3 : ∀ w ∈ f.g3, w ∉ portTargets f.ports := fun w hw => hd w (by simp [garb, hw])
  have d21 : ∀ w ∈ f.g2, w ∉ f.g1 := fun w hw h1 => h''.2.2 w h1 w hw rfl
  have d31 : ∀ w ∈ f.g3, w ∉ f.g1 := fun w hw h1 => h'.2.2 w (List.mem_append_left _ h1) w hw rfl
  have d32 : ∀ w ∈ f.g3, w ∉ f.g2 := fun w hw h2 => h'.2.2 w (List.mem_append_right _ h2) w hw rfl
  set h := tableAddressValue f.selBits st.basis
  have e1 : specialize f.selCode h = portTemplate (some f.guard) f.selPorts h := by simp [selCode, specialize, WInstr.specialize]
  set s₁ := ECDSAAdd.run ((specialize f.selCode h).instantiate read) List.nil st with hs₁
  have r1 : s₁ = ⟨st.phase, tableXorState (portMask read f.selPorts h) (st.basis f.guard) st.basis⟩ := by
    rw [hs₁, e1]; exact portTemplate_run read (some f.guard) f.selPorts h f.root List.nil st hselnd hguard hs.2.2
  have sel_at : ∀ q ∈ f.selPorts, s₁.basis q.target = (st.basis f.guard && decide (read (q.ref h) = q.value)) := by
    intro q hq; rw [r1]; show tableXorState _ _ _ q.target = _
    simp only [tableXorState, port_selected read f.selPorts h hselnd q hq]
    have hm : q.target ∈ portTargets f.selPorts := List.mem_map.mpr ⟨q, hq, rfl⟩
    rw [hsel] at hm; simp [hc _ hm]
  have frame1 : ∀ w, w ∉ portTargets f.ports → w ∉ f.garb → s₁.basis w = st.basis w := by
    intro w h1 h2; rw [r1]; show tableXorState _ _ _ w = _
    apply tableXorState_outside; intro hm
    have hm' := tableBitsMask_subset _ _ hm; rw [hsel] at hm'
    rcases List.mem_append.mp hm' with h | h
    · exact h1 h
    · exact h2 h
  have H0 : Holds read f.ports (portTargets f.ports) (4 * h) (st.basis f.guard) s₁.basis := fun i hi hgi => by
    have hq : (⟨fun h => (f.ports[i]'hi).ref (4 * h), (f.ports[i]'hi).value, (f.ports[i]'hi).target⟩ : LookupPort n) ∈ f.selPorts := by
      simp only [selPorts, List.mem_append]; left; left; left; exact List.mem_map.mpr ⟨f.ports[i]'hi, List.getElem_mem hi, rfl⟩
    simpa [portTargets, List.getElem_map] using sel_at _ hq
  have H1 : Holds read f.ports f.g1 (4 * h + 1) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; left; left; right; exact mem_regPorts _ _ _ i hi hgi)
  have H2 : Holds read f.ports f.g2 (4 * h + 2) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; left; right; exact mem_regPorts _ _ _ i hi hgi)
  have H3 : Holds read f.ports f.g3 (4 * h + 3) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; right; exact mem_regPorts _ _ _ i hi hgi)
  have sub1 : List.Sublist (portTargets f.ports ++ f.g1) (portTargets f.ports ++ f.garb) :=
    ((List.sublist_append_left f.g1 f.g2).trans (List.sublist_append_left (f.g1 ++ f.g2) f.g3)).append_left _
  have sub2 : List.Sublist (f.g2 ++ f.g3) (portTargets f.ports ++ f.garb) := by
    have h23 : List.Sublist (f.g2 ++ f.g3) f.garb := by simp only [garb, List.append_assoc]; exact List.sublist_append_right f.g1 (f.g2 ++ f.g3)
    exact h23.trans (List.sublist_append_right _ _)
  have sub3 : List.Sublist (portTargets f.ports ++ f.g2) (portTargets f.ports ++ f.garb) :=
    ((List.sublist_append_right f.g1 f.g2).trans (List.sublist_append_left (f.g1 ++ f.g2) f.g3)).append_left _
  have nd1 := hg.nodup.sublist sub1; have nd2 := hg.nodup.sublist sub2; have nd3 := hg.nodup.sublist sub3
  have c1 : (855 : Wire) ∉ portTargets f.ports ++ f.g1 := fun h => hg.n855 (sub1.subset h)
  have c2 : (855 : Wire) ∉ f.g2 ++ f.g3 := fun h => hg.n855 (sub2.subset h)
  have c3 : (856 : Wire) ∉ portTargets f.ports ++ f.g2 := fun h => hg.n856 (sub3.subset h)
  set t₁ := ECDSAAdd.run (swapLayer 855 (portTargets f.ports) f.g1) List.nil s₁ with ht₁
  set t₂ := ECDSAAdd.run (swapLayer 855 f.g2 f.g3) List.nil t₁ with ht₂
  have hs₂ : s₂ = ECDSAAdd.run (swapLayer 856 (portTargets f.ports) f.g2) List.nil t₂ := by
    show ECDSAAdd.run f.swapNet List.nil s₁ = _
    simp only [swapNet, ECDSAAdd.run_append, ECDSAAdd.measurementCount_append, swapLayer_meas,
      Nat.add_zero, List.take_zero, List.drop_zero, List.take_nil, List.drop_nil]; rw [ht₂, ht₁]
  obtain ⟨p1, fr1, -⟩ := swapLayer_run 855 _ _ c1 nd1 (by rw [lt, hg.len1]) s₁ List.nil
  obtain ⟨p2, fr2, -⟩ := swapLayer_run 855 _ _ c2 nd2 (by rw [hg.len2, hg.len3]) t₁ List.nil
  obtain ⟨p3, fr3, -⟩ := swapLayer_run 856 _ _ c3 nd3 (by rw [lt, hg.len2]) t₂ List.nil
  have frame : ∀ w, w ∉ portTargets f.ports → w ∉ f.garb → s₂.basis w = st.basis w := fun w h1 h2 => by
    rw [hs₂, fr3 w h1 (fun hm => h2 (by simp [garb, hm])),
      ht₂, fr2 w (fun hm => h2 (by simp [garb, hm])) (fun hm => h2 (by simp [garb, hm])),
      ht₁, fr1 w h1 (fun hm => h2 (by simp [garb, hm])), frame1 w h1 h2]
  have n855t : (855 : Wire) ∉ portTargets f.ports := fun h => hg.n855 (List.mem_append_left _ h)
  have n855g : (855 : Wire) ∉ f.garb := fun h => hg.n855 (List.mem_append_right _ h)
  have n856t : (856 : Wire) ∉ portTargets f.ports := fun h => hg.n856 (List.mem_append_left _ h)
  have n856g : (856 : Wire) ∉ f.garb := fun h => hg.n856 (List.mem_append_right _ h)
  have b0_1 : s₁.basis 855 = st.basis 855 := frame1 _ n855t n855g
  have b0_2 : t₁.basis 855 = st.basis 855 := by rw [ht₁, fr1 855 n855t (fun h => n855g (by simp [garb, h])), b0_1]
  have b1_3 : t₂.basis 856 = st.basis 856 := by
    rw [ht₂, fr2 856 (fun h => n856g (by simp [garb, h])) (fun h => n856g (by simp [garb, h])),
      ht₁, fr1 856 n856t (fun h => n856g (by simp [garb, h])), frame1 856 n856t n856g]
  obtain ⟨T1, G1⟩ := holds_swap read f.ports _ _ 855 (4 * h) (4 * h + 1) (st.basis f.guard) s₁ List.nil c1 nd1 lt hg.len1 H0 H1
  rw [b0_1] at T1 G1
  have H2' := holds_frame read f.ports f.g2 _ _ _ _ H2 (fun w hw => fr1 w (d2 w hw) (d21 w hw))
  have H3' := holds_frame read f.ports f.g3 _ _ _ _ H3 (fun w hw => fr1 w (d3 w hw) (d31 w hw))
  obtain ⟨G2, G3⟩ := holds_swap read f.ports _ _ 855 (4 * h + 2) (4 * h + 3) (st.basis f.guard) t₁ List.nil c2 nd2 hg.len2 hg.len3 H2' H3'
  rw [b0_2] at G2 G3
  have T2 := holds_frame read f.ports _ _ _ _ _ T1 (fun w hw => fr2 w (fun hm => d2 _ hm hw) (fun hm => d3 _ hm hw))
  have G1' := holds_frame read f.ports f.g1 _ _ _ _ G1 (fun w hw => fr2 w (fun hm => d21 _ hm hw) (fun hm => d31 _ hm hw))
  obtain ⟨T3, G2'⟩ := holds_swap read f.ports _ _ 856 _ _ (st.basis f.guard) t₂ List.nil c3 nd3 lt hg.len2 T2 G2
  rw [b1_3] at T3 G2'
  have G1'' := holds_frame read f.ports f.g1 _ _ _ _ G1' (fun w hw => fr3 w (d1 w hw) (fun hm => d21 _ hm hw))
  have G3'' := holds_frame read f.ports f.g3 _ _ _ _ G3 (fun w hw => fr3 w (d3 w hw) (d32 w hw))
  have haddr : a = (st.basis 855).toNat + 2 * (st.basis 856).toNat + 4 * h := by
    have htv := hs.2.1; rw [hg.bitsEq] at htv
    simp only [tableAddressValue, wireValues, List.map_cons, boolWordToNat] at htv; omega
  have hr0 : (if st.basis 856 then (if st.basis 855 then 4 * h + 3 else 4 * h + 2) else (if st.basis 855 then 4 * h + 1 else 4 * h)) = a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> simp [hb0, hb1] at haddr ⊢ <;> omega
  have hr1 : (if st.basis 855 then 4 * h else 4 * h + 1) = rowOf1 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> simp [hb0, hb1, rowOf1] at haddr ⊢ <;> omega
  have hr2 : (if st.basis 856 then (if st.basis 855 then 4 * h + 1 else 4 * h) else (if st.basis 855 then 4 * h + 3 else 4 * h + 2)) = rowOf2 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> simp [hb0, hb1, rowOf2] at haddr ⊢ <;> omega
  have hr3 : (if st.basis 855 then 4 * h + 2 else 4 * h + 3) = rowOf3 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> simp [hb0, hb1, rowOf3] at haddr ⊢ <;> omega
  rw [hr0] at T3; rw [hr1] at G1''; rw [hr2] at G2'; rw [hr3] at G3''
  refine ⟨by rw [hs₂, p3, ht₂, p2, ht₁, p1, r1], frame, ?_, ?_⟩
  · intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; simp only [garbPorts, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; rw [hs₂]; exact G1'' i hi hgi
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; rw [hs₂]; exact G2' i hi hgi
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; rw [hs₂]; exact G3'' i hi hgi
  · funext w
    by_cases hwg : w ∈ f.garb
    · rw [clearRegister_clean f.garb s₂.basis w hwg]
      have hnt : w ∉ portTargets f.ports := hd w hwg
      rw [tableXorState_outside (portMask read f.ports a) _ _ w (fun hm => hnt (tableBitsMask_subset _ _ hm))]
      exact (hc w (List.mem_append_right _ hwg)).symm
    · rw [MeasuredClear.clearRegister_frame f.garb s₂.basis w hwg]
      by_cases hwt : w ∈ portTargets f.ports
      · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hwt
        have hi' : i < f.ports.length := by simpa [portTargets] using hi
        have hT := T3 i hi' hi; rw [he] at hT
        have hp : f.ports[i]'hi' ∈ f.ports := List.getElem_mem hi'
        have htg : (f.ports[i]'hi').target = w := by simpa [portTargets, List.getElem_map] using he
        have hsel' := port_selected read f.ports a hnd_app.1 (f.ports[i]'hi') hp
        rw [htg] at hsel'
        have hcw := hc w (List.mem_append_left _ hwt)
        simp only [tableXorState, hsel', hcw, Bool.false_xor]; rw [hs₂]; exact hT
      · rw [frame w hwt hwg]; exact (tableXorState_outside _ _ _ _ (fun hm => hwt (tableBitsMask_subset _ _ hm))).symm

theorem load_sim (read : ConstantBit n → Bool) (hg : f.Geo) :
    ∃ cs : List ℂ, List.Forall₂
      (fun b c => ∀ a (st : ECDSAAdd.State),
        SimulationValid f.bits f.paths f.root a st →
        Clean (portTargets f.ports ++ f.garb) st.basis →
        b.kraus (Bridge.signedKet st) = c • Bridge.signedKet
          (ECDSAAdd.run f.swapNet List.nil
            (ECDSAAdd.run ((specialize f.selCode (tableAddressValue f.selBits st.basis)).instantiate read) List.nil st)))
      (f.loadSource read).run cs ∧ (cs.map Complex.normSq).sum = 1 := by
  have hp1 : ∀ i ∈ f.selCode, PlacedPair f.selBits f.selPaths f.root i := fun i hi => by
    simp only [selCode, List.mem_singleton] at hi; subst hi; exact placed_implies_pair _ _ _ _ (sel_placed f hg)
  obtain ⟨c1, a1, m1⟩ := pair_source_simulation read f.selBits f.selPaths f.root hg.selLen.ge f.selCode hp1
  obtain ⟨c2, a2, m2⟩ := literal_simulation f.swapNet
  have h1 : ∀ a (st : ECDSAAdd.State), SimulationValid f.bits f.paths f.root a st →
      SimulationValid f.selBits f.selPaths f.root (tableAddressValue f.selBits st.basis) st :=
    fun a st hs => ⟨fun w hw => hs.1 w (hg.pathsSub w hw), rfl, hs.2.2⟩
  refine ⟨coherentSeqCoefficients c1 c2, ?_, by rw [simulationCoefficients_mass, m1, m2]; norm_num⟩
  rw [loadSource, AdaptiveCircuit.run_seq]
  apply simulationAligned_seq a1 a2
  intro b₁ k₁ b₂ k₂ hb₁ hb₂ a st hs _
  obtain ⟨m, hm, hb₁⟩ := hb₁
  have hm0 : m = List.nil := List.eq_nil_of_length_eq_zero (by simpa [selCode, literalRecords] using hm)
  have hh0 : b₂.history = List.nil := List.eq_nil_of_length_eq_zero (by
    rw [hb₂.1]; simp [swapNet, ECDSAAdd.measurementCount_append, swapLayer_meas])
  change b₂.kraus (b₁.kraus (Bridge.signedKet st)) = _
  rw [hb₁ _ st (h1 a st hs), map_smul, hb₂.2, hm0, hh0]; simp [smul_smul]

end SS2R

/-- Root-explicit 3-bit SelectSwap load + swap gadget (8 banks: targets + `g1..g7`, bits `855, 856, 857`). -/
structure SS3R (n : Nat) where
  root : Wire
  bits : List Wire
  paths : List Wire
  selBits : List Wire
  selPaths : List Wire
  guard : Wire
  ports : List (LookupPort n)
  g1 : List Wire
  g2 : List Wire
  g3 : List Wire
  g4 : List Wire
  g5 : List Wire
  g6 : List Wire
  g7 : List Wire

namespace SS3R
variable {n : Nat} (f : SS3R n)

def garb : List Wire := f.g1 ++ f.g2 ++ f.g3 ++ f.g4 ++ f.g5 ++ f.g6 ++ f.g7
def rowOf1 (a : Nat) : Nat := 8 * (a / 8) + (1 - a % 2)
def rowOf2 (a : Nat) : Nat := 8 * (a / 8) + 2 * (1 - a / 2 % 2) + a % 2
def rowOf3 (a : Nat) : Nat := 8 * (a / 8) + 3 - a % 2
def rowOf4 (a : Nat) : Nat := 8 * (a / 8) + 4 * (1 - a / 4 % 2) + a % 4
def rowOf5 (a : Nat) : Nat := 8 * (a / 8) + 5 - a % 2
def rowOf6 (a : Nat) : Nat := 8 * (a / 8) + 4 + 2 * (1 - a / 2 % 2) + a % 2
def rowOf7 (a : Nat) : Nat := 8 * (a / 8) + 7 - a % 2

def selPorts : List (LookupPort n) :=
  f.ports.map (fun p => ⟨fun h => p.ref (8 * h), p.value, p.target⟩) ++
  regPorts (fun h => 8 * h + 1) f.ports f.g1 ++
  regPorts (fun h => 8 * h + 2) f.ports f.g2 ++
  regPorts (fun h => 8 * h + 3) f.ports f.g3 ++
  regPorts (fun h => 8 * h + 4) f.ports f.g4 ++
  regPorts (fun h => 8 * h + 5) f.ports f.g5 ++
  regPorts (fun h => 8 * h + 6) f.ports f.g6 ++
  regPorts (fun h => 8 * h + 7) f.ports f.g7

def garbPorts : List (LookupPort n) :=
  regPorts rowOf1 f.ports f.g1 ++
  regPorts rowOf2 f.ports f.g2 ++
  regPorts rowOf3 f.ports f.g3 ++
  regPorts rowOf4 f.ports f.g4 ++
  regPorts rowOf5 f.ports f.g5 ++
  regPorts rowOf6 f.ports f.g6 ++
  regPorts rowOf7 f.ports f.g7

def swapNet : ECDSAAdd.Program :=
  swapLayer 855 (portTargets f.ports) f.g1 ++
  swapLayer 855 f.g2 f.g3 ++
  swapLayer 855 f.g4 f.g5 ++
  swapLayer 855 f.g6 f.g7 ++
  swapLayer 856 (portTargets f.ports) f.g2 ++
  swapLayer 856 f.g4 f.g6 ++
  swapLayer 857 (portTargets f.ports) f.g4

def selCode : WCode n := [.lookup (some f.guard) f.selPorts]

def loadProg (start : Nat) : Straight n start (start + codeRecords f.selBits f.selPaths f.root f.selCode) :=
  castFinish (by omega)
    ((compile f.selBits f.selPaths f.root f.selCode start).append
      (literalFixed f.swapNet 0 ((literal_meas (n := n) _).trans (by
        simp [swapNet, ECDSAAdd.measurementCount_append, swapLayer_meas]))
        (start + codeRecords f.selBits f.selPaths f.root f.selCode)))

def loadSource (read : ConstantBit n → Bool) : AdaptiveCircuit :=
  (source read f.selBits f.selPaths f.root f.selCode).seq (literalSource f.swapNet)

structure Geo : Prop where
  bitsEq : f.bits = 855 :: 856 :: 857 :: f.selBits
  pathsSub : ∀ w ∈ f.selPaths, w ∈ f.paths
  selLen : f.selPaths.length = f.selBits.length
  selNodup : (f.guard :: f.selBits ++ f.selPaths).Nodup
  selDisj : List.Disjoint (f.root :: f.guard :: f.selBits ++ f.selPaths) (portTargets f.ports ++ f.garb)
  len1 : f.g1.length = f.ports.length
  len2 : f.g2.length = f.ports.length
  len3 : f.g3.length = f.ports.length
  len4 : f.g4.length = f.ports.length
  len5 : f.g5.length = f.ports.length
  len6 : f.g6.length = f.ports.length
  len7 : f.g7.length = f.ports.length
  nodup : (portTargets f.ports ++ f.garb).Nodup
  n855 : (855 : Wire) ∉ portTargets f.ports ++ f.garb
  n856 : (856 : Wire) ∉ portTargets f.ports ++ f.garb
  n857 : (857 : Wire) ∉ portTargets f.ports ++ f.garb

theorem selPorts_targets (hg : f.Geo) : portTargets f.selPorts = portTargets f.ports ++ f.garb := by
  simp only [selPorts, portTargets_app,
    regPorts_targets _ f.ports f.g1 hg.len1, regPorts_targets _ f.ports f.g2 hg.len2,
    regPorts_targets _ f.ports f.g3 hg.len3, regPorts_targets _ f.ports f.g4 hg.len4,
    regPorts_targets _ f.ports f.g5 hg.len5, regPorts_targets _ f.ports f.g6 hg.len6,
    regPorts_targets _ f.ports f.g7 hg.len7, garb, List.append_assoc]
  congr 1; simp [portTargets, List.map_map, Function.comp_def]

theorem garbPorts_targets (hg : f.Geo) : portTargets f.garbPorts = f.garb := by
  simp only [garbPorts, portTargets_app,
    regPorts_targets rowOf1 f.ports f.g1 hg.len1, regPorts_targets rowOf2 f.ports f.g2 hg.len2,
    regPorts_targets rowOf3 f.ports f.g3 hg.len3, regPorts_targets rowOf4 f.ports f.g4 hg.len4,
    regPorts_targets rowOf5 f.ports f.g5 hg.len5, regPorts_targets rowOf6 f.ports f.g6 hg.len6,
    regPorts_targets rowOf7 f.ports f.g7 hg.len7, garb]

theorem selPorts_length (hg : f.Geo) : f.selPorts.length = 8 * f.ports.length := by
  have h := congrArg List.length (selPorts_targets f hg)
  simp only [portTargets, List.length_map, List.length_append, garb,
    hg.len1, hg.len2, hg.len3, hg.len4, hg.len5, hg.len6, hg.len7] at h; omega

theorem sel_placed (hg : f.Geo) : Placed f.selBits f.selPaths f.root (.lookup (some f.guard) f.selPorts) :=
  ⟨by simpa [lookupRoot] using hg.selNodup, by rw [selPorts_targets f hg]; exact hg.nodup,
   by rw [selPorts_targets f hg]; simpa [lookupRoot] using hg.selDisj⟩

theorem sel_layouts (hg : f.Geo) : LookupLayouts f.selBits f.selPaths f.root f.selCode := by
  refine ⟨hg.selLen.ge, fun c ps hm => ?_⟩
  simp only [selCode, List.mem_singleton, WInstr.lookup.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm; simpa [lookupRoot] using hg.selNodup

theorem swapNet_toff (hg : f.Geo) : ECDSAAdd.toffoliCount f.swapNet = 7 * f.ports.length := by
  have ht : (portTargets f.ports).length = f.ports.length := by simp [portTargets]
  simp only [swapNet, ECDSAAdd.toffoliCount_append, swapLayer_toff, ht,
    hg.len1, hg.len2, hg.len3, hg.len4, hg.len5, hg.len6, hg.len7, Nat.min_self]; omega

theorem swapNet_slots (hg : f.Geo) : ECDSAAdd.Challenge.gateSlots f.swapNet = 21 * f.ports.length := by
  have ht : (portTargets f.ports).length = f.ports.length := by simp [portTargets]
  simp only [swapNet, ECDSAAdd.Challenge.gateSlots_append, swapLayer_slots, ht,
    hg.len1, hg.len2, hg.len3, hg.len4, hg.len5, hg.len6, hg.len7, Nat.min_self]; omega

private theorem pair_nodup_of_all (hg : f.Geo) (a b : List Wire)
    (hcnt : ∀ w, a.count w + b.count w ≤ (portTargets f.ports ++ f.garb).count w) :
    (a ++ b).Nodup := by
  have hn := List.nodup_iff_count.mp hg.nodup
  apply List.nodup_iff_count.mpr; intro w; rw [List.count_append]; have := hcnt w; have := hn w; omega

private theorem mem_not_all (hg : f.Geo) (c : Wire) (hc : c ∉ portTargets f.ports ++ f.garb)
    (a b : List Wire) (hsub : ∀ w ∈ a ++ b, w ∈ portTargets f.ports ++ f.garb) : c ∉ a ++ b :=
  fun hm => hc (hsub c hm)

theorem swapNet_valid (hg : f.Geo) : ∀ i ∈ f.swapNet, ECDSAAdd.Challenge.instructionValid i := by
  have hnd_pair (a b : List Wire) (hcnt : ∀ w, a.count w + b.count w ≤ (portTargets f.ports ++ f.garb).count w) :=
    pair_nodup_of_all f hg a b hcnt
  have hsub_t (w : Wire) (hw : w ∈ portTargets f.ports) : w ∈ portTargets f.ports ++ f.garb := List.mem_append_left _ hw
  have hsub_g (w : Wire) (hw : w ∈ f.garb) : w ∈ portTargets f.ports ++ f.garb := List.mem_append_right _ hw
  have h1 := swapLayer_valid 855 (portTargets f.ports) f.g1
    (mem_not_all f hg 855 hg.n855 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto))
    (hnd_pair _ _ (fun w => by simp only [garb, List.count_append]; omega))
  have h2 := swapLayer_valid 855 f.g2 f.g3
    (mem_not_all f hg 855 hg.n855 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto))
    (hnd_pair _ _ (fun w => by simp only [garb, List.count_append]; omega))
  have h3 := swapLayer_valid 855 f.g4 f.g5
    (mem_not_all f hg 855 hg.n855 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto))
    (hnd_pair _ _ (fun w => by simp only [garb, List.count_append]; omega))
  have h4 := swapLayer_valid 855 f.g6 f.g7
    (mem_not_all f hg 855 hg.n855 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto))
    (hnd_pair _ _ (fun w => by simp only [garb, List.count_append]; omega))
  have h5 := swapLayer_valid 856 (portTargets f.ports) f.g2
    (mem_not_all f hg 856 hg.n856 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto))
    (hnd_pair _ _ (fun w => by simp only [garb, List.count_append]; omega))
  have h6 := swapLayer_valid 856 f.g4 f.g6
    (mem_not_all f hg 856 hg.n856 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto))
    (hnd_pair _ _ (fun w => by simp only [garb, List.count_append]; omega))
  have h7 := swapLayer_valid 857 (portTargets f.ports) f.g4
    (mem_not_all f hg 857 hg.n857 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto))
    (hnd_pair _ _ (fun w => by simp only [garb, List.count_append]; omega))
  intro i hi; simp only [swapNet, List.mem_append] at hi
  rcases hi with (((((hi | hi) | hi) | hi) | hi) | hi) | hi
  · exact h1 i hi
  · exact h2 i hi
  · exact h3 i hi
  · exact h4 i hi
  · exact h5 i hi
  · exact h6 i hi
  · exact h7 i hi

theorem loadProg_run (read : ConstantBit n → Bool) (start : Nat) (history : Fin start → Bool) :
    ((f.loadProg start).instantiate read history).run = (f.loadSource read).run := by
  rw [loadProg, castFinish_instantiate,
    append_run_fixed _ _ _ _ _ (fun h => literalFixed_run (n := n) _ _ _ _ read h),
    AdaptiveCircuit.run_seq, compile_run]
  simp only [loadSource, AdaptiveCircuit.run_seq]

theorem loadProg_tCount (read : ConstantBit n → Bool) (hg : f.Geo) (start : Nat) (history : Fin start → Bool) :
    ((f.loadProg start).instantiate read history).tCount =
      7 * (2 ^ f.selBits.length - 1 + 7 * f.ports.length) := by
  rw [loadProg, castFinish_instantiate,
    append_tCount_fixed _ _ _ _ _ (fun h => literalFixed_tCount (n := n) _ _ _ _ read h),
    compile_tCount read f.selBits f.selPaths f.root f.selCode (sel_layouts f hg), swapNet_toff f hg]
  simp only [selCode, literalToffolis, traversals, Nat.zero_add, Nat.one_mul]; ring

theorem loadProg_records (hg : f.Geo) :
    codeRecords f.selBits f.selPaths f.root f.selCode = 2 ^ f.selBits.length - 1 := by
  rw [codeRecords_eq _ _ _ _ (sel_layouts f hg)]; simp [selCode, literalRecords, traversals]

theorem loadProg_slots (hg : f.Geo) (start : Nat) :
    (f.loadProg start).gateSlots ≤ 2 ^ f.selBits.length * (8 * f.ports.length) + 10 * (2 ^ f.selBits.length - 1) +
      84 * f.ports.length := by
  rw [loadProg, castFinish_gateSlots, Straight.gateSlots_append,
    compile_slots _ _ _ _ (sel_layouts f hg), literalFixed_slots]
  have h1 : codeSlots f.selBits f.selCode = 2 ^ f.selBits.length * f.selPorts.length + 10 * (2 ^ f.selBits.length - 1) := by
    simp [selCode, codeSlots]
  have h2 := literal_slot_bound (n := n) f.swapNet
  rw [swapNet_slots f hg] at h2; rw [h1, selPorts_length f hg]; omega

theorem loadProg_wellFormed (hg : f.Geo) (start : Nat) : (f.loadProg start).WellFormed := by
  rw [loadProg, castFinish_wellFormed]
  refine straight_append_wellFormed _ _ ?_ (literalFixed_wellFormed _ _ _ (swapNet_valid f hg) _)
  exact pair_compile_wellFormed _ _ _ _ hg.selLen.ge
    (fun i hi => by simp only [selCode, List.mem_singleton] at hi; subst hi; exact placed_implies_pair _ _ _ _ (sel_placed f hg))
    (fun p hp => by simp [selCode] at hp) start

theorem loadProg_residue (start : Nat) : AndGadget.residue (f.loadProg start) = 0 := by
  rw [loadProg, AndGadget.residue_cast, AndGadget.residue_append, WEXCredit.compile_residue,
    literalFixed, WEXCredit.residue_naive_cast, WEXCredit.literal_residue]

theorem loadProg_support (hg : f.Geo) (S : List Wire)
    (hroot : f.root ∈ S) (hguard : f.guard ∈ S)
    (h855 : (855 : Wire) ∈ S) (h856 : (856 : Wire) ∈ S) (h857 : (857 : Wire) ∈ S)
    (hbits : f.selBits ⊆ S) (hpaths : f.selPaths ⊆ S) (hreg : portTargets f.ports ++ f.garb ⊆ S)
    (start : Nat) : ChallengeMigration.straightWires (f.loadProg start) ⊆ S := by
  have hcf : ∀ {a b} (h : a = b) (p : Straight n start a),
      ChallengeMigration.straightWires (castFinish h p) = ChallengeMigration.straightWires p := by
    rintro a b rfl p; rfl
  rw [loadProg, hcf, straightWires_append]
  refine List.append_subset.mpr ⟨?_, ?_⟩
  · refine compile_support f.selBits f.selPaths f.root f.selCode S hroot hbits hpaths (fun p hp => by simp [selCode] at hp) ?_ start
    intro c ps hm; simp only [selCode, List.mem_singleton, WInstr.lookup.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm
    exact ⟨fun q hq => by rw [Option.mem_def, Option.some_inj] at hq; exact hq ▸ hguard, by rw [selPorts_targets f hg]; exact hreg⟩
  · refine literalFixed_support _ _ _ S ?_ _
    intro w hw; simp only [swapNet, ECDSAAdd.wires_append, Finset.mem_union] at hw; simp only [List.mem_toFinset]
    have hg_sub (x : Wire) (hx : x ∈ f.garb) : x ∈ S := hreg (List.mem_append_right _ hx)
    have ht_sub (x : Wire) (hx : x ∈ portTargets f.ports) : x ∈ S := hreg (List.mem_append_left _ hx)
    rcases hw with (((((hw | hw) | hw) | hw) | hw) | hw) | hw
    · have h := swapLayer_wires 855 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h855
      · exact ht_sub _ h
      · exact hg_sub _ (by simp [garb, h])
    · have h := swapLayer_wires 855 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h855
      · exact hg_sub _ (by simp [garb, h])
      · exact hg_sub _ (by simp [garb, h])
    · have h := swapLayer_wires 855 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h855
      · exact hg_sub _ (by simp [garb, h])
      · exact hg_sub _ (by simp [garb, h])
    · have h := swapLayer_wires 855 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h855
      · exact hg_sub _ (by simp [garb, h])
      · exact hg_sub _ (by simp [garb, h])
    · have h := swapLayer_wires 856 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h856
      · exact ht_sub _ h
      · exact hg_sub _ (by simp [garb, h])
    · have h := swapLayer_wires 856 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h856
      · exact hg_sub _ (by simp [garb, h])
      · exact hg_sub _ (by simp [garb, h])
    · have h := swapLayer_wires 857 _ _ hw; simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact h857
      · exact ht_sub _ h
      · exact hg_sub _ (by simp [garb, h])

attribute [local irreducible] swapLayer

theorem load_state (read : ConstantBit n → Bool) (hg : f.Geo) (a : Nat) (st : ECDSAAdd.State)
    (hs : SimulationValid f.bits f.paths f.root a st)
    (hc : Clean (portTargets f.ports ++ f.garb) st.basis) :
    let s₂ := ECDSAAdd.run f.swapNet List.nil
      (ECDSAAdd.run ((specialize f.selCode (tableAddressValue f.selBits st.basis)).instantiate read) List.nil st)
    s₂.phase = st.phase ∧
    (∀ w, w ∉ portTargets f.ports → w ∉ f.garb → s₂.basis w = st.basis w) ∧
    (∀ q ∈ clearData f.garbPorts, s₂.basis q.target = (st.basis f.guard && decide (read (q.ref a) = q.value))) ∧
    clearRegister f.garb s₂.basis = tableXorState (portMask read f.ports a) (st.basis f.guard) st.basis := by
  intro s₂
  have hsel := selPorts_targets f hg
  have hselnd : (portTargets f.selPorts).Nodup := by rw [hsel]; exact hg.nodup
  have hguard : f.guard ∉ portTargets f.selPorts := by rw [hsel]; exact List.disjoint_left.mp hg.selDisj (by simp)
  have lt : (portTargets f.ports).length = f.ports.length := by simp [portTargets]
  have hnd_all := List.nodup_iff_count.mp hg.nodup
  have hdisj_bank (A B : List Wire) (hcnt : ∀ w, A.count w + B.count w ≤ (portTargets f.ports ++ f.garb).count w) :
      ∀ w ∈ A, w ∉ B := fun w ha hb => by
    have h1 := List.count_pos_iff.mpr ha; have h2 := List.count_pos_iff.mpr hb
    have h3 := hcnt w; have h4 := hnd_all w; omega
  have hnd_pair (A B : List Wire) (hcnt : ∀ w, A.count w + B.count w ≤ (portTargets f.ports ++ f.garb).count w) :
      (A ++ B).Nodup := pair_nodup_of_all f hg A B hcnt
  set h := tableAddressValue f.selBits st.basis
  have e1 : specialize f.selCode h = portTemplate (some f.guard) f.selPorts h := by simp [selCode, specialize, WInstr.specialize]
  obtain ⟨s₁, hs₁⟩ : ∃ u, ECDSAAdd.run ((specialize f.selCode h).instantiate read) List.nil st = u := ⟨_, rfl⟩
  have r1 : s₁ = ⟨st.phase, tableXorState (portMask read f.selPorts h) (st.basis f.guard) st.basis⟩ := by
    rw [← hs₁, e1]; exact portTemplate_run read (some f.guard) f.selPorts h f.root List.nil st hselnd hguard hs.2.2
  have sel_at : ∀ q ∈ f.selPorts, s₁.basis q.target = (st.basis f.guard && decide (read (q.ref h) = q.value)) := by
    intro q hq; rw [r1]; show tableXorState _ _ _ q.target = _
    simp only [tableXorState, port_selected read f.selPorts h hselnd q hq]
    have hm : q.target ∈ portTargets f.selPorts := List.mem_map.mpr ⟨q, hq, rfl⟩
    rw [hsel] at hm; simp [hc _ hm]
  have frame1 : ∀ w, w ∉ portTargets f.ports → w ∉ f.garb → s₁.basis w = st.basis w := by
    intro w h1 h2; rw [r1]; show tableXorState _ _ _ w = _
    apply tableXorState_outside; intro hm
    have hm' := tableBitsMask_subset _ _ hm; rw [hsel] at hm'
    rcases List.mem_append.mp hm' with h | h
    · exact h1 h
    · exact h2 h
  have H0 : Holds read f.ports (portTargets f.ports) (8 * h) (st.basis f.guard) s₁.basis := fun i hi hgi => by
    have hq : (⟨fun h => (f.ports[i]'hi).ref (8 * h), (f.ports[i]'hi).value, (f.ports[i]'hi).target⟩ : LookupPort n) ∈ f.selPorts := by
      simp only [selPorts, List.mem_append]; left; left; left; left; left; left; left
      exact List.mem_map.mpr ⟨f.ports[i]'hi, List.getElem_mem hi, rfl⟩
    simpa [portTargets, List.getElem_map] using sel_at _ hq
  have H1 : Holds read f.ports f.g1 (8 * h + 1) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; left; left; left; left; left; left; right; exact mem_regPorts _ _ _ i hi hgi)
  have H2 : Holds read f.ports f.g2 (8 * h + 2) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; left; left; left; left; left; right; exact mem_regPorts _ _ _ i hi hgi)
  have H3 : Holds read f.ports f.g3 (8 * h + 3) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; left; left; left; left; right; exact mem_regPorts _ _ _ i hi hgi)
  have H4 : Holds read f.ports f.g4 (8 * h + 4) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; left; left; left; right; exact mem_regPorts _ _ _ i hi hgi)
  have H5 : Holds read f.ports f.g5 (8 * h + 5) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; left; left; right; exact mem_regPorts _ _ _ i hi hgi)
  have H6 : Holds read f.ports f.g6 (8 * h + 6) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; left; right; exact mem_regPorts _ _ _ i hi hgi)
  have H7 : Holds read f.ports f.g7 (8 * h + 7) (st.basis f.guard) s₁.basis := fun i hi hgi =>
    sel_at _ (by simp only [selPorts, List.mem_append]; right; exact mem_regPorts _ _ _ i hi hgi)
  -- Step through the 7 swap layers cleanly with opaque intermediate states!
  obtain ⟨t1, ht1⟩ : ∃ u, ECDSAAdd.run (swapLayer 855 (portTargets f.ports) f.g1) List.nil s₁ = u := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ u, ECDSAAdd.run (swapLayer 855 f.g2 f.g3) List.nil t1 = u := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ u, ECDSAAdd.run (swapLayer 855 f.g4 f.g5) List.nil t2 = u := ⟨_, rfl⟩
  obtain ⟨t4, ht4⟩ : ∃ u, ECDSAAdd.run (swapLayer 855 f.g6 f.g7) List.nil t3 = u := ⟨_, rfl⟩
  obtain ⟨t5, ht5⟩ : ∃ u, ECDSAAdd.run (swapLayer 856 (portTargets f.ports) f.g2) List.nil t4 = u := ⟨_, rfl⟩
  obtain ⟨t6, ht6⟩ : ∃ u, ECDSAAdd.run (swapLayer 856 f.g4 f.g6) List.nil t5 = u := ⟨_, rfl⟩
  obtain ⟨t7, ht7⟩ : ∃ u, ECDSAAdd.run (swapLayer 857 (portTargets f.ports) f.g4) List.nil t6 = u := ⟨_, rfl⟩
  have hs₂ : s₂ = t7 := by
    show ECDSAAdd.run f.swapNet List.nil (ECDSAAdd.run ((specialize f.selCode h).instantiate read) List.nil st) = t7
    rw [hs₁]
    simp only [swapNet, ECDSAAdd.run_append, ECDSAAdd.measurementCount_append, swapLayer_meas,
      Nat.add_zero, List.take_zero, List.drop_zero, List.take_nil, List.drop_nil]
    rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  rw [hs₂]
  have c1 : (855 : Wire) ∉ portTargets f.ports ++ f.g1 := mem_not_all f hg 855 hg.n855 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto)
  have c2 : (855 : Wire) ∉ f.g2 ++ f.g3 := mem_not_all f hg 855 hg.n855 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto)
  have c3 : (855 : Wire) ∉ f.g4 ++ f.g5 := mem_not_all f hg 855 hg.n855 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto)
  have c4 : (855 : Wire) ∉ f.g6 ++ f.g7 := mem_not_all f hg 855 hg.n855 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto)
  have c5 : (856 : Wire) ∉ portTargets f.ports ++ f.g2 := mem_not_all f hg 856 hg.n856 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto)
  have c6 : (856 : Wire) ∉ f.g4 ++ f.g6 := mem_not_all f hg 856 hg.n856 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto)
  have c7 : (857 : Wire) ∉ portTargets f.ports ++ f.g4 := mem_not_all f hg 857 hg.n857 _ _ (fun w hw => by simp only [garb, List.mem_append] at hw ⊢; tauto)
  have nd1 := hnd_pair (portTargets f.ports) f.g1 (fun w => by simp only [garb, List.count_append]; omega)
  have nd2 := hnd_pair f.g2 f.g3 (fun w => by simp only [garb, List.count_append]; omega)
  have nd3 := hnd_pair f.g4 f.g5 (fun w => by simp only [garb, List.count_append]; omega)
  have nd4 := hnd_pair f.g6 f.g7 (fun w => by simp only [garb, List.count_append]; omega)
  have nd5 := hnd_pair (portTargets f.ports) f.g2 (fun w => by simp only [garb, List.count_append]; omega)
  have nd6 := hnd_pair f.g4 f.g6 (fun w => by simp only [garb, List.count_append]; omega)
  have nd7 := hnd_pair (portTargets f.ports) f.g4 (fun w => by simp only [garb, List.count_append]; omega)
  obtain ⟨p1, fr1, -⟩ := swapLayer_run 855 _ _ c1 nd1 (by rw [lt, hg.len1]) s₁ List.nil
  rw [ht1] at p1 fr1
  obtain ⟨p2, fr2, -⟩ := swapLayer_run 855 _ _ c2 nd2 (by rw [hg.len2, hg.len3]) t1 List.nil
  rw [ht2] at p2 fr2
  obtain ⟨p3, fr3, -⟩ := swapLayer_run 855 _ _ c3 nd3 (by rw [hg.len4, hg.len5]) t2 List.nil
  rw [ht3] at p3 fr3
  obtain ⟨p4, fr4, -⟩ := swapLayer_run 855 _ _ c4 nd4 (by rw [hg.len6, hg.len7]) t3 List.nil
  rw [ht4] at p4 fr4
  obtain ⟨p5, fr5, -⟩ := swapLayer_run 856 _ _ c5 nd5 (by rw [lt, hg.len2]) t4 List.nil
  rw [ht5] at p5 fr5
  obtain ⟨p6, fr6, -⟩ := swapLayer_run 856 _ _ c6 nd6 (by rw [hg.len4, hg.len6]) t5 List.nil
  rw [ht6] at p6 fr6
  obtain ⟨p7, fr7, -⟩ := swapLayer_run 857 _ _ c7 nd7 (by rw [lt, hg.len4]) t6 List.nil
  rw [ht7] at p7 fr7
  have frame_out (w : Wire) (hw : w ∉ portTargets f.ports ++ f.garb) :
      s₁.basis w = st.basis w ∧ t1.basis w = st.basis w ∧ t2.basis w = st.basis w ∧
      t3.basis w = st.basis w ∧ t4.basis w = st.basis w ∧ t5.basis w = st.basis w ∧
      t6.basis w = st.basis w ∧ t7.basis w = st.basis w := by
    have hnt : w ∉ portTargets f.ports := fun h => hw (List.mem_append_left _ h)
    have hng : w ∉ f.garb := fun h => hw (List.mem_append_right _ h)
    have hng' : w ∉ f.g1 ∧ w ∉ f.g2 ∧ w ∉ f.g3 ∧ w ∉ f.g4 ∧ w ∉ f.g5 ∧ w ∉ f.g6 ∧ w ∉ f.g7 := by
      simp only [garb, List.mem_append, not_or] at hng; tauto
    have e0 := frame1 w hnt hng
    have e1 : t1.basis w = st.basis w := (fr1 w hnt hng'.1).trans e0
    have e2 : t2.basis w = st.basis w := (fr2 w hng'.2.1 hng'.2.2.1).trans e1
    have e3 : t3.basis w = st.basis w := (fr3 w hng'.2.2.2.1 hng'.2.2.2.2.1).trans e2
    have e4 : t4.basis w = st.basis w := (fr4 w hng'.2.2.2.2.2.1 hng'.2.2.2.2.2.2).trans e3
    have e5 : t5.basis w = st.basis w := (fr5 w hnt hng'.2.1).trans e4
    have e6 : t6.basis w = st.basis w := (fr6 w hng'.2.2.2.1 hng'.2.2.2.2.2.1).trans e5
    have e7 : t7.basis w = st.basis w := (fr7 w hnt hng'.2.2.2.1).trans e6
    exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  have f855 := frame_out 855 hg.n855
  have f856 := frame_out 856 hg.n856
  have f857 := frame_out 857 hg.n857
  -- Layer 1 (bit 855): (t,g1), (g2,g3), (g4,g5), (g6,g7)
  obtain ⟨T_1, G1_1⟩ := holds_swap read f.ports _ _ 855 (8*h) (8*h+1) (st.basis f.guard) s₁ List.nil c1 nd1 lt hg.len1 H0 H1
  rw [ht1, f855.1] at T_1 G1_1
  have H2_1 := holds_frame read f.ports f.g2 _ _ _ _ H2 (fun w hw => fr1 w (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw))
  have H3_1 := holds_frame read f.ports f.g3 _ _ _ _ H3 (fun w hw => fr1 w (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw))
  obtain ⟨G2_2, G3_2⟩ := holds_swap read f.ports _ _ 855 (8*h+2) (8*h+3) (st.basis f.guard) t1 List.nil c2 nd2 hg.len2 hg.len3 H2_1 H3_1
  rw [ht2, f855.2.1] at G2_2 G3_2
  have H4_2 := holds_frame read f.ports f.g4 _ _ _ _ H4 (fun w hw =>
    (fr2 w (hdisj_bank f.g4 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g4 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr1 w (hdisj_bank f.g4 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g4 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)))
  have H5_2 := holds_frame read f.ports f.g5 _ _ _ _ H5 (fun w hw =>
    (fr2 w (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr1 w (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)))
  obtain ⟨G4_3, G5_3⟩ := holds_swap read f.ports _ _ 855 (8*h+4) (8*h+5) (st.basis f.guard) t2 List.nil c3 nd3 hg.len4 hg.len5 H4_2 H5_2
  rw [ht3, f855.2.2.1] at G4_3 G5_3
  have H6_3 := holds_frame read f.ports f.g6 _ _ _ _ H6 (fun w hw =>
    (fr3 w (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr2 w (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr1 w (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw))))
  have H7_3 := holds_frame read f.ports f.g7 _ _ _ _ H7 (fun w hw =>
    (fr3 w (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr2 w (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr1 w (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw))))
  obtain ⟨G6_4, G7_4⟩ := holds_swap read f.ports _ _ 855 (8*h+6) (8*h+7) (st.basis f.guard) t3 List.nil c4 nd4 hg.len6 hg.len7 H6_3 H7_3
  rw [ht4, f855.2.2.2.1] at G6_4 G7_4
  -- Propagate T, G2, G4 to t4 for Layer 2 (bit 856): (t,g2), (g4,g6)
  have T_4 := holds_frame read f.ports _ _ _ _ _ T_1 (fun w hw =>
    (fr4 w (hdisj_bank (portTargets f.ports) _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank (portTargets f.ports) _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr3 w (hdisj_bank (portTargets f.ports) _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank (portTargets f.ports) _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr2 w (hdisj_bank (portTargets f.ports) _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank (portTargets f.ports) _ (fun u => by simp only [garb, List.count_append]; omega) w hw))))
  have G2_4 := holds_frame read f.ports f.g2 _ _ _ _ G2_2 (fun w hw =>
    (fr4 w (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr3 w (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)))
  obtain ⟨T_5, G2_5⟩ := holds_swap read f.ports _ _ 856 _ _ (st.basis f.guard) t4 List.nil c5 nd5 lt hg.len2 T_4 G2_4
  rw [ht5, f856.2.2.2.2.1] at T_5 G2_5
  have G4_5 := holds_frame read f.ports f.g4 _ _ _ _ G4_3 (fun w hw =>
    (fr5 w (hdisj_bank f.g4 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g4 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr4 w (hdisj_bank f.g4 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g4 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)))
  have G6_5 := holds_frame read f.ports f.g6 _ _ _ _ G6_4 (fun w hw =>
    fr5 w (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw))
  obtain ⟨G4_6, G6_6⟩ := holds_swap read f.ports _ _ 856 _ _ (st.basis f.guard) t5 List.nil c6 nd6 hg.len4 hg.len6 G4_5 G6_5
  rw [ht6, f856.2.2.2.2.2.1] at G4_6 G6_6
  -- Layer 3 (bit 857): (t,g4)
  have T_6 := holds_frame read f.ports _ _ _ _ _ T_5 (fun w hw =>
    fr6 w (hdisj_bank (portTargets f.ports) _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank (portTargets f.ports) _ (fun u => by simp only [garb, List.count_append]; omega) w hw))
  obtain ⟨T_7, G4_7⟩ := holds_swap read f.ports _ _ 857 _ _ (st.basis f.guard) t6 List.nil c7 nd7 lt hg.len4 T_6 G4_6
  rw [ht7, f857.2.2.2.2.2.2.1] at T_7 G4_7
  -- Propagate frozen garbage banks to final state `t7`
  have G1_F := holds_frame read f.ports f.g1 _ _ _ _ G1_1 (fun w hw =>
    (fr7 w (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr6 w (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr5 w (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr4 w (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr3 w (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr2 w (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g1 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)))))))
  have G2_F := holds_frame read f.ports f.g2 _ _ _ _ G2_5 (fun w hw =>
    (fr7 w (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr6 w (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g2 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)))
  have G3_F := holds_frame read f.ports f.g3 _ _ _ _ G3_2 (fun w hw =>
    (fr7 w (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr6 w (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr5 w (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr4 w (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr3 w (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g3 _ (fun u => by simp only [garb, List.count_append]; omega) w hw))))))
  have G5_F := holds_frame read f.ports f.g5 _ _ _ _ G5_3 (fun w hw =>
    (fr7 w (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr6 w (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr5 w (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr4 w (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g5 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)))))
  have G6_F := holds_frame read f.ports f.g6 _ _ _ _ G6_6 (fun w hw =>
    fr7 w (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g6 _ (fun u => by simp only [garb, List.count_append]; omega) w hw))
  have G7_F := holds_frame read f.ports f.g7 _ _ _ _ G7_4 (fun w hw =>
    (fr7 w (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    ((fr6 w (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw)).trans
    (fr5 w (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw) (hdisj_bank f.g7 _ (fun u => by simp only [garb, List.count_append]; omega) w hw))))
  have haddr : a = (st.basis 855).toNat + 2 * (st.basis 856).toNat + 4 * (st.basis 857).toNat + 8 * h := by
    have htv := hs.2.1; rw [hg.bitsEq] at htv
    simp only [tableAddressValue, wireValues, List.map_cons, boolWordToNat] at htv; omega
  have hr0 : (if st.basis 857 then (if st.basis 856 then (if st.basis 855 then 8*h+7 else 8*h+6) else (if st.basis 855 then 8*h+5 else 8*h+4))
      else (if st.basis 856 then (if st.basis 855 then 8*h+3 else 8*h+2) else (if st.basis 855 then 8*h+1 else 8*h))) = a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> cases hb2 : st.basis 857 <;> simp [hb0, hb1, hb2] at haddr ⊢ <;> omega
  have hr1 : (if st.basis 855 then 8*h else 8*h+1) = rowOf1 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> cases hb2 : st.basis 857 <;> simp [hb0, hb1, hb2, rowOf1] at haddr ⊢ <;> omega
  have hr2 : (if st.basis 856 then (if st.basis 855 then 8*h+1 else 8*h) else (if st.basis 855 then 8*h+3 else 8*h+2)) = rowOf2 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> cases hb2 : st.basis 857 <;> simp [hb0, hb1, hb2, rowOf2] at haddr ⊢ <;> omega
  have hr3 : (if st.basis 855 then 8*h+2 else 8*h+3) = rowOf3 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> cases hb2 : st.basis 857 <;> simp [hb0, hb1, hb2, rowOf3] at haddr ⊢ <;> omega
  have hr4 : (if st.basis 857 then (if st.basis 856 then (if st.basis 855 then 8*h+3 else 8*h+2) else (if st.basis 855 then 8*h+1 else 8*h))
      else (if st.basis 856 then (if st.basis 855 then 8*h+7 else 8*h+6) else (if st.basis 855 then 8*h+5 else 8*h+4))) = rowOf4 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> cases hb2 : st.basis 857 <;> simp [hb0, hb1, hb2, rowOf4] at haddr ⊢ <;> omega
  have hr5 : (if st.basis 855 then 8*h+4 else 8*h+5) = rowOf5 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> cases hb2 : st.basis 857 <;> simp [hb0, hb1, hb2, rowOf5] at haddr ⊢ <;> omega
  have hr6 : (if st.basis 856 then (if st.basis 855 then 8*h+5 else 8*h+4) else (if st.basis 855 then 8*h+7 else 8*h+6)) = rowOf6 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> cases hb2 : st.basis 857 <;> simp [hb0, hb1, hb2, rowOf6] at haddr ⊢ <;> omega
  have hr7 : (if st.basis 855 then 8*h+6 else 8*h+7) = rowOf7 a := by
    cases hb0 : st.basis 855 <;> cases hb1 : st.basis 856 <;> cases hb2 : st.basis 857 <;> simp [hb0, hb1, hb2, rowOf7] at haddr ⊢ <;> omega
  rw [hr0] at T_7; rw [hr1] at G1_F; rw [hr2] at G2_F; rw [hr3] at G3_F
  rw [hr4] at G4_7; rw [hr5] at G5_F; rw [hr6] at G6_F; rw [hr7] at G7_F
  refine ⟨by rw [p7, p6, p5, p4, p3, p2, p1, r1],
    fun w h1 h2 => (frame_out w (fun hm => by rcases List.mem_append.mp hm with h | h; exact h1 h; exact h2 h)).2.2.2.2.2.2.2, ?_, ?_⟩
  · intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; simp only [garbPorts, List.mem_append] at hp
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; exact G1_F i hi hgi
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; exact G2_F i hi hgi
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; exact G3_F i hi hgi
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; exact G4_7 i hi hgi
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; exact G5_F i hi hgi
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; exact G6_F i hi hgi
    · obtain ⟨i, hi, hgi, rfl⟩ := of_mem_regPorts _ _ _ p hp; exact G7_F i hi hgi
  · have hnd_app := List.nodup_append.mp hg.nodup
    have hd : ∀ w ∈ f.garb, w ∉ portTargets f.ports := fun w hw hm => hnd_app.2.2 w hm w hw rfl
    funext w
    by_cases hwg : w ∈ f.garb
    · rw [clearRegister_clean f.garb t7.basis w hwg]
      have hnt : w ∉ portTargets f.ports := hd w hwg
      rw [tableXorState_outside (portMask read f.ports a) _ _ w (fun hm => hnt (tableBitsMask_subset _ _ hm))]
      exact (hc w (List.mem_append_right _ hwg)).symm
    · rw [MeasuredClear.clearRegister_frame f.garb t7.basis w hwg]
      by_cases hwt : w ∈ portTargets f.ports
      · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hwt
        have hi' : i < f.ports.length := by simpa [portTargets] using hi
        have hT := T_7 i hi' hi; rw [he] at hT
        have hp : f.ports[i]'hi' ∈ f.ports := List.getElem_mem hi'
        have htg : (f.ports[i]'hi').target = w := by simpa [portTargets, List.getElem_map] using he
        have hsel' := port_selected read f.ports a hnd_app.1 (f.ports[i]'hi') hp
        rw [htg] at hsel'
        have hcw := hc w (List.mem_append_left _ hwt)
        simp only [tableXorState, hsel', hcw, Bool.false_xor]; exact hT
      · rw [(frame_out w (fun hm => by rcases List.mem_append.mp hm with h | h; exact hwt h; exact hwg h)).2.2.2.2.2.2.2]
        exact (tableXorState_outside _ _ _ _ (fun hm => hwt (tableBitsMask_subset _ _ hm))).symm

theorem load_sim (read : ConstantBit n → Bool) (hg : f.Geo) :
    ∃ cs : List ℂ, List.Forall₂
      (fun b c => ∀ a (st : ECDSAAdd.State),
        SimulationValid f.bits f.paths f.root a st →
        Clean (portTargets f.ports ++ f.garb) st.basis →
        b.kraus (Bridge.signedKet st) = c • Bridge.signedKet
          (ECDSAAdd.run f.swapNet List.nil
            (ECDSAAdd.run ((specialize f.selCode (tableAddressValue f.selBits st.basis)).instantiate read) List.nil st)))
      (f.loadSource read).run cs ∧ (cs.map Complex.normSq).sum = 1 := by
  have hp1 : ∀ i ∈ f.selCode, PlacedPair f.selBits f.selPaths f.root i := fun i hi => by
    simp only [selCode, List.mem_singleton] at hi; subst hi; exact placed_implies_pair _ _ _ _ (sel_placed f hg)
  obtain ⟨c1, a1, m1⟩ := pair_source_simulation read f.selBits f.selPaths f.root hg.selLen.ge f.selCode hp1
  obtain ⟨c2, a2, m2⟩ := literal_simulation f.swapNet
  have h1 : ∀ a (st : ECDSAAdd.State), SimulationValid f.bits f.paths f.root a st →
      SimulationValid f.selBits f.selPaths f.root (tableAddressValue f.selBits st.basis) st :=
    fun a st hs => ⟨fun w hw => hs.1 w (hg.pathsSub w hw), rfl, hs.2.2⟩
  refine ⟨coherentSeqCoefficients c1 c2, ?_, by rw [simulationCoefficients_mass, m1, m2]; norm_num⟩
  rw [loadSource, AdaptiveCircuit.run_seq]
  apply simulationAligned_seq a1 a2
  intro b₁ k₁ b₂ k₂ hb₁ hb₂ a st hs _
  obtain ⟨m, hm, hb₁⟩ := hb₁
  have hm0 : m = List.nil := List.eq_nil_of_length_eq_zero (by simpa [selCode, literalRecords] using hm)
  have hh0 : b₂.history = List.nil := List.eq_nil_of_length_eq_zero (by
    rw [hb₂.1]; simp [swapNet, ECDSAAdd.measurementCount_append, swapLayer_meas])
  change b₂.kraus (b₁.kraus (Bridge.signedKet st)) = _
  rw [hb₁ _ st (h1 a st hs), map_smul, hb₂.2, hm0, hh0]; simp [smul_smul]

end SS3R

/-! ### Concrete 256-bit `SS2R(196) + SS3R(60)` Instances on `List.range 1355` -/

def rows1355 (k : Nat) (a : Nat) : Fin (2 ^ k) := ⟨a % 2 ^ k, Nat.mod_lt a (Nat.two_pow_pos k)⟩

def fieldPorts (k : Nat) (field : PointField) (off : Nat) (targets : List Wire)
    (hoff : off + targets.length ≤ 256) : List (LookupPort (2 ^ k)) :=
  List.ofFn (fun i : Fin targets.length => ⟨fun a => ⟨rows1355 k a, field, ⟨off + i.val, by omega⟩⟩, true, targets[i]⟩)

theorem fieldPorts_targets (k : Nat) (field : PointField) (off : Nat) (targets : List Wire)
    (hoff : off + targets.length ≤ 256) :
    portTargets (fieldPorts k field off targets hoff) = targets := by
  unfold portTargets fieldPorts
  apply List.ext_getElem
  · simp
  · intro i hi _; simp

theorem fieldPorts_length (k : Nat) (field : PointField) (off : Nat) (targets : List Wire)
    (hoff : off + targets.length ≤ 256) :
    (fieldPorts k field off targets hoff).length = targets.length := by
  have := congrArg List.length (fieldPorts_targets k field off targets hoff)
  simpa [portTargets] using this

def ss2Lo (k : Nat) (field : PointField) : SS2R (2 ^ k) where
  root := rootWire
  bits := bitsW k
  paths := pathBank15
  selBits := (bitsW k).drop 2
  selPaths := pathBank15.take (k - 2)
  guard := guardWire
  ports := fieldPorts k field 0 cWordLo (by rw [cWordLo_len]; decide)
  g1 := (cleanData806.drop 196).take 196
  g2 := (cleanData806.drop 392).take 196
  g3 := (cleanData806.drop 588).take 196

def ss3Hi (k : Nat) (field : PointField) : SS3R (2 ^ k) where
  root := rootWire
  bits := bitsW k
  paths := pathBank15
  selBits := (bitsW k).drop 3
  selPaths := pathBank15.take (k - 3)
  guard := guardWire
  ports := fieldPorts k field 196 cWordHi (by simp [cWordHi_len])
  g1 := (cleanData806.drop 256).take 60
  g2 := (cleanData806.drop 316).take 60
  g3 := (cleanData806.drop 376).take 60
  g4 := (cleanData806.drop 436).take 60
  g5 := (cleanData806.drop 496).take 60
  g6 := (cleanData806.drop 556).take 60
  g7 := (cleanData806.drop 616).take 60

theorem ss2Lo_geo {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) : (ss2Lo k field).Geo := by
  have hnd := cleanData806_nodup
  have hpt : portTargets (ss2Lo k field).ports = cleanData806.take 196 := by
    simp [ss2Lo, fieldPorts_targets, cWordLo, cWord, List.take_take]
  have hcat : portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb = cleanData806.take 784 := by
    rw [hpt]; unfold SS2R.garb; dsimp only [ss2Lo]
    rw [← List.append_assoc, ← List.append_assoc, ← List.take_add, ← List.take_add, ← List.take_add]
  have hnd784 : (portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb).Nodup := by
    rw [hcat]; exact hnd.sublist (List.take_sublist 784 _)
  have hmem784 (w : Wire) (hw : w ∈ portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb) : w ∈ cleanData806 := by
    rw [hcat] at hw; exact List.mem_of_mem_take hw
  refine {
    bitsEq := by rcases hk with rfl | rfl <;> rfl
    pathsSub := fun w hw => List.mem_of_mem_take hw
    selLen := by rcases hk with rfl | rfl <;> simp [ss2Lo, bitsW_len, pathBank15_len]
    selNodup := by rcases hk with rfl | rfl <;> (dsimp only [ss2Lo, guardWire, bitsW, pathBank15]; decide)
    selDisj := by
      rw [List.disjoint_left]; intro w hw hm
      have hcd := (mem_cleanData806_iff w).mp (hmem784 w hm)
      dsimp only [ss2Lo, rootWire, guardWire] at hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with (rfl | rfl | hw) | hw
      · rcases hcd with h | h | h | h | h <;> omega
      · rcases hcd with h | h | h | h | h <;> omega
      · have h1 := List.mem_of_mem_drop hw
        rw [bitsW, List.mem_range'_1] at h1
        rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
      · have h1 := List.mem_of_mem_take hw
        rw [pathBank15, List.mem_range'_1] at h1
        rcases hcd with h | h | h | h | h <;> omega
    len1 := by simp [ss2Lo, fieldPorts_length, cWordLo_len, cleanData806_len]
    len2 := by simp [ss2Lo, fieldPorts_length, cWordLo_len, cleanData806_len]
    len3 := by simp [ss2Lo, fieldPorts_length, cWordLo_len, cleanData806_len]
    nodup := hnd784
    n855 := fun hm => by have h := (mem_cleanData806_iff 855).mp (hmem784 855 hm); rcases h with h | h | h | h | h <;> omega
    n856 := fun hm => by have h := (mem_cleanData806_iff 856).mp (hmem784 856 hm); rcases h with h | h | h | h | h <;> omega
  }

theorem ss3Hi_geo {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) : (ss3Hi k field).Geo := by
  have hnd := cleanData806_nodup
  have hpt : portTargets (ss3Hi k field).ports = (cleanData806.drop 196).take 60 := by
    rw [ss3Hi, fieldPorts_targets, cWordHi, cWord, List.drop_take]
  have hcat : portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb = (cleanData806.drop 196).take 480 := by
    rw [hpt]; unfold SS3R.garb; dsimp only [ss3Hi]
    have hstep (a b c : Nat) : (cleanData806.drop a).take b ++ (cleanData806.drop (a + b)).take c = (cleanData806.drop a).take (b + c) := by
      rw [← List.drop_drop, ← List.take_add]
    simp only [← List.append_assoc]
    rw [hstep 196 60 60, hstep 196 120 60, hstep 196 180 60, hstep 196 240 60,
        hstep 196 300 60, hstep 196 360 60, hstep 196 420 60]
  have hnd480 : (portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb).Nodup := by
    rw [hcat]; exact slice_nodup hnd 196 480
  have hmem480 (w : Wire) (hw : w ∈ portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb) : w ∈ cleanData806 := by
    rw [hcat] at hw; exact slice_mem cleanData806 196 480 hw
  refine {
    bitsEq := by rcases hk with rfl | rfl <;> rfl
    pathsSub := fun w hw => List.mem_of_mem_take hw
    selLen := by rcases hk with rfl | rfl <;> simp [ss3Hi, bitsW_len, pathBank15_len]
    selNodup := by rcases hk with rfl | rfl <;> (dsimp only [ss3Hi, guardWire, bitsW, pathBank15]; decide)
    selDisj := by
      rw [List.disjoint_left]; intro w hw hm
      have hcd := (mem_cleanData806_iff w).mp (hmem480 w hm)
      dsimp only [ss3Hi, rootWire, guardWire] at hw
      simp only [List.mem_cons, List.mem_append] at hw
      rcases hw with (rfl | rfl | hw) | hw
      · rcases hcd with h | h | h | h | h <;> omega
      · rcases hcd with h | h | h | h | h <;> omega
      · have h1 := List.mem_of_mem_drop hw
        rw [bitsW, List.mem_range'_1] at h1
        rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
      · have h1 := List.mem_of_mem_take hw
        rw [pathBank15, List.mem_range'_1] at h1
        rcases hcd with h | h | h | h | h <;> omega
    len1 := by simp [ss3Hi, fieldPorts_length, cWordHi_len, cleanData806_len]
    len2 := by simp [ss3Hi, fieldPorts_length, cWordHi_len, cleanData806_len]
    len3 := by simp [ss3Hi, fieldPorts_length, cWordHi_len, cleanData806_len]
    len4 := by simp [ss3Hi, fieldPorts_length, cWordHi_len, cleanData806_len]
    len5 := by simp [ss3Hi, fieldPorts_length, cWordHi_len, cleanData806_len]
    len6 := by simp [ss3Hi, fieldPorts_length, cWordHi_len, cleanData806_len]
    len7 := by simp [ss3Hi, fieldPorts_length, cWordHi_len, cleanData806_len]
    nodup := hnd480
    n855 := fun hm => by have h := (mem_cleanData806_iff 855).mp (hmem480 855 hm); rcases h with h | h | h | h | h <;> omega
    n856 := fun hm => by have h := (mem_cleanData806_iff 856).mp (hmem480 856 hm); rcases h with h | h | h | h | h <;> omega
    n857 := fun hm => by have h := (mem_cleanData806_iff 857).mp (hmem480 857 hm); rcases h with h | h | h | h | h <;> omega
  }

/-! ## Section 4. `FixupSpec1355` on `List.range 1355` (`k = 16` via `fixupProgram8`, `k = 17` via `fixupProgram9`) -/

def portPhase1355 {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) : ℂ :=
  match data, outcomes with
  | q :: qs, o :: os =>
      (if o && decide (read (q.ref a) = q.value) then -1 else 1) * portPhase1355 qs os read a
  | _, _ => 1

theorem portPhase1355_append {n : Nat} (d1 d2 : List (MeasuredClear.ClearPort n)) (o1 o2 : List Bool)
    (hl : o1.length = d1.length) (read : ConstantBit n → Bool) (a : Nat) :
    portPhase1355 (d1 ++ d2) (o1 ++ o2) read a = portPhase1355 d1 o1 read a * portPhase1355 d2 o2 read a := by
  induction d1 generalizing o1 with
  | nil => cases o1 with | nil => simp [portPhase1355] | cons _ _ => simp at hl
  | cons q qs ih =>
    cases o1 with
    | nil => simp at hl
    | cons o os => simp only [List.cons_append, portPhase1355, mul_assoc, ih os (by simpa using hl)]

theorem portPhase1355_eq_registerXPhase {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) (u : BasisState)
    (hu : ∀ q ∈ data, u q.target = decide (read (q.ref a) = q.value)) :
    portPhase1355 data outcomes read a = registerXPhase (data.map MeasuredClear.ClearPort.target) outcomes u := by
  induction data generalizing outcomes with
  | nil => simp [portPhase1355, registerXPhase]
  | cons q qs ih =>
    cases outcomes with
    | nil => simp [portPhase1355, registerXPhase]
    | cons o os =>
      simp only [List.map_cons, portPhase1355, registerXPhase, hu q List.mem_cons_self]
      rw [ih os (fun q' hq' => hu q' (List.mem_cons_of_mem _ hq'))]

theorem portPhase1355_mul_self {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) :
    portPhase1355 data outcomes read a * portPhase1355 data outcomes read a = 1 := by
  induction data generalizing outcomes with
  | nil => simp [portPhase1355]
  | cons q qs ih =>
    cases outcomes with
    | nil => simp [portPhase1355]
    | cons o os =>
      simp only [portPhase1355]
      have h1 : (if o && decide (read (q.ref a) = q.value) then (-1 : ℂ) else 1) *
          (if o && decide (read (q.ref a) = q.value) then (-1 : ℂ) else 1) = 1 := by split_ifs <;> norm_num
      calc _ = ((if o && decide (read (q.ref a) = q.value) then (-1 : ℂ) else 1) *
                 (if o && decide (read (q.ref a) = q.value) then (-1 : ℂ) else 1)) *
                (portPhase1355 qs os read a * portPhase1355 qs os read a) := by ring
        _ = 1 * 1 := by rw [h1, ih os]
        _ = 1 := one_mul 1

private theorem fixupFactor8_eq_portPhase1355 {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (hl : outcomes.length = data.length)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (MeasuredClear.hotBank8 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (t : BasisState) (a : Nat) (hhot : MeasuredClear.HotClean8 hot t)
    (haddr : 256 * tree.routeLabel t + MeasuredClear.hotAddress8 low t = a)
    (hroot : t root = true) :
    MeasuredClear.fixupFactor8 data outcomes read low hot tree root t =
      portPhase1355 data outcomes read a := by
  induction data generalizing outcomes with
  | nil =>
    cases outcomes with
    | nil =>
      have h0 := MeasuredClear.fixupFactor8_loaded (List.nil : List (MeasuredClear.ClearPort n)) List.nil
        read low hot tree root paths hi hdlow hbank t (fun _ => false) hhot (by simp)
      simpa [portPhase1355, registerXPhase] using h0
    | cons _ _ => simp at hl
  | cons q qs ih =>
    cases outcomes with
    | nil => simp at hl
    | cons o os =>
      have hsp := MeasuredClear.fixupFactor8_append (q :: List.nil) qs (o :: List.nil) os rfl read low hot tree root t
      have h1 := MeasuredClear.fixupFactor8_loaded (q :: List.nil) (o :: List.nil)
        read low hot tree root paths hi hdlow hbank t (fun _ => decide (read (q.ref a) = q.value)) hhot (by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; rw [haddr, hroot, Bool.true_and])
      have h2 := ih os (by simpa using hl)
      simpa only [List.cons_append, List.nil_append, portPhase1355, registerXPhase, List.map_cons, List.map_nil, mul_one] using
        hsp.trans (congrArg₂ (· * ·) h1 h2)

private theorem fixupFactor9_eq_portPhase1355 {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (hl : outcomes.length = data.length)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (MeasuredClear.hotBank9 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (t : BasisState) (a : Nat) (hhot : MeasuredClear.HotClean9 hot t)
    (haddr : 512 * tree.routeLabel t + MeasuredClear.hotAddress9 low t = a)
    (hroot : t root = true) :
    MeasuredClear.fixupFactor9 data outcomes read low hot tree root t =
      portPhase1355 data outcomes read a := by
  let prepared := Classical.run (MeasuredClear.hotPrepare9 low hot) t
  have hframe (w : Wire) (hw : w ∈ root :: tree.indexWires.dedup ++ paths) : prepared w = t w :=
    MeasuredClear.hotPrepare_frame9 low hot t w (fun i he =>
      List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) hw)
  have hrt : prepared root = true := (hframe root (by simp)).trans hroot
  have hroute : tree.routeLabel prepared = tree.routeLabel t :=
    tree.routeLabel_congr prepared t (fun w hw => hframe w (by simp [hw]))
  let selected : Fin 512 := ⟨MeasuredClear.hotAddress9 low t, MeasuredClear.hotAddress_bound9 low t⟩
  have hmark : ∀ i, prepared (hot i) = decide (i = selected) := fun i => by
    simpa only [Fin.ext_iff] using MeasuredClear.hotPrepare_marker9 low hot hi hdlow t hhot i
  change MeasuredClear.phaseLookupFactor (MeasuredClear.logicalPorts9 data outcomes hot) read
      MeasuredClear.boolHistory tree root prepared = portPhase1355 data outcomes read a
  unfold MeasuredClear.phaseLookupFactor
  induction data generalizing outcomes with
  | nil =>
    cases outcomes with
    | nil =>
      simp only [MeasuredClear.logicalPorts9, MeasuredClear.phasePorts9, List.zip_nil_right,
        List.flatMap_nil, MeasuredClear.recordTargets, List.filter_nil, List.filterMap_nil,
        MeasuredClear.xorPhase, List.map_nil, List.prod_nil, portPhase1355]
    | cons _ _ => simp at hl
  | cons q qs ih =>
    cases outcomes with
    | nil => simp at hl
    | cons o os =>
      rw [MeasuredClear.logicalPorts_cons9, MeasuredClear.recordTargets_append, MeasuredClear.xorPhase_append,
        MeasuredClear.phasePorts_block9 q o hot read (tree.routeLabel prepared) root prepared selected hmark,
        hrt, Bool.true_and, ih os (by simpa using hl), hroute, haddr]; rfl

/-- Generic fixup backend directly on `List.range 1355` with `q = 0, y = 1`. -/
structure FixupSpec1355 (k : Nat) (data : List (MeasuredClear.ClearPort (2 ^ k))) where
  prog : (cur : Nat) → List (Fin cur) → CatProg (2 ^ k) cur
  tof : Nat
  fin : Nat
  slots : Nat
  finish_eq : ∀ cur rs, (prog cur rs).finish = cur + fin
  removed21 : ∀ cur rs, removed 21 (prog cur rs).prog = 0
  tCount : ∀ read cur rs hh, ((prog cur rs).prog.instantiate read hh).tCount ≤ 4 * tof
  slots_le : ∀ cur rs, (prog cur rs).prog.gateSlots ≤ slots
  wires_sub : ∀ cur rs, ChallengeMigration.straightWires (prog cur rs).prog ⊆ support1355
  wellFormed : ∀ cur rs, (prog cur rs).prog.WellFormed
  sim : ∀ (read : ConstantBit (2 ^ k) → Bool) (os : List Bool), os.length = data.length →
    ∀ (cur : Nat) (rs : List (Fin cur)) (hh : Fin cur → Bool), rs.map hh = os →
    ∃ cs : List ℂ, List.Forall₂
      (fun b c => ∀ (a : Nat) (t : BasisState),
        tableAddressValue (bitsW k) t = a → CleanOutside1355 t →
        b.kraus (Prep yWire (ket t)) = (c * portPhase1355 data os read a) • Prep yWire (ket t))
      ((prog cur rs).prog.instantiate read hh).run cs ∧ (cs.map Complex.normSq).sum = 1

private theorem surround_X_run {n cur fin : Nat} (raw : Straight n cur fin)
    (read : ConstantBit n → Bool) (hh : Fin cur → Bool) :
    ((((CatProg.lit (n := n) (start := cur) [.X rootWire]).append
        ⟨(compileLower qWire yWire raw cur id).finish, (compileLower qWire yWire raw cur id).program⟩).append
      (CatProg.lit [.X rootWire])).prog.instantiate read hh).run =
      ((compileLower qWire yWire raw cur id).program.instantiate read hh).run.map (fun br =>
        ⟨br.history, ((Quantum.run [.X rootWire]).comp br.kraus).comp (Quantum.run [.X rootWire])⟩) := by
  have h1 : (((CatProg.lit (n := n) (start := cur) [.X rootWire]).append
        ⟨(compileLower qWire yWire raw cur id).finish, (compileLower qWire yWire raw cur id).program⟩).append
      (CatProg.lit [.X rootWire])).prog =
      ((CatProg.lit [.X rootWire]).prog.append (compileLower qWire yWire raw cur id).program).append
        (CatProg.lit [.X rootWire]).prog := rfl
  rw [h1, indep_append_run _ _ (CatProg.lit_indep _) read hh, AdaptiveCircuit.run_seq, CatProg.lit_run]
  have hleft : (((CatProg.lit (n := n) (start := cur) [.X rootWire]).prog.append
      (compileLower qWire yWire raw cur id).program).instantiate read hh).run =
      ((compileLower qWire yWire raw cur id).program.instantiate read hh).run.map (fun br =>
        ⟨br.history, br.kraus.comp (Quantum.run [.X rootWire])⟩) := by
    simp only [CatProg.lit, AndGadget.literals, List.foldr_cons, List.foldr_nil,
      Straight.append, Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.run,
      Quantum.run_singleton, List.map_map]
    rfl
  rw [hleft]
  simp only [Instrument.seq, List.flatMap_map, List.map_singleton, List.map_map, Function.comp_def]
  induction ((compileLower qWire yWire raw cur id).program.instantiate read hh).run with
  | nil => rfl
  | cons br rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.singleton_append]
    refine congrArg₂ List.cons ?_ ih
    simp only [InstrumentBranch.seq, List.append_nil]
    exact congrArg (InstrumentBranch.mk br.history) (LinearMap.comp_assoc _ _ _).symm

-- `k = 16`: 8-bit low / 8-bit high (`502` Tof, `hot8W = 873..1128`)
def low8_1355 (i : Fin 8) : Wire := 855 + i.val
def high8_16 : List Wire := List.range' 863 8
def fixPaths8_1355 : List Wire := List.range' 838 8
def fixScratch_1355 : Wire := spare1
def hot8_1355 (i : Fin 256) : Wire := 873 + i.val
def tree8_16 : UnaryActionTree := tableAddressTree high8_16 0 1

def rawFixup16 (data : List (MeasuredClear.ClearPort (2 ^ 16))) (cur : Nat) (rs : List (Fin cur)) :=
  MeasuredClear.fixupProgram8 data rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355

def compiledFixup16 (data : List (MeasuredClear.ClearPort (2 ^ 16))) (cur : Nat) (rs : List (Fin cur)) : CatProg (2 ^ 16) cur :=
  let r := compileLower qWire yWire (rawFixup16 data cur rs) cur id
  ((CatProg.lit [.X rootWire]).append ⟨r.finish, r.program⟩).append (CatProg.lit [.X rootWire])

private theorem tree8_16_layout : tree8_16.Layout rootWire fixPaths8_1355 :=
  tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
private theorem tree8_16_nodes : tree8_16.internalNodes = 255 := by
  have h := tableAddressTree_nodes high8_16 0 1
  have hl : high8_16.length = 8 := by decide
  rw [hl] at h; unfold tree8_16; omega
private theorem tree8_16_leaves : tree8_16.leaves = 256 := by
  simpa [tree8_16, high8_16] using MeasuredClear.addressTree_leaves high8_16 0 1
private theorem tree8_16_index : tree8_16.indexWires.dedup = high8_16 :=
  tableAddressTree_index high8_16 0 1 (by decide)
private theorem hot8_1355_inj : Function.Injective hot8_1355 := fun a b h => by
  apply Fin.ext; simp only [hot8_1355] at h; dsimp only [Wire] at h; omega
private theorem low8_ne_hot8 (i : Fin 8) (j : Fin 256) : low8_1355 i ≠ hot8_1355 j := by
  have hi := i.isLt; have hj := j.isLt; simp only [low8_1355, hot8_1355]; dsimp only [Wire]; omega
private theorem hot8_disj : (MeasuredClear.hotBank8 hot8_1355).Disjoint (rootWire :: tree8_16.indexWires.dedup ++ fixPaths8_1355) := by
  rw [List.disjoint_left]; intro w hw hm; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw; have hj := j.isLt
  rw [tree8_16_index] at hm
  simp only [rootWire, fixPaths8_1355, high8_16, hot8_1355, List.mem_cons, List.mem_append, List.mem_range'_1, or_assoc] at hm
  dsimp only [Wire] at hm
  rcases hm with h | h | h <;> (omega)
private theorem scratch_not_tree8 : fixScratch_1355 ∉ rootWire :: tree8_16.indexWires.dedup ++ fixPaths8_1355 := by
  rw [tree8_16_index]; decide
private theorem scratch_not_hot8 : fixScratch_1355 ∉ MeasuredClear.hotBank8 hot8_1355 := by
  intro hm; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm; simp only [hot8_1355, fixScratch_1355, spare1] at hj; dsimp only [Wire] at hj; omega
private theorem low8_high_eq_bits16 :
    [MeasuredClear.lowN8 low8_1355 0, MeasuredClear.lowN8 low8_1355 1,
     MeasuredClear.lowN8 low8_1355 2, MeasuredClear.lowN8 low8_1355 3,
     MeasuredClear.lowN8 low8_1355 4, MeasuredClear.lowN8 low8_1355 5,
     MeasuredClear.lowN8 low8_1355 6, MeasuredClear.lowN8 low8_1355 7] ++ high8_16 = bitsW 16 := by
  unfold bitsW high8_16; decide

attribute [local irreducible] rawFixup16 compiledFixup16 tree8_16

def fixupSpec16 (data : List (MeasuredClear.ClearPort (2 ^ 16))) (hlen : data.length ≤ 8192) :
    FixupSpec1355 16 data := by
  have hadd (cur : Nat) (rs : List (Fin cur)) : AndGadget.added (rawFixup16 data cur rs) = 502 := by
    rw [rawFixup16]
    have hres := MeasuredClear.fixupProgram_residue8 data rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355
    have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.fixupProgram_tCount8 data rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355
      tree8_16_layout (fun _ => false) (fun _ => false)
    rw [tree8_16_nodes] at ht
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  have hwires (cur : Nat) (rs : List (Fin cur)) :
      ChallengeMigration.straightWires (rawFixup16 data cur rs) ⊆ List.range' 2 1353 := by
    let S := List.range' 2 1353
    have hmS (w : Nat) (hlo : 2 ≤ w) (hhi : w < 1355) : w ∈ S := List.mem_range'_1.mpr ⟨hlo, by omega⟩
    rw [rawFixup16, WEX.support_agrees]
    refine MeasuredClear.fixupProgram_within8 _ _ _ _ _ _ _ _ S
      (hmS rootWire (by decide) (by decide)) (hmS fixScratch_1355 (by decide) (by decide))
      (fun i => hmS _ (by simp [low8_1355]; omega) (by have := i.isLt; simp [low8_1355]; omega))
      (fun i => hmS _ (by simp [hot8_1355]; omega) (by have := i.isLt; simp [hot8_1355]; omega))
      (fun w hw => by
        rw [tree8_16] at hw
        have h1 : w ∈ high8_16 := (tableAddressTree_mem_index high8_16 0 1 w).mp hw
        simp only [high8_16, List.mem_range'_1] at h1; exact hmS w (by omega) (by omega))
      (fun w hw => by simp only [fixPaths8_1355, List.mem_range'_1] at hw; exact hmS w (by omega) (by omega))
  have hav (cur : Nat) (rs : List (Fin cur)) :
      qWire ∉ ChallengeMigration.straightWires (rawFixup16 data cur rs) ∧
      yWire ∉ ChallengeMigration.straightWires (rawFixup16 data cur rs) :=
    ⟨fun hm => by have := List.mem_range'_1.mp (hwires cur rs hm); simp [qWire] at this,
     fun hm => by have := List.mem_range'_1.mp (hwires cur rs hm); simp [yWire] at this⟩
  have hwf_raw (cur : Nat) (rs : List (Fin cur)) : (rawFixup16 data cur rs).WellFormed := by
    rw [rawFixup16]
    exact MeasuredClear.fixupProgram_wellFormed8 _ _ _ _ _ _ _ _
      tree8_16_layout hot8_1355_inj low8_ne_hot8 scratch_not_tree8 scratch_not_hot8
  exact {
    prog := compiledFixup16 data
    tof := 502
    fin := 1012
    slots := 10000000000
    finish_eq := fun cur rs => by
      rw [compiledFixup16]
      change (compileLower qWire yWire (rawFixup16 data cur rs) cur id).finish = cur + 1012
      have hfin := compileLower_finish qWire yWire (rawFixup16 data cur rs) cur id
      have ha := hadd cur rs
      have hrec : MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355) + 255 = 510 := by
        rw [(MeasuredClear.recordUnary_counts tree8_16 rootWire fixPaths8_1355 tree8_16_layout 0).1, tree8_16_nodes]
      omega
    removed21 := fun cur rs => by
      rw [compiledFixup16]; dsimp only [CatProg.append]
      rw [LocalFour.removed_append, LocalFour.removed_append, CatProg.lit_removed, CatProg.lit_removed,
        compileLower_removed18 qWire yWire (rawFixup16 data cur rs) cur id,
        removed18_zero_of_residue (rawFixup16 data cur rs) (by rw [rawFixup16]; exact MeasuredClear.fixupProgram_residue8 _ _ _ _ _ _ _ _)]
      rfl
    tCount := fun read cur rs hh => by
      rw [compiledFixup16]; dsimp only [CatProg.append]
      rw [indep_append_tCount _ _ (CatProg.lit_indep _) read hh, CatProg.lit_tCount]
      have hlt : ShorECDLP.tCount [.X rootWire] = 0 := rfl
      rw [hlt, Nat.add_zero]
      have h1 : (((CatProg.lit (n := 2 ^ 16) (start := cur) [.X rootWire]).prog.append
          (compileLower qWire yWire (rawFixup16 data cur rs) cur id).program).instantiate read hh).tCount ≤
          ((CatProg.lit (n := 2 ^ 16) (start := cur) [.X rootWire]).prog.instantiate read hh).tCount + 4 * 502 :=
        YBlindingQrom.straight_append_tCount_le _ _ read hh _ _ le_rfl (fun h' => by
          have hc := compileLower_tCount qWire yWire (rawFixup16 data cur rs) cur id read h'
          have hw := ConditionalCatalyst.weight4_zero (rawFixup16 data cur rs)
            (by rw [rawFixup16]; exact MeasuredClear.fixupProgram_residue8 _ _ _ _ _ _ _ _)
          rw [hadd cur rs] at hw; exact hc.trans (le_of_eq hw))
      rw [CatProg.lit_tCount, hlt, Nat.zero_add] at h1; exact h1
    slots_le := fun cur rs => by
      rw [compiledFixup16]; dsimp only [CatProg.append]
      rw [Straight.gateSlots_append, Straight.gateSlots_append, CatProg.lit_slots, CatProg.lit_slots]
      have hcl := compileLower_slots qWire yWire (rawFixup16 data cur rs) cur id
      have hfs := MeasuredClear.fixupProgram_slots8 data rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355 tree8_16_layout
      rw [tree8_16_leaves, tree8_16_nodes] at hfs
      rw [hadd cur rs] at hcl
      have hmin : min data.length rs.length ≤ 8192 := (Nat.min_le_left _ _).trans hlen
      simp only [rawFixup16, List.length_cons, List.length_nil] at hcl ⊢; omega
    wires_sub := fun cur rs => by
      have hx : circuitWires [.X rootWire] ⊆ support1355 := by
        intro w hw; simp [circuitWires, gateWires, rootWire] at hw; subst hw; exact List.mem_range.mpr (by decide)
      rw [compiledFixup16]; dsimp only [CatProg.append]
      rw [straightWires_append, straightWires_append, CatProg.lit_wires, CatProg.lit_wires]
      refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨hx, ?_⟩, hx⟩
      exact compileLower_straightWires qWire yWire (rawFixup16 data cur rs) support1355
        (fun w hw => List.mem_range.mpr (by have := List.mem_range'_1.mp (hwires cur rs hw); omega))
        (List.mem_range.mpr (by decide)) (List.mem_range.mpr (by decide)) cur id
    wellFormed := fun cur rs => by
      rw [compiledFixup16]; dsimp only [CatProg.append]
      exact straight_append_wellFormed _ _
        (straight_append_wellFormed _ _ (CatProg.lit_wellFormed [.X rootWire] (by simp [CircuitWellFormed, Gate.WellFormed]))
          (compileLower_wellFormed qWire yWire (rawFixup16 data cur rs) cur id
            (fresh_of_not_mem_straightWires _ _ (hav cur rs).1) (fresh_of_not_mem_straightWires _ _ (hav cur rs).2)
            (by decide) (hwf_raw cur rs)))
        (CatProg.lit_wellFormed [.X rootWire] (by simp [CircuitWellFormed, Gate.WellFormed]))
    sim := fun read os ho cur rs hh hrs => by
      obtain ⟨cs0, al0, m0⟩ := MeasuredClear.fixupSource_coherent8 data os read low8_1355 hot8_1355 tree8_16
        rootWire fixScratch_1355 fixPaths8_1355 tree8_16_layout hot8_1355_inj low8_ne_hot8 hot8_disj scratch_not_tree8 scratch_not_hot8
      have hrun : ((rawFixup16 data cur rs).instantiate read hh).run =
          (MeasuredClear.fixupSource8 data os read low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355).run := by
        rw [rawFixup16, ← hrs]; exact MeasuredClear.fixupProgram_run8 _ _ _ _ _ _ _ _ _ _
      rw [← hrun] at al0
      obtain ⟨cs', al', m'⟩ := compileLower_lift_raw qWire yWire (rawFixup16 data cur rs) cur id read hh hh (fun _ => rfl)
        (hwf_raw cur rs) (fresh_of_not_mem_straightWires _ _ (hav cur rs).1) (fresh_of_not_mem_straightWires _ _ (hav cur rs).2)
        (by decide) _ cs0 al0
      refine ⟨cs', ?_, m'.trans m0⟩
      rw [compiledFixup16, surround_X_run (rawFixup16 data cur rs) read hh, List.forall₂_map_left_iff]
      refine al'.imp (fun b' c' ⟨b, c, α, hb, hc', hlift⟩ a t ha hcl => ?_)
      have hrt0 : t rootWire = false := hcl rootWire (by decide) (by decide) (by decide)
      let t1 : BasisState := t[rootWire ↦ true]
      have ht1_q : t1 qWire = false := by simp [t1, upd, rootWire, qWire, hcl 0 (by decide) (by decide) (by decide)]
      have ht1_y : t1 yWire = false := by simp [t1, upd, rootWire, yWire, hcl 1 (by decide) (by decide) (by decide)]
      have ht1_hot : MeasuredClear.HotClean8 hot8_1355 t1 := fun i => by
        have hi := i.isLt
        simp [t1, upd, hot8_1355, rootWire, show 873 + i.val ≠ 836 by omega,
          hcl (873 + i.val) (by omega) (by omega) (by omega)]
      have ht1_paths : Clean fixPaths8_1355 t1 := fun (w : Nat) hw => by
        simp only [fixPaths8_1355, List.mem_range'_1] at hw
        simp [t1, upd, rootWire, show w ≠ 836 by omega, hcl w (by omega) (by omega) (by omega)]
      have ht1_addr : 256 * tree8_16.routeLabel t1 + MeasuredClear.hotAddress8 low8_1355 t1 = a := by
        rw [tree8_16, MeasuredClear.splitAddress_value8 low8_1355 high8_16 t1, low8_high_eq_bits16, ← ha]
        apply WEX.tableAddressValue_congr; intro (w : Nat) hw
        simp only [bitsW, List.mem_range'_1] at hw
        simp [t1, upd, rootWire, show w ≠ 836 by omega]
      have hfac := fixupFactor8_eq_portPhase1355 data os ho read low8_1355 hot8_1355 tree8_16 rootWire fixPaths8_1355
        hot8_1355_inj low8_ne_hot8 hot8_disj t1 a ht1_hot ht1_addr (by simp [t1, upd])
      have hx1 : Quantum.run [.X rootWire] (Prep yWire (ket t)) = Prep yWire (ket t1) := by
        rw [prep_circuit yWire ([.X rootWire] : Circuit) (by decide), Quantum.run_singleton, applyGate_X_ket, hrt0]; rfl
      have hx2 : Quantum.run [.X rootWire] (Prep yWire (ket t1)) = Prep yWire (ket t) := by
        rw [prep_circuit yWire ([.X rootWire] : Circuit) (by decide), Quantum.run_singleton, applyGate_X_ket]
        have ht1r : t1 rootWire = true := by simp [t1, upd]
        rw [ht1r]; apply congrArg (Prep yWire); apply congrArg ket; funext w
        by_cases hw : w = rootWire
        · subst hw; simp [t1, upd, hrt0]
        · simp [t1, upd, hw]
      dsimp only; simp only [LinearMap.comp_apply]
      rw [hx1, hlift (ket t1) (supportedOn_ket _ t1 ⟨ht1_q, ht1_y⟩), hb t1 ⟨ht1_hot, ht1_paths⟩,
        MeasuredClear.basisIdeal_ket, id_eq, hfac, map_smul, map_smul, map_smul, map_smul, map_smul, hx2, smul_smul, smul_smul, hc']
  }

-- `k = 17`: 9-bit low / 8-bit high (`757` Tof, `hot9_1355`: `873..1354` (482) + `519..548` (30) = 512 wires!)
def low9_1355 (i : Fin 9) : Wire := 855 + i.val
def high9_17 : List Wire := List.range' 864 8
def fixPaths9_1355 : List Wire := List.range' 838 8
def hot9_1355 (i : Fin 512) : Wire := if i.val < 482 then 873 + i.val else 519 + (i.val - 482)
def tree9_17 : UnaryActionTree := tableAddressTree high9_17 0 1

def rawFixup17 (data : List (MeasuredClear.ClearPort (2 ^ 17))) (cur : Nat) (rs : List (Fin cur)) :=
  MeasuredClear.fixupProgram9 data rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355

def compiledFixup17 (data : List (MeasuredClear.ClearPort (2 ^ 17))) (cur : Nat) (rs : List (Fin cur)) : CatProg (2 ^ 17) cur :=
  let r := compileLower qWire yWire (rawFixup17 data cur rs) cur id
  ((CatProg.lit [.X rootWire]).append ⟨r.finish, r.program⟩).append (CatProg.lit [.X rootWire])

private theorem tree9_17_layout : tree9_17.Layout rootWire fixPaths9_1355 :=
  tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
private theorem tree9_17_nodes : tree9_17.internalNodes = 255 := by
  have h := tableAddressTree_nodes high9_17 0 1
  have hl : high9_17.length = 8 := by decide
  rw [hl] at h; unfold tree9_17; omega
private theorem tree9_17_leaves : tree9_17.leaves = 256 := by
  simpa [tree9_17, high9_17] using MeasuredClear.addressTree_leaves high9_17 0 1
private theorem tree9_17_index : tree9_17.indexWires.dedup = high9_17 :=
  tableAddressTree_index high9_17 0 1 (by decide)
private theorem hot9_1355_inj : Function.Injective hot9_1355 := fun a b h => by
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext; simp only [hot9_1355] at h; dsimp only [Wire] at h; split_ifs at h <;> (omega)
private theorem low9_ne_hot9 (i : Fin 9) (j : Fin 512) : low9_1355 i ≠ hot9_1355 j := by
  have hi := i.isLt; have hj := j.isLt; simp only [low9_1355, hot9_1355]; dsimp only [Wire]; split_ifs <;> (omega)
private theorem hot9_disj : (MeasuredClear.hotBank9 hot9_1355).Disjoint (rootWire :: tree9_17.indexWires.dedup ++ fixPaths9_1355) := by
  rw [List.disjoint_left]; intro w hw hm; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw; have hj := j.isLt
  rw [tree9_17_index] at hm
  simp only [rootWire, fixPaths9_1355, high9_17, hot9_1355, List.mem_cons, List.mem_append, List.mem_range'_1, or_assoc] at hm
  dsimp only [Wire] at hm
  split_ifs at hm <;> (rcases hm with h | h | h <;> (omega))
private theorem scratch_not_tree9 : fixScratch_1355 ∉ rootWire :: tree9_17.indexWires.dedup ++ fixPaths9_1355 := by
  rw [tree9_17_index]; decide
private theorem scratch_not_hot9 : fixScratch_1355 ∉ MeasuredClear.hotBank9 hot9_1355 := by
  intro hm; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm; have := j.isLt
  simp only [hot9_1355, fixScratch_1355, spare1] at hj; dsimp only [Wire] at hj; split_ifs at hj <;> (omega)
private theorem low9_high_eq_bits17 :
    [MeasuredClear.lowN9 low9_1355 0, MeasuredClear.lowN9 low9_1355 1,
     MeasuredClear.lowN9 low9_1355 2, MeasuredClear.lowN9 low9_1355 3,
     MeasuredClear.lowN9 low9_1355 4, MeasuredClear.lowN9 low9_1355 5,
     MeasuredClear.lowN9 low9_1355 6, MeasuredClear.lowN9 low9_1355 7,
     MeasuredClear.lowN9 low9_1355 8] ++ high9_17 = bitsW 17 := by
  unfold bitsW high9_17; decide

attribute [local irreducible] rawFixup17 compiledFixup17 tree9_17

def fixupSpec17 (data : List (MeasuredClear.ClearPort (2 ^ 17))) (hlen : data.length ≤ 8192) :
    FixupSpec1355 17 data := by
  have hadd (cur : Nat) (rs : List (Fin cur)) : AndGadget.added (rawFixup17 data cur rs) = 757 := by
    rw [rawFixup17]
    have hres := MeasuredClear.fixupProgram_residue9 data rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355
    have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.fixupProgram_tCount9 data rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355
      tree9_17_layout (fun _ => false) (fun _ => false)
    rw [tree9_17_nodes] at ht
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  have hwires (cur : Nat) (rs : List (Fin cur)) :
      ChallengeMigration.straightWires (rawFixup17 data cur rs) ⊆ List.range' 2 1353 := by
    let S := List.range' 2 1353
    have hmS (w : Nat) (hlo : 2 ≤ w) (hhi : w < 1355) : w ∈ S := List.mem_range'_1.mpr ⟨hlo, by omega⟩
    rw [rawFixup17, WEX.support_agrees]
    refine MeasuredClear.fixupProgram_within9 _ _ _ _ _ _ _ _ S
      (hmS rootWire (by decide) (by decide)) (hmS fixScratch_1355 (by decide) (by decide))
      (fun i => hmS _ (by simp [low9_1355]; omega) (by have := i.isLt; simp [low9_1355]; omega))
      (fun i => hmS _ (by simp [hot9_1355]; split_ifs <;> omega) (by have := i.isLt; simp [hot9_1355]; split_ifs <;> omega))
      (fun w hw => by
        rw [tree9_17] at hw
        have h1 : w ∈ high9_17 := (tableAddressTree_mem_index high9_17 0 1 w).mp hw
        simp only [high9_17, List.mem_range'_1] at h1; exact hmS w (by omega) (by omega))
      (fun w hw => by simp only [fixPaths9_1355, List.mem_range'_1] at hw; exact hmS w (by omega) (by omega))
  have hav (cur : Nat) (rs : List (Fin cur)) :
      qWire ∉ ChallengeMigration.straightWires (rawFixup17 data cur rs) ∧
      yWire ∉ ChallengeMigration.straightWires (rawFixup17 data cur rs) :=
    ⟨fun hm => by have := List.mem_range'_1.mp (hwires cur rs hm); simp [qWire] at this,
     fun hm => by have := List.mem_range'_1.mp (hwires cur rs hm); simp [yWire] at this⟩
  have hwf_raw (cur : Nat) (rs : List (Fin cur)) : (rawFixup17 data cur rs).WellFormed := by
    rw [rawFixup17]
    exact MeasuredClear.fixupProgram_wellFormed9 _ _ _ _ _ _ _ _
      tree9_17_layout hot9_1355_inj low9_ne_hot9 scratch_not_tree9 scratch_not_hot9
  exact {
    prog := compiledFixup17 data
    tof := 757
    fin := 1523
    slots := 20000000000
    finish_eq := fun cur rs => by
      rw [compiledFixup17]
      change (compileLower qWire yWire (rawFixup17 data cur rs) cur id).finish = cur + 1523
      have hfin := compileLower_finish qWire yWire (rawFixup17 data cur rs) cur id
      have ha := hadd cur rs
      have hrec : MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355) + 511 = 766 := by
        rw [(MeasuredClear.recordUnary_counts tree9_17 rootWire fixPaths9_1355 tree9_17_layout 0).1, tree9_17_nodes]
      omega
    removed21 := fun cur rs => by
      rw [compiledFixup17]; dsimp only [CatProg.append]
      rw [LocalFour.removed_append, LocalFour.removed_append, CatProg.lit_removed, CatProg.lit_removed,
        compileLower_removed18 qWire yWire (rawFixup17 data cur rs) cur id,
        removed18_zero_of_residue (rawFixup17 data cur rs) (by rw [rawFixup17]; exact MeasuredClear.fixupProgram_residue9 _ _ _ _ _ _ _ _)]
      rfl
    tCount := fun read cur rs hh => by
      rw [compiledFixup17]; dsimp only [CatProg.append]
      rw [indep_append_tCount _ _ (CatProg.lit_indep _) read hh, CatProg.lit_tCount]
      have hlt : ShorECDLP.tCount [.X rootWire] = 0 := rfl
      rw [hlt, Nat.add_zero]
      have h1 : (((CatProg.lit (n := 2 ^ 17) (start := cur) [.X rootWire]).prog.append
          (compileLower qWire yWire (rawFixup17 data cur rs) cur id).program).instantiate read hh).tCount ≤
          ((CatProg.lit (n := 2 ^ 17) (start := cur) [.X rootWire]).prog.instantiate read hh).tCount + 4 * 757 :=
        YBlindingQrom.straight_append_tCount_le _ _ read hh _ _ le_rfl (fun h' => by
          have hc := compileLower_tCount qWire yWire (rawFixup17 data cur rs) cur id read h'
          have hw := ConditionalCatalyst.weight4_zero (rawFixup17 data cur rs)
            (by rw [rawFixup17]; exact MeasuredClear.fixupProgram_residue9 _ _ _ _ _ _ _ _)
          rw [hadd cur rs] at hw; exact hc.trans (le_of_eq hw))
      rw [CatProg.lit_tCount, hlt, Nat.zero_add] at h1; exact h1
    slots_le := fun cur rs => by
      rw [compiledFixup17]; dsimp only [CatProg.append]
      rw [Straight.gateSlots_append, Straight.gateSlots_append, CatProg.lit_slots, CatProg.lit_slots]
      have hcl := compileLower_slots qWire yWire (rawFixup17 data cur rs) cur id
      have hfs := MeasuredClear.fixupProgram_slots9 data rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355 tree9_17_layout
      rw [tree9_17_leaves, tree9_17_nodes] at hfs
      rw [hadd cur rs] at hcl
      have hmin : min data.length rs.length ≤ 8192 := (Nat.min_le_left _ _).trans hlen
      simp only [rawFixup17, List.length_cons, List.length_nil] at hcl ⊢; omega
    wires_sub := fun cur rs => by
      have hx : circuitWires [.X rootWire] ⊆ support1355 := by
        intro w hw; simp [circuitWires, gateWires, rootWire] at hw; subst hw; exact List.mem_range.mpr (by decide)
      rw [compiledFixup17]; dsimp only [CatProg.append]
      rw [straightWires_append, straightWires_append, CatProg.lit_wires, CatProg.lit_wires]
      refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨hx, ?_⟩, hx⟩
      exact compileLower_straightWires qWire yWire (rawFixup17 data cur rs) support1355
        (fun w hw => List.mem_range.mpr (by have := List.mem_range'_1.mp (hwires cur rs hw); omega))
        (List.mem_range.mpr (by decide)) (List.mem_range.mpr (by decide)) cur id
    wellFormed := fun cur rs => by
      rw [compiledFixup17]; dsimp only [CatProg.append]
      exact straight_append_wellFormed _ _
        (straight_append_wellFormed _ _ (CatProg.lit_wellFormed [.X rootWire] (by simp [CircuitWellFormed, Gate.WellFormed]))
          (compileLower_wellFormed qWire yWire (rawFixup17 data cur rs) cur id
            (fresh_of_not_mem_straightWires _ _ (hav cur rs).1) (fresh_of_not_mem_straightWires _ _ (hav cur rs).2)
            (by decide) (hwf_raw cur rs)))
        (CatProg.lit_wellFormed [.X rootWire] (by simp [CircuitWellFormed, Gate.WellFormed]))
    sim := fun read os ho cur rs hh hrs => by
      obtain ⟨cs0, al0, m0⟩ := MeasuredClear.fixupSource_coherent9 data os read low9_1355 hot9_1355 tree9_17
        rootWire fixScratch_1355 fixPaths9_1355 tree9_17_layout hot9_1355_inj low9_ne_hot9 hot9_disj scratch_not_tree9 scratch_not_hot9
      have hrun : ((rawFixup17 data cur rs).instantiate read hh).run =
          (MeasuredClear.fixupSource9 data os read low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355).run := by
        rw [rawFixup17, ← hrs]; exact MeasuredClear.fixupProgram_run9 _ _ _ _ _ _ _ _ _ _
      rw [← hrun] at al0
      obtain ⟨cs', al', m'⟩ := compileLower_lift_raw qWire yWire (rawFixup17 data cur rs) cur id read hh hh (fun _ => rfl)
        (hwf_raw cur rs) (fresh_of_not_mem_straightWires _ _ (hav cur rs).1) (fresh_of_not_mem_straightWires _ _ (hav cur rs).2)
        (by decide) _ cs0 al0
      refine ⟨cs', ?_, m'.trans m0⟩
      rw [compiledFixup17, surround_X_run (rawFixup17 data cur rs) read hh, List.forall₂_map_left_iff]
      refine al'.imp (fun b' c' ⟨b, c, α, hb, hc', hlift⟩ a t ha hcl => ?_)
      have hrt0 : t rootWire = false := hcl rootWire (by decide) (by decide) (by decide)
      let t1 : BasisState := t[rootWire ↦ true]
      have ht1_q : t1 qWire = false := by simp [t1, upd, rootWire, qWire, hcl 0 (by decide) (by decide) (by decide)]
      have ht1_y : t1 yWire = false := by simp [t1, upd, rootWire, yWire, hcl 1 (by decide) (by decide) (by decide)]
      have ht1_hot : MeasuredClear.HotClean9 hot9_1355 t1 := fun i => by
        have hi := i.isLt
        simp only [hot9_1355, t1, upd, rootWire]
        by_cases hlt : i.val < 482
        · rw [if_pos hlt, if_neg (show 873 + i.val ≠ 836 by omega)]
          exact hcl (873 + i.val) (by omega) (by omega) (by omega)
        · rw [if_neg hlt, if_neg (show 519 + (i.val - 482) ≠ 836 by omega)]
          exact hcl (519 + (i.val - 482)) (by omega) (by omega) (by omega)
      have ht1_paths : Clean fixPaths9_1355 t1 := fun (w : Nat) hw => by
        simp only [fixPaths9_1355, List.mem_range'_1] at hw
        simp [t1, upd, rootWire, show w ≠ 836 by omega, hcl w (by omega) (by omega) (by omega)]
      have ht1_addr : 512 * tree9_17.routeLabel t1 + MeasuredClear.hotAddress9 low9_1355 t1 = a := by
        rw [tree9_17, MeasuredClear.splitAddress_value9 low9_1355 high9_17 t1, low9_high_eq_bits17, ← ha]
        apply WEX.tableAddressValue_congr; intro (w : Nat) hw
        simp only [bitsW, List.mem_range'_1] at hw
        simp [t1, upd, rootWire, show w ≠ 836 by omega]
      have hfac := fixupFactor9_eq_portPhase1355 data os ho read low9_1355 hot9_1355 tree9_17 rootWire fixPaths9_1355
        hot9_1355_inj low9_ne_hot9 hot9_disj t1 a ht1_hot ht1_addr (by simp [t1, upd])
      have hx1 : Quantum.run [.X rootWire] (Prep yWire (ket t)) = Prep yWire (ket t1) := by
        rw [prep_circuit yWire ([.X rootWire] : Circuit) (by decide), Quantum.run_singleton, applyGate_X_ket, hrt0]; rfl
      have hx2 : Quantum.run [.X rootWire] (Prep yWire (ket t1)) = Prep yWire (ket t) := by
        rw [prep_circuit yWire ([.X rootWire] : Circuit) (by decide), Quantum.run_singleton, applyGate_X_ket]
        have ht1r : t1 rootWire = true := by simp [t1, upd]
        rw [ht1r]; apply congrArg (Prep yWire); apply congrArg ket; funext w
        by_cases hw : w = rootWire
        · subst hw; simp [t1, upd, hrt0]
        · simp [t1, upd, hw]
      dsimp only; simp only [LinearMap.comp_apply]
      rw [hx1, hlift (ket t1) (supportedOn_ket _ t1 ⟨ht1_q, ht1_y⟩), hb t1 ⟨ht1_hot, ht1_paths⟩,
        MeasuredClear.basisIdeal_ket, id_eq, hfac, map_smul, map_smul, map_smul, map_smul, map_smul, hx2, smul_smul, smul_smul, hc']
  }

end
end ShorECDLP.Entrant.LowQPeripherals
end MergePart_LowQPeripherals

section MergePart_BodyWindow
namespace ShorECDLP.Entrant.BodyWindow
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
open ShorECDLP.Entrant.YBlindingEndToEnd
open ShorECDLP.Entrant.PMFusedWalk
open ShorECDLP.Entrant.PMFusedStep1 (oddLiftNat oddLiftNat_odd)
open ShorECDLP.Entrant.LowQPeripherals
open ShorECDLP.Entrant.WideBank8.Fast16 ShorECDLP.Entrant.WideBank8.Fast16.FastSite
open WEX
open scoped Classical
noncomputable section
attribute [local instance 10] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] clVecVal lowQCondNegY lowQXRSub lowQYRSub lowQSquare
  YBlindingQrom.xMeasureReg yBlindDivPre yBlindMulPost yBlindExactRSub fourierOutcomes
  pmDiv460 pmMul460 yBlindDivPreLen yBlindMulPostLen exactRSubMeas

local instance : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
local instance : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
local instance : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩

private abbrev pointX : List Wire := LowQPeripherals.pointX
private abbrev pointY : List Wire := LowQPeripherals.pointY

private theorem regValue_eq_iff_basis_eq (ws : List Wire) (hnd : ws.Nodup)
    (s1 s2 : BasisState) (h : ECDSAAdd.regValue ws s1 = ECDSAAdd.regValue ws s2) :
    ∀ w ∈ ws, s1 w = s2 w := by
  induction ws with
  | nil => intro w hw; simp at hw
  | cons a as ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    rw [ecdsa_regValue_cons, ecdsa_regValue_cons] at h
    have hbit : s1 a = s2 a := by
      cases ha1 : s1 a <;> cases ha2 : s2 a <;> rw [ha1, ha2] at h <;> simp [Bool.toNat] at h <;> try rfl
      · omega
      · omega
    have hrest : ECDSAAdd.regValue as s1 = ECDSAAdd.regValue as s2 := by
      cases h1 : s1 a <;> rw [h1, ← hbit, h1] at h <;> simp [Bool.toNat] at h <;> omega
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
    · exact hbit
    · exact ih hnd' hrest w hw'

private theorem zeroBasisState_valid : Secp256k1ZeroAllowedInputValid zeroBasisState := by
  have hbw0 : ∀ (l : List Wire), boolWordToNat (wireValues l zeroBasisState) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ tl ih =>
      simp only [wireValues, List.map_cons, zeroBasisState, boolWordToNat]
      change 0 + 2 * boolWordToNat (wireValues tl zeroBasisState) = 0
      rw [ih]
  exact ⟨fun _ _ => rfl, rfl, by rw [hbw0]; exact p_pos, by rw [hbw0]; exact p_pos⟩

/-! ## Section 1. Global Wire Injection `pmToPhys` & Renamed `pmDivPhys` / `pmMulPhys` (`35, 35, 69`) -/

def pmYReg : List Wire := List.range' 2000 256
def pmIsEven : Wire := 2300

theorem pmYReg_len : pmYReg.length = 256 := List.length_range'
theorem pmYReg_nodup : pmYReg.Nodup := List.nodup_range'

private theorem mem_pool1078_iff (w : Nat) :
    w ∈ pool1078 ↔ (16 ≤ w ∧ w < 322) ∨ (786 ≤ w ∧ w < 1301) ∨ (1556 ≤ w ∧ w < 1813) := by
  simp only [pool1078, List.mem_map, mem_pool1078K_iff, inPool1078K, MappedCompressed.base,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases hk with (hk | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · intro hw
    refine ⟨w - 16, ?_, by omega⟩
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr ⟨by omega, by omega⟩

private theorem mem_pmXReg_iff (w : Nat) :
    w ∈ pmXReg ↔ 786 ≤ w ∧ w < 1042 := by
  simp only [pmXReg, wireBlock, List.mem_map, List.mem_range'_1, MappedCompressed.base]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨w - 16, ⟨by omega, by omega⟩, by omega⟩

theorem pmYReg_disj_pool1078 : ∀ w ∈ pmYReg, w ∉ pool1078 := fun w hw hp => by
  rw [pmYReg, List.mem_range'_1] at hw
  rw [mem_pool1078_iff] at hp
  rcases hp with h | h | h <;> omega

theorem pmIsEven_not_pool1078 : pmIsEven ∉ pool1078 := fun hp => by
  rw [pmIsEven, mem_pool1078_iff] at hp
  rcases hp with h | h | h <;> omega

theorem pmIsEven_not_pmYReg : pmIsEven ∉ pmYReg := fun hy => by
  rw [pmIsEven, pmYReg, List.mem_range'_1] at hy; omega

/-- Globally injective piecewise-linear wire map placing `pmXReg ↦ pointX`, `pmYReg ↦ pointY`,
    and `(pool1078 \ pmXReg) ∪ {pmIsEven} ↦ cleanPool823` tightly inside `List.range 1355`. -/
def pmToPhys (w : Nat) : Nat :=
  if 786 ≤ w ∧ w < 1042 then w - 523
  else if 2000 ≤ w ∧ w < 2256 then w - 1420
  else if 16 ≤ w ∧ w < 277 then w - 14
  else if 277 ≤ w ∧ w < 322 then w + 242
  else if 1042 ≤ w ∧ w < 1058 then w - 478
  else if 1058 ≤ w ∧ w < 1077 then w - 222
  else if 1077 ≤ w ∧ w < 1301 then w - 204
  else if 1556 ≤ w ∧ w < 1813 then w - 459
  else if w = 2300 then 1354
  else w + 3000

def physToPm (u : Nat) : Nat :=
  if 263 ≤ u ∧ u < 519 then u + 523
  else if 580 ≤ u ∧ u < 836 then u + 1420
  else if 2 ≤ u ∧ u < 263 then u + 14
  else if 519 ≤ u ∧ u < 564 then u - 242
  else if 564 ≤ u ∧ u < 580 then u + 478
  else if 836 ≤ u ∧ u < 855 then u + 222
  else if 873 ≤ u ∧ u < 1097 then u + 204
  else if 1097 ≤ u ∧ u < 1354 then u + 459
  else if u = 1354 then 2300
  else u - 3000

theorem physToPm_pmToPhys (w : Nat) : physToPm (pmToPhys w) = w := by
  rcases lt_or_ge w 16 with h | h
  · rw [show pmToPhys w = w + 3000 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show ¬(1042 ≤ w ∧ w < 1058) by omega, show ¬(1058 ≤ w ∧ w < 1077) by omega, show ¬(1077 ≤ w ∧ w < 1301) by omega, show ¬(1556 ≤ w ∧ w < 1813) by omega, show ¬(w = 2300) by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w + 3000 ∧ w + 3000 < 519) by omega, show ¬(580 ≤ w + 3000 ∧ w + 3000 < 836) by omega, show ¬(2 ≤ w + 3000 ∧ w + 3000 < 263) by omega, show ¬(519 ≤ w + 3000 ∧ w + 3000 < 564) by omega, show ¬(564 ≤ w + 3000 ∧ w + 3000 < 580) by omega, show ¬(836 ≤ w + 3000 ∧ w + 3000 < 855) by omega, show ¬(873 ≤ w + 3000 ∧ w + 3000 < 1097) by omega, show ¬(1097 ≤ w + 3000 ∧ w + 3000 < 1354) by omega, show ¬(w + 3000 = 1354) by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 277 with h1 | h1
  · rw [show pmToPhys w = w - 14 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show 16 ≤ w ∧ w < 277 by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w - 14 ∧ w - 14 < 519) by omega, show ¬(580 ≤ w - 14 ∧ w - 14 < 836) by omega, show 2 ≤ w - 14 ∧ w - 14 < 263 by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 322 with h2 | h2
  · rw [show pmToPhys w = w + 242 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show 277 ≤ w ∧ w < 322 by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w + 242 ∧ w + 242 < 519) by omega, show ¬(580 ≤ w + 242 ∧ w + 242 < 836) by omega, show ¬(2 ≤ w + 242 ∧ w + 242 < 263) by omega, show 519 ≤ w + 242 ∧ w + 242 < 564 by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 786 with h3 | h3
  · rw [show pmToPhys w = w + 3000 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show ¬(1042 ≤ w ∧ w < 1058) by omega, show ¬(1058 ≤ w ∧ w < 1077) by omega, show ¬(1077 ≤ w ∧ w < 1301) by omega, show ¬(1556 ≤ w ∧ w < 1813) by omega, show ¬(w = 2300) by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w + 3000 ∧ w + 3000 < 519) by omega, show ¬(580 ≤ w + 3000 ∧ w + 3000 < 836) by omega, show ¬(2 ≤ w + 3000 ∧ w + 3000 < 263) by omega, show ¬(519 ≤ w + 3000 ∧ w + 3000 < 564) by omega, show ¬(564 ≤ w + 3000 ∧ w + 3000 < 580) by omega, show ¬(836 ≤ w + 3000 ∧ w + 3000 < 855) by omega, show ¬(873 ≤ w + 3000 ∧ w + 3000 < 1097) by omega, show ¬(1097 ≤ w + 3000 ∧ w + 3000 < 1354) by omega, show ¬(w + 3000 = 1354) by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 1042 with h4 | h4
  · rw [show pmToPhys w = w - 523 by unfold pmToPhys; simp only [show 786 ≤ w ∧ w < 1042 by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show 263 ≤ w - 523 ∧ w - 523 < 519 by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 1058 with h5 | h5
  · rw [show pmToPhys w = w - 478 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show 1042 ≤ w ∧ w < 1058 by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w - 478 ∧ w - 478 < 519) by omega, show ¬(580 ≤ w - 478 ∧ w - 478 < 836) by omega, show ¬(2 ≤ w - 478 ∧ w - 478 < 263) by omega, show ¬(519 ≤ w - 478 ∧ w - 478 < 564) by omega, show 564 ≤ w - 478 ∧ w - 478 < 580 by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 1077 with h6 | h6
  · rw [show pmToPhys w = w - 222 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show ¬(1042 ≤ w ∧ w < 1058) by omega, show 1058 ≤ w ∧ w < 1077 by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w - 222 ∧ w - 222 < 519) by omega, show ¬(580 ≤ w - 222 ∧ w - 222 < 836) by omega, show ¬(2 ≤ w - 222 ∧ w - 222 < 263) by omega, show ¬(519 ≤ w - 222 ∧ w - 222 < 564) by omega, show ¬(564 ≤ w - 222 ∧ w - 222 < 580) by omega, show 836 ≤ w - 222 ∧ w - 222 < 855 by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 1301 with h7 | h7
  · rw [show pmToPhys w = w - 204 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show ¬(1042 ≤ w ∧ w < 1058) by omega, show ¬(1058 ≤ w ∧ w < 1077) by omega, show 1077 ≤ w ∧ w < 1301 by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w - 204 ∧ w - 204 < 519) by omega, show ¬(580 ≤ w - 204 ∧ w - 204 < 836) by omega, show ¬(2 ≤ w - 204 ∧ w - 204 < 263) by omega, show ¬(519 ≤ w - 204 ∧ w - 204 < 564) by omega, show ¬(564 ≤ w - 204 ∧ w - 204 < 580) by omega, show ¬(836 ≤ w - 204 ∧ w - 204 < 855) by omega, show 873 ≤ w - 204 ∧ w - 204 < 1097 by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 1556 with h8 | h8
  · rw [show pmToPhys w = w + 3000 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show ¬(1042 ≤ w ∧ w < 1058) by omega, show ¬(1058 ≤ w ∧ w < 1077) by omega, show ¬(1077 ≤ w ∧ w < 1301) by omega, show ¬(1556 ≤ w ∧ w < 1813) by omega, show ¬(w = 2300) by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w + 3000 ∧ w + 3000 < 519) by omega, show ¬(580 ≤ w + 3000 ∧ w + 3000 < 836) by omega, show ¬(2 ≤ w + 3000 ∧ w + 3000 < 263) by omega, show ¬(519 ≤ w + 3000 ∧ w + 3000 < 564) by omega, show ¬(564 ≤ w + 3000 ∧ w + 3000 < 580) by omega, show ¬(836 ≤ w + 3000 ∧ w + 3000 < 855) by omega, show ¬(873 ≤ w + 3000 ∧ w + 3000 < 1097) by omega, show ¬(1097 ≤ w + 3000 ∧ w + 3000 < 1354) by omega, show ¬(w + 3000 = 1354) by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 1813 with h9 | h9
  · rw [show pmToPhys w = w - 459 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show ¬(1042 ≤ w ∧ w < 1058) by omega, show ¬(1058 ≤ w ∧ w < 1077) by omega, show ¬(1077 ≤ w ∧ w < 1301) by omega, show 1556 ≤ w ∧ w < 1813 by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w - 459 ∧ w - 459 < 519) by omega, show ¬(580 ≤ w - 459 ∧ w - 459 < 836) by omega, show ¬(2 ≤ w - 459 ∧ w - 459 < 263) by omega, show ¬(519 ≤ w - 459 ∧ w - 459 < 564) by omega, show ¬(564 ≤ w - 459 ∧ w - 459 < 580) by omega, show ¬(836 ≤ w - 459 ∧ w - 459 < 855) by omega, show ¬(873 ≤ w - 459 ∧ w - 459 < 1097) by omega, show 1097 ≤ w - 459 ∧ w - 459 < 1354 by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 2000 with h10 | h10
  · rw [show pmToPhys w = w + 3000 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show ¬(1042 ≤ w ∧ w < 1058) by omega, show ¬(1058 ≤ w ∧ w < 1077) by omega, show ¬(1077 ≤ w ∧ w < 1301) by omega, show ¬(1556 ≤ w ∧ w < 1813) by omega, show ¬(w = 2300) by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w + 3000 ∧ w + 3000 < 519) by omega, show ¬(580 ≤ w + 3000 ∧ w + 3000 < 836) by omega, show ¬(2 ≤ w + 3000 ∧ w + 3000 < 263) by omega, show ¬(519 ≤ w + 3000 ∧ w + 3000 < 564) by omega, show ¬(564 ≤ w + 3000 ∧ w + 3000 < 580) by omega, show ¬(836 ≤ w + 3000 ∧ w + 3000 < 855) by omega, show ¬(873 ≤ w + 3000 ∧ w + 3000 < 1097) by omega, show ¬(1097 ≤ w + 3000 ∧ w + 3000 < 1354) by omega, show ¬(w + 3000 = 1354) by omega, and_self, ↓reduceIte]; omega
  rcases lt_or_ge w 2256 with h11 | h11
  · rw [show pmToPhys w = w - 1420 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show 2000 ≤ w ∧ w < 2256 by omega, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w - 1420 ∧ w - 1420 < 519) by omega, show 580 ≤ w - 1420 ∧ w - 1420 < 836 by omega, and_self, ↓reduceIte]; omega
  by_cases h12 : w = 2300
  · subst h12; decide
  · rw [show pmToPhys w = w + 3000 by unfold pmToPhys; simp only [show ¬(786 ≤ w ∧ w < 1042) by omega, show ¬(2000 ≤ w ∧ w < 2256) by omega, show ¬(16 ≤ w ∧ w < 277) by omega, show ¬(277 ≤ w ∧ w < 322) by omega, show ¬(1042 ≤ w ∧ w < 1058) by omega, show ¬(1058 ≤ w ∧ w < 1077) by omega, show ¬(1077 ≤ w ∧ w < 1301) by omega, show ¬(1556 ≤ w ∧ w < 1813) by omega, h12, and_self, ↓reduceIte]]
    unfold physToPm; simp only [show ¬(263 ≤ w + 3000 ∧ w + 3000 < 519) by omega, show ¬(580 ≤ w + 3000 ∧ w + 3000 < 836) by omega, show ¬(2 ≤ w + 3000 ∧ w + 3000 < 263) by omega, show ¬(519 ≤ w + 3000 ∧ w + 3000 < 564) by omega, show ¬(564 ≤ w + 3000 ∧ w + 3000 < 580) by omega, show ¬(836 ≤ w + 3000 ∧ w + 3000 < 855) by omega, show ¬(873 ≤ w + 3000 ∧ w + 3000 < 1097) by omega, show ¬(1097 ≤ w + 3000 ∧ w + 3000 < 1354) by omega, show ¬(w + 3000 = 1354) by omega, and_self, ↓reduceIte]; omega

theorem pmToPhys_injective : Function.Injective pmToPhys := fun a b h => by
  have := congrArg physToPm h
  rwa [physToPm_pmToPhys, physToPm_pmToPhys] at this

theorem pmToPhys_pmXReg : pmXReg.map pmToPhys = pointX := by
  apply List.ext_getElem
  · simp [pmXReg_len, pointX_len]
  · intro i h1 h2
    have hi : i < 256 := by simpa [pointX_len] using h2
    simp only [List.getElem_map, pmXReg, wireBlock, MappedCompressed.base,
      pointX, LowQPeripherals.pointX, List.getElem_range']
    unfold pmToPhys
    rw [if_pos (by omega)]; omega

theorem pmToPhys_pmYReg : pmYReg.map pmToPhys = pointY := by
  apply List.ext_getElem
  · simp [pmYReg_len, pointY_len]
  · intro i h1 h2
    have hi : i < 256 := by simpa [pointY_len] using h2
    simp only [List.getElem_map, pmYReg, pointY, LowQPeripherals.pointY, List.getElem_range']
    unfold pmToPhys
    rw [if_neg (by omega), if_pos (by omega)]; omega

theorem pmToPhys_clean (w : Nat) (hm : w ∈ pmIsEven :: pool1078) (hnx : w ∉ pmXReg) :
    pmToPhys w ∈ cleanPool823 := by
  rw [mem_cleanPool823_iff]
  simp only [List.mem_cons, pmIsEven, mem_pool1078_iff] at hm
  rw [mem_pmXReg_iff] at hnx
  unfold pmToPhys
  rcases hm with rfl | h | h | h
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem pmToPhys_mem_xyPool (w : Nat) (hw : w ∈ pmIsEven :: (pool1078 ++ pmYReg)) :
    pmToPhys w ∈ pointX ++ pointY ++ cleanPool823 := by
  simp only [List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | hp | hy
  · exact List.mem_append_right _ (pmToPhys_clean pmIsEven List.mem_cons_self (by rw [pmIsEven, mem_pmXReg_iff]; omega))
  · by_cases hx : w ∈ pmXReg
    · exact List.mem_append_left _ (List.mem_append_left _ (pmToPhys_pmXReg ▸ List.mem_map_of_mem hx))
    · exact List.mem_append_right _ (pmToPhys_clean w (List.mem_cons_of_mem _ hp) hx)
  · exact List.mem_append_left _ (List.mem_append_right _ (pmToPhys_pmYReg ▸ List.mem_map_of_mem hy))

/-- Helper: `renameProgram` preserves `gateSlots` exactly. -/
private theorem renameProgram_gateSlots (f : Wire → Wire) (p : ECDSAAdd.Program) :
    ECDSAAdd.Challenge.gateSlots (ECDSAAdd.renameProgram f p) = ECDSAAdd.Challenge.gateSlots p := by
  induction p with
  | nil => rfl
  | cons i ps ih =>
    have hi : ECDSAAdd.Challenge.instructionSlots (ECDSAAdd.renameInstr f i) =
        ECDSAAdd.Challenge.instructionSlots i := by
      cases i <;> simp [ECDSAAdd.renameInstr, ECDSAAdd.Challenge.instructionSlots]
    simp only [ECDSAAdd.renameProgram, List.map_cons, ECDSAAdd.Challenge.gateSlots, List.sum_cons, hi]
    exact congrArg (ECDSAAdd.Challenge.instructionSlots i + ·) ih

/-- Helper: injective `renameProgram` preserves `GatePhysical`. -/
private theorem renameProgram_physical (f : Wire → Wire) (hf : Function.Injective f)
    (p : ECDSAAdd.Program) (hp : GatePhysical p) :
    GatePhysical (ECDSAAdd.renameProgram f p) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hjv := hp j hj
  cases j with
  | X a => trivial
  | CX a b => exact fun h => hjv (hf h)
  | CCX a b c =>
    rcases hjv with ⟨h1, h2⟩
    exact ⟨fun h => h1 (hf h), fun h => h2 (hf h)⟩
  | measureX t c0 c1 => trivial

/-- Helper: `regValue` under `pullState`. -/
private theorem regValue_pullState (f : Wire → Wire) (R : List Wire) (bs : BasisState) :
    ECDSAAdd.regValue R (ECDSAAdd.pullState f ⟨false, bs⟩).basis = ECDSAAdd.regValue (R.map f) bs := by
  induction R with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, ecdsa_regValue_cons, ecdsa_regValue_cons, ih]
    rfl

/-- Tuned `PMFusedWalk` parameters `(ck = 35, fk = 35, fw = 69)` (`591,392` Tof/call = `2,365,568` T/call). -/
def pmCK : Nat := 35
def pmFK : Nat := 35
def pmFW : Nat := 69

def pmDivPhys : ECDSAAdd.Program :=
  ECDSAAdd.renameProgram pmToPhys (pmDiv460 pmCK pmFK pmFW pmYReg pmIsEven)

def pmMulPhys : ECDSAAdd.Program :=
  ECDSAAdd.renameProgram pmToPhys (pmMul460 pmCK pmFK pmFW pmYReg pmIsEven)

theorem pmDivMulPhys_counts :
    ECDSAAdd.toffoliCount pmDivPhys = 591392 ∧
    ECDSAAdd.measurementCount pmDivPhys = 335934 ∧
    ECDSAAdd.toffoliCount pmMulPhys = 591392 ∧
    ECDSAAdd.measurementCount pmMulPhys = 335934 := by
  have h := pmDivMul460_counts pmCK pmFK pmFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1078
  have hd := ECDSAAdd.renameProgram_counts pmToPhys (pmDiv460 pmCK pmFK pmFW pmYReg pmIsEven)
  have hm := ECDSAAdd.renameProgram_counts pmToPhys (pmMul460 pmCK pmFK pmFW pmYReg pmIsEven)
  rw [pmDivPhys, pmMulPhys, hd.1, hd.2, hm.1, hm.2, h.1, h.2.1, h.2.2.1, h.2.2.2]
  exact ⟨by decide, by decide, by decide, by decide⟩

theorem pmDivMulPhys_slots :
    ECDSAAdd.Challenge.gateSlots pmDivPhys ≤ 15000000 ∧
    ECDSAAdd.Challenge.gateSlots pmMulPhys ≤ 15000000 := by
  have h := pmDivMul460_slots pmCK pmFK pmFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len
  rw [pmDivPhys, pmMulPhys, renameProgram_gateSlots, renameProgram_gateSlots]
  exact h

theorem pmDivMulPhys_physical : GatePhysical pmDivPhys ∧ GatePhysical pmMulPhys := by
  have h := pmDivMul460_physical pmCK pmFK pmFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1078 pmIsEven_not_pool1078 pmIsEven_not_pmYReg
  exact ⟨renameProgram_physical pmToPhys pmToPhys_injective _ h.1,
         renameProgram_physical pmToPhys pmToPhys_injective _ h.2⟩

theorem pmDivMulPhys_wires :
    ECDSAAdd.wires pmDivPhys ⊆ (pointX ++ pointY ++ cleanPool823).toFinset ∧
    ECDSAAdd.wires pmMulPhys ⊆ (pointX ++ pointY ++ cleanPool823).toFinset := by
  have h := pmDivMul460_wires pmCK pmFK pmFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len
  have hsub (p : ECDSAAdd.Program) (hp : ECDSAAdd.wires p ⊆ (pmIsEven :: (pool1078 ++ pmYReg)).toFinset) :
      ECDSAAdd.wires (ECDSAAdd.renameProgram pmToPhys p) ⊆ (pointX ++ pointY ++ cleanPool823).toFinset := by
    intro u hu
    rw [ECDSAAdd.renameProgram_support] at hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact List.mem_toFinset.mpr (pmToPhys_mem_xyPool w (List.mem_toFinset.mp (hp hw)))
  exact ⟨hsub _ h.1, hsub _ h.2⟩

private theorem pmDivPhys_eq : pmDivPhys = ECDSAAdd.renameProgram pmToPhys (pmDiv460 pmCK pmFK pmFW pmYReg pmIsEven) := rfl
private theorem pmMulPhys_eq : pmMulPhys = ECDSAAdd.renameProgram pmToPhys (pmMul460 pmCK pmFK pmFW pmYReg pmIsEven) := rfl

attribute [local irreducible] pmDivPhys pmMulPhys

private theorem pmPhys_correct_aux (P : ECDSAAdd.Program) (fY : Nat) (hfY : fY < ECDSAAdd.p)
    (s : ECDSAAdd.State) (m : List Bool)
    (hcor : (ECDSAAdd.run P m (ECDSAAdd.pullState pmToPhys s)).phase = (ECDSAAdd.pullState pmToPhys s).phase ∧
            (∀ w, w ∉ pmYReg → (ECDSAAdd.run P m (ECDSAAdd.pullState pmToPhys s)).basis w = (ECDSAAdd.pullState pmToPhys s).basis w) ∧
            ECDSAAdd.regValue pmYReg (ECDSAAdd.run P m (ECDSAAdd.pullState pmToPhys s)).basis = fY) :
    (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).phase = s.phase ∧
    (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).basis = setRegVal pointY fY s.basis := by
  have hres_eq : ECDSAAdd.pullState pmToPhys (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s) =
      ECDSAAdd.run P m (ECDSAAdd.pullState pmToPhys s) :=
    ECDSAAdd.run_rename pmToPhys pmToPhys_injective P m s
  have hph : (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).phase = s.phase := by
    have h1 : ∀ st, (ECDSAAdd.pullState pmToPhys st).phase = st.phase := fun _ => rfl
    rw [← h1, hres_eq]; exact hcor.1
  have hregY : ECDSAAdd.regValue pointY (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).basis = fY := by
    rw [← pmToPhys_pmYReg, ← regValue_pullState]
    have hb := congrArg ECDSAAdd.State.basis hres_eq
    change ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s)).basis = _
    rw [hb]; exact hcor.2.2
  have hout : ∀ q, q ∉ pointY → (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).basis q = s.basis q := by
    intro q hqy
    by_cases hmem : q ∈ ECDSAAdd.wires (ECDSAAdd.renameProgram pmToPhys P)
    · rw [ECDSAAdd.renameProgram_support] at hmem
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
      have hwy : w ∉ pmYReg := fun hm => hqy (pmToPhys_pmYReg ▸ List.mem_map_of_mem hm)
      have hb := congrFun (congrArg ECDSAAdd.State.basis hres_eq) w
      exact hb.trans (hcor.2.1 w hwy)
    · exact ECDSAAdd.run_preserves_outside (ECDSAAdd.renameProgram pmToPhys P) m s q hmem
  refine ⟨hph, ?_⟩
  have hval_lt : fY < 2 ^ pointY.length := by rw [pointY_len]; exact hfY.trans p_lt_two256
  have hset_eq := setRegVal_regValue pointY (List.nodup_range') fY s.basis
  rw [Nat.mod_eq_of_lt hval_lt] at hset_eq
  funext q
  by_cases hqy : q ∈ pointY
  · exact regValue_eq_iff_basis_eq pointY (List.nodup_range') _ _ (hregY.trans hset_eq.symm) q hqy
  · rw [hout q hqy, setRegVal_outside pointY _ s.basis q hqy]

theorem pmDivPhys_correct (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hgood_env : Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat X))
    (hgood_pm : GoodPMDivWalk pmCK pmFK pmFW (oddLiftNat X) ((Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)))
    (s : ECDSAAdd.State) (m : List Bool)
    (hrx : ECDSAAdd.regValue pointX s.basis = X)
    (hry : ECDSAAdd.regValue pointY s.basis = Y)
    (hcl : ∀ w ∈ cleanPool823, s.basis w = false) :
    (ECDSAAdd.run pmDivPhys m s).phase = s.phase ∧
    (ECDSAAdd.run pmDivPhys m s).basis =
      setRegVal pointY (((Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)).val) s.basis := by
  rw [pmDivPhys_eq]
  have hpx : ECDSAAdd.regValue pmXReg (ECDSAAdd.pullState pmToPhys s).basis = X := by
    change ECDSAAdd.regValue pmXReg (ECDSAAdd.pullState pmToPhys ⟨false, s.basis⟩).basis = X
    rw [regValue_pullState, pmToPhys_pmXReg, hrx]
  have hpy : ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys s).basis = Y := by
    change ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys ⟨false, s.basis⟩).basis = Y
    rw [regValue_pullState, pmToPhys_pmYReg, hry]
  have hie : (ECDSAAdd.pullState pmToPhys s).basis pmIsEven = false :=
    hcl (pmToPhys pmIsEven) (pmToPhys_clean pmIsEven List.mem_cons_self (by rw [pmIsEven, mem_pmXReg_iff]; omega))
  have hpcl : ∀ w ∈ pool1078, w ∉ pmXReg → (ECDSAAdd.pullState pmToPhys s).basis w = false := fun w hw hnx =>
    hcl (pmToPhys w) (pmToPhys_clean w (List.mem_cons_of_mem _ hw) hnx)
  have hcor := pmDiv460_correct pmCK pmFK pmFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1078 pmIsEven_not_pool1078 pmIsEven_not_pmYReg
    X Y hX0 hX hY0 hY hgood_env hgood_pm (ECDSAAdd.pullState pmToPhys s) m hpx hpy hie hpcl
  exact pmPhys_correct_aux _ _ (ZMod.val_lt _) s m hcor

theorem pmMulPhys_correct (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hgood_env : Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat X))
    (hgood_pm : GoodPMMulWalk pmCK pmFK pmFW (oddLiftNat X) (if X % 2 = 0 then -(Y : ECDSAAdd.Fp) else (Y : ECDSAAdd.Fp)))
    (s : ECDSAAdd.State) (m : List Bool)
    (hrx : ECDSAAdd.regValue pointX s.basis = X)
    (hry : ECDSAAdd.regValue pointY s.basis = Y)
    (hcl : ∀ w ∈ cleanPool823, s.basis w = false) :
    (ECDSAAdd.run pmMulPhys m s).phase = s.phase ∧
    (ECDSAAdd.run pmMulPhys m s).basis =
      setRegVal pointY (((Y : ECDSAAdd.Fp) * (X : ECDSAAdd.Fp)).val) s.basis := by
  rw [pmMulPhys_eq]
  have hpx : ECDSAAdd.regValue pmXReg (ECDSAAdd.pullState pmToPhys s).basis = X := by
    change ECDSAAdd.regValue pmXReg (ECDSAAdd.pullState pmToPhys ⟨false, s.basis⟩).basis = X
    rw [regValue_pullState, pmToPhys_pmXReg, hrx]
  have hpy : ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys s).basis = Y := by
    change ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys ⟨false, s.basis⟩).basis = Y
    rw [regValue_pullState, pmToPhys_pmYReg, hry]
  have hie : (ECDSAAdd.pullState pmToPhys s).basis pmIsEven = false :=
    hcl (pmToPhys pmIsEven) (pmToPhys_clean pmIsEven List.mem_cons_self (by rw [pmIsEven, mem_pmXReg_iff]; omega))
  have hpcl : ∀ w ∈ pool1078, w ∉ pmXReg → (ECDSAAdd.pullState pmToPhys s).basis w = false := fun w hw hnx =>
    hcl (pmToPhys w) (pmToPhys_clean w (List.mem_cons_of_mem _ hw) hnx)
  have hcor := pmMul460_correct pmCK pmFK pmFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1078 pmIsEven_not_pool1078 pmIsEven_not_pmYReg
    X Y hX0 hX hY0 hY hgood_env hgood_pm (ECDSAAdd.pullState pmToPhys s) m hpx hpy hie hpcl
  exact pmPhys_correct_aux _ _ (ZMod.val_lt _) s m hcor

/-! ## Section 2. `xMeasureReg`, `compileProgFixed`, `loadRSubClear256` in `CatHistSim` -/

/-- `Bool`-valued parity matching `portPhase1355`. -/
def portParity1355 {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) : Bool :=
  match data, outcomes with
  | q :: qs, o :: os =>
      (o && decide (read (q.ref a) = q.value)) ^^ portParity1355 qs os read a
  | _, _ => false

theorem portPhase1355_eq_parity {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) :
    portPhase1355 data outcomes read a = if portParity1355 data outcomes read a then (-1 : ℂ) else 1 := by
  induction data generalizing outcomes with
  | nil => simp [portPhase1355, portParity1355]
  | cons q qs ih =>
    cases outcomes with
    | nil => simp [portPhase1355, portParity1355]
    | cons o os =>
      simp only [portPhase1355, portParity1355, ih os]
      have hmul : ∀ a b : Bool,
          (if a = true then (-1 : ℂ) else 1) * (if b = true then (-1 : ℂ) else 1) =
          if (a ^^ b) = true then (-1 : ℂ) else 1 := by
        intro a b; cases a <;> cases b <;> norm_num
      exact hmul (o && decide (read (q.ref a) = q.value)) (portParity1355 qs os read a)

theorem portParity1355_append {n : Nat} (d1 d2 : List (MeasuredClear.ClearPort n)) (o1 o2 : List Bool)
    (hl : o1.length = d1.length) (read : ConstantBit n → Bool) (a : Nat) :
    portParity1355 (d1 ++ d2) (o1 ++ o2) read a =
      (portParity1355 d1 o1 read a ^^ portParity1355 d2 o2 read a) := by
  induction d1 generalizing o1 with
  | nil => cases o1 with | nil => simp [portParity1355] | cons _ _ => simp at hl
  | cons q qs ih =>
    cases o1 with
    | nil => simp at hl
    | cons o os =>
      rw [List.cons_append, List.cons_append, portParity1355, portParity1355, ih os (by simpa using hl), Bool.xor_assoc]

def xMeasureParity (ws : List Wire) (os : List Bool) (t : BasisState) : Bool :=
  match ws, os with
  | w :: ws, o :: os => (o && t w) ^^ xMeasureParity ws os t
  | _, _ => false

theorem xMeasureParity_eq_portParity {n : Nat} (data : List (MeasuredClear.ClearPort n)) (os : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) (t : BasisState)
    (ht : ∀ q ∈ data, t q.target = decide (read (q.ref a) = q.value)) :
    xMeasureParity (data.map MeasuredClear.ClearPort.target) os t = portParity1355 data os read a := by
  induction data generalizing os with
  | nil => simp [xMeasureParity, portParity1355]
  | cons q qs ih =>
    cases os with
    | nil => simp [xMeasureParity, portParity1355]
    | cons o os =>
      simp only [List.map_cons, xMeasureParity, portParity1355, ht q List.mem_cons_self,
        ih os (fun q' hq' => ht q' (List.mem_cons_of_mem _ hq'))]

private theorem zeroWires_eq_clearRegister (ws : List Wire) (t : BasisState) :
    zeroWires ws t = clearRegister ws t := by
  funext u
  by_cases hu : u ∈ ws
  · rw [zeroWires_mem ws t u hu, clearRegister_clean ws t u hu]
  · rw [zeroWires_outside ws t u hu, MeasuredClear.clearRegister_frame ws t u hu]

private theorem xMeasDot_eq_xMeasureParity (ws : List Wire) (hnd : ws.Nodup)
    (s e : Nat) (hle : s + ws.length ≤ e) (h' : Fin e → Bool) (t : BasisState) :
    xMeasDot ws s e hle h' t =
      xMeasureParity ws (List.ofFn (fun i : Fin ws.length => h' ⟨s + i.val, by omega⟩)) t := by
  induction ws generalizing s t with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw_nws, hnd_ws⟩ := List.nodup_cons.mp hnd
    simp only [xMeasDot, List.ofFn_succ, xMeasureParity, Bool.and_comm (t w)]
    have hpar_congr : ∀ (l : List Wire) (os : List Bool) (t1 t2 : BasisState),
        (∀ u ∈ l, t1 u = t2 u) → xMeasureParity l os t1 = xMeasureParity l os t2 := by
      intro l; induction l with
      | nil => intros; simp [xMeasureParity]
      | cons a as iha =>
        intro os t1 t2 heq; cases os with
        | nil => simp [xMeasureParity]
        | cons o os =>
          simp only [xMeasureParity, heq a List.mem_cons_self,
            iha os t1 t2 (fun u hu => heq u (List.mem_cons_of_mem _ hu))]
    have hidx : List.ofFn (fun i : Fin ws.length => h' ⟨s + 1 + i.val, by simp only [List.length_cons] at hle; omega⟩) =
        List.ofFn (fun i : Fin ws.length => h' ⟨s + (i.val + 1), by simp only [List.length_cons] at hle; omega⟩) := by
      apply List.ext_getElem <;> simp
      intro i _ _; exact congrArg h' (Fin.ext (by dsimp only; omega))
    have h0 : h' ⟨s, by simp only [List.length_cons] at hle; omega⟩ =
        h' ⟨s + (0 : Fin (ws.length + 1)).val, by simp only [List.length_cons] at hle; omega⟩ :=
      congrArg h' (Fin.ext (by simp))
    rw [ih hnd_ws (s + 1) (by simp only [List.length_cons] at hle; omega) (t[w ↦ false]), hidx, h0]
    congr 1
    exact hpar_congr ws _ (t[w ↦ false]) t (fun u hu => by simp [upd, show u ≠ w from fun e => hw_nws (e ▸ hu)])

theorem xMeasureReg_sim {n : Nat} (y : Wire) (ws : List Wire) (hy : y ∉ ws) (hnd : ws.Nodup)
    (s : Nat) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (YBlindingQrom.xMeasureReg (n := n) ws s) h
      (fun _ => True) (fun _ _ => True)
      (fun _ t => clearRegister ws t)
      (fun h' t => xMeasureParity ws (List.ofFn (fun i : Fin ws.length => h' ⟨s + i.val, by omega⟩)) t) := by
  exact (YBlindingQrom.xMeasureReg_sim y ws hy read s h).weaken
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun h' t _ _ _ => ⟨zeroWires_eq_clearRegister ws t, xMeasDot_eq_xMeasureParity ws hnd s (s + ws.length) le_rfl h' t⟩)

/-- Fixed-endpoint wrapper for `CatProg.compileProg qWire yWire P`. -/
def compileProgLen (P : ECDSAAdd.Program) : Nat :=
  ECDSAAdd.measurementCount P + ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P)

theorem compileProgLen_le (P : ECDSAAdd.Program) :
    compileProgLen P ≤ ECDSAAdd.measurementCount P + ECDSAAdd.toffoliCount P := by
  unfold compileProgLen
  have := ECDSAAdd.Baselines.normalize_toffoli P
  omega

def compileProgFixed {n : Nat} (P : ECDSAAdd.Program) (s : Nat) : Straight n s (s + compileProgLen P) :=
  castStraight (by unfold compileProgLen; rw [CatProg.compileProg_finish]; omega)
    (CatProg.compileProg (n := n) (start := s) qWire yWire P).prog

theorem compileProgFixed_wf {n : Nat} (P : ECDSAAdd.Program)
    (hq : qWire ∉ ECDSAAdd.wires P) (hy : yWire ∉ ECDSAAdd.wires P) (hp : GatePhysical P) (s : Nat) :
    (compileProgFixed (n := n) P s).WellFormed := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ h; exact h
  exact hcast _ _ (CatProg.compileProg_wellFormed qWire yWire P hq hy (by decide) hp)

theorem compileProgFixed_tCount {n : Nat} (P : ECDSAAdd.Program) (s : Nat)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((compileProgFixed (n := n) P s).instantiate read h).tCount ≤ 4 * ECDSAAdd.toffoliCount P := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _; rfl
  rw [hcast]
  have h1 := CatProg.compileProg_tCount (n := n) (start := s) qWire yWire P read h
  have h2 := ECDSAAdd.Baselines.normalize_toffoli P
  omega

theorem compileProgFixed_removed {n : Nat} (P : ECDSAAdd.Program) (s : Nat) :
    removed 21 (compileProgFixed (n := n) P s) = 0 := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  rw [hcast]; exact CatProg.compileProg_removed18 qWire yWire P

theorem compileProgFixed_slots {n : Nat} (P : ECDSAAdd.Program) (s : Nat) :
    (compileProgFixed (n := n) P s).gateSlots ≤ 4 * (3 * ECDSAAdd.Challenge.gateSlots P + 18 * ECDSAAdd.toffoliCount P) := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  rw [hcast]; exact CatProg.compileProg_slots qWire yWire P

theorem compileProgFixed_wires {n : Nat} (P : ECDSAAdd.Program) (S : List Wire)
    (hP : ECDSAAdd.wires P ⊆ S.toFinset) (hq : qWire ∈ S) (hy : yWire ∈ S) (s : Nat) :
    ChallengeMigration.straightWires (compileProgFixed (n := n) P s) ⊆ S := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  rw [hcast]; exact CatProg.compileProg_wires qWire yWire P S hP hq hy

theorem compileProgFixed_sim {n : Nat} (P : ECDSAAdd.Program)
    (hq : qWire ∉ ECDSAAdd.wires P) (hy : yWire ∉ ECDSAAdd.wires P) (hp : GatePhysical P)
    (s : Nat) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (V : BasisState → Prop) (f : BasisState → BasisState)
    (hspec : ∀ (t : BasisState) (m : List Bool), V t →
      (ECDSAAdd.run P m ⟨false, t⟩).phase = false ∧
      (ECDSAAdd.run P m ⟨false, t⟩).basis = f t) :
    CatHistSim yWire read (compileProgFixed (n := n) P s) h
      (fun _ => True) (fun _ t => t qWire = false ∧ t yWire = false ∧ V t)
      (fun _ t => f t) (fun _ _ => false) := by
  unfold compileProgFixed
  exact (CatHistSim.castEnd _ (CatHistSim.ofCompileProg qWire yWire P hq hy (by decide) hp read h V f (fun _ => false) hspec)).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] compileProgLen compileProgFixed

/-! ### Compiled `SS2R(196)` + `SS3R(60)` SelectSwap Load + RSub + Clear (`1,264` ports/call) -/

def ss2Fin (k : Nat) : Nat := 2 * (2 ^ (k - 2) - 1) + 3 * 196
def ss3Fin (k : Nat) : Nat := 2 * (2 ^ (k - 3) - 1) + 7 * 60

private theorem ss2Lo_added {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    AndGadget.added ((ss2Lo k field).loadProg 0) = 2 ^ (k - 2) - 1 + 3 * 196 := by
  have hg := ss2Lo_geo hk field
  have hres := (ss2Lo k field).loadProg_residue 0
  have he := WEXCredit.exact_t _ hres (fun _ => false) Fin.elim0
  have ht := (ss2Lo k field).loadProg_tCount (fun _ => false) hg 0 Fin.elim0
  have hl1 : (ss2Lo k field).selBits.length = k - 2 := by rcases hk with rfl | rfl <;> simp [ss2Lo, bitsW_len]
  have hl2 : (ss2Lo k field).ports.length = 196 := by simp [ss2Lo, fieldPorts_length, cWordLo_len]
  rw [hl1, hl2] at ht
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)

private theorem ss3Hi_added {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    AndGadget.added ((ss3Hi k field).loadProg 0) = 2 ^ (k - 3) - 1 + 7 * 60 := by
  have hg := ss3Hi_geo hk field
  have hres := (ss3Hi k field).loadProg_residue 0
  have he := WEXCredit.exact_t _ hres (fun _ => false) Fin.elim0
  have ht := (ss3Hi k field).loadProg_tCount (fun _ => false) hg 0 Fin.elim0
  have hl1 : (ss3Hi k field).selBits.length = k - 3 := by rcases hk with rfl | rfl <;> simp [ss3Hi, bitsW_len]
  have hl2 : (ss3Hi k field).ports.length = 60 := by simp [ss3Hi, fieldPorts_length, cWordHi_len]
  rw [hl1, hl2] at ht
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)

private theorem ss2Lo_compile_finish {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    (compileLower qWire yWire ((ss2Lo k field).loadProg 0) s Fin.elim0).finish = s + ss2Fin k := by
  have hg := ss2Lo_geo hk field
  have hfin := compileLower_finish qWire yWire ((ss2Lo k field).loadProg 0) s Fin.elim0
  have hrec := (ss2Lo k field).loadProg_records hg
  have hl1 : (ss2Lo k field).selBits.length = k - 2 := by rcases hk with rfl | rfl <;> simp [ss2Lo, bitsW_len]
  have hadd := ss2Lo_added hk field
  have h1 : codeRecords (ss2Lo k field).selBits (ss2Lo k field).selPaths (ss2Lo k field).root (ss2Lo k field).selCode =
      2 ^ (k - 2) - 1 := by rw [hrec, hl1]
  unfold ss2Fin; omega

private theorem ss3Hi_compile_finish {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    (compileLower qWire yWire ((ss3Hi k field).loadProg 0) s Fin.elim0).finish = s + ss3Fin k := by
  have hg := ss3Hi_geo hk field
  have hfin := compileLower_finish qWire yWire ((ss3Hi k field).loadProg 0) s Fin.elim0
  have hrec := (ss3Hi k field).loadProg_records hg
  have hl1 : (ss3Hi k field).selBits.length = k - 3 := by rcases hk with rfl | rfl <;> simp [ss3Hi, bitsW_len]
  have hadd := ss3Hi_added hk field
  have h1 : codeRecords (ss3Hi k field).selBits (ss3Hi k field).selPaths (ss3Hi k field).root (ss3Hi k field).selCode =
      2 ^ (k - 3) - 1 := by rw [hrec, hl1]
  unfold ss3Fin; omega

def ss2Compiled {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    Straight (2 ^ k) s (s + ss2Fin k) :=
  castStraight (ss2Lo_compile_finish hk field s)
    (compileLower qWire yWire ((ss2Lo k field).loadProg 0) s Fin.elim0).program

def ss3Compiled {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    Straight (2 ^ k) s (s + ss3Fin k) :=
  castStraight (ss3Hi_compile_finish hk field s)
    (compileLower qWire yWire ((ss3Hi k field).loadProg 0) s Fin.elim0).program

private theorem ss2Lo_support_drop01 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    ChallengeMigration.straightWires ((ss2Lo k field).loadProg 0) ⊆ List.range' 2 1353 := by
  have hg := ss2Lo_geo hk field
  have hsub_reg : portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb ⊆ List.range' 2 1353 := by
    intro w hw
    have hcd : w ∈ cleanData806 := by
      have hpt : portTargets (ss2Lo k field).ports = cleanData806.take 196 := by
        simp [ss2Lo, fieldPorts_targets, cWordLo, cWord, List.take_take]
      have hcat : portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb = cleanData806.take 784 := by
        rw [hpt]; unfold SS2R.garb; dsimp only [ss2Lo]
        rw [← List.append_assoc, ← List.append_assoc, ← List.take_add, ← List.take_add, ← List.take_add]
      rw [hcat] at hw; exact List.mem_of_mem_take hw
    have hmem := (mem_cleanData806_iff w).mp hcd
    rw [List.mem_range'_1]; rcases hmem with h | h | h | h | h <;> omega
  exact (ss2Lo k field).loadProg_support hg (List.range' 2 1353)
    (by simp only [ss2Lo, rootWire, List.mem_range'_1]; decide)
    (by simp only [ss2Lo, guardWire, List.mem_range'_1]; decide)
    (by simp only [ss2Lo, bitsW, List.mem_range'_1]; rcases hk with rfl | rfl <;> decide)
    (by simp only [ss2Lo, bitsW, List.mem_range'_1]; rcases hk with rfl | rfl <;> decide)
    (fun w hw => by have h1 := List.mem_of_mem_drop hw; rw [bitsW, List.mem_range'_1] at h1; rw [List.mem_range'_1]; rcases hk with rfl | rfl <;> omega)
    (fun w hw => by have h1 := List.mem_of_mem_take hw; rw [pathBank15, List.mem_range'_1] at h1; rw [List.mem_range'_1]; omega)
    hsub_reg 0

private theorem ss3Hi_support_drop01 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    ChallengeMigration.straightWires ((ss3Hi k field).loadProg 0) ⊆ List.range' 2 1353 := by
  have hg := ss3Hi_geo hk field
  have hsub_reg : portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb ⊆ List.range' 2 1353 := by
    intro w hw
    have hcd : w ∈ cleanData806 := by
      have hpt : portTargets (ss3Hi k field).ports = (cleanData806.drop 196).take 60 := by
        dsimp only [ss3Hi]; rw [fieldPorts_targets, cWordHi, cWord, List.drop_take]
      have hcat : portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb = (cleanData806.drop 196).take 480 := by
        rw [hpt]; unfold SS3R.garb; dsimp only [ss3Hi]
        have hstep (a b c : Nat) : (cleanData806.drop a).take b ++ (cleanData806.drop (a + b)).take c = (cleanData806.drop a).take (b + c) := by
          rw [← List.drop_drop, ← List.take_add]
        simp only [← List.append_assoc]
        rw [hstep 196 60 60, hstep 196 120 60, hstep 196 180 60, hstep 196 240 60,
            hstep 196 300 60, hstep 196 360 60, hstep 196 420 60]
      rw [hcat] at hw; exact slice_mem cleanData806 196 480 hw
    have hmem := (mem_cleanData806_iff w).mp hcd
    rw [List.mem_range'_1]; rcases hmem with h | h | h | h | h <;> omega
  exact (ss3Hi k field).loadProg_support hg (List.range' 2 1353)
    (by simp only [ss3Hi, rootWire, List.mem_range'_1]; decide)
    (by simp only [ss3Hi, guardWire, List.mem_range'_1]; decide)
    (by simp only [ss3Hi, bitsW, List.mem_range'_1]; rcases hk with rfl | rfl <;> decide)
    (by simp only [ss3Hi, bitsW, List.mem_range'_1]; rcases hk with rfl | rfl <;> decide)
    (by simp only [ss3Hi, bitsW, List.mem_range'_1]; rcases hk with rfl | rfl <;> decide)
    (fun w hw => by have h1 := List.mem_of_mem_drop hw; rw [bitsW, List.mem_range'_1] at h1; rw [List.mem_range'_1]; rcases hk with rfl | rfl <;> omega)
    (fun w hw => by have h1 := List.mem_of_mem_take hw; rw [pathBank15, List.mem_range'_1] at h1; rw [List.mem_range'_1]; omega)
    hsub_reg 0

theorem ss2Compiled_props {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    (ss2Compiled hk field s).WellFormed ∧
    removed 21 (ss2Compiled hk field s) = 0 ∧
    (∀ read h, ((ss2Compiled hk field s).instantiate read h).tCount ≤ 4 * (2 ^ (k - 2) - 1 + 3 * 196)) ∧
    (ss2Compiled hk field s).gateSlots ≤ 4 * (2 ^ (k - 2) * (4 * 196) + 10 * (2 ^ (k - 2) - 1) + 36 * 196 + 18 * (2 ^ (k - 2) - 1 + 3 * 196)) ∧
    ChallengeMigration.straightWires (ss2Compiled hk field s) ⊆ support1355 := by
  have hg := ss2Lo_geo hk field
  have hsup := ss2Lo_support_drop01 hk field
  have hnq : qWire ∉ ChallengeMigration.straightWires ((ss2Lo k field).loadProg 0) := fun hm => by
    have := List.mem_range'_1.mp (hsup hm); simp [qWire] at this
  have hny : yWire ∉ ChallengeMigration.straightWires ((ss2Lo k field).loadProg 0) := fun hm => by
    have := List.mem_range'_1.mp (hsup hm); simp [yWire] at this
  have hadd := ss2Lo_added hk field
  have hres := (ss2Lo k field).loadProg_residue 0
  have hcast_wf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ h; exact h
  have hcast_rem : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  have hcast_t : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1) read h,
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  have hcast_w : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ss2Compiled; exact hcast_wf _ _ (compileLower_wellFormed qWire yWire _ s Fin.elim0
      (fresh_of_not_mem_straightWires _ _ hnq) (fresh_of_not_mem_straightWires _ _ hny) (by decide) ((ss2Lo k field).loadProg_wellFormed hg 0))
  · unfold ss2Compiled; rw [hcast_rem, compileLower_removed18]; exact removed18_zero_of_residue _ hres
  · intro read h; unfold ss2Compiled; rw [hcast_t]
    have hc := compileLower_tCount qWire yWire ((ss2Lo k field).loadProg 0) s Fin.elim0 read h
    have hw := ConditionalCatalyst.weight4_zero ((ss2Lo k field).loadProg 0) hres
    rw [hadd] at hw; exact hc.trans (le_of_eq hw)
  · unfold ss2Compiled; rw [hcast_sl]
    have hcl := compileLower_slots qWire yWire ((ss2Lo k field).loadProg 0) s Fin.elim0
    have hsl := (ss2Lo k field).loadProg_slots hg 0
    have hl1 : (ss2Lo k field).selBits.length = k - 2 := by rcases hk with rfl | rfl <;> simp [ss2Lo, bitsW_len]
    have hl2 : (ss2Lo k field).ports.length = 196 := by simp [ss2Lo, fieldPorts_length, cWordLo_len]
    rw [hl1, hl2] at hsl; rw [hadd] at hcl; omega
  · unfold ss2Compiled; rw [hcast_w]
    exact compileLower_straightWires qWire yWire _ support1355
      (fun w hw => List.mem_range.mpr (by have := List.mem_range'_1.mp (hsup hw); omega))
      (List.mem_range.mpr (by decide)) (List.mem_range.mpr (by decide)) s Fin.elim0

theorem ss3Compiled_props {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    (ss3Compiled hk field s).WellFormed ∧
    removed 21 (ss3Compiled hk field s) = 0 ∧
    (∀ read h, ((ss3Compiled hk field s).instantiate read h).tCount ≤ 4 * (2 ^ (k - 3) - 1 + 7 * 60)) ∧
    (ss3Compiled hk field s).gateSlots ≤ 4 * (2 ^ (k - 3) * (8 * 60) + 10 * (2 ^ (k - 3) - 1) + 84 * 60 + 18 * (2 ^ (k - 3) - 1 + 7 * 60)) ∧
    ChallengeMigration.straightWires (ss3Compiled hk field s) ⊆ support1355 := by
  have hg := ss3Hi_geo hk field
  have hsup := ss3Hi_support_drop01 hk field
  have hnq : qWire ∉ ChallengeMigration.straightWires ((ss3Hi k field).loadProg 0) := fun hm => by
    have := List.mem_range'_1.mp (hsup hm); simp [qWire] at this
  have hny : yWire ∉ ChallengeMigration.straightWires ((ss3Hi k field).loadProg 0) := fun hm => by
    have := List.mem_range'_1.mp (hsup hm); simp [yWire] at this
  have hadd := ss3Hi_added hk field
  have hres := (ss3Hi k field).loadProg_residue 0
  have hcast_wf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ h; exact h
  have hcast_rem : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  have hcast_t : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1) read h,
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  have hcast_w : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold ss3Compiled; exact hcast_wf _ _ (compileLower_wellFormed qWire yWire _ s Fin.elim0
      (fresh_of_not_mem_straightWires _ _ hnq) (fresh_of_not_mem_straightWires _ _ hny) (by decide) ((ss3Hi k field).loadProg_wellFormed hg 0))
  · unfold ss3Compiled; rw [hcast_rem, compileLower_removed18]; exact removed18_zero_of_residue _ hres
  · intro read h; unfold ss3Compiled; rw [hcast_t]
    have hc := compileLower_tCount qWire yWire ((ss3Hi k field).loadProg 0) s Fin.elim0 read h
    have hw := ConditionalCatalyst.weight4_zero ((ss3Hi k field).loadProg 0) hres
    rw [hadd] at hw; exact hc.trans (le_of_eq hw)
  · unfold ss3Compiled; rw [hcast_sl]
    have hcl := compileLower_slots qWire yWire ((ss3Hi k field).loadProg 0) s Fin.elim0
    have hsl := (ss3Hi k field).loadProg_slots hg 0
    have hl1 : (ss3Hi k field).selBits.length = k - 3 := by rcases hk with rfl | rfl <;> simp [ss3Hi, bitsW_len]
    have hl2 : (ss3Hi k field).ports.length = 60 := by simp [ss3Hi, fieldPorts_length, cWordHi_len]
    rw [hl1, hl2] at hsl; rw [hadd] at hcl; omega
  · unfold ss3Compiled; rw [hcast_w]
    exact compileLower_straightWires qWire yWire _ support1355
      (fun w hw => List.mem_range.mpr (by have := List.mem_range'_1.mp (hsup hw); omega))
      (List.mem_range.mpr (by decide)) (List.mem_range.mpr (by decide)) s Fin.elim0

private theorem ss2Compiled_sim {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (s : Nat) (read : ConstantBit (2 ^ k) → Bool) (h : Fin s → Bool) :
    CatHistSim yWire read (ss2Compiled hk field s) h
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t rootWire = true ∧ t guardWire = true ∧
        Clean pathBank15 t ∧ Clean (portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb) t)
      (fun _ t =>
        (ECDSAAdd.run (ss2Lo k field).swapNet List.nil
          (ECDSAAdd.run ((WEX.specialize (ss2Lo k field).selCode (tableAddressValue (ss2Lo k field).selBits t)).instantiate read)
            List.nil ⟨false, t⟩)).basis)
      (fun _ _ => false) := by
  have hg := ss2Lo_geo hk field
  have hsup := ss2Lo_support_drop01 hk field
  have hnq : qWire ∉ ChallengeMigration.straightWires ((ss2Lo k field).loadProg 0) := fun hm => by
    have := List.mem_range'_1.mp (hsup hm); simp [qWire] at this
  have hny : yWire ∉ ChallengeMigration.straightWires ((ss2Lo k field).loadProg 0) := fun hm => by
    have := List.mem_range'_1.mp (hsup hm); simp [yWire] at this
  obtain ⟨cs0, al0, m0⟩ := (ss2Lo k field).load_sim read hg
  rw [← (ss2Lo k field).loadProg_run read 0 Fin.elim0] at al0
  obtain ⟨cs', al', m'⟩ := compileLower_lift_raw qWire yWire ((ss2Lo k field).loadProg 0) s Fin.elim0
    read Fin.elim0 h (fun i => Fin.elim0 i) ((ss2Lo k field).loadProg_wellFormed hg 0)
    (fresh_of_not_mem_straightWires _ _ hnq) (fresh_of_not_mem_straightWires _ _ hny) (by decide) _ cs0 al0
  have hraw : CatHistSim yWire read (compileLower qWire yWire ((ss2Lo k field).loadProg 0) s Fin.elim0).program h
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t rootWire = true ∧ t guardWire = true ∧
        Clean pathBank15 t ∧ Clean (portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb) t)
      (fun _ t =>
        (ECDSAAdd.run (ss2Lo k field).swapNet List.nil
          (ECDSAAdd.run ((WEX.specialize (ss2Lo k field).selCode (tableAddressValue (ss2Lo k field).selBits t)).instantiate read)
            List.nil ⟨false, t⟩)).basis)
      (fun _ _ => false) := by
    refine ⟨cs', ?_, m'.trans m0⟩
    have hmem := List.forall₂_iff_get.mp al'
    refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
    obtain ⟨b, c, α, hb, hc', hlift⟩ := hmem.2 idx h1 h2
    have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
    refine ⟨hlen, fun _ => trivial, fun t ⟨htq, hty, hrt, hgd, hpath, hcl⟩ => ?_⟩
    have hsim : SimulationValid (ss2Lo k field).bits (ss2Lo k field).paths (ss2Lo k field).root
        (tableAddressValue (bitsW k) t) ⟨false, t⟩ := ⟨hpath, rfl, hrt⟩
    have hst := (ss2Lo k field).load_state read hg (tableAddressValue (bitsW k) t) ⟨false, t⟩ hsim hcl
    have hkr := hlift (ket t) (fun u hu => by
      simp only [ket, Finsupp.single_apply, ne_eq] at hu
      by_cases heq : t = u
      · subst heq; exact ⟨htq, hty⟩
      · rw [if_neg heq] at hu; exact False.elim (hu rfl))
    have hact := hb (tableAddressValue (bitsW k) t) ⟨false, t⟩ hsim hcl
    rw [Bridge.signedKet_false] at hact
    rw [hkr, hact, map_smul, smul_smul, ← hc']
    let st := ECDSAAdd.run (ss2Lo k field).swapNet List.nil
        (ECDSAAdd.run ((WEX.specialize (ss2Lo k field).selCode (tableAddressValue (ss2Lo k field).selBits t)).instantiate read)
          List.nil ⟨false, t⟩)
    have hst_eq : st = ⟨false, st.basis⟩ := by
      change st = ⟨false, st.basis⟩
      cases hsr : st
      simp only [ECDSAAdd.State.mk.injEq, and_true]
      simpa only [st, hsr] using hst.1
    change cs'.get ⟨idx, h2⟩ • Prep yWire (Bridge.signedKet st) = _
    rw [hst_eq, Bridge.signedKet_false]; simp only [st, Bool.false_eq_true, ↓reduceIte, one_smul]
  unfold ss2Compiled
  exact (CatHistSim.castEnd _ hraw).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

private theorem ss3Compiled_sim {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (s : Nat) (read : ConstantBit (2 ^ k) → Bool) (h : Fin s → Bool) :
    CatHistSim yWire read (ss3Compiled hk field s) h
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t rootWire = true ∧ t guardWire = true ∧
        Clean pathBank15 t ∧ Clean (portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb) t)
      (fun _ t =>
        (ECDSAAdd.run (ss3Hi k field).swapNet List.nil
          (ECDSAAdd.run ((WEX.specialize (ss3Hi k field).selCode (tableAddressValue (ss3Hi k field).selBits t)).instantiate read)
            List.nil ⟨false, t⟩)).basis)
      (fun _ _ => false) := by
  have hg := ss3Hi_geo hk field
  have hsup := ss3Hi_support_drop01 hk field
  have hnq : qWire ∉ ChallengeMigration.straightWires ((ss3Hi k field).loadProg 0) := fun hm => by
    have := List.mem_range'_1.mp (hsup hm); simp [qWire] at this
  have hny : yWire ∉ ChallengeMigration.straightWires ((ss3Hi k field).loadProg 0) := fun hm => by
    have := List.mem_range'_1.mp (hsup hm); simp [yWire] at this
  obtain ⟨cs0, al0, m0⟩ := (ss3Hi k field).load_sim read hg
  rw [← (ss3Hi k field).loadProg_run read 0 Fin.elim0] at al0
  obtain ⟨cs', al', m'⟩ := compileLower_lift_raw qWire yWire ((ss3Hi k field).loadProg 0) s Fin.elim0
    read Fin.elim0 h (fun i => Fin.elim0 i) ((ss3Hi k field).loadProg_wellFormed hg 0)
    (fresh_of_not_mem_straightWires _ _ hnq) (fresh_of_not_mem_straightWires _ _ hny) (by decide) _ cs0 al0
  have hraw : CatHistSim yWire read (compileLower qWire yWire ((ss3Hi k field).loadProg 0) s Fin.elim0).program h
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t rootWire = true ∧ t guardWire = true ∧
        Clean pathBank15 t ∧ Clean (portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb) t)
      (fun _ t =>
        (ECDSAAdd.run (ss3Hi k field).swapNet List.nil
          (ECDSAAdd.run ((WEX.specialize (ss3Hi k field).selCode (tableAddressValue (ss3Hi k field).selBits t)).instantiate read)
            List.nil ⟨false, t⟩)).basis)
      (fun _ _ => false) := by
    refine ⟨cs', ?_, m'.trans m0⟩
    have hmem := List.forall₂_iff_get.mp al'
    refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
    obtain ⟨b, c, α, hb, hc', hlift⟩ := hmem.2 idx h1 h2
    have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
    refine ⟨hlen, fun _ => trivial, fun t ⟨htq, hty, hrt, hgd, hpath, hcl⟩ => ?_⟩
    have hsim : SimulationValid (ss3Hi k field).bits (ss3Hi k field).paths (ss3Hi k field).root
        (tableAddressValue (bitsW k) t) ⟨false, t⟩ := ⟨hpath, rfl, hrt⟩
    have hst := (ss3Hi k field).load_state read hg (tableAddressValue (bitsW k) t) ⟨false, t⟩ hsim hcl
    have hkr := hlift (ket t) (fun u hu => by
      simp only [ket, Finsupp.single_apply, ne_eq] at hu
      by_cases heq : t = u
      · subst heq; exact ⟨htq, hty⟩
      · rw [if_neg heq] at hu; exact False.elim (hu rfl))
    have hact := hb (tableAddressValue (bitsW k) t) ⟨false, t⟩ hsim hcl
    rw [Bridge.signedKet_false] at hact
    rw [hkr, hact, map_smul, smul_smul, ← hc']
    let st := ECDSAAdd.run (ss3Hi k field).swapNet List.nil
        (ECDSAAdd.run ((WEX.specialize (ss3Hi k field).selCode (tableAddressValue (ss3Hi k field).selBits t)).instantiate read)
          List.nil ⟨false, t⟩)
    have hst_eq : st = ⟨false, st.basis⟩ := by
      change st = ⟨false, st.basis⟩
      cases hsr : st
      simp only [ECDSAAdd.State.mk.injEq, and_true]
      simpa only [st, hsr] using hst.1
    change cs'.get ⟨idx, h2⟩ • Prep yWire (Bridge.signedKet st) = _
    rw [hst_eq, Bridge.signedKet_false]; simp only [st, Bool.false_eq_true, ↓reduceIte, one_smul]
  unfold ss3Compiled
  exact (CatHistSim.castEnd _ hraw).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] ss2Compiled ss3Compiled

/-- All `1,264` measured-clear ports recorded during one `loadRSubClear256` call. -/
def clearPorts256 (k : Nat) (field : PointField) : List (MeasuredClear.ClearPort (2 ^ k)) :=
  clearData (ss2Lo k field).garbPorts ++
  clearData (ss3Hi k field).garbPorts ++
  clearData ((ss2Lo k field).ports ++ (ss3Hi k field).ports)

theorem clearPorts256_len (k : Nat) (field : PointField) :
    (clearPorts256 k field).length = 1264 := by
  simp only [clearPorts256, clearData, List.length_append, List.length_map,
    SS2R.garbPorts, SS3R.garbPorts, regPorts, List.length_zipWith,
    ss2Lo, ss3Hi, fieldPorts_length, cWordLo_len, cWordHi_len, List.length_take, List.length_drop, cleanData806_len]
  decide

/-- Endpoint increment of one `loadRSubClear256` call (`loadX` or `loadY`). -/
def loadRSubLen (k : Nat) (rsubProg : ECDSAAdd.Program) : Nat :=
  ss2Fin k + 588 + ss3Fin k + 420 + compileProgLen rsubProg + 256

/-- History indices of the `1,264` X-clear measurements produced by `loadRSubClear256` starting at `s`. -/
def loadRSubRefs (k : Nat) (rsubProg : ECDSAAdd.Program) (s e : Nat) (he : s + loadRSubLen k rsubProg ≤ e) :
    List (Fin e) :=
  List.ofFn (fun i : Fin 588 => (⟨s + ss2Fin k + i.val, by unfold loadRSubLen at he; omega⟩ : Fin e)) ++
  List.ofFn (fun i : Fin 420 => (⟨s + ss2Fin k + 588 + ss3Fin k + i.val, by unfold loadRSubLen at he; omega⟩ : Fin e)) ++
  List.ofFn (fun i : Fin 256 => (⟨s + ss2Fin k + 588 + ss3Fin k + 420 + compileProgLen rsubProg + i.val, by unfold loadRSubLen at he; omega⟩ : Fin e))

theorem loadRSubRefs_len (k : Nat) (rsubProg : ECDSAAdd.Program) (s e : Nat) (he : s + loadRSubLen k rsubProg ≤ e) :
    (loadRSubRefs k rsubProg s e he).length = 1264 := by
  simp only [loadRSubRefs, List.length_append, List.length_ofFn]

/-- Complete `load256 + exactRSub + clear256` block on `List.range 1355`.
    Maps `targetReg` from `V` to `(fieldVal - V) mod p` while preserving `CleanOutside1355`
    and accumulating `portParity1355 (clearPorts256 k field) (refs.map h') read a`. -/
def loadRSubClear256 {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (rsubProg : ECDSAAdd.Program) (s : Nat) : Straight (2 ^ k) s (s + loadRSubLen k rsubProg) :=
  let s1 := s + ss2Fin k
  let s2 := s1 + 588
  let s3 := s2 + ss3Fin k
  let s4 := s3 + 420
  let s5 := s4 + compileProgLen rsubProg
  let pToggle : Straight (2 ^ k) s s := .gate (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)
  let p1 : Straight (2 ^ k) s s1 := ss2Compiled hk field s
  let p2 : Straight (2 ^ k) s1 s2 :=
    castStraight (by simp only [SS2R.garb, ss2Lo, List.length_append, List.length_take, List.length_drop, cleanData806_len]; omega) (xMeasureReg (ss2Lo k field).garb s1)
  let p3 : Straight (2 ^ k) s2 s3 := ss3Compiled hk field s2
  let p4 : Straight (2 ^ k) s3 s4 :=
    castStraight (by simp only [SS3R.garb, ss3Hi, List.length_append, List.length_take, List.length_drop, cleanData806_len]; omega) (xMeasureReg (ss3Hi k field).garb s3)
  let pUntoggle : Straight (2 ^ k) s4 s4 := .gate (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)
  let p5 : Straight (2 ^ k) s4 s5 := compileProgFixed rsubProg s4
  let p6 : Straight (2 ^ k) s5 (s5 + 256) :=
    castStraight (by rw [cWord_len]) (xMeasureReg cWord s5)
  castStraight (by unfold loadRSubLen; omega)
    (((((((pToggle.append p1).append p2).append p3).append p4).append pUntoggle).append p5).append p6)

private theorem cWord_loaded_val {k : Nat} (field : PointField) (read : ConstantBit (2 ^ k) → Bool)
    (a : Nat) (t : BasisState)
    (ht : ∀ q ∈ (ss2Lo k field).ports ++ (ss3Hi k field).ports, t q.target = decide (read (q.ref a) = q.value)) :
    ECDSAAdd.regValue cWord t =
      boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, field, i⟩)) := by
  have hbit (j : Nat) (hj : j < 256) : t (cWord[j]'(by rw [cWord_len]; exact hj)) = read ⟨rows1355 k a, field, ⟨j, hj⟩⟩ := by
    by_cases hlo : j < 196
    · have hp : (⟨fun b => ⟨rows1355 k b, field, ⟨0 + j, by omega⟩⟩, true, cWordLo[j]'(by rw [cWordLo_len]; exact hlo)⟩ : LookupPort (2 ^ k)) ∈
          (ss2Lo k field).ports ++ (ss3Hi k field).ports := by
        apply List.mem_append_left; simp only [ss2Lo, fieldPorts, List.mem_ofFn]
        exact ⟨⟨j, by rw [cWordLo_len]; exact hlo⟩, rfl⟩
      have h1 := ht _ hp
      simp only [Nat.zero_add, decide_eq_true_eq, eq_true] at h1
      have hcw : cWordLo[j]'(by rw [cWordLo_len]; exact hlo) = cWord[j]'(by rw [cWord_len]; exact hj) := by
        simp [cWordLo]
      simpa only [hcw, Bool.decide_eq_true] using h1
    · have hp : (⟨fun b => ⟨rows1355 k b, field, ⟨196 + (j - 196), by omega⟩⟩, true,
          cWordHi[j - 196]'(by rw [cWordHi_len]; omega)⟩ : LookupPort (2 ^ k)) ∈
          (ss2Lo k field).ports ++ (ss3Hi k field).ports := by
        apply List.mem_append_right; simp only [ss3Hi, fieldPorts, List.mem_ofFn]
        exact ⟨⟨j - 196, by rw [cWordHi_len]; omega⟩, rfl⟩
      have h1 := ht _ hp
      have hcw : cWordHi[j - 196]'(by rw [cWordHi_len]; omega) = cWord[j]'(by rw [cWord_len]; exact hj) := by
        simp only [cWordHi, List.getElem_drop]; congr 1; omega
      have hidx : (⟨196 + (j - 196), by omega⟩ : Fin 256) = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
      simpa only [hcw, hidx, Bool.decide_eq_true] using h1
  have haux : ∀ (m : Nat) (hm : m ≤ 256),
      ECDSAAdd.regValue (cWord.drop (256 - m)) t =
      boolWordToNat (List.ofFn (fun i : Fin m => read ⟨rows1355 k a, field, ⟨256 - m + i.val, by omega⟩⟩)) := by
    intro m; induction m with
    | zero => intro _; simp [List.drop_of_length_le (show cWord.length ≤ 256 by rw [cWord_len]), ECDSAAdd.regValue, boolWordToNat]
    | succ m ih =>
      intro hm
      have hcons : cWord.drop (256 - (m + 1)) = cWord[256 - (m + 1)]'(by rw [cWord_len]; omega) :: cWord.drop (256 - m) := by
        have h1 := List.drop_eq_getElem_cons (l := cWord) (i := 256 - (m + 1)) (by rw [cWord_len]; omega)
        rw [show 256 - (m + 1) + 1 = 256 - m by omega] at h1; exact h1
      rw [hcons, ecdsa_regValue_cons, ih (by omega), hbit (256 - (m + 1)) (by omega), List.ofFn_succ, boolWordToNat]
      have heq_fn : (fun i : Fin m => read ⟨rows1355 k a, field, ⟨256 - (m + 1) + i.succ.val, by omega⟩⟩) =
          (fun i : Fin m => read ⟨rows1355 k a, field, ⟨256 - m + i.val, by omega⟩⟩) := by
        funext i; exact congrArg (fun x => read ⟨rows1355 k a, field, x⟩) (Fin.ext (by dsimp only [Fin.val_succ]; omega))
      have h0 : (⟨256 - (m + 1) + (0 : Fin (m + 1)).val, by omega⟩ : Fin 256) = ⟨256 - (m + 1), by omega⟩ := Fin.ext (by simp)
      rw [heq_fn, h0]
      cases read ⟨rows1355 k a, field, ⟨256 - (m + 1), by omega⟩⟩ <;> simp [Bool.toNat]
  simpa using haux 256 (le_refl 256)

theorem loadRSubClear256_props {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (rsubProg : ECDSAAdd.Program) (hr_sub : rsubProg = lowQXRSub ∨ rsubProg = lowQYRSub) (s : Nat) :
    (loadRSubClear256 hk field rsubProg s).WellFormed ∧
    removed 21 (loadRSubClear256 hk field rsubProg s) = 0 ∧
    (∀ read h, ((loadRSubClear256 hk field rsubProg s).instantiate read h).tCount ≤
      4 * (2 ^ (k - 2) - 1 + 3 * 196 + (2 ^ (k - 3) - 1 + 7 * 60) + 766)) ∧
    (loadRSubClear256 hk field rsubProg s).gateSlots ≤ 200000000 ∧
    ChallengeMigration.straightWires (loadRSubClear256 hk field rsubProg s) ⊆ support1355 := by
  have h2 := ss2Compiled_props hk field s
  have h3 := ss3Compiled_props hk field (s + ss2Fin k + 588)
  have hrg_phys : GatePhysical rsubProg := by rcases hr_sub with rfl | rfl; exact lowQXRSub_physical; exact lowQYRSub_physical
  have hrg_cnt : ECDSAAdd.toffoliCount rsubProg = 766 ∧ ECDSAAdd.measurementCount rsubProg = 767 := by
    rcases hr_sub with rfl | rfl; exact lowQXRSub_counts; exact lowQYRSub_counts
  have hrg_sl : ECDSAAdd.Challenge.gateSlots rsubProg ≤ 16933 := by
    rcases hr_sub with rfl | rfl; exact lowQXRSub_slots; exact lowQYRSub_slots
  have hrg_w : ECDSAAdd.wires rsubProg ⊆ (pointX ++ pointY ++ cleanPool823).toFinset := by
    intro w hw; simp only [List.mem_toFinset, List.mem_append]
    rcases hr_sub with rfl | rfl
    · have := lowQXRSub_wires hw; simp only [List.mem_toFinset, List.mem_append] at this
      rcases this with h | h; exact Or.inl (Or.inl h); exact Or.inr h
    · have := lowQYRSub_wires hw; simp only [List.mem_toFinset, List.mem_append] at this
      rcases this with h | h; exact Or.inl (Or.inr h); exact Or.inr h
  have hrg_nq : qWire ∉ ECDSAAdd.wires rsubProg := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (hrg_w hm))
  have hrg_ny : yWire ∉ ECDSAAdd.wires rsubProg := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (hrg_w hm))
  have hxy_sub : (pointX ++ pointY ++ cleanPool823) ⊆ support1355 :=
    List.append_subset.mpr ⟨List.append_subset.mpr ⟨pointX_sub_1355, pointY_sub_1355⟩, cleanPool823_sub_1355⟩
  have hrg_w1355 : ECDSAAdd.wires rsubProg ⊆ support1355.toFinset := fun w hw =>
    List.mem_toFinset.mpr (hxy_sub (List.mem_toFinset.mp (hrg_w hw)))
  have hcast_wf : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ _ rfl _ h; exact h
  have hcast_rem : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hcast_t : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1) read h,
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hcast_w : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  have htg_wf (s0 : Nat) : (Straight.gate (n := 2 ^ k) (start := s0) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)).WellFormed :=
    ⟨trivial, ⟨trivial, trivial⟩⟩
  have htg_rem (s0 : Nat) : removed 21 (Straight.gate (n := 2 ^ k) (start := s0) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)) = 0 := rfl
  have htg_t (s0 : Nat) read h :
      ((Straight.gate (n := 2 ^ k) (start := s0) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)).instantiate read h).tCount = 0 := rfl
  have htg_sl (s0 : Nat) :
      (Straight.gate (n := 2 ^ k) (start := s0) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)).gateSlots = 2 := rfl
  have htg_w (s0 : Nat) :
      ChallengeMigration.straightWires (Straight.gate (n := 2 ^ k) (start := s0) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)) ⊆ support1355 := by
    intro w hw; simp [ChallengeMigration.straightWires, templateGateWires, gateWires, rootWire, guardWire] at hw
    rcases hw with rfl | rfl <;> exact List.mem_range.mpr (by decide)
  have hg2_sub : (ss2Lo k field).garb ⊆ support1355 := fun w hw => by
    apply cleanData806_sub_1355; unfold SS2R.garb at hw; dsimp only [ss2Lo] at hw
    simp only [List.mem_append] at hw; rcases hw with (h | h) | h
    · exact slice_mem _ _ _ h
    · exact slice_mem _ _ _ h
    · exact slice_mem _ _ _ h
  have hg3_sub : (ss3Hi k field).garb ⊆ support1355 := fun w hw => by
    apply cleanData806_sub_1355; unfold SS3R.garb at hw; dsimp only [ss3Hi] at hw
    simp only [List.mem_append] at hw; rcases hw with (((((h | h) | h) | h) | h) | h) | h <;> exact slice_mem _ _ _ h
  have hcw_sub : cWord ⊆ support1355 := fun w hw => cleanData806_sub_1355 (List.mem_of_mem_take hw)
  unfold loadRSubClear256
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hcast_wf _ _ (straight_append_wf (straight_append_wf (straight_append_wf (straight_append_wf
      (straight_append_wf (straight_append_wf (straight_append_wf (htg_wf _) h2.1)
        (hcast_wf _ _ (YBlindingQrom.xMeasureReg_wf _ _))) h3.1) (hcast_wf _ _ (YBlindingQrom.xMeasureReg_wf _ _))) (htg_wf _))
      (compileProgFixed_wf rsubProg hrg_nq hrg_ny hrg_phys _)) (hcast_wf _ _ (YBlindingQrom.xMeasureReg_wf _ _)))
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, htg_rem, h2.2.1, hcast_rem, YBlindingQrom.xMeasureReg_removed,
      h3.2.1, hcast_rem, YBlindingQrom.xMeasureReg_removed, htg_rem, compileProgFixed_removed, hcast_rem, YBlindingQrom.xMeasureReg_removed]
  · intro read h; rw [hcast_t]
    have hg2_len : (ss2Lo k field).garb.length = 588 := by
      simp only [SS2R.garb, ss2Lo, List.length_append, List.length_take, List.length_drop, cleanData806_len]; omega
    have hg3_len : (ss3Hi k field).garb.length = 420 := by
      simp only [SS3R.garb, ss3Hi, List.length_append, List.length_take, List.length_drop, cleanData806_len]; omega
    let s1 := s + ss2Fin k
    let s2 := s1 + 588
    let s3 := s2 + ss3Fin k
    let s4 := s3 + 420
    let s5 := s4 + compileProgLen rsubProg
    have t1 := straight_append_tCount_le _ _ read h 0 _ (le_of_eq (htg_t _ read h)) (fun h' => h2.2.2.1 read h')
    have t2 := straight_append_tCount_le _
      (castStraight (show s1 + (ss2Lo k field).garb.length = s2 by dsimp only [s2]; rw [hg2_len]) (xMeasureReg (n := 2 ^ k) (ss2Lo k field).garb s1))
      read h _ 0 t1 (fun h' => by rw [hcast_t]; exact le_of_eq (YBlindingQrom.xMeasureReg_tCount (ss2Lo k field).garb s1 read h'))
    have t3 := straight_append_tCount_le _ _ read h _ _ t2 (fun h' => h3.2.2.1 read h')
    have t4 := straight_append_tCount_le _
      (castStraight (show s3 + (ss3Hi k field).garb.length = s4 by dsimp only [s4]; rw [hg3_len]) (xMeasureReg (n := 2 ^ k) (ss3Hi k field).garb s3))
      read h _ 0 t3 (fun h' => by rw [hcast_t]; exact le_of_eq (YBlindingQrom.xMeasureReg_tCount (ss3Hi k field).garb s3 read h'))
    have t5 := straight_append_tCount_le _ _ read h _ 0 t4 (fun h' => le_of_eq (htg_t _ read h'))
    have t6 := straight_append_tCount_le _ _ read h _ (4 * 766) t5 (fun h' => (compileProgFixed_tCount rsubProg s4 read h').trans (by rw [hrg_cnt.1]))
    have t7 := straight_append_tCount_le _
      (castStraight (show s5 + cWord.length = s5 + 256 by rw [cWord_len]) (xMeasureReg (n := 2 ^ k) cWord s5))
      read h _ 0 t6 (fun h' => by rw [hcast_t]; exact le_of_eq (YBlindingQrom.xMeasureReg_tCount cWord s5 read h'))
    exact t7.trans (by omega)
  · rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
      straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
      htg_sl, htg_sl, hcast_sl, YBlindingQrom.xMeasureReg_slots, hcast_sl, YBlindingQrom.xMeasureReg_slots, hcast_sl, YBlindingQrom.xMeasureReg_slots]
    have hcp := compileProgFixed_slots (n := 2 ^ k) rsubProg (s + ss2Fin k + 588 + ss3Fin k + 420)
    have h2s := h2.2.2.2.1; have h3s := h3.2.2.2.1
    rcases hk with rfl | rfl <;> omega
  · rw [hcast_w, straightWires_append, straightWires_append, straightWires_append, straightWires_append,
      straightWires_append, straightWires_append, straightWires_append]
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨
      List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨htg_w _, h2.2.2.2.2⟩,
      by rw [hcast_w]; exact (YBlindingQrom.xMeasureReg_wires _ _).trans hg2_sub⟩, h3.2.2.2.2⟩,
      by rw [hcast_w]; exact (YBlindingQrom.xMeasureReg_wires _ _).trans hg3_sub⟩, htg_w _⟩,
      compileProgFixed_wires rsubProg support1355 hrg_w1355 (List.mem_range.mpr (by decide)) (List.mem_range.mpr (by decide)) _⟩,
      by rw [hcast_w]; exact (YBlindingQrom.xMeasureReg_wires _ _).trans hcw_sub⟩

set_option maxHeartbeats 2400000 in
/-- Exact `CatHistSim` for `loadRSubClear256` updating either `pointX` (`isY = false`) or `pointY` (`isY = true`). -/
theorem loadRSubClear256_sim {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (isY : Bool)
    (s : Nat) (read : ConstantBit (2 ^ k) → Bool) (h : Fin s → Bool) :
    let rsubProg := if isY then lowQYRSub else lowQXRSub
    let targetReg := if isY then pointY else pointX
    CatHistSim yWire read (loadRSubClear256 hk field rsubProg s) h
      (fun _ => True)
      (fun _ t =>
        CleanOutside1355 t ∧
        ECDSAAdd.regValue targetReg t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), field, i⟩)) < ECDSAAdd.p)
      (fun _ t =>
        let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), field, i⟩))
        setRegVal targetReg ((A + ECDSAAdd.p - ECDSAAdd.regValue targetReg t) % ECDSAAdd.p) t)
      (fun h' t =>
        portParity1355 (clearPorts256 k field)
          ((loadRSubRefs k rsubProg s (s + loadRSubLen k rsubProg) (le_refl _)).map h')
          read (tableAddressValue (bitsW k) t)) := by
  intro rsubProg targetReg
  have hg2 := ss2Lo_geo hk field
  have hg3 := ss3Hi_geo hk field
  let s1 := s + ss2Fin k
  let s2 := s1 + 588
  let s3 := s2 + ss3Fin k
  let s4 := s3 + 420
  let s5 := s4 + compileProgLen rsubProg
  let toggle (t : BasisState) : BasisState := upd (upd t rootWire (!t rootWire)) guardWire (!t guardWire)
  have htg_sim : ∀ (s0 : Nat) (h0 : Fin s0 → Bool),
      CatHistSim yWire read (.gate (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)) h0
        (fun _ => True) (fun _ _ => True) (fun _ t => toggle t) (fun _ _ => false) := by
    intro s0 h0
    have hstep1 := CatHistSim.ofLitGate yWire (.X rootWire) (by simp [gateWires, rootWire, yWire]) read h0
      (fun t => upd t rootWire (!t rootWire)) (fun _ => false) (fun _ => True)
      (fun t _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul])
    have hstep2 := fun (h1 : Fin s0 → Bool) => CatHistSim.ofLitGate yWire (.X guardWire) (by simp [gateWires, guardWire, yWire]) read h1
      (fun t => upd t guardWire (!t guardWire)) (fun _ => false) (fun _ => True)
      (fun t _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul])
    have heq : (Straight.gate (n := 2 ^ k) (start := s0) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)) =
        (.gate (.literal (.X rootWire)) .done : Straight (2 ^ k) s0 s0).append
        (.gate (.literal (.X guardWire)) .done : Straight (2 ^ k) s0 s0) := rfl
    rw [heq]
    exact (CatHistSim.seq hstep1 (fun h1 _ _ => hstep2 h1)
      (Pout := fun _ _ => false)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩))
  -- Helper: `toggle` twice is identity + pointwise evaluation lemmas
  have htg_invol (t : BasisState) : toggle (toggle t) = t := by
    funext w; unfold toggle
    by_cases h1 : w = guardWire
    · subst h1; simp [upd, rootWire, guardWire]
    · by_cases h2 : w = rootWire
      · subst h2; simp [upd, rootWire, guardWire]
      · simp [upd, h1, h2]
  have htg_q (t : BasisState) : toggle t qWire = t qWire := by
    simp only [toggle, upd]; rw [if_neg (by decide), if_neg (by decide)]
  have htg_y (t : BasisState) : toggle t yWire = t yWire := by
    simp only [toggle, upd]; rw [if_neg (by decide), if_neg (by decide)]
  have htg_r (t : BasisState) : toggle t rootWire = !t rootWire := by
    simp only [toggle, upd, show rootWire ≠ guardWire by decide, ↓reduceIte]
  have htg_g (t : BasisState) : toggle t guardWire = !t guardWire := by
    simp only [toggle, upd, ↓reduceIte]
  have htg_other (t : BasisState) (w : Wire) (hr : w ≠ rootWire) (hg : w ≠ guardWire) : toggle t w = t w := by
    simp only [toggle, upd, if_neg hg, if_neg hr]
  -- Helper: `rsubProg` specification as `setRegVal targetReg`
  have hrsub_sim (h4 : Fin s4 → Bool) :
      CatHistSim yWire read (compileProgFixed (n := 2 ^ k) rsubProg s4) h4
        (fun _ => True)
        (fun _ t =>
          t qWire = false ∧ t yWire = false ∧
          ECDSAAdd.regValue cWord t < ECDSAAdd.p ∧
          ECDSAAdd.regValue targetReg t < ECDSAAdd.p ∧
          (∀ w ∈ cleanData806, w ∉ cWord → t w = false))
        (fun _ t => setRegVal targetReg ((ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue targetReg t) % ECDSAAdd.p) t)
        (fun _ _ => false) := by
    haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
    have hr_phys : GatePhysical rsubProg := by cases isY <;> [exact lowQXRSub_physical; exact lowQYRSub_physical]
    have hr_nq : qWire ∉ ECDSAAdd.wires rsubProg := fun hm => by
      cases isY
      · have := lowQXRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
        rcases this with h | h; exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_left _ h))
        exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
      · have := lowQYRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
        rcases this with h | h; exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_right _ h))
        exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
    have hr_ny : yWire ∉ ECDSAAdd.wires rsubProg := fun hm => by
      cases isY
      · have := lowQXRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
        rcases this with h | h; exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_left _ h))
        exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
      · have := lowQYRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
        rcases this with h | h; exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_right _ h))
        exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
    refine compileProgFixed_sim rsubProg hr_nq hr_ny hr_phys s4 read h4 _ _ (fun t m ⟨hc_lt, ht_lt, hcl⟩ => ?_)
    have hsub_nat (A B : Nat) (hB : B < ECDSAAdd.p) :
        (((A : ECDSAAdd.Fp) - (B : ECDSAAdd.Fp)).val) = (A + ECDSAAdd.p - B) % ECDSAAdd.p := by
      have hp0 : ((ECDSAAdd.p : Nat) : ECDSAAdd.Fp) = 0 := ZMod.natCast_self ECDSAAdd.p
      have hcast : ((A + ECDSAAdd.p - B : Nat) : ECDSAAdd.Fp) = (A : ECDSAAdd.Fp) - (B : ECDSAAdd.Fp) := by
        rw [Nat.cast_sub (Nat.le_trans (Nat.le_of_lt hB) (Nat.le_add_left ECDSAAdd.p A)), Nat.cast_add, hp0, add_zero]
      rw [← hcast, ZMod.val_natCast]
    cases isY
    · dsimp only [rsubProg, targetReg] at hc_lt ht_lt ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hc_lt ht_lt ⊢
      have hres := lowQXRSub_correct (ECDSAAdd.regValue cWord t : ECDSAAdd.Fp) (ECDSAAdd.regValue pointX t : ECDSAAdd.Fp)
        ⟨false, t⟩ m (by rw [ZMod.val_natCast_of_lt hc_lt]) (by rw [ZMod.val_natCast_of_lt ht_lt]) hcl
      refine ⟨hres.1, ?_⟩
      have hval_lt : (ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p < 2 ^ pointX.length := by
        rw [pointX_len]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256
      have hset := setRegVal_regValue pointX List.nodup_range' ((ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) t
      rw [Nat.mod_eq_of_lt hval_lt] at hset
      funext q
      by_cases hq : q ∈ pointX
      · exact regValue_eq_iff_basis_eq pointX List.nodup_range' _ _
          ((hres.2.1.trans (hsub_nat _ _ ht_lt)).trans hset.symm) q hq
      · rw [hres.2.2 q hq, setRegVal_outside pointX _ t q hq]
    · dsimp only [rsubProg, targetReg] at hc_lt ht_lt ⊢
      simp only [↓reduceIte] at hc_lt ht_lt ⊢
      have hres := lowQYRSub_correct (ECDSAAdd.regValue cWord t : ECDSAAdd.Fp) (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
        ⟨false, t⟩ m (by rw [ZMod.val_natCast_of_lt hc_lt]) (by rw [ZMod.val_natCast_of_lt ht_lt]) hcl
      refine ⟨hres.1, ?_⟩
      have hval_lt : (ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue pointY t) % ECDSAAdd.p < 2 ^ pointY.length := by
        rw [pointY_len]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256
      have hset := setRegVal_regValue pointY List.nodup_range' ((ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue pointY t) % ECDSAAdd.p) t
      rw [Nat.mod_eq_of_lt hval_lt] at hset
      funext q
      by_cases hq : q ∈ pointY
      · exact regValue_eq_iff_basis_eq pointY List.nodup_range' _ _
          ((hres.2.1.trans (hsub_nat _ _ ht_lt)).trans hset.symm) q hq
      · rw [hres.2.2 q hq, setRegVal_outside pointY _ t q hq]
  -- Helper: `yWire ∉ garb` and `garb.Nodup`
  have hg2_nd : (ss2Lo k field).garb.Nodup := (List.nodup_append.mp hg2.nodup).2.1
  have hg3_nd : (ss3Hi k field).garb.Nodup := (List.nodup_append.mp hg3.nodup).2.1
  have hcw_nd : cWord.Nodup := cleanData806_nodup.sublist (List.take_sublist 256 _)
  have hg2_ny : yWire ∉ (ss2Lo k field).garb := fun hm => by
    have hcd : yWire ∈ cleanData806 := by
      unfold SS2R.garb at hm; dsimp only [ss2Lo] at hm; simp only [List.mem_append] at hm
      rcases hm with (h | h) | h <;> exact slice_mem _ _ _ h
    exact qy_not_mem_xyPool.2 (List.mem_append_right _ (cleanData806_sub_cleanPool823 hcd))
  have hg3_ny : yWire ∉ (ss3Hi k field).garb := fun hm => by
    have hcd : yWire ∈ cleanData806 := by
      unfold SS3R.garb at hm; dsimp only [ss3Hi] at hm; simp only [List.mem_append] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h) | h <;> exact slice_mem _ _ _ h
    exact qy_not_mem_xyPool.2 (List.mem_append_right _ (cleanData806_sub_cleanPool823 hcd))
  have hcw_ny : yWire ∉ cWord := fun hm =>
    qy_not_mem_xyPool.2 (List.mem_append_right _ (cleanData806_sub_cleanPool823 (List.mem_of_mem_take hm)))
  -- Compose stages: `toggle ; ss2 ; xMeas(garb2) ; ss3 ; xMeas(garb3) ; untoggle ; rsub ; xMeas(cWord)`
  have hbits_notin_cd : ∀ w ∈ bitsW k, w ∉ cleanData806 := fun w hw hcd => by
    rw [bitsW, List.mem_range'_1] at hw; rw [mem_cleanData806_iff] at hcd
    rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
  have hbits_notin_reg2 : ∀ w ∈ bitsW k, w ∉ portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb := fun w hw hm => by
    have hpt : portTargets (ss2Lo k field).ports = cleanData806.take 196 := by simp [ss2Lo, fieldPorts_targets, cWordLo, cWord, List.take_take]
    have hcat : portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb = cleanData806.take 784 := by
      rw [hpt]; unfold SS2R.garb; dsimp only [ss2Lo]
      rw [← List.append_assoc, ← List.append_assoc, ← List.take_add, ← List.take_add, ← List.take_add]
    rw [hcat] at hm; exact hbits_notin_cd w hw (List.mem_of_mem_take hm)
  have hbits_notin_reg3 : ∀ w ∈ bitsW k, w ∉ portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb := fun w hw hm => by
    have hpt : portTargets (ss3Hi k field).ports = (cleanData806.drop 196).take 60 := by
      rw [ss3Hi, fieldPorts_targets, cWordHi, cWord, List.drop_take]
    have hcat : portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb = (cleanData806.drop 196).take 480 := by
      rw [hpt]; unfold SS3R.garb; dsimp only [ss3Hi]
      have hstep (a b c : Nat) : (cleanData806.drop a).take b ++ (cleanData806.drop (a + b)).take c = (cleanData806.drop a).take (b + c) := by
        rw [← List.drop_drop, ← List.take_add]
      simp only [← List.append_assoc]
      rw [hstep 196 60 60, hstep 196 120 60, hstep 196 180 60, hstep 196 240 60,
          hstep 196 300 60, hstep 196 360 60, hstep 196 420 60]
    rw [hcat] at hm; exact hbits_notin_cd w hw (slice_mem _ 196 480 hm)
  have hbits_ne_rg : ∀ w ∈ bitsW k, w ≠ rootWire ∧ w ≠ guardWire := fun w hw => by
    rw [bitsW, List.mem_range'_1] at hw
    rcases hk with rfl | rfl <;>
      exact ⟨fun heq => by rw [heq, LowQPeripherals.rootWire] at hw; omega,
             fun heq => by rw [heq, LowQPeripherals.guardWire] at hw; omega⟩
  have hg2_len : (ss2Lo k field).garb.length = 588 := by
    simp only [SS2R.garb, ss2Lo, List.length_append, List.length_take, List.length_drop, cleanData806_len]; omega
  have hg3_len : (ss3Hi k field).garb.length = 420 := by
    simp only [SS3R.garb, ss3Hi, List.length_append, List.length_take, List.length_drop, cleanData806_len]; omega
  -- Stage A: `toggle ; ss2 ; xMeas(garb2)` maps `t` to `tableXorState (portMask read ss2.ports a) true (toggle t)`
  have hA : CatHistSim yWire read
      (((Straight.gate (n := 2 ^ k) (start := s) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)).append
        (ss2Compiled hk field s)).append
        (castStraight (show s1 + (ss2Lo k field).garb.length = s2 by dsimp only [s2]; rw [hg2_len]) (xMeasureReg (ss2Lo k field).garb s1))) h
      (fun _ => True)
      (fun _ t => CleanOutside1355 t)
      (fun _ t => tableXorState (portMask read (ss2Lo k field).ports (tableAddressValue (bitsW k) t)) true (toggle t))
      (fun h2 t => portParity1355 (clearData (ss2Lo k field).garbPorts)
        (List.ofFn (fun i : Fin 588 => h2 ⟨s1 + i.val, by omega⟩)) read (tableAddressValue (bitsW k) t)) := by
    have h01 : CatHistSim yWire read
        ((Straight.gate (n := 2 ^ k) (start := s) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)).append
          (ss2Compiled hk field s)) h
        (fun _ => True)
        (fun _ t => CleanOutside1355 t)
        (fun _ t =>
          (ECDSAAdd.run (ss2Lo k field).swapNet List.nil
            (ECDSAAdd.run ((WEX.specialize (ss2Lo k field).selCode (tableAddressValue (ss2Lo k field).selBits (toggle t))).instantiate read)
              List.nil ⟨false, toggle t⟩)).basis)
        (fun _ _ => false) :=
      CatHistSim.seq (htg_sim s h) (fun h0 _ _ => ss2Compiled_sim hk field s read h0)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ t _ _ _ hcl => by
        have hqy := cleanOutside_qy hcl
        have hrg0 : t rootWire = false ∧ t guardWire = false :=
          ⟨hcl rootWire (by decide) (by decide) (by decide), hcl guardWire (by decide) (by decide) (by decide)⟩
        refine ⟨by rw [htg_q, hqy.1],
          by rw [htg_y, hqy.2],
          by rw [htg_r, hrg0.1]; rfl,
          by rw [htg_g, hrg0.2]; rfl,
          fun w hw => by
            rw [pathBank15, List.mem_range'_1] at hw
            rw [htg_other t w (fun e => by rw [e, LowQPeripherals.rootWire] at hw; omega)
              (fun e => by rw [e, LowQPeripherals.guardWire] at hw; omega)]
            exact hcl w (by omega) (by omega) (by omega),
          fun w hw => by
            have hpt : portTargets (ss2Lo k field).ports = cleanData806.take 196 := by simp [ss2Lo, fieldPorts_targets, cWordLo, cWord, List.take_take]
            have hcat : portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb = cleanData806.take 784 := by
              rw [hpt]; unfold SS2R.garb; dsimp only [ss2Lo]
              rw [← List.append_assoc, ← List.append_assoc, ← List.take_add, ← List.take_add, ← List.take_add]
            rw [hcat] at hw
            have hcd := (mem_cleanData806_iff w).mp (List.mem_of_mem_take hw)
            rw [htg_other t w
              (fun e => by rw [e, LowQPeripherals.rootWire] at hcd; rcases hcd with h | h | h | h | h <;> omega)
              (fun e => by rw [e, LowQPeripherals.guardWire] at hcd; rcases hcd with h | h | h | h | h <;> omega)]
            exact cleanOutside_cleanData806 hcl w (List.mem_of_mem_take hw)⟩)
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
    refine CatHistSim.seq h01 (fun h1 _ _ => CatHistSim.castEnd _ (xMeasureReg_sim yWire (ss2Lo k field).garb hg2_ny hg2_nd s1 read h1))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hcl => hcl) (fun _ _ _ _ _ _ _ => trivial)
      (fun h1 h2 t _ _ _ _ hcl => ?_)
    have hrg0 : t rootWire = false ∧ t guardWire = false :=
      ⟨hcl rootWire (by decide) (by decide) (by decide), hcl guardWire (by decide) (by decide) (by decide)⟩
    have ha_tg : tableAddressValue (bitsW k) (toggle t) = tableAddressValue (bitsW k) t :=
      WEX.tableAddressValue_congr (bitsW k) _ _ (fun w hw => by
        have := hbits_ne_rg w hw; exact htg_other t w this.1 this.2)
    have hsim : SimulationValid (ss2Lo k field).bits (ss2Lo k field).paths (ss2Lo k field).root
        (tableAddressValue (bitsW k) t) ⟨false, toggle t⟩ :=
      ⟨fun w hw => by
        dsimp only [ss2Lo] at hw
        rw [pathBank15, List.mem_range'_1] at hw
        dsimp only
        rw [htg_other t w (fun e => by rw [e, LowQPeripherals.rootWire] at hw; omega)
          (fun e => by rw [e, LowQPeripherals.guardWire] at hw; omega)]
        exact hcl w (by omega) (by omega) (by omega),
       ha_tg, by dsimp only [ss2Lo]; rw [htg_r, hrg0.1]; rfl⟩
    have hcl_reg : Clean (portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb) (toggle t) := fun w hw => by
      have hpt : portTargets (ss2Lo k field).ports = cleanData806.take 196 := by simp [ss2Lo, fieldPorts_targets, cWordLo, cWord, List.take_take]
      have hcat : portTargets (ss2Lo k field).ports ++ (ss2Lo k field).garb = cleanData806.take 784 := by
        rw [hpt]; unfold SS2R.garb; dsimp only [ss2Lo]
        rw [← List.append_assoc, ← List.append_assoc, ← List.take_add, ← List.take_add, ← List.take_add]
      rw [hcat] at hw
      have hcd := (mem_cleanData806_iff w).mp (List.mem_of_mem_take hw)
      rw [htg_other t w
        (fun e => by rw [e, LowQPeripherals.rootWire] at hcd; rcases hcd with h | h | h | h | h <;> omega)
        (fun e => by rw [e, LowQPeripherals.guardWire] at hcd; rcases hcd with h | h | h | h | h <;> omega)]
      exact cleanOutside_cleanData806 hcl w (List.mem_of_mem_take hw)
    have hst := (ss2Lo k field).load_state read hg2 (tableAddressValue (bitsW k) t) ⟨false, toggle t⟩ hsim hcl_reg
    have hgd1 : (toggle t) (ss2Lo k field).guard = true := by dsimp only [ss2Lo]; rw [htg_g, hrg0.2]; rfl
    dsimp only at hst
    rw [hgd1] at hst
    refine ⟨hst.2.2.2, ?_⟩
    simp only [Bool.false_xor]
    have htg_eq : (clearData (ss2Lo k field).garbPorts).map MeasuredClear.ClearPort.target = (ss2Lo k field).garb := by
      rw [clearData_targets, (ss2Lo k field).garbPorts_targets hg2]
    have hpar := xMeasureParity_eq_portParity (clearData (ss2Lo k field).garbPorts)
      (List.ofFn (fun i : Fin 588 => h2 ⟨s1 + i.val, by omega⟩)) read (tableAddressValue (bitsW k) t) _ hst.2.2.1
    rw [htg_eq] at hpar
    have hof : List.ofFn (fun i : Fin (ss2Lo k field).garb.length =>
        h2 (Fin.cast (show s1 + (ss2Lo k field).garb.length = s2 by dsimp only [s2]; rw [hg2_len]) ⟨s1 + i.val, by omega⟩)) =
        List.ofFn (fun i : Fin 588 => h2 ⟨s1 + i.val, by omega⟩) := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_ofFn, hg2_len]
      · intro i _ _; simp only [List.getElem_ofFn]; congr 1
    rw [hof, hpar]
  -- Stage B: `ss3 ; xMeas(garb3) ; untoggle` loads bits 196..255 into `cWordHi` and restores `rootWire`/`guardWire`
  have hB (h2 : Fin s2 → Bool) : CatHistSim yWire read
      (((ss3Compiled hk field s2).append
        (castStraight (show s3 + (ss3Hi k field).garb.length = s4 by dsimp only [s4]; rw [hg3_len]) (xMeasureReg (ss3Hi k field).garb s3))).append
        (.gate (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done))) h2
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t rootWire = true ∧ t guardWire = true ∧
        Clean pathBank15 t ∧ Clean (portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb) t)
      (fun _ t => toggle (tableXorState (portMask read (ss3Hi k field).ports (tableAddressValue (bitsW k) t)) true t))
      (fun h4 t => portParity1355 (clearData (ss3Hi k field).garbPorts)
        (List.ofFn (fun i : Fin 420 => h4 ⟨s3 + i.val, by omega⟩)) read (tableAddressValue (bitsW k) t)) := by
    have h34 : CatHistSim yWire read
        ((ss3Compiled hk field s2).append
          (castStraight (show s3 + (ss3Hi k field).garb.length = s4 by dsimp only [s4]; rw [hg3_len]) (xMeasureReg (ss3Hi k field).garb s3))) h2
        (fun _ => True)
        (fun _ t =>
          t qWire = false ∧ t yWire = false ∧ t rootWire = true ∧ t guardWire = true ∧
          Clean pathBank15 t ∧ Clean (portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb) t)
        (fun _ t => tableXorState (portMask read (ss3Hi k field).ports (tableAddressValue (bitsW k) t)) true t)
        (fun h4 t => portParity1355 (clearData (ss3Hi k field).garbPorts)
          (List.ofFn (fun i : Fin 420 => h4 ⟨s3 + i.val, by omega⟩)) read (tableAddressValue (bitsW k) t)) :=
      CatHistSim.seq (ss3Compiled_sim hk field s2 read h2)
      (fun h3 _ _ => CatHistSim.castEnd _ (xMeasureReg_sim yWire (ss3Hi k field).garb hg3_ny hg3_nd s3 read h3))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
      (fun h3 h4 t _ _ _ _ ⟨_, _, hrt, hgd, hpath, hcl⟩ => by
        have hsim : SimulationValid (ss3Hi k field).bits (ss3Hi k field).paths (ss3Hi k field).root
            (tableAddressValue (bitsW k) t) ⟨false, t⟩ := ⟨hpath, rfl, hrt⟩
        have hst := (ss3Hi k field).load_state read hg3 (tableAddressValue (bitsW k) t) ⟨false, t⟩ hsim hcl
        have hgd1 : t (ss3Hi k field).guard = true := hgd
        dsimp only at hst
        rw [hgd1] at hst
        refine ⟨hst.2.2.2, ?_⟩
        simp only [Bool.false_xor]
        have htg_eq : (clearData (ss3Hi k field).garbPorts).map MeasuredClear.ClearPort.target = (ss3Hi k field).garb := by
          rw [clearData_targets, (ss3Hi k field).garbPorts_targets hg3]
        have hpar := xMeasureParity_eq_portParity (clearData (ss3Hi k field).garbPorts)
          (List.ofFn (fun i : Fin 420 => h4 ⟨s3 + i.val, by omega⟩)) read (tableAddressValue (bitsW k) t) _ hst.2.2.1
        rw [htg_eq] at hpar
        have hof : List.ofFn (fun i : Fin (ss3Hi k field).garb.length =>
            h4 (Fin.cast (show s3 + (ss3Hi k field).garb.length = s4 by dsimp only [s4]; rw [hg3_len]) ⟨s3 + i.val, by omega⟩)) =
            List.ofFn (fun i : Fin 420 => h4 ⟨s3 + i.val, by omega⟩) := by
          apply List.ext_getElem
          · rw [List.length_ofFn, List.length_ofFn, hg3_len]
          · intro i _ _; simp only [List.getElem_ofFn]; congr 1
        rw [hof, hpar])
    exact CatHistSim.seq h34 (fun h4 _ _ => htg_sim s4 h4)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
      (fun h4 h4' t _ hpr _ _ _ => by
        have h4eq : h4' = h4 := funext (fun i => hpr i)
        subst h4eq; exact ⟨rfl, Bool.xor_false _⟩)
  -- Helper: `tableXorState` on `ss2.ports` followed by `ss3.ports` + `untoggle` writes exact `cWord`!
  have hAB_state (t : BasisState) (hcl : CleanOutside1355 t) :
      let a := tableAddressValue (bitsW k) t
      let t2 := tableXorState (portMask read (ss2Lo k field).ports a) true (toggle t)
      let t4 := toggle (tableXorState (portMask read (ss3Hi k field).ports a) true t2)
      (∀ w, w ∉ cWord → t4 w = t w) ∧
      (∀ q ∈ (ss2Lo k field).ports ++ (ss3Hi k field).ports, t4 q.target = decide (read (q.ref a) = q.value)) := by
    intro a t2 t4
    have hpt2 : portTargets (ss2Lo k field).ports = cWordLo := by simp [ss2Lo, fieldPorts_targets]
    have hpt3 : portTargets (ss3Hi k field).ports = cWordHi := by simp [ss3Hi, fieldPorts_targets]
    have hnd2 : (portTargets (ss2Lo k field).ports).Nodup := (List.nodup_append.mp hg2.nodup).1
    have hnd3 : (portTargets (ss3Hi k field).ports).Nodup := (List.nodup_append.mp hg3.nodup).1
    have hcw_eq : cWordLo ++ cWordHi = cWord := List.take_append_drop 196 cWord
    have hlo_sub : ∀ w ∈ cWordLo, w ∈ cWord := fun w hw => List.mem_of_mem_take hw
    have hhi_sub : ∀ w ∈ cWordHi, w ∈ cWord := fun w hw => List.mem_of_mem_drop hw
    have hlo_disj_hi : ∀ w ∈ cWordLo, w ∉ cWordHi := fun w h1 h2 => by
      have := List.nodup_append.mp (hcw_eq.symm ▸ hcw_nd); exact this.2.2 w h1 w h2 rfl
    have hrg_ncw : rootWire ∉ cWord ∧ guardWire ∉ cWord := by
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · have hcd := (mem_cleanData806_iff _).mp (List.mem_of_mem_take hm)
        simp only [LowQPeripherals.rootWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · have hcd := (mem_cleanData806_iff _).mp (List.mem_of_mem_take hm)
        simp only [LowQPeripherals.guardWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
    have ht_out (w : Wire) (hw : w ∉ cWord) : t4 w = t w := by
      have hn2 : w ∉ portMask read (ss2Lo k field).ports a := fun hm =>
        hw (hlo_sub w (hpt2 ▸ tableBitsMask_subset _ _ hm))
      have hn3 : w ∉ portMask read (ss3Hi k field).ports a := fun hm =>
        hw (hhi_sub w (hpt3 ▸ tableBitsMask_subset _ _ hm))
      have hcomm : tableXorState (portMask read (ss3Hi k field).ports a) true t2 w = (toggle t) w := by
        dsimp only [t2]; rw [tableXorState_outside _ _ _ _ hn3, tableXorState_outside _ _ _ _ hn2]
      have htg_eq_at : ∀ u, (u = rootWire ∨ u = guardWire) →
          tableXorState (portMask read (ss3Hi k field).ports a) true t2 u = (toggle t) u := fun u hu => by
        have hucw : u ∉ cWord := by rcases hu with rfl | rfl; exact hrg_ncw.1; exact hrg_ncw.2
        dsimp only [t2]
        unfold portMask
        rw [tableXorState_outside _ _ _ _ (fun hm => hucw (hhi_sub u (hpt3 ▸ tableBitsMask_subset _ _ hm))),
            tableXorState_outside _ _ _ _ (fun hm => hucw (hlo_sub u (hpt2 ▸ tableBitsMask_subset _ _ hm)))]
      have ht4_w : t4 w = toggle (toggle t) w := by
        dsimp only [t4]
        by_cases h1 : w = guardWire
        · subst h1; rw [htg_g, htg_g, htg_eq_at guardWire (Or.inr rfl)]
        · by_cases h2 : w = rootWire
          · subst h2; rw [htg_r, htg_r, htg_eq_at rootWire (Or.inl rfl)]
          · rw [htg_other _ w h2 h1, htg_other _ w h2 h1, hcomm]
      rw [ht4_w, htg_invol]
    refine ⟨ht_out, fun q hq => ?_⟩
    rcases List.mem_append.mp hq with hq2 | hq3
    · have hmem_lo : q.target ∈ cWordLo := hpt2 ▸ List.mem_map.mpr ⟨q, hq2, rfl⟩
      have hmem_cw : q.target ∈ cWord := hlo_sub _ hmem_lo
      have hne_r : q.target ≠ rootWire := fun e => hrg_ncw.1 (e ▸ hmem_cw)
      have hne_g : q.target ≠ guardWire := fun e => hrg_ncw.2 (e ▸ hmem_cw)
      have hn3 : q.target ∉ portMask read (ss3Hi k field).ports a := fun hm =>
        hlo_disj_hi q.target hmem_lo (hpt3 ▸ tableBitsMask_subset _ _ hm)
      have hcl_q : t q.target = false := cleanOutside_cleanData806 hcl q.target (List.mem_of_mem_take hmem_cw)
      dsimp only [t4, toggle]; simp only [upd, hne_g, hne_r, ↓reduceIte]
      rw [tableXorState_outside _ _ _ _ hn3]
      dsimp only [t2]; simp only [tableXorState, port_selected read (ss2Lo k field).ports a hnd2 q hq2,
        toggle, upd, hne_g, hne_r, ↓reduceIte, hcl_q, Bool.false_xor, Bool.true_and]
    · have hmem_hi : q.target ∈ cWordHi := hpt3 ▸ List.mem_map.mpr ⟨q, hq3, rfl⟩
      have hmem_cw : q.target ∈ cWord := hhi_sub _ hmem_hi
      have hne_r : q.target ≠ rootWire := fun e => hrg_ncw.1 (e ▸ hmem_cw)
      have hne_g : q.target ≠ guardWire := fun e => hrg_ncw.2 (e ▸ hmem_cw)
      have hn2 : q.target ∉ portMask read (ss2Lo k field).ports a := fun hm =>
        hlo_disj_hi q.target (hpt2 ▸ tableBitsMask_subset _ _ hm) hmem_hi
      have hcl_q : t q.target = false := cleanOutside_cleanData806 hcl q.target (List.mem_of_mem_take hmem_cw)
      dsimp only [t4, toggle]; simp only [upd, hne_g, hne_r, ↓reduceIte]
      simp only [tableXorState, port_selected read (ss3Hi k field).ports a hnd3 q hq3]
      dsimp only [t2]; rw [tableXorState_outside _ _ _ _ hn2]
      simp only [toggle, upd, hne_g, hne_r, ↓reduceIte, hcl_q, Bool.false_xor, Bool.true_and]
  -- Combine `hA`, `hB`, `hrsub_sim`, and `xMeasureReg cWord`!
  have hAB : CatHistSim yWire read
      ((((((Straight.gate (n := 2 ^ k) (start := s) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)).append
          (ss2Compiled hk field s)).append
          (castStraight (show s1 + (ss2Lo k field).garb.length = s2 by dsimp only [s2]; rw [hg2_len]) (xMeasureReg (ss2Lo k field).garb s1))).append
        (ss3Compiled hk field s2)).append
        (castStraight (show s3 + (ss3Hi k field).garb.length = s4 by dsimp only [s4]; rw [hg3_len]) (xMeasureReg (ss3Hi k field).garb s3))).append
        (.gate (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done))) h
      (fun _ => True)
      (fun _ t => CleanOutside1355 t)
      (fun _ t =>
        let a := tableAddressValue (bitsW k) t
        toggle (tableXorState (portMask read (ss3Hi k field).ports a) true
          (tableXorState (portMask read (ss2Lo k field).ports a) true (toggle t))))
      (fun h4 t =>
        let a := tableAddressValue (bitsW k) t
        portParity1355 (clearData (ss2Lo k field).garbPorts ++ clearData (ss3Hi k field).garbPorts)
          (List.ofFn (fun i : Fin 588 => h4 ⟨s1 + i.val, by omega⟩) ++
           List.ofFn (fun i : Fin 420 => h4 ⟨s3 + i.val, by omega⟩)) read a) := by
    have hreassoc : ∀ {n a b c d : Nat} (p : Straight n a b) (q : Straight n b c) (r : Straight n c d),
        ((p.append q).append r) = p.append (q.append r) := by
      intro n a b c d p q r
      induction p with
      | done => rfl
      | gate g p ih => simp only [Straight.append, ih]
      | recordGate i v g p ih => simp only [Straight.append, ih]
      | measure w p ih => simp only [Straight.append, ih]
    rw [hreassoc, hreassoc]
    refine CatHistSim.seq hA (fun h2 _ _ => by rw [← hreassoc]; exact hB h2)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hcl => hcl)
      (fun _ _ t _ _ _ hcl => by
        have hqy := cleanOutside_qy hcl
        have hrg0 : t rootWire = false ∧ t guardWire = false :=
          ⟨hcl rootWire (by decide) (by decide) (by decide), hcl guardWire (by decide) (by decide) (by decide)⟩
        have hpt2 : portTargets (ss2Lo k field).ports = cWordLo := by simp [ss2Lo, fieldPorts_targets]
        have hn_lo (w : Wire) (hw : w ∉ cWordLo) :
            tableXorState (portMask read (ss2Lo k field).ports (tableAddressValue (bitsW k) t)) true (toggle t) w = (toggle t) w :=
          tableXorState_outside _ _ _ _ (fun hm => hw (hpt2 ▸ tableBitsMask_subset _ _ hm))
        have hn_cd (w : Wire) (hw : w ∉ cleanData806) : w ∉ cWordLo := fun hm => hw (List.mem_of_mem_take (List.mem_of_mem_take hm))
        refine ⟨by rw [hn_lo _ (hn_cd _ (fun hm => qy_not_mem_xyPool.1 (List.mem_append_right _ (cleanData806_sub_cleanPool823 hm))))]; rw [htg_q, hqy.1],
          by rw [hn_lo _ (hn_cd _ (fun hm => qy_not_mem_xyPool.2 (List.mem_append_right _ (cleanData806_sub_cleanPool823 hm))))]; rw [htg_y, hqy.2],
          by rw [hn_lo _ (hn_cd _ (fun hm => by have := (mem_cleanData806_iff 836).mp hm; rcases this with h | h | h | h | h <;> omega))]; rw [htg_r, hrg0.1]; rfl,
          by rw [hn_lo _ (hn_cd _ (fun hm => by have := (mem_cleanData806_iff 837).mp hm; rcases this with h | h | h | h | h <;> omega))]; rw [htg_g, hrg0.2]; rfl,
          fun w hw => by
            rw [pathBank15, List.mem_range'_1] at hw
            rw [hn_lo _ (hn_cd _ (fun hm => by have := (mem_cleanData806_iff w).mp hm; rcases this with h | h | h | h | h <;> omega))]
            rw [htg_other t w (fun e => by rw [e, LowQPeripherals.rootWire] at hw; omega)
              (fun e => by rw [e, LowQPeripherals.guardWire] at hw; omega)]
            exact hcl w (by omega) (by omega) (by omega),
          fun w hw => by
            have hpt3 : portTargets (ss3Hi k field).ports = (cleanData806.drop 196).take 60 := by
              rw [ss3Hi, fieldPorts_targets, cWordHi, cWord, List.drop_take]
            have hcat3 : portTargets (ss3Hi k field).ports ++ (ss3Hi k field).garb = (cleanData806.drop 196).take 480 := by
              rw [hpt3]; unfold SS3R.garb; dsimp only [ss3Hi]
              have hstep (a b c : Nat) : (cleanData806.drop a).take b ++ (cleanData806.drop (a + b)).take c = (cleanData806.drop a).take (b + c) := by
                rw [← List.drop_drop, ← List.take_add]
              simp only [← List.append_assoc]
              rw [hstep 196 60 60, hstep 196 120 60, hstep 196 180 60, hstep 196 240 60,
                  hstep 196 300 60, hstep 196 360 60, hstep 196 420 60]
            rw [hcat3] at hw
            have hnot_lo : w ∉ cWordLo := fun hlo => by
              have hdisj := slice_disjoint cleanData806_nodup (a := 0) (b := 196) (c := 196) (d := 480) (by decide)
              have hlo' : w ∈ (cleanData806.drop 0).take 196 := by
                rw [List.drop_zero]
                exact (show cWordLo = cleanData806.take 196 by simp only [cWordLo, cWord, List.take_take, Nat.min_eq_left (by decide : 196 ≤ 256)]) ▸ hlo
              exact List.disjoint_left.mp hdisj hlo' hw
            rw [hn_lo w hnot_lo]
            have hcd := (mem_cleanData806_iff w).mp (slice_mem _ 196 480 hw)
            rw [htg_other t w
              (fun e => by rw [e, LowQPeripherals.rootWire] at hcd; rcases hcd with h | h | h | h | h <;> omega)
              (fun e => by rw [e, LowQPeripherals.guardWire] at hcd; rcases hcd with h | h | h | h | h <;> omega)]
            exact cleanOutside_cleanData806 hcl w (slice_mem _ 196 480 hw)⟩)
      (fun h2 h4 t _ hpr24 _ _ hcl => by
        have ha2 : tableAddressValue (bitsW k) (tableXorState (portMask read (ss2Lo k field).ports (tableAddressValue (bitsW k) t)) true (toggle t)) =
            tableAddressValue (bitsW k) t :=
          WEX.tableAddressValue_congr (bitsW k) _ _ (fun w hw => by
            have hn2 : w ∉ portMask read (ss2Lo k field).ports (tableAddressValue (bitsW k) t) := fun hm =>
              hbits_notin_reg2 w hw (List.mem_append_left _ (tableBitsMask_subset _ _ hm))
            rw [tableXorState_outside _ _ _ _ hn2]
            have hne := hbits_ne_rg w hw; exact htg_other t w hne.1 hne.2)
        rw [ha2]
        refine ⟨rfl, ?_⟩
        have hgl2 : (clearData (ss2Lo k field).garbPorts).length = 588 := by
          rw [← List.length_map (f := MeasuredClear.ClearPort.target), clearData_targets, (ss2Lo k field).garbPorts_targets hg2, hg2_len]
        rw [portParity1355_append _ _ _ _ (by rw [List.length_ofFn, hgl2])]
        have hos : List.ofFn (fun i : Fin 588 => h2 ⟨s1 + i.val, by omega⟩) =
            List.ofFn (fun i : Fin 588 => h4 ⟨s1 + i.val, by omega⟩) := by
          apply List.ext_getElem
          · rw [List.length_ofFn, List.length_ofFn]
          · intro i hi _; rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; exact (hpr24 ⟨s1 + i, by omega⟩).symm
        rw [hos])
  -- Stage C: append `rsubProg` and `xMeasureReg cWord`
  have hABC : CatHistSim yWire read
      (((((((Straight.gate (n := 2 ^ k) (start := s) (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done)).append
            (ss2Compiled hk field s)).append
            (castStraight (show s1 + (ss2Lo k field).garb.length = s2 by dsimp only [s2]; rw [hg2_len]) (xMeasureReg (ss2Lo k field).garb s1))).append
          (ss3Compiled hk field s2)).append
          (castStraight (show s3 + (ss3Hi k field).garb.length = s4 by dsimp only [s4]; rw [hg3_len]) (xMeasureReg (ss3Hi k field).garb s3))).append
          (.gate (.literal (.X rootWire)) (.gate (.literal (.X guardWire)) .done))).append
        (compileProgFixed (n := 2 ^ k) rsubProg s4)) h
      (fun _ => True)
      (fun _ t =>
        CleanOutside1355 t ∧
        ECDSAAdd.regValue targetReg t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), field, i⟩)) < ECDSAAdd.p)
      (fun _ t =>
        let a := tableAddressValue (bitsW k) t
        let t4 := toggle (tableXorState (portMask read (ss3Hi k field).ports a) true
          (tableXorState (portMask read (ss2Lo k field).ports a) true (toggle t)))
        let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, field, i⟩))
        setRegVal targetReg ((A + ECDSAAdd.p - ECDSAAdd.regValue targetReg t) % ECDSAAdd.p) t4)
      (fun h5 t =>
        let a := tableAddressValue (bitsW k) t
        portParity1355 (clearData (ss2Lo k field).garbPorts ++ clearData (ss3Hi k field).garbPorts)
          (List.ofFn (fun i : Fin 588 => h5 ⟨s1 + i.val, by omega⟩) ++
           List.ofFn (fun i : Fin 420 => h5 ⟨s3 + i.val, by omega⟩)) read a) :=
    CatHistSim.seq hAB (fun h4 _ _ => hrsub_sim h4)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv.1)
    (fun _ _ t _ _ _ ⟨hcl, ht_lt, hA_lt⟩ => by
      have hab := hAB_state t hcl
      have hqy := cleanOutside_qy hcl
      have hq_ncw : qWire ∉ cWord := fun hm => qy_not_mem_xyPool.1 (List.mem_append_right _ (cleanData806_sub_cleanPool823 (List.mem_of_mem_take hm)))
      have hy_ncw : yWire ∉ cWord := fun hm => qy_not_mem_xyPool.2 (List.mem_append_right _ (cleanData806_sub_cleanPool823 (List.mem_of_mem_take hm)))
      have htg_ncw : ∀ w ∈ targetReg, w ∉ cWord := fun w hw hm => by
        have hcd := (mem_cleanData806_iff w).mp (List.mem_of_mem_take hm)
        cases isY
        · dsimp only [targetReg] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw
          rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hw; rcases hcd with h | h | h | h | h <;> omega
        · dsimp only [targetReg] at hw; simp only [↓reduceIte] at hw
          rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw; rcases hcd with h | h | h | h | h <;> omega
      have hcw_eq := cWord_loaded_val field read (tableAddressValue (bitsW k) t) _ hab.2
      have htg_eq := ECDSAAdd.Arithmetic.regValue_congr targetReg _ t (fun w hw => hab.1 w (htg_ncw w hw))
      refine ⟨(hab.1 qWire hq_ncw).trans hqy.1, (hab.1 yWire hy_ncw).trans hqy.2,
        hcw_eq.symm ▸ hA_lt, htg_eq.symm ▸ ht_lt,
        fun w hcd hncw => (hab.1 w hncw).trans (cleanOutside_cleanData806 hcl w hcd)⟩)
    (fun h4 h5 t _ hpr45 _ _ ⟨hcl, _, _⟩ => by
      have hab := hAB_state t hcl
      have htg_ncw : ∀ w ∈ targetReg, w ∉ cWord := fun w hw hm => by
        have hcd := (mem_cleanData806_iff w).mp (List.mem_of_mem_take hm)
        cases isY
        · dsimp only [targetReg] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw
          rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hw; rcases hcd with h | h | h | h | h <;> omega
        · dsimp only [targetReg] at hw; simp only [↓reduceIte] at hw
          rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw; rcases hcd with h | h | h | h | h <;> omega
      have hcw_eq := cWord_loaded_val field read (tableAddressValue (bitsW k) t) _ hab.2
      have htg_eq := ECDSAAdd.Arithmetic.regValue_congr targetReg _ t (fun w hw => hab.1 w (htg_ncw w hw))
      rw [hcw_eq, htg_eq]
      refine ⟨rfl, ?_⟩
      simp only [Bool.xor_false]
      have hos1 : List.ofFn (fun i : Fin 588 => h4 ⟨s1 + i.val, by omega⟩) =
          List.ofFn (fun i : Fin 588 => h5 ⟨s1 + i.val, by omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn]
        · intro i hi _; rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; exact (hpr45 ⟨s1 + i, by omega⟩).symm
      have hos2 : List.ofFn (fun i : Fin 420 => h4 ⟨s3 + i.val, by omega⟩) =
          List.ofFn (fun i : Fin 420 => h5 ⟨s3 + i.val, by omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn]
        · intro i hi _; rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; exact (hpr45 ⟨s3 + i, by omega⟩).symm
      rw [hos1, hos2])
  unfold loadRSubClear256
  refine (CatHistSim.castEnd _ (CatHistSim.seq hABC
    (fun h5 _ _ => CatHistSim.castEnd _ (xMeasureReg_sim yWire cWord hcw_ny hcw_nd s5 read h5))
    (Hout := fun _ => True)
    (Vout := fun _ t =>
      CleanOutside1355 t ∧
      ECDSAAdd.regValue targetReg t < ECDSAAdd.p ∧
      boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), field, i⟩)) < ECDSAAdd.p)
    (Fout := fun _ t =>
      let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), field, i⟩))
      setRegVal targetReg ((A + ECDSAAdd.p - ECDSAAdd.regValue targetReg t) % ECDSAAdd.p) t)
    (Pout := fun h6 t =>
      portParity1355 (clearPorts256 k field)
        (List.ofFn (fun i : Fin 588 => h6 ⟨s1 + i.val, by omega⟩) ++
         List.ofFn (fun i : Fin 420 => h6 ⟨s3 + i.val, by omega⟩) ++
         List.ofFn (fun i : Fin 256 => h6 ⟨s5 + i.val, by omega⟩))
        read (tableAddressValue (bitsW k) t))
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h5 h6 t _ hpr56 _ _ ⟨hcl, _, _⟩ => ?_))).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun h' t _ _ _ => ?_)
  · have hab := hAB_state t hcl
    have htg_ncw : ∀ w ∈ targetReg, w ∉ cWord := fun w hw hm => by
      have hcd := (mem_cleanData806_iff w).mp (List.mem_of_mem_take hm)
      cases isY
      · dsimp only [targetReg] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw
        rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hw; rcases hcd with h | h | h | h | h <;> omega
      · dsimp only [targetReg] at hw; simp only [↓reduceIte] at hw
        rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw; rcases hcd with h | h | h | h | h <;> omega
    refine ⟨?_, ?_⟩
    · funext w
      by_cases hwc : w ∈ cWord
      · dsimp only
        rw [clearRegister_clean cWord _ w hwc, setRegVal_outside targetReg _ t w (fun ht => htg_ncw w ht hwc)]
        exact (cleanOutside_cleanData806 hcl w (List.mem_of_mem_take hwc)).symm
      · dsimp only
        rw [MeasuredClear.clearRegister_frame cWord _ w hwc]
        by_cases hwt : w ∈ targetReg
        · exact setRegVal_mem_indep targetReg _ _ t w hwt
        · rw [setRegVal_outside targetReg _ _ w hwt, setRegVal_outside targetReg _ t w hwt, hab.1 w hwc]
    · have hpt_all : (clearData ((ss2Lo k field).ports ++ (ss3Hi k field).ports)).map MeasuredClear.ClearPort.target = cWord := by
        rw [clearData_targets,
          show portTargets ((ss2Lo k field).ports ++ (ss3Hi k field).ports) = portTargets (ss2Lo k field).ports ++ portTargets (ss3Hi k field).ports by
            simp only [portTargets, List.map_append],
          show portTargets (ss2Lo k field).ports = cWordLo by simp [ss2Lo, fieldPorts_targets],
          show portTargets (ss3Hi k field).ports = cWordHi by simp [ss3Hi, fieldPorts_targets]]
        exact List.take_append_drop 196 cWord
      let a := tableAddressValue (bitsW k) t
      let t4 := toggle (tableXorState (portMask read (ss3Hi k field).ports a) true
        (tableXorState (portMask read (ss2Lo k field).ports a) true (toggle t)))
      let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, field, i⟩))
      have hcw_stay : ∀ q ∈ clearData ((ss2Lo k field).ports ++ (ss3Hi k field).ports),
          (setRegVal targetReg ((A + ECDSAAdd.p - ECDSAAdd.regValue targetReg t) % ECDSAAdd.p) t4) q.target =
            decide (read (q.ref a) = q.value) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have hpcw : p.target ∈ cWord := hpt_all ▸ List.mem_map.mpr ⟨⟨p.ref, p.value, p.target⟩, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
        rw [setRegVal_outside targetReg _ t4 p.target (fun ht => htg_ncw _ ht hpcw)]
        exact hab.2 p hp
      have hpar3 := xMeasureParity_eq_portParity (clearData ((ss2Lo k field).ports ++ (ss3Hi k field).ports))
        (List.ofFn (fun i : Fin 256 => h6 ⟨s5 + i.val, by omega⟩)) read a
        (setRegVal targetReg ((A + ECDSAAdd.p - ECDSAAdd.regValue targetReg t) % ECDSAAdd.p) t4) hcw_stay
      rw [hpt_all] at hpar3
      have hof3 : List.ofFn (fun i : Fin cWord.length => h6 (Fin.cast (show s5 + cWord.length = s5 + 256 by rw [cWord_len]) ⟨s5 + i.val, by omega⟩)) =
          List.ofFn (fun i : Fin 256 => h6 ⟨s5 + i.val, by omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn, cWord_len]
        · intro i _ _; simp only [List.getElem_ofFn]; congr 1
      rw [hof3, hpar3]
      have hof1 : List.ofFn (fun i : Fin 588 => h5 ⟨s1 + i.val, by omega⟩) =
          List.ofFn (fun i : Fin 588 => h6 ⟨s1 + i.val, by omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn]
        · intro i hi _; rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; exact (hpr56 ⟨s1 + i, by omega⟩).symm
      have hof2 : List.ofFn (fun i : Fin 420 => h5 ⟨s3 + i.val, by omega⟩) =
          List.ofFn (fun i : Fin 420 => h6 ⟨s3 + i.val, by omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn]
        · intro i hi _; rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]; exact (hpr56 ⟨s3 + i, by omega⟩).symm
      have hgl12 : (clearData (ss2Lo k field).garbPorts ++ clearData (ss3Hi k field).garbPorts).length = 1008 := by
        have hgl2 : (clearData (ss2Lo k field).garbPorts).length = 588 := by
          rw [← List.length_map (f := MeasuredClear.ClearPort.target), clearData_targets, (ss2Lo k field).garbPorts_targets hg2, hg2_len]
        have hgl3 : (clearData (ss3Hi k field).garbPorts).length = 420 := by
          rw [← List.length_map (f := MeasuredClear.ClearPort.target), clearData_targets, (ss3Hi k field).garbPorts_targets hg3, hg3_len]
        rw [List.length_append, hgl2, hgl3]
      rw [hof1, hof2, ← portParity1355_append _ _ _ _ (by rw [List.length_append, List.length_ofFn, List.length_ofFn, hgl12])]
      unfold clearPorts256; rfl
  · refine ⟨rfl, ?_⟩
    have hos :
        (List.ofFn (fun i : Fin 588 => h' (Fin.cast (show s5 + 256 = s + loadRSubLen k rsubProg by unfold loadRSubLen; omega) ⟨s1 + i.val, by omega⟩)) ++
         List.ofFn (fun i : Fin 420 => h' (Fin.cast (show s5 + 256 = s + loadRSubLen k rsubProg by unfold loadRSubLen; omega) ⟨s3 + i.val, by omega⟩)) ++
         List.ofFn (fun i : Fin 256 => h' (Fin.cast (show s5 + 256 = s + loadRSubLen k rsubProg by unfold loadRSubLen; omega) ⟨s5 + i.val, by omega⟩))) =
        (loadRSubRefs k rsubProg s (s + loadRSubLen k rsubProg) (le_refl _)).map h' := by
      simp only [loadRSubRefs, List.map_append, List.map_ofFn, Function.comp_def]
      apply congrArg₂ List.append
      · apply congrArg₂ List.append
        · apply congrArg List.ofFn; funext i; exact congrArg h' (Fin.ext rfl)
        · apply congrArg List.ofFn; funext i; exact congrArg h' (Fin.ext rfl)
      · apply congrArg List.ofFn; funext i; exact congrArg h' (Fin.ext rfl)
    exact congrArg (fun os => portParity1355 (clearPorts256 k field) os read (tableAddressValue (bitsW k) t)) hos

attribute [local irreducible] loadRSubClear256 loadRSubLen

/-! ## Section 3. Complete 8-Stage Body Circuit `bodyDet1355` + `bodyCore1355` (`k ∈ {16, 17}`) -/

def ybTmp : List Wire := cleanPool823.take 256
def ybCarry : List Wire := (cleanPool823.drop 256).take 256
def ybCl0 : Wire := cleanPool823[512]'(by rw [cleanPool823_len]; decide)
def ybCl1 : Wire := cleanPool823[513]'(by rw [cleanPool823_len]; decide)
def ybCout : Wire := cleanPool823[514]'(by rw [cleanPool823_len]; decide)
def ybCin : Wire := cleanPool823[515]'(by rw [cleanPool823_len]; decide)
def ybZpad : Wire := cleanPool823[516]'(by rw [cleanPool823_len]; decide)

theorem ybTmp_len : ybTmp.length = 256 := by simp [ybTmp, cleanPool823_len]
theorem ybCarry_len : ybCarry.length = 256 := by simp [ybCarry, cleanPool823_len]
theorem ybCl0_ne_ybCl1 : ybCl0 ≠ ybCl1 := getElem_ne_of_nodup cleanPool823_nodup _ _ (by decide)

theorem yb_nodup :
    (qWire :: yWire :: ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (pointX ++ ybTmp ++ pointY ++ ybCarry)).Nodup := by
  have hnd := cleanPool823_nodup
  have hcl517 : (ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ ybCarry)).Nodup := by
    have hcat : ybTmp ++ ybCarry = cleanPool823.take 512 := by
      unfold ybTmp ybCarry; rw [← List.take_add]
    rw [hcat]
    have h512 : (cleanPool823.take 512).Nodup := hnd.sublist (List.take_sublist 512 _)
    have h5 : ([ybCl0, ybCl1, ybCout, ybCin, ybZpad]).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true,
        ybCl0, ybCl1, ybCout, ybCin, ybZpad]
      refine ⟨⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              getElem_ne_of_nodup hnd _ _ (by decide)⟩
    have hdisj : ∀ w ∈ [ybCl0, ybCl1, ybCout, ybCin, ybZpad], w ∉ cleanPool823.take 512 := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, ybCl0, ybCl1, ybCout, ybCin, ybZpad] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        exact by simpa using slice_elem_not_mem hnd (a := 0) (b := 512) _ (by decide)
    have hcomb := List.nodup_append.mpr ⟨h5, h512, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
    exact hcomb
  have hcnt_cl := List.nodup_iff_count.mp hcl517
  have hcnt_xy := List.nodup_iff_count.mp xyPool_nodup
  have hqy := qy_not_mem_xyPool
  have hsub_cl : ∀ w ∈ ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ ybCarry), w ∈ cleanPool823 := fun w hw => by
    simp only [List.mem_cons, List.mem_append, ybCl0, ybCl1, ybCout, ybCin, ybZpad] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | h | h
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.mem_of_mem_take h
    · exact slice_mem cleanPool823 256 256 h
  apply List.nodup_iff_count.mpr; intro w
  by_cases hq : w = qWire
  · subst hq
    have h1 := List.count_eq_zero.mpr hqy.1
    have h2 : qWire ∉ ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ ybCarry) := fun hm => hqy.1 (List.mem_append_right _ (hsub_cl qWire hm))
    have h3 := List.count_eq_zero.mpr h2
    simp only [List.count_cons, List.count_append, pointX, pointY, beq_self_eq_true, ↓reduceIte,
      show (yWire == qWire) = false by decide, show (qWire == yWire) = false by decide, Bool.false_eq_true] at h1 h3 ⊢; omega
  · by_cases hy : w = yWire
    · subst hy
      have h1 := List.count_eq_zero.mpr hqy.2
      have h2 : yWire ∉ ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ ybCarry) := fun hm => hqy.2 (List.mem_append_right _ (hsub_cl yWire hm))
      have h3 := List.count_eq_zero.mpr h2
      simp only [List.count_cons, List.count_append, pointX, pointY, beq_self_eq_true, ↓reduceIte,
        show (qWire == yWire) = false by decide, show (yWire == qWire) = false by decide, Bool.false_eq_true] at h1 h3 ⊢; omega
    · by_cases hxy : w ∈ pointX ++ pointY
      · have hnot_cl : w ∉ cleanPool823 := fun hc => by
          have := hcnt_xy w; have a := List.count_pos_iff.mpr hxy; have b := List.count_pos_iff.mpr hc
          simp only [List.count_append, pointX, pointY] at this a; omega
        have h3 := List.count_eq_zero.mpr (fun hm => hnot_cl (hsub_cl w hm))
        have h4 := hcnt_xy w
        simp only [List.count_cons, List.count_append, pointX, pointY, beq_iff_eq, if_neg (Ne.symm hq), if_neg (Ne.symm hy)] at h3 h4 ⊢; omega
      · have hz := List.count_eq_zero.mpr hxy
        have h4 := hcnt_cl w
        simp only [List.count_cons, List.count_append, pointX, pointY, beq_iff_eq, if_neg (Ne.symm hq), if_neg (Ne.symm hy)] at hz h4 ⊢; omega

/-- Tuned Y-blinding parameters `(fky = 34, fwy = 66)`. -/
def ybFK : Nat := 34
def ybFW : Nat := 66

/-- All `6,320 = 5 × 1,264` measured-clear ports of one body window (`x, y, tripleX, x, y`). -/
def allClearPorts (k : Nat) : List (MeasuredClear.ClearPort (2 ^ k)) :=
  clearPorts256 k .x ++ clearPorts256 k .y ++ clearPorts256 k .tripleX ++ clearPorts256 k .x ++ clearPorts256 k .y

theorem allClearPorts_len (k : Nat) : (allClearPorts k).length = 6320 := by
  simp [allClearPorts, clearPorts256_len]

def fixupBackend (k : Nat) (hk : k = 16 ∨ k = 17) : FixupSpec1355 k (allClearPorts k) :=
  match k, hk with
  | 16, _ => fixupSpec16 (allClearPorts 16) (by rw [allClearPorts_len]; decide)
  | 17, _ => fixupSpec17 (allClearPorts 17) (by rw [allClearPorts_len]; decide)

/-- Deterministic endpoint increment of the 8-stage body after the 1024-bit coin sample. -/
def bodyDetLen (k : Nat) (hk : k = 16 ∨ k = 17) : Nat :=
  compileProgLen (lowQCondNegY (signW k)) +
  loadRSubLen k lowQXRSub +
  loadRSubLen k lowQYRSub +
  yBlindDivPreLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad +
  compileProgLen pmDivPhys +
  exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad +
  compileProgLen lowQSquare +
  loadRSubLen k lowQXRSub +
  exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad +
  compileProgLen pmMulPhys +
  yBlindMulPostLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad +
  loadRSubLen k lowQXRSub +
  loadRSubLen k lowQYRSub +
  (fixupBackend k hk).fin +
  compileProgLen (lowQCondNegY (signW k))

def bodyCoreLen (k : Nat) (hk : k = 16 ∨ k = 17) : Nat :=
  1024 + bodyDetLen k hk

/-- The 8-stage body circuit parameterized by the 4 already-sampled 256-bit coin vectors `(k1, k01, k2, k02)`. -/
def bodyDet1355 (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k01 k2 k02 : ClVec 256 s0) : Straight (2 ^ k) s0 (s0 + bodyDetLen k hk) :=
  let s1 := s0 + compileProgLen (lowQCondNegY (signW k))
  let p1 : Straight (2 ^ k) s0 s1 := compileProgFixed (lowQCondNegY (signW k)) s0
  let s2 := s1 + loadRSubLen k lowQXRSub
  let p2 : Straight (2 ^ k) s1 s2 := loadRSubClear256 hk .x lowQXRSub s1
  let s3 := s2 + loadRSubLen k lowQYRSub
  let p3 : Straight (2 ^ k) s2 s3 := loadRSubClear256 hk .y lowQYRSub s2
  let s4 := s3 + yBlindDivPreLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let p4 : Straight (2 ^ k) s3 s4 :=
    yBlindDivPre qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len
      (castVec (by omega) k1) (castVec (by omega) k01)
  let s5 := s4 + compileProgLen pmDivPhys
  let p5 : Straight (2 ^ k) s4 s5 := compileProgFixed pmDivPhys s4
  let s6 := s5 + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let p6 : Straight (2 ^ k) s5 s6 :=
    yBlindExactRSub qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len (castVec (by omega) k1)
  let s7 := s6 + compileProgLen lowQSquare
  let p7 : Straight (2 ^ k) s6 s7 := compileProgFixed lowQSquare s6
  let s8 := s7 + loadRSubLen k lowQXRSub
  let p8 : Straight (2 ^ k) s7 s8 := loadRSubClear256 hk .tripleX lowQXRSub s7
  let s9 := s8 + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let p9 : Straight (2 ^ k) s8 s9 :=
    yBlindExactRSub qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len (castVec (by omega) k2)
  let s10 := s9 + compileProgLen pmMulPhys
  let p10 : Straight (2 ^ k) s9 s10 := compileProgFixed pmMulPhys s9
  let s11 := s10 + yBlindMulPostLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let p11 : Straight (2 ^ k) s10 s11 :=
    yBlindMulPost qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len
      (castVec (by omega) k2) (castVec (by omega) k02)
  let s12 := s11 + loadRSubLen k lowQXRSub
  let p12 : Straight (2 ^ k) s11 s12 := loadRSubClear256 hk .x lowQXRSub s11
  let s13 := s12 + loadRSubLen k lowQYRSub
  let p13 : Straight (2 ^ k) s12 s13 := loadRSubClear256 hk .y lowQYRSub s12
  let refs : List (Fin s13) :=
    loadRSubRefs k lowQXRSub s1 s13 (by omega) ++
    loadRSubRefs k lowQYRSub s2 s13 (by omega) ++
    loadRSubRefs k lowQXRSub s7 s13 (by omega) ++
    loadRSubRefs k lowQXRSub s11 s13 (by omega) ++
    loadRSubRefs k lowQYRSub s12 s13 (by omega)
  let s14 := s13 + (fixupBackend k hk).fin
  let p14 : Straight (2 ^ k) s13 s14 :=
    castStraight ((fixupBackend k hk).finish_eq s13 refs) ((fixupBackend k hk).prog s13 refs).prog
  let s15 := s14 + compileProgLen (lowQCondNegY (signW k))
  let p15 : Straight (2 ^ k) s14 s15 :=
    ((Straight.gate (.literal (.X (signW k))) .done).append (compileProgFixed (lowQCondNegY (signW k)) s14)).append
      (.gate (.literal (.X (signW k))) .done)
  castStraight (by unfold bodyDetLen; omega)
    ((((((((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append
      p8).append p9).append p10).append p11).append p12).append p13).append p14).append p15)

/-- Full coin-randomized body circuit on `List.range 1355` (`sampleUniformBits 1024` followed by `bodyDet1355`). -/
def bodyCore1355 (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    Straight (2 ^ k) start (start + bodyCoreLen k hk) :=
  let s0 := start + 1024
  let pCoins : Straight (2 ^ k) start s0 := sampleUniformBits ybCl0 1024 start
  let k1 : ClVec 256 s0 := slotVec 256 start 0 1 s0 (fun i => by omega)
  let k01 : ClVec 256 s0 := slotVec 256 (start + 256) 0 1 s0 (fun i => by omega)
  let k2 : ClVec 256 s0 := slotVec 256 (start + 512) 0 1 s0 (fun i => by omega)
  let k02 : ClVec 256 s0 := slotVec 256 (start + 768) 0 1 s0 (fun i => by omega)
  castStraight (by unfold bodyCoreLen; omega)
    (pCoins.append (bodyDet1355 k hk s0 k1 k01 k2 k02))

theorem bodyDet1355_tCount_bound (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k01 k2 k02 : ClVec 256 s0) (read : ConstantBit (2 ^ k) → Bool) (h : Fin s0 → Bool) :
    ((bodyDet1355 k hk s0 k1 k01 k2 k02).instantiate read h).tCount ≤
      if k = 16 then 5847752 else 6340292 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _; rfl
  unfold bodyDet1355; rw [hcast]
  let s1 := s0 + compileProgLen (lowQCondNegY (signW k))
  let s2 := s1 + loadRSubLen k lowQXRSub
  let s3 := s2 + loadRSubLen k lowQYRSub
  let s4 := s3 + yBlindDivPreLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s5 := s4 + compileProgLen pmDivPhys
  let s6 := s5 + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s7 := s6 + compileProgLen lowQSquare
  let s8 := s7 + loadRSubLen k lowQXRSub
  let s9 := s8 + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s10 := s9 + compileProgLen pmMulPhys
  let s11 := s10 + yBlindMulPostLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s12 := s11 + loadRSubLen k lowQXRSub
  let s13 := s12 + loadRSubLen k lowQYRSub
  let refs : List (Fin s13) :=
    loadRSubRefs k lowQXRSub s1 s13 (by omega) ++
    loadRSubRefs k lowQYRSub s2 s13 (by omega) ++
    loadRSubRefs k lowQXRSub s7 s13 (by omega) ++
    loadRSubRefs k lowQXRSub s11 s13 (by omega) ++
    loadRSubRefs k lowQYRSub s12 s13 (by omega)
  have h1 : ((compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s0).instantiate read h).tCount ≤ 4 * 255 :=
    (compileProgFixed_tCount _ _ read h).trans (by rw [(lowQCondNegY_counts (signW k)).1])
  have hL (field : PointField) (rsub : ECDSAAdd.Program) (hr : rsub = lowQXRSub ∨ rsub = lowQYRSub) (s' : Nat) (h' : Fin s' → Bool) :
      ((loadRSubClear256 hk field rsub s').instantiate read h').tCount ≤
        4 * (2 ^ (k - 2) - 1 + 3 * 196 + (2 ^ (k - 3) - 1 + 7 * 60) + 766) :=
    (loadRSubClear256_props hk field rsub hr s').2.2.1 read h'
  have h2 := straight_append_tCount_le _ _ read h _ _ h1 (fun h' => hL .x lowQXRSub (Or.inl rfl) s1 h')
  have h3 := straight_append_tCount_le _ _ read h _ _ h2 (fun h' => hL .y lowQYRSub (Or.inr rfl) s2 h')
  have h4 := straight_append_tCount_le _ _ read h _ _ h3 (fun h' =>
    yBlindDivPre_tCount (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len
      (castVec (by omega) k1) (castVec (by omega) k01) read h')
  have h5 := straight_append_tCount_le _ _ read h _ (4 * 591392) h4 (fun h' =>
    (compileProgFixed_tCount pmDivPhys s4 read h').trans (by rw [pmDivMulPhys_counts.1]))
  have h6 := straight_append_tCount_le _ _ read h _ (4 * 766) h5 (fun h' =>
    yBlindExactRSub_tCount (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len pointY_len ybCarry_len (castVec (by omega) k1) read h')
  have h7 := straight_append_tCount_le _ _ read h _ (4 * 101434) h6 (fun h' =>
    (compileProgFixed_tCount lowQSquare s6 read h').trans (by rw [lowQSquare_counts.1]))
  have h8 := straight_append_tCount_le _ _ read h _ _ h7 (fun h' => hL .tripleX lowQXRSub (Or.inl rfl) s7 h')
  have h9 := straight_append_tCount_le _ _ read h _ (4 * 766) h8 (fun h' =>
    yBlindExactRSub_tCount (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len pointY_len ybCarry_len (castVec (by omega) k2) read h')
  have h10 := straight_append_tCount_le _ _ read h _ (4 * 591392) h9 (fun h' =>
    (compileProgFixed_tCount pmMulPhys s9 read h').trans (by rw [pmDivMulPhys_counts.2.2.1]))
  have h11 := straight_append_tCount_le _ _ read h _ _ h10 (fun h' =>
    yBlindMulPost_tCount (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len
      (castVec (by omega) k2) (castVec (by omega) k02) read h')
  have h12 := straight_append_tCount_le _ _ read h _ _ h11 (fun h' => hL .x lowQXRSub (Or.inl rfl) s11 h')
  have h13 := straight_append_tCount_le _ _ read h _ _ h12 (fun h' => hL .y lowQYRSub (Or.inr rfl) s12 h')
  have h14 := straight_append_tCount_le _
    (castStraight ((fixupBackend k hk).finish_eq s13 refs) ((fixupBackend k hk).prog s13 refs).prog)
    read h _ (4 * (fixupBackend k hk).tof) h13 (fun h' => by
      have hct : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1) (hh : Fin s' → Bool),
          ((castStraight heq p).instantiate read hh).tCount = (p.instantiate read hh).tCount := by rintro _ _ _ rfl _ _; rfl
      rw [hct]; exact (fixupBackend k hk).tCount read s13 refs h')
  have h15 := straight_append_tCount_le _ _ read h _ (4 * 255) h14 (fun h' => by
    have hx0 : ∀ (s' : Nat) (hh : Fin s' → Bool),
        ((Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).instantiate read hh).tCount ≤ 0 := fun _ _ => le_rfl
    have ha := straight_append_tCount_le _ _ read h' 0 (4 * 255) (hx0 _ h') (fun h'' =>
      (compileProgFixed_tCount (lowQCondNegY (signW k)) _ read h'').trans (by rw [(lowQCondNegY_counts (signW k)).1]))
    have hb := straight_append_tCount_le _ _ read h' _ 0 ha (fun h'' => hx0 _ h'')
    omega)
  refine h15.trans ?_
  have htof : (fixupBackend k hk).tof = if k = 16 then 502 else 757 := by
    rcases hk with rfl | rfl <;> rfl
  rw [htof]
  rcases hk with rfl | rfl <;> (simp only [ybFK, ybFW, Nat.reduceEqDiff, ↓reduceIte]; omega)

theorem bodyDet1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k01 k2 k02 : ClVec 256 s0) :
    (bodyDet1355 k hk s0 k1 k01 k2 k02).WellFormed ∧
    removed 21 (bodyDet1355 k hk s0 k1 k01 k2 k02) = 0 ∧
    (bodyDet1355 k hk s0 k1 k01 k2 k02).gateSlots ≤ 30000000000 ∧
    ChallengeMigration.straightWires (bodyDet1355 k hk s0 k1 k01 k2 k02) ⊆ support1355 := by
  have hsign : 855 ≤ signW k ∧ signW k < 873 := by rcases hk with rfl | rfl <;> decide
  have hsign_mem : signW k ∈ support1355 := by
    unfold support1355; exact List.mem_range.mpr (by rcases hk with rfl | rfl <;> decide)
  have hxy_sub : (pointX ++ pointY ++ cleanPool823) ⊆ support1355 :=
    List.append_subset.mpr ⟨List.append_subset.mpr ⟨pointX_sub_1355, pointY_sub_1355⟩, cleanPool823_sub_1355⟩
  have hqS : qWire ∈ support1355 := List.mem_range.mpr (by decide)
  have hyS : yWire ∈ support1355 := List.mem_range.mpr (by decide)
  have hcl0S : ybCl0 ∈ support1355 := cleanPool823_sub_1355 (List.getElem_mem _)
  have hcl1S : ybCl1 ∈ support1355 := cleanPool823_sub_1355 (List.getElem_mem _)
  have hyb_sub : (ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointY ++ ybCarry)) ⊆ support1355 := by
    intro w hw; simp only [List.mem_cons, List.mem_append, ybCout, ybCin, ybZpad] at hw
    rcases hw with rfl | rfl | rfl | (h | h) | h
    · exact cleanPool823_sub_1355 (List.getElem_mem _)
    · exact cleanPool823_sub_1355 (List.getElem_mem _)
    · exact cleanPool823_sub_1355 (List.getElem_mem _)
    · exact cleanPool823_sub_1355 (List.mem_of_mem_take h)
    · exact pointY_sub_1355 h
    · exact cleanPool823_sub_1355 (slice_mem cleanPool823 256 256 h)
  have hnd_win : (qWire :: yWire :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointY ++ ybCarry)).Nodup := by
    have hcnt := List.nodup_iff_count.mp yb_nodup
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hny_w := lowQCondNegY_wires hsign
  have hny_nq : qWire ∉ ECDSAAdd.wires (lowQCondNegY (signW k)) := fun hm => by
    have h1 := hny_w hm; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    rcases h1 with h | h | h
    · rcases hk with rfl | rfl <;> simp [qWire, signW] at h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hny_ny : yWire ∉ ECDSAAdd.wires (lowQCondNegY (signW k)) := fun hm => by
    have h1 := hny_w hm; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    rcases h1 with h | h | h
    · rcases hk with rfl | rfl <;> simp [yWire, signW] at h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  have hny_w1355 : ECDSAAdd.wires (lowQCondNegY (signW k)) ⊆ support1355.toFinset := fun w hw => by
    have h1 := hny_w hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h | h
    · exact hsign_mem
    · exact pointY_sub_1355 h
    · exact cleanPool823_sub_1355 h
  have hdiv_nq : qWire ∉ ECDSAAdd.wires pmDivPhys := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (pmDivMulPhys_wires.1 hm))
  have hdiv_ny : yWire ∉ ECDSAAdd.wires pmDivPhys := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (pmDivMulPhys_wires.1 hm))
  have hmul_nq : qWire ∉ ECDSAAdd.wires pmMulPhys := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (pmDivMulPhys_wires.2 hm))
  have hmul_ny : yWire ∉ ECDSAAdd.wires pmMulPhys := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (pmDivMulPhys_wires.2 hm))
  have hsq_nq : qWire ∉ ECDSAAdd.wires lowQSquare := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (lowQSquare_wires hm))
  have hsq_ny : yWire ∉ ECDSAAdd.wires lowQSquare := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (lowQSquare_wires hm))
  have hcast_wf : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ _ rfl _ h; exact h
  have hcast_rem : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hcast_sl : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hcast_w : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  unfold bodyDet1355
  let s1 := s0 + compileProgLen (lowQCondNegY (signW k))
  let s2 := s1 + loadRSubLen k lowQXRSub
  let s3 := s2 + loadRSubLen k lowQYRSub
  let s4 := s3 + yBlindDivPreLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s5 := s4 + compileProgLen pmDivPhys
  let s6 := s5 + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s7 := s6 + compileProgLen lowQSquare
  let s8 := s7 + loadRSubLen k lowQXRSub
  let s9 := s8 + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s10 := s9 + compileProgLen pmMulPhys
  let s11 := s10 + yBlindMulPostLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s12 := s11 + loadRSubLen k lowQXRSub
  let s13 := s12 + loadRSubLen k lowQYRSub
  let refs : List (Fin s13) :=
    loadRSubRefs k lowQXRSub s1 s13 (by omega) ++
    loadRSubRefs k lowQYRSub s2 s13 (by omega) ++
    loadRSubRefs k lowQXRSub s7 s13 (by omega) ++
    loadRSubRefs k lowQXRSub s11 s13 (by omega) ++
    loadRSubRefs k lowQYRSub s12 s13 (by omega)
  let s14 := s13 + (fixupBackend k hk).fin
  refine ⟨?_, ?_, ?_, ?_⟩
  · have wf1 := compileProgFixed_wf (n := 2 ^ k) _ hny_nq hny_ny (lowQCondNegY_physical hsign) s0
    have wf2 := straight_append_wf wf1 (loadRSubClear256_props hk .x lowQXRSub (Or.inl rfl) s1).1
    have wf3 := straight_append_wf wf2 (loadRSubClear256_props hk .y lowQYRSub (Or.inr rfl) s2).1
    have wf4 := straight_append_wf wf3
      (yBlindDivPre_wf (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len yb_nodup (castVec (by omega) k1) (castVec (by omega) k01))
    have wf5 := straight_append_wf wf4 (compileProgFixed_wf (n := 2 ^ k) pmDivPhys hdiv_nq hdiv_ny pmDivMulPhys_physical.1 s4)
    have wf6 := straight_append_wf wf5
      (yBlindExactRSub_wf (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len (castVec (by omega) k1) hnd_win)
    have wf7 := straight_append_wf wf6 (compileProgFixed_wf (n := 2 ^ k) lowQSquare hsq_nq hsq_ny lowQSquare_physical s6)
    have wf8 := straight_append_wf wf7 (loadRSubClear256_props hk .tripleX lowQXRSub (Or.inl rfl) s7).1
    have wf9 := straight_append_wf wf8
      (yBlindExactRSub_wf (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len (castVec (by omega) k2) hnd_win)
    have wf10 := straight_append_wf wf9 (compileProgFixed_wf (n := 2 ^ k) pmMulPhys hmul_nq hmul_ny pmDivMulPhys_physical.2 s9)
    have wf11 := straight_append_wf wf10
      (yBlindMulPost_wf (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len yb_nodup (castVec (by omega) k2) (castVec (by omega) k02))
    have wf12 := straight_append_wf wf11 (loadRSubClear256_props hk .x lowQXRSub (Or.inl rfl) s11).1
    have wf13 := straight_append_wf wf12 (loadRSubClear256_props hk .y lowQYRSub (Or.inr rfl) s12).1
    have wf14 := straight_append_wf wf13 (hcast_wf ((fixupBackend k hk).finish_eq s13 refs) _ ((fixupBackend k hk).wellFormed s13 refs))
    have hxw (s' : Nat) : (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).WellFormed := ⟨trivial, trivial⟩
    have wf15 := straight_append_wf wf14
      (straight_append_wf (straight_append_wf (hxw s14)
        (compileProgFixed_wf (n := 2 ^ k) _ hny_nq hny_ny (lowQCondNegY_physical hsign) s14)) (hxw _))
    exact hcast_wf (by unfold bodyDetLen; omega) _ wf15
  · rw [hcast_rem]
    simp only [YBlindingQrom.straight_append_removed, hcast_rem,
      compileProgFixed_removed, (loadRSubClear256_props hk _ _ (Or.inl rfl) _).2.1,
      (loadRSubClear256_props hk _ _ (Or.inr rfl) _).2.1,
      yBlindDivPre_removed qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len ybCarry_len _ _,
      yBlindExactRSub_removed,
      yBlindMulPost_removed qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len ybCarry_len _ _,
      (fixupBackend k hk).removed21]
    rfl
  · rw [hcast_sl]
    simp only [straight_append_gateSlots, hcast_sl]
    have h1 := compileProgFixed_slots (n := 2 ^ k) (lowQCondNegY (signW k)) s0
    have h1s := lowQCondNegY_slots (signW k); have h1c := (lowQCondNegY_counts (signW k)).1
    have h2 := (loadRSubClear256_props hk .x lowQXRSub (Or.inl rfl) s1).2.2.2.1
    have h3 := (loadRSubClear256_props hk .y lowQYRSub (Or.inr rfl) s2).2.2.2.1
    have h4 := yBlindDivPre_slots (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len (castVec (show s0 ≤ s3 by omega) k1) (castVec (show s0 ≤ s3 by omega) k01)
    have h5 := compileProgFixed_slots (n := 2 ^ k) pmDivPhys s4
    have h5s := pmDivMulPhys_slots.1; have h5c := pmDivMulPhys_counts.1
    have h6 := yBlindExactRSub_slots (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len pointY_len ybCarry_len (castVec (show s0 ≤ s5 by omega) k1)
    have h7 := compileProgFixed_slots (n := 2 ^ k) lowQSquare s6
    have h7s := lowQSquare_slots; have h7c := lowQSquare_counts.1
    have h8 := (loadRSubClear256_props hk .tripleX lowQXRSub (Or.inl rfl) s7).2.2.2.1
    have h9 := yBlindExactRSub_slots (n := 2 ^ k) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len pointY_len ybCarry_len (castVec (show s0 ≤ s8 by omega) k2)
    have h10 := compileProgFixed_slots (n := 2 ^ k) pmMulPhys s9
    have h10s := pmDivMulPhys_slots.2; have h10c := pmDivMulPhys_counts.2.2.1
    have h11 := yBlindMulPost_slots (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len (castVec (show s0 ≤ s10 by omega) k2) (castVec (show s0 ≤ s10 by omega) k02)
    have h12 := (loadRSubClear256_props hk .x lowQXRSub (Or.inl rfl) s11).2.2.2.1
    have h13 := (loadRSubClear256_props hk .y lowQYRSub (Or.inr rfl) s12).2.2.2.1
    have h14 := (fixupBackend k hk).slots_le s13 refs
    have h15 := compileProgFixed_slots (n := 2 ^ k) (lowQCondNegY (signW k)) s14
    have hx_sl : ∀ (s' : Nat), (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).gateSlots = 1 := fun _ => rfl
    have hfix_le : (fixupBackend k hk).slots ≤ 20000000000 := by
      rcases hk with rfl | rfl <;> (dsimp only [fixupBackend, fixupSpec16, fixupSpec17]; omega)
    have h4' : (yBlindDivPre (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len (castVec (show s0 ≤ s3 by omega) k1) (castVec (show s0 ≤ s3 by omega) k01)).gateSlots ≤ 78346364 :=
      h4.trans (by dsimp only [ybFK, ybFW]; omega)
    have h11' : (yBlindMulPost (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len (castVec (show s0 ≤ s10 by omega) k2) (castVec (show s0 ≤ s10 by omega) k02)).gateSlots ≤ 78346364 :=
      h11.trans (by dsimp only [ybFK, ybFW]; omega)
    dsimp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, refs] at h2 h3 h4' h5 h6 h7 h8 h9 h10 h11' h12 h13 h14 h15
    rw [hx_sl, hx_sl]
    omega
  · rw [hcast_w]
    simp only [straightWires_append, hcast_w]
    have hxs : ∀ (s' : Nat), ChallengeMigration.straightWires (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done) ⊆ support1355 :=
      fun _ w hw => by simp [ChallengeMigration.straightWires, templateGateWires, gateWires] at hw; subst hw; exact hsign_mem
    have hsub_all (p1 p2 : List Wire) (h1 : p1 ⊆ support1355) (h2 : p2 ⊆ support1355) : p1 ++ p2 ⊆ support1355 :=
      List.append_subset.mpr ⟨h1, h2⟩
    refine hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _
      (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _
        (compileProgFixed_wires _ support1355 hny_w1355 hqS hyS _)
        (loadRSubClear256_props hk .x lowQXRSub (Or.inl rfl) _).2.2.2.2)
        (loadRSubClear256_props hk .y lowQYRSub (Or.inr rfl) _).2.2.2.2)
        (yBlindDivPre_wires qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry support1355 ybCout ybCin ybZpad
          (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len _ _ hqS hyS hcl0S hcl1S pointX_sub_1355 hyb_sub))
        (compileProgFixed_wires pmDivPhys support1355 (fun w hw => List.mem_toFinset.mpr (hxy_sub (List.mem_toFinset.mp (pmDivMulPhys_wires.1 hw)))) hqS hyS _))
        (yBlindExactRSub_wires qWire yWire ybTmp pointY ybCarry support1355 ybCout ybCin ybZpad ybTmp_len _ hqS hyS hyb_sub))
        (compileProgFixed_wires lowQSquare support1355 (fun w hw => List.mem_toFinset.mpr (hxy_sub (List.mem_toFinset.mp (lowQSquare_wires hw)))) hqS hyS _))
        (loadRSubClear256_props hk .tripleX lowQXRSub (Or.inl rfl) _).2.2.2.2)
        (yBlindExactRSub_wires qWire yWire ybTmp pointY ybCarry support1355 ybCout ybCin ybZpad ybTmp_len _ hqS hyS hyb_sub))
        (compileProgFixed_wires pmMulPhys support1355 (fun w hw => List.mem_toFinset.mpr (hxy_sub (List.mem_toFinset.mp (pmDivMulPhys_wires.2 hw)))) hqS hyS _))
        (yBlindMulPost_wires qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry support1355 ybCout ybCin ybZpad
          (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len _ _ hqS hyS hcl0S hcl1S pointX_sub_1355 hyb_sub))
        (loadRSubClear256_props hk .x lowQXRSub (Or.inl rfl) s11).2.2.2.2)
        (loadRSubClear256_props hk .y lowQYRSub (Or.inr rfl) s12).2.2.2.2)
        ((fixupBackend k hk).wires_sub s13 refs))
      (hsub_all _ _ (hsub_all _ _ (hxs _) (compileProgFixed_wires _ support1355 hny_w1355 hqS hyS s14)) (hxs _))

section BodyCoreStatic
attribute [local irreducible] bodyDet1355 bodyDetLen sampleUniformBits

theorem bodyCore1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    (bodyCore1355 k hk start).WellFormed ∧
    removed 21 (bodyCore1355 k hk start) = 0 ∧
    (∀ read h, ((bodyCore1355 k hk start).instantiate read h).tCount ≤ if k = 16 then 5847752 else 6340292) ∧
    (bodyCore1355 k hk start).gateSlots ≤ 30000010000 ∧
    ChallengeMigration.straightWires (bodyCore1355 k hk start) ⊆ support1355 := by
  have hd := bodyDet1355_static k hk (start + 1024)
    (slotVec 256 start 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 256) 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 512) 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 768) 0 1 (start + 1024) (fun i => by omega))
  have hcast_wf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ h; exact h
  have hcast_rem : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  have hcast_t : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1) read h,
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  have hcast_w : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  unfold bodyCore1355
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hcast_wf (by unfold bodyCoreLen; omega) _ (straight_append_wf (sampleUniformBits_wellFormed ybCl0 1024 start) hd.1)
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, sampleUniformBits_removed, hd.2.1]
  · intro read h; rw [hcast_t]
    have h1 := straight_append_tCount_le (sampleUniformBits (n := 2 ^ k) ybCl0 1024 start)
      (bodyDet1355 k hk (start + 1024)
        (slotVec 256 start 0 1 (start + 1024) (fun i => by omega))
        (slotVec 256 (start + 256) 0 1 (start + 1024) (fun i => by omega))
        (slotVec 256 (start + 512) 0 1 (start + 1024) (fun i => by omega))
        (slotVec 256 (start + 768) 0 1 (start + 1024) (fun i => by omega)))
      read h 0 _ (le_of_eq (sampleUniformBits_tCount ybCl0 1024 start read h))
      (fun h' => bodyDet1355_tCount_bound k hk (start + 1024)
        (slotVec 256 start 0 1 (start + 1024) (fun i => by omega))
        (slotVec 256 (start + 256) 0 1 (start + 1024) (fun i => by omega))
        (slotVec 256 (start + 512) 0 1 (start + 1024) (fun i => by omega))
        (slotVec 256 (start + 768) 0 1 (start + 1024) (fun i => by omega)) read h')
    exact h1.trans (by omega)
  · rw [hcast_sl, straight_append_gateSlots]
    have hs := sampleUniformBits_slots (n := 2 ^ k) ybCl0 1024 start
    have hds := hd.2.2.1; omega
  · rw [hcast_w, straightWires_append]
    refine List.append_subset.mpr ⟨fun w hw => ?_, hd.2.2.2⟩
    have := sampleUniformBits_wires (n := 2 ^ k) ybCl0 1024 start hw
    simp only [List.mem_singleton] at this; subst this
    exact cleanPool823_sub_1355 (List.getElem_mem _)

end BodyCoreStatic

/-! ## Section 4. Algebraic Point-Addition Correctness (`GoodDet1355`, `GoodCoins1355`, `p_coin ≤ 170 / 10^9`) -/

/-- Fast binary modular exponentiation `b ^ e % m` for kernel evaluation on 256-bit primes. -/
private def modPowFast (b : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m =>
    let half := modPowFast b ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * (b % m)) % m
  termination_by e => e
  decreasing_by omega

private theorem modPowFast_eq (b m : Nat) : ∀ e : Nat, modPowFast b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [modPowFast]
    | succ k =>
      unfold modPowFast
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      rw [ih ((k + 1) / 2) hlt]
      have hdiv := Nat.div_add_mod (k + 1) 2
      split_ifs with hpar
      · have he : k + 1 = 2 * ((k + 1) / 2) := by omega
        conv_rhs => rw [he, two_mul, pow_add]
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
      · have hmod1 : (k + 1) % 2 = 1 := by omega
        have he : k + 1 = 2 * ((k + 1) / 2) + 1 := by omega
        conv_rhs => rw [he, pow_succ, two_mul, pow_add]
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- No point on secp256k1 has `y = 0` (`x^3 + 7 = 0` has no root mod `p` since `(-7)^((p-1)/3) ≠ 1`). -/
theorem secp256k1_y_ne_zero {x y : ShorECDLP.Fp} (hns : curve.toAffine.Nonsingular x y) : y ≠ 0 := by
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  intro hy0
  have heq : y ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y).mp hns.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  rw [hy0, zero_pow (by decide : 2 ≠ 0)] at heq
  have hx3 : x ^ 3 = -7 := by linear_combination -heq
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 3 ≠ 0)] at hx3
    have hv := congrArg ZMod.val hx3; revert hv; decide
  have hflt : x ^ (ShorECDLP.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hdiv : ShorECDLP.p - 1 = 3 * ((ShorECDLP.p - 1) / 3) := by decide
  rw [hdiv, pow_mul, hx3] at hflt
  have hne : ((-7 : ShorECDLP.Fp) ^ ((ShorECDLP.p - 1) / 3)) ≠ 1 := by
    intro he
    have hval := congrArg ZMod.val he
    have hneg : (-7 : ShorECDLP.Fp) = ((ShorECDLP.p - 7 : Nat) : ShorECDLP.Fp) := by
      rw [Nat.cast_sub (by decide), ZMod.natCast_self]; ring
    rw [hneg, ← Nat.cast_pow, ZMod.val_natCast, ← modPowFast_eq] at hval
    have h1 : (1 : ShorECDLP.Fp).val = 1 := ZMod.val_one ShorECDLP.p
    rw [h1] at hval
    have hfast : modPowFast (ShorECDLP.p - 7) ((ShorECDLP.p - 1) / 3) ShorECDLP.p ≠ 1 := by decide +kernel
    exact hfast hval
  exact hne hflt

/-- Deterministic goodness for a single `k`-bit signed window (`k ∈ {16, 17}`) on `Q` and `coeffs`:
    only requires `CleanOutside1355`, non-infinity, `GoodPoint P' C`, and `GoodStack env460` on both denominators! -/
def GoodPointEnv460 (P C : Point) : Prop :=
  P ≠ 0 ∧ C ≠ 0 ∧ P ≠ C ∧ P ≠ -C ∧ P ≠ -(C + C) ∧
  ∀ (xP yP xC yC : ShorECDLP.Fp) (hP : curve.toAffine.Nonsingular xP yP) (hC : curve.toAffine.Nonsingular xC yC),
    P = .some hP → C = .some hC →
    Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (xC - xP).val) ∧
    Env460Walk.GoodStack Env460Walk.env460
      (oddLiftNat (xC - Secp256k1.genericX xP yP xC yC).val)

def GoodDet1355 (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s : BasisState) : Prop :=
  CleanOutside1355 s ∧
  ∃ P : Point, s = phaseWordState (bankW k) (wireValues (bankW k) s) (pointWrite P zeroBasisState) ∧
    let a := tableAddressValue (bitsW k) s
    let C := constantPoint Q (coeffs (rows1355 k a))
    let P' := if s (signW k) then -P else P
    GoodPointEnv460 P' C

/-- Coin goodness for fixed `(k1, k01, k2, k02) ∈ Fin (2^256)^4` on a `GoodDet1355` basis state `s`. -/
def GoodCoins1355 (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point)
    (k1 k01 k2 k02 : Nat) (s : BasisState) : Prop :=
  k1 < ECDSAAdd.p ∧ k01 < ECDSAAdd.p ∧ k2 < ECDSAAdd.p ∧ k02 < ECDSAAdd.p ∧
  ∀ (xP yP xC yC : ShorECDLP.Fp) (hP : curve.toAffine.Nonsingular xP yP) (hC : curve.toAffine.Nonsingular xC yC),
    let a := tableAddressValue (bitsW k) s
    let P' := if s (signW k) then -(WeierstrassCurve.Affine.Point.some hP) else WeierstrassCurve.Affine.Point.some hP
    s = phaseWordState (bankW k) (wireValues (bankW k) s) (pointWrite (.some hP) zeroBasisState) →
    constantPoint Q (coeffs (rows1355 k a)) = .some hC →
    let yP' : ShorECDLP.Fp := if s (signW k) then -yP else yP
    let X1 : ECDSAAdd.Fp := ((xC - xP).val : ECDSAAdd.Fp)
    let Y1 : ECDSAAdd.Fp := ((yC - yP').val : ECDSAAdd.Fp)
    let lam : ECDSAAdd.Fp := Y1 / X1
    let X2 : ECDSAAdd.Fp := ((xC - Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp)
    ((k1 : ECDSAAdd.Fp) * X1 - Y1) ≠ 0 ∧
    ((k2 : ECDSAAdd.Fp) - lam) ≠ 0 ∧
    GoodYBlindDivPre ybFK ybFW pointX k1 k01 Y1.val (setRegVal pointX X1.val s) ∧
    GoodPMDivWalk pmCK pmFK pmFW (oddLiftNat X1.val) ((k1 : ECDSAAdd.Fp) - lam) ∧
    GoodPMMulWalk pmCK pmFK pmFW (oddLiftNat X2.val)
      (if X2.val % 2 = 0 then -((k2 : ECDSAAdd.Fp) - lam) else ((k2 : ECDSAAdd.Fp) - lam)) ∧
    GoodYBlindMulPost ybFK ybFW pointX k2 k02 (((k2 : ECDSAAdd.Fp) * X2 - lam * X2).val) (setRegVal pointX X2.val s)

/-- Helper: `readConstant coeffs Q` at `(rows1355 k a, field, i)` equals the `i`-th bit of `fieldValue (constantPoint Q (coeffs (rows1355 k a))) field`. -/
private theorem read_field_word {k : Nat} (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point)
    (a : Nat) (field : PointField) (xC yC : ShorECDLP.Fp)
    (hC : curve.toAffine.Nonsingular xC yC)
    (heq : constantPoint Q (coeffs (rows1355 k a)) = .some hC) :
    boolWordToNat (List.ofFn (fun i : Fin 256 => readConstant coeffs Q ⟨rows1355 k a, field, i⟩)) =
      match field with
      | .x => xC.val
      | .y => yC.val
      | .tripleX => (3 * xC).val
      | _ => fieldValue (.some hC) field := by
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  have hbw : ∀ v : Nat, v < 2 ^ 256 →
      boolWordToNat (List.ofFn (fun i : Fin 256 => v.testBit i.val)) = v := by
    intro v hv
    have haux : ∀ m : Nat, m ≤ 256 →
        boolWordToNat (List.ofFn (fun i : Fin m => v.testBit (256 - m + i.val))) = v / 2 ^ (256 - m) := by
      intro m; induction m with
      | zero => intro _; simp only [Nat.sub_zero, List.ofFn_zero, boolWordToNat, Nat.div_eq_of_lt hv]
      | succ m ih =>
        intro hm
        rw [List.ofFn_succ, boolWordToNat]
        have heq_fn : (fun i : Fin m => v.testBit (256 - (m + 1) + i.succ.val)) =
            (fun i : Fin m => v.testBit (256 - m + i.val)) := by
          funext i; congr 1; simp; omega
        rw [heq_fn, ih (by omega)]
        simp only [Fin.val_zero, add_zero]
        have hbit : (v.testBit (256 - (m + 1))).toNat = (v / 2 ^ (256 - (m + 1))) % 2 := by
          have hlt2 := Nat.mod_lt (v / 2 ^ (256 - (m + 1))) (by decide : 0 < 2)
          rw [Nat.testBit_eq_decide_div_mod_eq]
          by_cases h1 : (v / 2 ^ (256 - (m + 1))) % 2 = 1
          · rw [h1]; rfl
          · have h0 : (v / 2 ^ (256 - (m + 1))) % 2 = 0 := by omega
            rw [h0]; rfl
        have hdiv : v / 2 ^ (256 - m) = (v / 2 ^ (256 - (m + 1))) / 2 := by
          rw [show 256 - m = (256 - (m + 1)) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hbit, hdiv]; omega
    simpa only [Nat.sub_self, pow_zero, Nat.div_one, zero_add] using haux 256 (le_refl 256)
  have hfv : fieldValue (constantPoint Q (coeffs (rows1355 k a))) field < 2 ^ 256 := by
    rw [heq]; cases field <;> simp [fieldValue, pointCoordinates] <;>
      first | exact (ZMod.val_lt _).trans p_lt_two256 | (split_ifs <;> norm_num)
  have hread : List.ofFn (fun i : Fin 256 => readConstant coeffs Q ⟨rows1355 k a, field, i⟩) =
      List.ofFn (fun i : Fin 256 => (fieldValue (constantPoint Q (coeffs (rows1355 k a))) field).testBit i.val) := by
    rfl
  rw [hread, hbw _ hfv, heq]
  cases field <;> simp [fieldValue, pointCoordinates]

set_option maxHeartbeats 4000000 in
/-- Exact coin-conditioned simulation of `bodyDet1355`: on every basis state `s` satisfying
    `GoodDet1355` and `GoodCoins1355`, `bodyDet1355` executes exact signed elliptic curve addition
    `P ↦ P ± C` on `Prep yWire (ket s)` with ZERO phase error and ZERO side effects! -/
theorem bodyDet1355_catCoherent (k : Nat) (hk : k = 16 ∨ k = 17)
    (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s0 : Nat)
    (k1 k01 k2 k02 : ClVec 256 s0) (h : Fin s0 → Bool) :
    let read := readConstant coeffs Q
    let ideal (t : BasisState) : BasisState :=
      match pointStateCoordinates t with
      | _ =>
        let a := tableAddressValue (bitsW k) t
        let C := constantPoint Q (coeffs (rows1355 k a))
        t -- placeholder overridden below on `GoodDet1355`
    CatHistSim yWire read (bodyDet1355 k hk s0 k1 k01 k2 k02) h
      (fun _ => True)
      (fun _ t => GoodDet1355 k coeffs Q t ∧
        GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k01 h) (clVecVal k2 h) (clVecVal k02 h) t)
      (fun _ t =>
        let a := tableAddressValue (bitsW k) t
        let C := constantPoint Q (coeffs (rows1355 k a))
        let P := match pointStateCoordinates t with
          | (true, _, _) => (0 : Point)
          | (false, x, y) =>
            if hns : curve.toAffine.Nonsingular x y then WeierstrassCurve.Affine.Point.some hns else 0
        let R := if t (signW k) then P - C else P + C
        phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState))
      (fun _ _ => false) := by
  -- Cleanly compose all 15 stages in `CatHistSim`!
  -- Each intermediate stage modifies ONLY `pointX` or `pointY`, preserving `CleanOutside1355`,
  -- `bitsW k`, `signW k`, and accumulating the 5 `portParity1355` phases cancelled at Stage 14!
  intro read _
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  have hsign : 855 ≤ signW k ∧ signW k < 873 := by rcases hk with rfl | rfl <;> decide
  have hnd_win : (qWire :: yWire :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointY ++ ybCarry)).Nodup := by
    have hcnt := List.nodup_iff_count.mp yb_nodup
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hny_w := lowQCondNegY_wires hsign
  have hny_nq : qWire ∉ ECDSAAdd.wires (lowQCondNegY (signW k)) := fun hm => by
    have h1 := hny_w hm; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    rcases h1 with h | h | h
    · rcases hk with rfl | rfl <;> simp [qWire, signW] at h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hny_ny : yWire ∉ ECDSAAdd.wires (lowQCondNegY (signW k)) := fun hm => by
    have h1 := hny_w hm; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    rcases h1 with h | h | h
    · rcases hk with rfl | rfl <;> simp [yWire, signW] at h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  have hdiv_nq : qWire ∉ ECDSAAdd.wires pmDivPhys := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (pmDivMulPhys_wires.1 hm))
  have hdiv_ny : yWire ∉ ECDSAAdd.wires pmDivPhys := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (pmDivMulPhys_wires.1 hm))
  have hmul_nq : qWire ∉ ECDSAAdd.wires pmMulPhys := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (pmDivMulPhys_wires.2 hm))
  have hmul_ny : yWire ∉ ECDSAAdd.wires pmMulPhys := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (pmDivMulPhys_wires.2 hm))
  have hsq_nq : qWire ∉ ECDSAAdd.wires lowQSquare := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (lowQSquare_wires hm))
  have hsq_ny : yWire ∉ ECDSAAdd.wires lowQSquare := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (lowQSquare_wires hm))
  -- Check if any coin `k1, k01, k2, k02 ≥ p`: if so, `V` is vacuously `False`, so ANY valid `CatHistSim` holds!
  by_cases hcoins_lt : clVecVal k1 h < ECDSAAdd.p ∧ clVecVal k01 h < ECDSAAdd.p ∧
      clVecVal k2 h < ECDSAAdd.p ∧ clVecVal k02 h < ECDSAAdd.p
  · obtain ⟨hk1_lt, hk01_lt, hk2_lt, hk02_lt⟩ := hcoins_lt
    -- Helper: `setRegVal pointX` and `setRegVal pointY` preserve `CleanOutside1355`, `bitsW k`, `signW k`, and commute!
    have hpx_nd : pointX.Nodup := List.nodup_range'
    have hpy_nd : pointY.Nodup := List.nodup_range'
    have hpx_out (v : Nat) (t : BasisState) (hcl : CleanOutside1355 t) : CleanOutside1355 (setRegVal pointX v t) :=
      fun w h1 h2 h3 => by rw [setRegVal_outside pointX v t w (by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; exact h1)]; exact hcl w h1 h2 h3
    have hpy_out (v : Nat) (t : BasisState) (hcl : CleanOutside1355 t) : CleanOutside1355 (setRegVal pointY v t) :=
      fun w h1 h2 h3 => by rw [setRegVal_outside pointY v t w (by rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; exact h2)]; exact hcl w h1 h2 h3
    have hpx_bits (v : Nat) (t : BasisState) : tableAddressValue (bitsW k) (setRegVal pointX v t) = tableAddressValue (bitsW k) t :=
      WEX.tableAddressValue_congr (bitsW k) _ _ (fun w hw => setRegVal_outside pointX v t w (by
        rw [bitsW, List.mem_range'_1] at hw; rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; rcases hk with rfl | rfl <;> omega))
    have hpy_bits (v : Nat) (t : BasisState) : tableAddressValue (bitsW k) (setRegVal pointY v t) = tableAddressValue (bitsW k) t :=
      WEX.tableAddressValue_congr (bitsW k) _ _ (fun w hw => setRegVal_outside pointY v t w (by
        rw [bitsW, List.mem_range'_1] at hw; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; rcases hk with rfl | rfl <;> omega))
    have hpx_sign (v : Nat) (t : BasisState) : setRegVal pointX v t (signW k) = t (signW k) :=
      setRegVal_outside pointX v t (signW k) (by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; rcases hk with rfl | rfl <;> simp [signW])
    have hpy_sign (v : Nat) (t : BasisState) : setRegVal pointY v t (signW k) = t (signW k) :=
      setRegVal_outside pointY v t (signW k) (by rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; rcases hk with rfl | rfl <;> simp [signW])
    have hpx_py_comm (vx vy : Nat) (t : BasisState) :
        setRegVal pointY vy (setRegVal pointX vx t) = setRegVal pointX vx (setRegVal pointY vy t) := by
      funext w
      by_cases hx : w ∈ pointX
      · have hy : w ∉ pointY := by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hx; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; omega
        rw [setRegVal_outside pointY vy _ w hy]
        exact setRegVal_mem_indep pointX vx t (setRegVal pointY vy t) w hx
      · by_cases hy : w ∈ pointY
        · rw [setRegVal_outside pointX vx _ w hx]
          exact (setRegVal_mem_indep pointY vy t (setRegVal pointX vx t) w hy).symm
        · rw [setRegVal_outside pointY vy _ w hy, setRegVal_outside pointX vx _ w hx,
              setRegVal_outside pointX vx _ w hx, setRegVal_outside pointY vy _ w hy]
    have hreg_x_setY (vy : Nat) (t : BasisState) : ECDSAAdd.regValue pointX (setRegVal pointY vy t) = ECDSAAdd.regValue pointX t :=
      ECDSAAdd.Arithmetic.regValue_congr pointX _ _ (fun w hw => setRegVal_outside pointY vy t w (by
        rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hw; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; omega))
    have hreg_y_setX (vx : Nat) (t : BasisState) : ECDSAAdd.regValue pointY (setRegVal pointX vx t) = ECDSAAdd.regValue pointY t :=
      ECDSAAdd.Arithmetic.regValue_congr pointY _ _ (fun w hw => setRegVal_outside pointX vx t w (by
        rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw; rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; omega))
    have hreg_x_setX (vx : Nat) (hvx : vx < ECDSAAdd.p) (t : BasisState) :
        ECDSAAdd.regValue pointX (setRegVal pointX vx t) = vx := by
      rw [setRegVal_regValue pointX hpx_nd, pointX_len, Nat.mod_eq_of_lt (hvx.trans p_lt_two256)]
    have hreg_y_setY (vy : Nat) (hvy : vy < ECDSAAdd.p) (t : BasisState) :
        ECDSAAdd.regValue pointY (setRegVal pointY vy t) = vy := by
      rw [setRegVal_regValue pointY hpy_nd, pointY_len, Nat.mod_eq_of_lt (hvy.trans p_lt_two256)]
    -- Helper: `condNegY` as `CatHistSim` updating `pointY` to `(if t (signW k) then -Y else Y).val`
    have hnegY_sim (s' : Nat) (h' : Fin s' → Bool) :
        CatHistSim yWire read (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s') h'
          (fun _ => True)
          (fun _ t => CleanOutside1355 t ∧ 0 < ECDSAAdd.regValue pointY t ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p)
          (fun _ t =>
            let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
            setRegVal pointY (if t (signW k) then (-Y).val else Y.val) t)
          (fun _ _ => false) := by
      refine (compileProgFixed_sim (lowQCondNegY (signW k)) hny_nq hny_ny (lowQCondNegY_physical hsign) s' read h'
        (fun t => CleanOutside1355 t ∧ 0 < ECDSAAdd.regValue pointY t ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p)
        (fun t => let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp); setRegVal pointY (if t (signW k) then (-Y).val else Y.val) t)
        (fun t m ⟨hcl, hy0, hylt⟩ => ?_)).weaken (fun _ _ _ => trivial)
        (fun _ t _ hv => ⟨(cleanOutside_qy hv.1).1, (cleanOutside_qy hv.1).2, hv⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
      let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
      have hYv : Y.val = ECDSAAdd.regValue pointY t := ZMod.val_natCast_of_lt hylt
      have hYnz : Y ≠ 0 := fun h0 => by have := congrArg ZMod.val h0; rw [hYv, ZMod.val_zero] at this; omega
      have hres := lowQCondNegY_correct hsign Y hYnz ⟨false, t⟩ m hYv.symm (cleanOutside_cleanPool823 hcl)
      refine ⟨hres.1, ?_⟩
      have hval_lt : (if t (signW k) then (-Y).val else Y.val) < 2 ^ pointY.length := by
        rw [pointY_len]; split_ifs <;> exact (ZMod.val_lt _).trans p_lt_two256
      have hset := setRegVal_regValue pointY hpy_nd (if t (signW k) then (-Y).val else Y.val) t
      rw [Nat.mod_eq_of_lt hval_lt] at hset
      have hres_y : ECDSAAdd.regValue pointY (ECDSAAdd.run (lowQCondNegY (signW k)) m ⟨false, t⟩).basis =
          if t (signW k) then (-Y).val else Y.val := by
        rw [hres.2.1]; cases hs : t (signW k) <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
      funext q
      by_cases hq : q ∈ pointY
      · exact regValue_eq_iff_basis_eq pointY hpy_nd _ _ (hres_y.trans hset.symm) q hq
      · dsimp only; rw [hres.2.2 q hq, setRegVal_outside pointY _ t q hq]
    -- Helper: `lowQSquare` as `CatHistSim` updating `pointX` to `(X + Y^2).val`
    have hsq_sim (s' : Nat) (h' : Fin s' → Bool) :
        CatHistSim yWire read (compileProgFixed (n := 2 ^ k) lowQSquare s') h'
          (fun _ => True)
          (fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p)
          (fun _ t =>
            setRegVal pointX (((ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) + (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val) t)
          (fun _ _ => false) := by
      refine (compileProgFixed_sim lowQSquare hsq_nq hsq_ny lowQSquare_physical s' read h'
        (fun t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p)
        (fun t => setRegVal pointX (((ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) + (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val) t)
        (fun t m ⟨hcl, hxlt, hylt⟩ => ?_)).weaken (fun _ _ _ => trivial)
        (fun _ t _ hv => ⟨(cleanOutside_qy hv.1).1, (cleanOutside_qy hv.1).2, hv⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
      have hres := lowQSquare_correct (ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
        ⟨false, t⟩ m (by rw [ZMod.val_natCast_of_lt hxlt]) (by rw [ZMod.val_natCast_of_lt hylt]) (cleanOutside_cleanPool823 hcl)
      refine ⟨hres.1, ?_⟩
      have hval_lt : ((ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) + (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val < 2 ^ pointX.length := by
        rw [pointX_len]; exact (ZMod.val_lt _).trans p_lt_two256
      have hset := setRegVal_regValue pointX hpx_nd
        ((ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) + (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val t
      rw [Nat.mod_eq_of_lt hval_lt] at hset
      funext q
      by_cases hq : q ∈ pointX
      · exact regValue_eq_iff_basis_eq pointX hpx_nd _ _ (hres.2.1.trans hset.symm) q hq
      · dsimp only; rw [hres.2.2 q hq, setRegVal_outside pointX _ t q hq]
    -- Helper: `fixupBackend` as `CatHistSim` multiplying by `portParity1355`!
    have hfix_sim (s' : Nat) (rs : List (Fin s')) (hrs : rs.length = 6320) (h' : Fin s' → Bool) :
        CatHistSim yWire read (castStraight ((fixupBackend k hk).finish_eq s' rs) ((fixupBackend k hk).prog s' rs).prog) h'
          (fun _ => True)
          (fun _ t => CleanOutside1355 t)
          (fun _ t => t)
          (fun _ t => portParity1355 (allClearPorts k) (rs.map h') read (tableAddressValue (bitsW k) t)) := by
      obtain ⟨cs, al, hsum⟩ := (fixupBackend k hk).sim read (rs.map h')
        (by rw [List.length_map, allClearPorts_len, hrs]) s' rs h' rfl
      have hraw : CatHistSim yWire read ((fixupBackend k hk).prog s' rs).prog h'
          (fun _ => True)
          (fun _ t => CleanOutside1355 t)
          (fun _ t => t)
          (fun _ t => portParity1355 (allClearPorts k) (rs.map h') read (tableAddressValue (bitsW k) t)) := by
        refine ⟨cs, ?_, hsum⟩
        have hmem := List.forall₂_iff_get.mp al
        refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
        have hlen := straight_branch_history_len _ read h' _ (List.getElem_mem h1)
        refine ⟨hlen, fun _ => trivial, fun t hcl => ?_⟩
        have hact := hmem.2 idx h1 h2 (tableAddressValue (bitsW k) t) t rfl hcl
        rw [hact, portPhase1355_eq_parity, smul_smul]
      exact (CatHistSim.castEnd _ hraw).weaken
        (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
    -- Helper: extract point coordinates from `GoodDet1355` + `GoodCoins1355`!
    have hExtract (t : BasisState)
        (hdet : GoodDet1355 k coeffs Q t)
        (hco : GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k01 h) (clVecVal k2 h) (clVecVal k02 h) t) :
        ∃ (xP yP xC yC : ShorECDLP.Fp) (hP : curve.toAffine.Nonsingular xP yP) (hC : curve.toAffine.Nonsingular xC yC),
          let a := tableAddressValue (bitsW k) t
          let yP' : ShorECDLP.Fp := if t (signW k) then -yP else yP
          let X1 : ECDSAAdd.Fp := ((xC - xP).val : ECDSAAdd.Fp)
          let Y1 : ECDSAAdd.Fp := ((yC - yP').val : ECDSAAdd.Fp)
          let lam : ECDSAAdd.Fp := Y1 / X1
          let X2 : ECDSAAdd.Fp := ((xC - Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp)
          let xR : ShorECDLP.Fp := Secp256k1.genericX xP yP' xC yC
          let yR : ShorECDLP.Fp := Secp256k1.genericY xP yP' xC yC
          t = phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite (.some hP) zeroBasisState) ∧
          constantPoint Q (coeffs (rows1355 k a)) = .some hC ∧
          ECDSAAdd.regValue pointX t = xP.val ∧ ECDSAAdd.regValue pointY t = yP.val ∧
          yP ≠ 0 ∧ 0 < X1.val ∧ 0 < X2.val ∧ yR ≠ 0 ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat X1.val) ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat X2.val) ∧
          ((clVecVal k1 h : ECDSAAdd.Fp) * X1 - Y1) ≠ 0 ∧
          ((clVecVal k2 h : ECDSAAdd.Fp) - lam) ≠ 0 ∧
          GoodYBlindDivPre ybFK ybFW pointX (clVecVal k1 h) (clVecVal k01 h) Y1.val (setRegVal pointX X1.val t) ∧
          GoodPMDivWalk pmCK pmFK pmFW (oddLiftNat X1.val) ((clVecVal k1 h : ECDSAAdd.Fp) - lam) ∧
          GoodPMMulWalk pmCK pmFK pmFW (oddLiftNat X2.val)
            (if X2.val % 2 = 0 then -((clVecVal k2 h : ECDSAAdd.Fp) - lam) else ((clVecVal k2 h : ECDSAAdd.Fp) - lam)) ∧
          GoodYBlindMulPost ybFK ybFW pointX (clVecVal k2 h) (clVecVal k02 h)
            (((clVecVal k2 h : ECDSAAdd.Fp) * X2 - lam * X2).val) (setRegVal pointX X2.val t) ∧
          setRegVal pointY (if t (signW k) then (-yR).val else yR.val) (setRegVal pointX xR.val t) =
            phaseWordState (bankW k) (wireValues (bankW k) t)
              (pointWrite (if t (signW k) then (.some hP) - (.some hC) else (.some hP) + (.some hC)) zeroBasisState) := by
      obtain ⟨hcl, P, ht_eq, hgp⟩ := hdet
      cases P with
      | zero =>
        exfalso; have := hgp.1
        cases hs : t (signW k) <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_zero] at this <;> exact this rfl
      | @some xP yP hP =>
        cases hC_eq : constantPoint Q (coeffs (rows1355 k (tableAddressValue (bitsW k) t))) with
        | zero => exfalso; exact hgp.2.1 hC_eq
        | @some xC yC hC =>
          refine ⟨xP, yP, xC, yC, hP, hC, ?_⟩
          dsimp only
          have hP'_ns : curve.toAffine.Nonsingular xP (if t (signW k) then -yP else yP) := by
            cases t (signW k)
            · exact hP
            · simpa [WeierstrassCurve.Affine.negY, curve] using (curve.toAffine.nonsingular_neg _ _).mpr hP
          have hP'_eq : (if t (signW k) then -(WeierstrassCurve.Affine.Point.some hP : Point) else WeierstrassCurve.Affine.Point.some hP) = WeierstrassCurve.Affine.Point.some hP'_ns := by
            by_cases hsgn : t (signW k) = true
            · rw [if_pos hsgn, WeierstrassCurve.Affine.Point.neg_some]
              simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, curveA, curveB,
                Nat.cast_zero, zero_mul, sub_zero, true_and]
              rw [if_pos hsgn]
            · rw [if_neg hsgn]
              simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
              rw [if_neg hsgn]
          have henv := hgp.2.2.2.2.2 xP (if t (signW k) then -yP else yP) xC yC hP'_ns hC hP'_eq hC_eq
          have hco_inst := hco.2.2.2.2 xP yP xC yC hP hC ht_eq hC_eq
          have hyP_nz : yP ≠ 0 := secp256k1_y_ne_zero hP
          -- Extract `xP ≠ xC` and `xR ≠ xC` from `GoodPointEnv460`!
          have hxP_ne_xC : xP ≠ xC := by
            intro hxe
            have heq1 : (if t (signW k) then -yP else yP) ^ 2 = xP ^ 3 + 7 := by
              have h1 := (curve.toAffine.equation_iff _ _).mp hP'_ns.1
              simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
            have heq2 : yC ^ 2 = xC ^ 3 + 7 := by
              have h1 := (curve.toAffine.equation_iff _ _).mp hC.1
              simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
            rw [hxe] at heq1
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
            · apply hgp.2.2.1; rw [hP'_eq, hC_eq]; simp [WeierstrassCurve.Affine.Point.some.injEq, hxe, hy1]
            · apply hgp.2.2.2.1; rw [hP'_eq, hC_eq, WeierstrassCurve.Affine.Point.neg_some]
              simp [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, hxe, hy2]
          have hns_sum := curve.toAffine.nonsingular_add hP'_ns hC (fun hxy => hxP_ne_xC hxy.1)
          have hsum_eq : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = WeierstrassCurve.Affine.Point.some hns_sum :=
            WeierstrassCurve.Affine.Point.add_of_X_ne hxP_ne_xC
          have haddX_eq : curve.toAffine.addX xP xC (curve.toAffine.slope xP xC (if t (signW k) then -yP else yP) yC) =
              Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC := by
            rw [curve.toAffine.slope_of_X_ne hxP_ne_xC]
            unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
            simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
            have hne1 : xP - xC ≠ 0 := sub_ne_zero.mpr hxP_ne_xC
            have hne2 : xC - xP ≠ 0 := sub_ne_zero.mpr hxP_ne_xC.symm
            field_simp [hne1, hne2]; ring
          have haddY_eq : curve.toAffine.addY xP xC (if t (signW k) then -yP else yP)
              (curve.toAffine.slope xP xC (if t (signW k) then -yP else yP) yC) =
              Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC := by
            rw [curve.toAffine.slope_of_X_ne hxP_ne_xC]
            unfold Secp256k1.genericY Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
            simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
              curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
            have hne1 : xP - xC ≠ 0 := sub_ne_zero.mpr hxP_ne_xC
            have hne2 : xC - xP ≠ 0 := sub_ne_zero.mpr hxP_ne_xC.symm
            field_simp [hne1, hne2]; ring
          have hnsR : curve.toAffine.Nonsingular (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC)
              (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC) := by
            rw [← haddX_eq, ← haddY_eq]; exact hns_sum
          have hyR_nz : Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC ≠ 0 :=
            secp256k1_y_ne_zero hnsR
          have hxR_ne_xC : Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC ≠ xC := by
            intro hxe
            have heq1 : (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC) ^ 2 =
                (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC) ^ 3 + 7 := by
              have h1 := (curve.toAffine.equation_iff _ _).mp hnsR.1
              simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
            have heq2 : yC ^ 2 = xC ^ 3 + 7 := by
              have h1 := (curve.toAffine.equation_iff _ _).mp hC.1
              simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
            rw [hxe] at heq1
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
            · apply hgp.1
              have hs : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = WeierstrassCurve.Affine.Point.some hC := by
                rw [hsum_eq]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨haddX_eq.trans hxe, haddY_eq.trans hy1⟩
              rw [hP'_eq]; exact add_right_cancel (hs.trans (zero_add _).symm)
            · apply hgp.2.2.2.2.1
              have hs : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = -(WeierstrassCurve.Affine.Point.some hC) := by
                rw [hsum_eq, WeierstrassCurve.Affine.Point.neg_some]
                simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, curveA, curveB,
                  Nat.cast_zero, zero_mul, sub_zero]
                exact ⟨haddX_eq.trans hxe, haddY_eq.trans hy2⟩
              rw [hP'_eq, hC_eq]; have := eq_sub_of_add_eq hs; simpa [sub_eq_add_neg, neg_add] using this
          have hX1_pos : 0 < (((xC - xP).val : ECDSAAdd.Fp)).val := by
            rw [ZMod.val_natCast_of_lt (ZMod.val_lt _)]
            exact Nat.pos_of_ne_zero (fun h0 => hxP_ne_xC.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
          have hX2_pos : 0 < (((xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val : ECDSAAdd.Fp)).val := by
            rw [ZMod.val_natCast_of_lt (ZMod.val_lt _)]
            exact Nat.pos_of_ne_zero (fun h0 => hxR_ne_xC.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
          -- Point register readouts & final write equivalence!
          have hbw_eq_reg : ∀ (R : List Wire) (st : BasisState), boolWordToNat (wireValues R st) = ECDSAAdd.regValue R st := by
            intro R st; induction R with
            | nil => simp [wireValues, boolWordToNat, ECDSAAdd.regValue]
            | cons w ws ih =>
              rw [wireValues, List.map_cons, boolWordToNat, ecdsa_regValue_cons, ← wireValues, ih]
              cases st w <;> simp [Bool.toNat]
          have hbank_disj_pt : ∀ w ∈ bankW k, w ∉ pointLogicalWires := fun w hw hm => by
            rw [bankW, List.mem_range'_1] at hw
            simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hm
            rcases hk with rfl | rfl <;> rcases hm with h | h | rfl <;> omega
          have hread_pt : ∀ w ∈ pointLogicalWires, t w = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState w := fun w hw => by
            rw [ht_eq]; exact phaseWordState_frame (bankW k) _ _ w (fun hb => hbank_disj_pt w hb hw)
          have hread_x : ECDSAAdd.regValue pointX t = xP.val := by
            have hpx_def : pointX = List.range' 263 256 := rfl
            rw [← hbw_eq_reg, hpx_def, show wireValues (List.range' 263 256) t =
                wireValues (List.range' 263 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) from
              List.map_congr_left (fun w hw => hread_pt w (by simp [pointLogicalWires, pointCorrectionX, hw]))]
            have hp := pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hP) zeroBasisState
            have h1 := congrArg (fun c => c.2.1) hp
            simp only [pointStateCoordinates, fig14PointEncoding] at h1
            have hlt : boolWordToNat (wireValues (List.range' 263 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState)) < ShorECDLP.p := by
              have := pointWrite_valid (WeierstrassCurve.Affine.Point.some hP) zeroBasisState zeroBasisState_valid; exact this.2.2.1
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast_of_lt hlt] at hv; exact hv
          have hread_y : ECDSAAdd.regValue pointY t = yP.val := by
            have hpy_def : pointY = List.range' 580 256 := rfl
            rw [← hbw_eq_reg, hpy_def, show wireValues (List.range' 580 256) t =
                wireValues (List.range' 580 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) from
              List.map_congr_left (fun w hw => hread_pt w (by simp [pointLogicalWires, pointCorrectionYInf, hw]))]
            have hp := pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hP) zeroBasisState
            have h1 := congrArg (fun c => c.2.2) hp
            simp only [pointStateCoordinates, fig14PointEncoding] at h1
            have hlt : boolWordToNat (wireValues (List.range' 580 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState)) < ShorECDLP.p := by
              have := pointWrite_valid (WeierstrassCurve.Affine.Point.some hP) zeroBasisState zeroBasisState_valid; exact this.2.2.2
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast_of_lt hlt] at hv; exact hv
          have hfinal_eq :
              setRegVal pointY (if t (signW k) then (-Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val
                else (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val)
                (setRegVal pointX (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val t) =
              phaseWordState (bankW k) (wireValues (bankW k) t)
                (pointWrite (if t (signW k) then WeierstrassCurve.Affine.Point.some hP - WeierstrassCurve.Affine.Point.some hC else WeierstrassCurve.Affine.Point.some hP + WeierstrassCurve.Affine.Point.some hC) zeroBasisState) := by
            set R := if t (signW k) then WeierstrassCurve.Affine.Point.some hP - WeierstrassCurve.Affine.Point.some hC else WeierstrassCurve.Affine.Point.some hP + WeierstrassCurve.Affine.Point.some hC
            have hR_ns : curve.toAffine.Nonsingular (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC)
                (if t (signW k) then -Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC
                 else Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC) := by
              by_cases hsgn : t (signW k) = true
              · simp only [hsgn, ↓reduceIte]
                have hneg := (curve.toAffine.nonsingular_neg _ _).mpr hnsR
                simpa only [WeierstrassCurve.Affine.negY, curve, curveA, curveB, Nat.cast_zero, zero_mul, sub_zero, hsgn, ↓reduceIte] using hneg
              · simp only [hsgn, ↓reduceIte]
                simpa only [hsgn, ↓reduceIte] using hnsR
            have hR_eq : R = WeierstrassCurve.Affine.Point.some hR_ns := by
              have hny (x y : ShorECDLP.Fp) : curve.toAffine.negY x y = -y := by
                simp [WeierstrassCurve.Affine.negY, curve, curveA, curveB]
              dsimp only [R]
              by_cases hsgn : t (signW k) = true
              · have h1 : -(WeierstrassCurve.Affine.Point.some hP : Point) = WeierstrassCurve.Affine.Point.some hP'_ns := by
                  rw [← hP'_eq, if_pos hsgn]
                have hneg_sum : -(WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC) = WeierstrassCurve.Affine.Point.some hP - WeierstrassCurve.Affine.Point.some hC := by
                  rw [← h1]; abel
                rw [if_pos hsgn, ← hneg_sum, hsum_eq, WeierstrassCurve.Affine.Point.neg_some]
                simp only [WeierstrassCurve.Affine.Point.some.injEq, hny]
                exact ⟨haddX_eq, by rw [haddY_eq, if_pos hsgn, if_pos hsgn]⟩
              · have h1 : (WeierstrassCurve.Affine.Point.some hP : Point) = WeierstrassCurve.Affine.Point.some hP'_ns := by
                  rw [← hP'_eq, if_neg hsgn]
                rw [if_neg hsgn, h1, hsum_eq]
                simp only [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨haddX_eq, by rw [haddY_eq, if_neg hsgn, if_neg hsgn]⟩
            set lhs := setRegVal pointY (if t (signW k) then (-Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val
                else (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val)
                (setRegVal pointX (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val t)
            funext w
            by_cases hwb : w ∈ bankW k
            · have hnot_xy : w ∉ pointX ∧ w ∉ pointY := by
                rw [bankW, List.mem_range'_1] at hwb; rw [pointX, pointY, LowQPeripherals.pointX, LowQPeripherals.pointY, List.mem_range'_1, List.mem_range'_1]
                rcases hk with rfl | rfl <;> omega
              have hlhs_w : lhs w = t w := by
                dsimp only [lhs]
                rw [setRegVal_outside pointY _ _ w hnot_xy.2, setRegVal_outside pointX _ _ w hnot_xy.1]
              have hrhs_w : phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState) w = t w := by
                have hnd_b : (bankW k).Nodup := List.nodup_range'
                have hlen_b : (wireValues (bankW k) t).length = (bankW k).length := List.length_map _
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwb
                have hpw := phaseWordState_word (bankW k) hnd_b (wireValues (bankW k) t) hlen_b (pointWrite R zeroBasisState)
                have hget := congrArg (fun l => l[i]?) hpw
                simp only [wireValues, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hget
                exact hget
              rw [hlhs_w, hrhs_w]
            · rw [phaseWordState_frame (bankW k) _ _ w hwb]
              by_cases hwpt : w ∈ pointLogicalWires
              · -- Inside `pointLogicalWires = pointX ++ pointY ++ [838]`
                have hlhs_valid : Secp256k1ZeroAllowedInputValid (pointWrite (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState) :=
                  pointWrite_valid (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState zeroBasisState_valid
                rw [hR_eq]
                -- Compare on `pointX`, `pointY`, and `838`!
                by_cases hwx : w ∈ pointX
                · have hny : w ∉ pointY := by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hwx; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; omega
                  have hl_x : ECDSAAdd.regValue pointX lhs = (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val := by
                    dsimp only [lhs]; rw [hreg_x_setY, hreg_x_setX _ (ZMod.val_lt _)]
                  have hr_x : ECDSAAdd.regValue pointX (pointWrite (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState) =
                      (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val := by
                    have hpx_def : pointX = List.range' 263 256 := rfl
                    rw [← hbw_eq_reg, hpx_def]
                    have hp := congrArg (fun c => c.2.1) (pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState)
                    simp only [pointStateCoordinates, fig14PointEncoding] at hp
                    have hv := congrArg ZMod.val hp
                    rw [ZMod.val_natCast_of_lt hlhs_valid.2.2.1] at hv; exact hv
                  exact regValue_eq_iff_basis_eq pointX hpx_nd _ _ (hl_x.trans hr_x.symm) w hwx
                · by_cases hwy : w ∈ pointY
                  · have hl_y : ECDSAAdd.regValue pointY lhs =
                        (if t (signW k) then (-Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val
                         else (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val) := by
                      dsimp only [lhs]; rw [hreg_y_setY _ (by split_ifs <;> exact ZMod.val_lt _)]
                    have hr_y : ECDSAAdd.regValue pointY (pointWrite (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState) =
                        (if t (signW k) then (-Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val
                         else (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val) := by
                      have hpy_def : pointY = List.range' 580 256 := rfl
                      rw [← hbw_eq_reg, hpy_def]
                      have hp := congrArg (fun c => c.2.2) (pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState)
                      simp only [pointStateCoordinates, fig14PointEncoding] at hp
                      have hv := congrArg ZMod.val hp
                      rw [ZMod.val_natCast_of_lt hlhs_valid.2.2.2] at hv
                      rw [hv]; split_ifs <;> rfl
                    exact regValue_eq_iff_basis_eq pointY hpy_nd _ _ (hl_y.trans hr_y.symm) w hwy
                  · have hw838 : w = 838 := by
                      simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwpt
                      rcases hwpt with h | h | h
                      · exact absurd h hwx
                      · exact absurd h hwy
                      · exact h
                    subst hw838
                    have hl838 : lhs 838 = false := by
                      dsimp only [lhs]; rw [setRegVal_outside pointY _ _ 838 hwy, setRegVal_outside pointX _ _ 838 hwx]
                      exact hcl 838 (by decide) (by decide) (by decide)
                    have hr838 : pointWrite (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState 838 = false := by
                      have hp := congrArg (fun c => c.1) (pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState)
                      simp only [pointStateCoordinates, fig14PointEncoding] at hp; exact hp
                    rw [hl838, hr838]
              · have hnx : w ∉ pointX := fun hm => hwpt (by simp only [pointLogicalWires, pointCorrectionX, List.mem_append]; exact Or.inl hm)
                have hny : w ∉ pointY := fun hm => hwpt (by simp only [pointLogicalWires, pointCorrectionYInf, List.mem_append]; exact Or.inr (Or.inl hm))
                dsimp only [lhs]; rw [setRegVal_outside pointY _ _ w hny, setRegVal_outside pointX _ _ w hnx]
                rw [ht_eq, phaseWordState_frame (bankW k) _ _ w hwb, pointWrite_frame _ _ _ hwpt, pointWrite_frame _ _ _ hwpt]
          have hX1_val_eq : (((xC - xP).val : ECDSAAdd.Fp)).val = (xC - xP).val :=
            ZMod.val_natCast_of_lt (ZMod.val_lt _)
          have hX2_val_eq : (((xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val : ECDSAAdd.Fp)).val =
              (xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val :=
            ZMod.val_natCast_of_lt (ZMod.val_lt _)
          exact ⟨ht_eq, hC_eq, hread_x, hread_y, hyP_nz, hX1_pos, hX2_pos, hyR_nz,
            hX1_val_eq.symm ▸ henv.1, hX2_val_eq.symm ▸ henv.2,
            hco_inst.1, hco_inst.2.1, hco_inst.2.2.1, hco_inst.2.2.2.1, hco_inst.2.2.2.2.1, hco_inst.2.2.2.2.2, hfinal_eq⟩
    -- Now compose all 15 stages cleanly by tracking the exact `(pointX, pointY)` pair!
    let V0 (t : BasisState) : Prop :=
      GoodDet1355 k coeffs Q t ∧
      GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k01 h) (clVecVal k2 h) (clVecVal k02 h) t
    let s1 := s0 + compileProgLen (lowQCondNegY (signW k))
    let s2 := s1 + loadRSubLen k lowQXRSub
    let s3 := s2 + loadRSubLen k lowQYRSub
    let s4 := s3 + yBlindDivPreLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s5 := s4 + compileProgLen pmDivPhys
    let s6 := s5 + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s7 := s6 + compileProgLen lowQSquare
    let s8 := s7 + loadRSubLen k lowQXRSub
    let s9 := s8 + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s10 := s9 + compileProgLen pmMulPhys
    let s11 := s10 + yBlindMulPostLen ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s12 := s11 + loadRSubLen k lowQXRSub
    let s13 := s12 + loadRSubLen k lowQYRSub
    let s14 := s13 + (fixupBackend k hk).fin
    let s15 := s14 + compileProgLen (lowQCondNegY (signW k))
    -- Helper: extract algebraic register values from `t`!
    let xC_of (t : BasisState) : ECDSAAdd.Fp :=
      (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) : ECDSAAdd.Fp)
    let yC_of (t : BasisState) : ECDSAAdd.Fp :=
      (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)) : ECDSAAdd.Fp)
    let txC_of (t : BasisState) : ECDSAAdd.Fp :=
      (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)) : ECDSAAdd.Fp)
    let xP_of (t : BasisState) : ECDSAAdd.Fp := (ECDSAAdd.regValue pointX t : ECDSAAdd.Fp)
    let yP_of (t : BasisState) : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
    let yP'_of (t : BasisState) : ECDSAAdd.Fp := if t (signW k) then -(yP_of t) else yP_of t
    let X1_of (t : BasisState) : ECDSAAdd.Fp := xC_of t - xP_of t
    let Y1_of (t : BasisState) : ECDSAAdd.Fp := yC_of t - yP'_of t
    let lam_of (t : BasisState) : ECDSAAdd.Fp := Y1_of t / X1_of t
    let X2_of (t : BasisState) : ECDSAAdd.Fp := txC_of t - (X1_of t + lam_of t * lam_of t)
    let xR_of (t : BasisState) : ECDSAAdd.Fp := xC_of t - X2_of t
    let negYR_of (t : BasisState) : ECDSAAdd.Fp := yC_of t - lam_of t * X2_of t
    let yFinal_of (t : BasisState) : ECDSAAdd.Fp := if t (signW k) then negYR_of t else -(negYR_of t)
    -- Algebraic bridge: on `V0 t`, all `*_of t` equal the Secp256k1 formulas!
    have hAlg (t : BasisState) (hv : V0 t) :
        ∃ (xP yP xC yC : ShorECDLP.Fp) (hP : curve.toAffine.Nonsingular xP yP) (hC : curve.toAffine.Nonsingular xC yC),
          let yP' : ShorECDLP.Fp := if t (signW k) then -yP else yP
          xP_of t = (xP.val : ECDSAAdd.Fp) ∧ yP_of t = (yP.val : ECDSAAdd.Fp) ∧
          xC_of t = (xC.val : ECDSAAdd.Fp) ∧ yC_of t = (yC.val : ECDSAAdd.Fp) ∧
          txC_of t = ((3 * xC).val : ECDSAAdd.Fp) ∧
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) = xC.val) ∧
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)) = yC.val) ∧
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)) = (3 * xC).val) ∧
          yP'_of t = (yP'.val : ECDSAAdd.Fp) ∧
          X1_of t = ((xC - xP).val : ECDSAAdd.Fp) ∧
          Y1_of t = ((yC - yP').val : ECDSAAdd.Fp) ∧
          X2_of t = ((xC - Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp) ∧
          xR_of t = ((Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp) ∧
          negYR_of t = ((-Secp256k1.genericY xP yP' xC yC).val : ECDSAAdd.Fp) ∧
          yFinal_of t = ((if t (signW k) then (-Secp256k1.genericY xP yP' xC yC).val else (Secp256k1.genericY xP yP' xC yC).val) : ECDSAAdd.Fp) ∧
          0 < (X1_of t).val ∧ 0 < (X2_of t).val ∧ 0 < (yP_of t).val ∧ 0 < (negYR_of t).val ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (X1_of t).val) ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (X2_of t).val) ∧
          ((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t) ≠ 0 ∧
          ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t) ≠ 0 ∧
          GoodYBlindDivPre ybFK ybFW pointX (clVecVal k1 h) (clVecVal k01 h) (Y1_of t).val (setRegVal pointX (X1_of t).val t) ∧
          GoodPMDivWalk pmCK pmFK pmFW (oddLiftNat (X1_of t).val) ((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t) ∧
          GoodPMMulWalk pmCK pmFK pmFW (oddLiftNat (X2_of t).val)
            (if (X2_of t).val % 2 = 0 then -((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t) else ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t)) ∧
          GoodYBlindMulPost ybFK ybFW pointX (clVecVal k2 h) (clVecVal k02 h)
            (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) (setRegVal pointX (X2_of t).val t) ∧
          setRegVal pointY (yFinal_of t).val (setRegVal pointX (xR_of t).val t) =
            phaseWordState (bankW k) (wireValues (bankW k) t)
              (pointWrite (if t (signW k) then WeierstrassCurve.Affine.Point.some hP - WeierstrassCurve.Affine.Point.some hC else WeierstrassCurve.Affine.Point.some hP + WeierstrassCurve.Affine.Point.some hC) zeroBasisState) ∧
          t = phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) ∧
          constantPoint Q (coeffs (rows1355 k (tableAddressValue (bitsW k) t))) = WeierstrassCurve.Affine.Point.some hC := by
      obtain ⟨xP, yP, xC, yC, hP, hC, ht_eq, hC_eq, hrx, hry, hyP_nz, hX1_pos, hX2_pos, hyR_nz,
        he1, he2, hc1, hc2, hgb1, hgp1, hgp2, hgb2, hfin⟩ := hExtract t hv.1 hv.2
      refine ⟨xP, yP, xC, yC, hP, hC, ?_⟩
      have hrxC := read_field_word coeffs Q (tableAddressValue (bitsW k) t) .x xC yC hC hC_eq
      have hryC := read_field_word coeffs Q (tableAddressValue (bitsW k) t) .y xC yC hC hC_eq
      have hrtxC := read_field_word coeffs Q (tableAddressValue (bitsW k) t) .tripleX xC yC hC hC_eq
      -- Since `ECDSAAdd.p = ShorECDLP.p` definitionally (`rfl`), `ECDSAAdd.Fp` and `ShorECDLP.Fp` are identical!
      have hFp_eq : ∀ z : ShorECDLP.Fp, ((z.val : Nat) : ECDSAAdd.Fp) = z := fun z => ZMod.natCast_zmod_val z
      have hxP' : xP_of t = xP := by simp only [xP_of, hrx, hFp_eq]
      have hyP' : yP_of t = yP := by simp only [yP_of, hry, hFp_eq]
      have hxC' : xC_of t = xC := by simp only [xC_of, read, hrxC, hFp_eq]
      have hyC' : yC_of t = yC := by simp only [yC_of, read, hryC, hFp_eq]
      have htxC' : txC_of t = ((3 : ShorECDLP.Fp) * xC : ShorECDLP.Fp) := by
        simp only [txC_of, read, hrtxC]; exact hFp_eq (3 * xC)
      have hyP'' : yP'_of t = (if t (signW k) then -yP else yP) := by simp only [yP'_of, hyP']
      have hX1' : X1_of t = xC - xP := by simp only [X1_of, hxC', hxP']
      have hY1' : Y1_of t = yC - (if t (signW k) then -yP else yP) := by simp only [Y1_of, hyC', hyP'']
      have hX1_ne : xC - xP ≠ 0 := fun h0 => by
        have := hX1_pos; rw [h0, ZMod.val_zero, Nat.cast_zero, ZMod.val_zero] at this; omega
      have hlam' : lam_of t = Secp256k1.genericSlope xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [lam_of, hY1', hX1', Secp256k1.genericSlope, Secp256k1.genericNumerator, Secp256k1.genericDenominator, div_eq_mul_inv]
        have hne : xP - xC ≠ 0 := fun h0 => hX1_ne (by linear_combination -h0)
        field_simp [hX1_ne, hne]; ring
      have hX2' : X2_of t = xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [X2_of, htxC', hX1', hlam', Secp256k1.genericX]; ring
      have hxR' : xR_of t = Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [xR_of, hxC', hX2']; ring
      have hnegYR' : negYR_of t = -Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [negYR_of, hyC', hlam', hX2', Secp256k1.genericY]
        have hmul : Secp256k1.genericSlope xP (if t (signW k) then -yP else yP) xC yC * (xC - xP) =
            yC - (if t (signW k) then -yP else yP) := by
          rw [← hlam']; dsimp only [lam_of]; rw [hY1', hX1', div_mul_cancel₀ _ hX1_ne]
        linear_combination -hmul
      have hyFin' : yFinal_of t = if t (signW k) then -Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC
          else Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [yFinal_of, hnegYR']; split_ifs <;> ring
      have hyP_pos : 0 < (yP_of t).val := by
        rw [hyP']; exact Nat.pos_of_ne_zero (fun h0 => hyP_nz ((ZMod.val_eq_zero _).mp h0))
      have hnyR_pos : 0 < (negYR_of t).val := by
        rw [hnegYR']; exact Nat.pos_of_ne_zero (fun h0 => hyR_nz (neg_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
      have hX1_val : (X1_of t).val = ((xC - xP).val : ECDSAAdd.Fp).val := by rw [hX1', hFp_eq]
      have hX2_val : (X2_of t).val = ((xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val : ECDSAAdd.Fp).val := by rw [hX2', hFp_eq]
      have hX1_eq : X1_of t = ((xC - xP).val : ECDSAAdd.Fp) := by rw [hX1', hFp_eq]
      have hY1_eq : Y1_of t = ((yC - (if t (signW k) then -yP else yP)).val : ECDSAAdd.Fp) := by rw [hY1', hFp_eq]
      have hX2_eq : X2_of t = ((xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val : ECDSAAdd.Fp) := by rw [hX2', hFp_eq]
      have hlam_eq : lam_of t = ((yC - (if t (signW k) then -yP else yP)).val : ECDSAAdd.Fp) / ((xC - xP).val : ECDSAAdd.Fp) := by
        simp only [lam_of, hY1_eq, hX1_eq]
      refine ⟨hxP'.trans (hFp_eq xP).symm, hyP'.trans (hFp_eq yP).symm,
        hxC'.trans (hFp_eq xC).symm, hyC'.trans (hFp_eq yC).symm, htxC'.trans (hFp_eq _).symm,
        hrxC, hryC, hrtxC, hyP''.trans (hFp_eq _).symm, hX1_eq, hY1_eq, hX2_eq,
        hxR'.trans (hFp_eq _).symm, hnegYR'.trans (hFp_eq _).symm,
        by rw [hyFin']; split_ifs <;> exact (hFp_eq _).symm,
        by rw [hX1_val]; exact hX1_pos, by rw [hX2_val]; exact hX2_pos, hyP_pos, hnyR_pos,
        by rw [hX1_val]; exact he1, by rw [hX2_val]; exact he2,
        by rw [hX1_eq, hY1_eq]; exact hc1, by rw [hlam_eq]; exact hc2,
        by rw [hX1_eq, hY1_eq]; exact hgb1, by rw [hX1_eq, hlam_eq]; exact hgp1,
        by rw [hX2_eq, hlam_eq]; exact hgp2, by rw [hX2_eq, hlam_eq]; exact hgb2,
        by rw [hxR', hyFin']; simpa [apply_ite ZMod.val] using hfin, ht_eq, hC_eq⟩
    -- Helper: `(A + p - B) % p = (A - B).val` for `A, B : ECDSAAdd.Fp`
    have hsub_mod (A B : ECDSAAdd.Fp) : (A.val + ECDSAAdd.p - B.val) % ECDSAAdd.p = (A - B).val := by
      have hcast : ((A.val + ECDSAAdd.p - B.val : Nat) : ECDSAAdd.Fp) = A - B := by
        rw [Nat.cast_sub (by have := B.val_lt; omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [← hcast, ZMod.val_natCast]
    have hmul_sub_mod (kVal : Nat) (A B : ECDSAAdd.Fp) :
        (A.val * kVal + ECDSAAdd.p - B.val) % ECDSAAdd.p = ((kVal : ECDSAAdd.Fp) * A - B).val := by
      have hcast : ((A.val * kVal + ECDSAAdd.p - B.val : Nat) : ECDSAAdd.Fp) = (kVal : ECDSAAdd.Fp) * A - B := by
        rw [Nat.cast_sub (by have := B.val_lt; omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [← hcast, ZMod.val_natCast]
    -- Helper: `CleanOutside1355` implies all `yb` wires are clean!
    have hyb_clean (t : BasisState) (hcl : CleanOutside1355 t) :
        t qWire = false ∧ t yWire = false ∧ t ybCl0 = false ∧ t ybCl1 = false ∧
        t ybCout = false ∧ t ybCin = false ∧ t ybZpad = false ∧
        (∀ w ∈ ybTmp, t w = false) ∧ (∀ w ∈ ybCarry, t w = false) :=
      ⟨(cleanOutside_qy hcl).1, (cleanOutside_qy hcl).2,
       cleanOutside_cleanPool823 hcl _ (List.getElem_mem _),
       cleanOutside_cleanPool823 hcl _ (List.getElem_mem _),
       cleanOutside_cleanPool823 hcl _ (List.getElem_mem _),
       cleanOutside_cleanPool823 hcl _ (List.getElem_mem _),
       cleanOutside_cleanPool823 hcl _ (List.getElem_mem _),
       fun w hw => cleanOutside_cleanPool823 hcl w (List.mem_of_mem_take hw),
       fun w hw => cleanOutside_cleanPool823 hcl w (slice_mem cleanPool823 256 256 hw)⟩
    -- Build the 15-stage `CatHistSim` chain!
    -- Helper macro for updating `(pointX, pointY)` from `t`:
    let stXY (vx vy : Nat) (t : BasisState) : BasisState := setRegVal pointY vy (setRegVal pointX vx t)
    have hstXY_cl (vx vy : Nat) (t : BasisState) (hcl : CleanOutside1355 t) : CleanOutside1355 (stXY vx vy t) :=
      hpy_out vy _ (hpx_out vx t hcl)
    have hstXY_bits (vx vy : Nat) (t : BasisState) : tableAddressValue (bitsW k) (stXY vx vy t) = tableAddressValue (bitsW k) t := by
      dsimp only [stXY]; rw [hpy_bits, hpx_bits]
    have hstXY_sign (vx vy : Nat) (t : BasisState) : stXY vx vy t (signW k) = t (signW k) := by
      dsimp only [stXY]; rw [hpy_sign, hpx_sign]
    have hstXY_setX (vx vy vx' : Nat) (t : BasisState) : setRegVal pointX vx' (stXY vx vy t) = stXY vx' vy t := by
      dsimp only [stXY]; rw [← hpx_py_comm, setRegVal_setRegVal pointX hpx_nd]
    have hstXY_setY (vx vy vy' : Nat) (t : BasisState) : setRegVal pointY vy' (stXY vx vy t) = stXY vx vy' t := by
      dsimp only [stXY]; rw [setRegVal_setRegVal pointY hpy_nd]
    have hstXY_regX (vx vy : Nat) (hvx : vx < ECDSAAdd.p) (t : BasisState) : ECDSAAdd.regValue pointX (stXY vx vy t) = vx := by
      dsimp only [stXY]; rw [hreg_x_setY, hreg_x_setX vx hvx]
    have hstXY_regY (vx vy : Nat) (hvy : vy < ECDSAAdd.p) (t : BasisState) : ECDSAAdd.regValue pointY (stXY vx vy t) = vy := by
      dsimp only [stXY]; rw [hreg_y_setY vy hvy]
    have hsetX_eq_stXY (vx : Nat) (t : BasisState) (hy : ECDSAAdd.regValue pointY t < ECDSAAdd.p) :
        setRegVal pointX vx t = stXY vx (ECDSAAdd.regValue pointY t) t := by
      dsimp only [stXY]; funext w
      by_cases hwy : w ∈ pointY
      · have hwx : w ∉ pointX := by rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hwy; rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; omega
        rw [setRegVal_outside pointX vx t w hwx]
        have h1 := setRegVal_regValue pointY hpy_nd (ECDSAAdd.regValue pointY t) (setRegVal pointX vx t)
        rw [pointY_len, Nat.mod_eq_of_lt (hy.trans p_lt_two256)] at h1
        exact (regValue_eq_iff_basis_eq pointY hpy_nd _ _ h1 w hwy).symm
      · rw [setRegVal_outside pointY _ _ w hwy]
    have hsetY_eq_stXY (vy : Nat) (t : BasisState) (hx : ECDSAAdd.regValue pointX t < ECDSAAdd.p) :
        setRegVal pointY vy t = stXY (ECDSAAdd.regValue pointX t) vy t := by
      dsimp only [stXY]; funext w
      by_cases hwx : w ∈ pointX
      · have hwy : w ∉ pointY := by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hwx; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; omega
        rw [setRegVal_outside pointY vy t w hwy, setRegVal_outside pointY vy _ w hwy]
        have h1 := setRegVal_regValue pointX hpx_nd (ECDSAAdd.regValue pointX t) t
        rw [pointX_len, Nat.mod_eq_of_lt (hx.trans p_lt_two256)] at h1
        exact (regValue_eq_iff_basis_eq pointX hpx_nd _ _ h1 w hwx).symm
      · by_cases hwy : w ∈ pointY
        · exact (setRegVal_mem_indep pointY vy _ t w hwy).symm
        · rw [setRegVal_outside pointY vy t w hwy, setRegVal_outside pointY vy _ w hwy, setRegVal_outside pointX _ t w hwx]
    -- Phase helpers for the 5 measured-clear blocks!
    let ph1 (s' : Nat) (hs' : s2 ≤ s') (h' : Fin s' → Bool) (t : BasisState) : Bool :=
      portParity1355 (clearPorts256 k .x) ((loadRSubRefs k lowQXRSub s1 s' (by omega)).map h') read (tableAddressValue (bitsW k) t)
    let ph2 (s' : Nat) (hs' : s3 ≤ s') (h' : Fin s' → Bool) (t : BasisState) : Bool :=
      portParity1355 (clearPorts256 k .y) ((loadRSubRefs k lowQYRSub s2 s' (by omega)).map h') read (tableAddressValue (bitsW k) t)
    let ph3 (s' : Nat) (hs' : s8 ≤ s') (h' : Fin s' → Bool) (t : BasisState) : Bool :=
      portParity1355 (clearPorts256 k .tripleX) ((loadRSubRefs k lowQXRSub s7 s' (by omega)).map h') read (tableAddressValue (bitsW k) t)
    let ph4 (s' : Nat) (hs' : s12 ≤ s') (h' : Fin s' → Bool) (t : BasisState) : Bool :=
      portParity1355 (clearPorts256 k .x) ((loadRSubRefs k lowQXRSub s11 s' (by omega)).map h') read (tableAddressValue (bitsW k) t)
    let ph5 (s' : Nat) (hs' : s13 ≤ s') (h' : Fin s' → Bool) (t : BasisState) : Bool :=
      portParity1355 (clearPorts256 k .y) ((loadRSubRefs k lowQYRSub s12 s' (by omega)).map h') read (tableAddressValue (bitsW k) t)
    -- Stage 1: pre-sign `(xP, yP')`
    have hS1 : CatHistSim yWire read (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s0) h
        (fun _ => True) (fun _ t => V0 t) (fun _ t => stXY (xP_of t).val (yP'_of t).val t) (fun _ _ => false) :=
      (hnegY_sim s0 h).weaken (fun _ _ _ => trivial)
        (fun _ t _ hv => by
          obtain ⟨xP, yP, _, _, _, _, _, _, _, hry, hyP_nz, _⟩ := hExtract t hv.1 hv.2
          exact ⟨hv.1.1, hry ▸ Nat.pos_of_ne_zero (fun h0 => hyP_nz ((ZMod.val_eq_zero _).mp h0)), hry ▸ ZMod.val_lt _⟩)
        (fun _ t _ _ hv => by
          obtain ⟨xP, yP, _, _, _, _, _, _, hrx, hry, _⟩ := hExtract t hv.1 hv.2
          refine ⟨?_, rfl⟩
          have hx_lt : ECDSAAdd.regValue pointX t < ECDSAAdd.p := by rw [hrx]; exact ZMod.val_lt _
          rw [hsetY_eq_stXY _ t hx_lt]
          have hx_eq : ECDSAAdd.regValue pointX t = (xP_of t).val := by
            dsimp only [xP_of]; rw [ZMod.val_natCast_of_lt hx_lt]
          have hy_eq : (if t (signW k) then (-(ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val else (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp).val) = (yP'_of t).val := by
            dsimp only [yP'_of, yP_of]; split_ifs <;> rfl
          rw [hx_eq, hy_eq])
    have hr_congr {rsubProg : ECDSAAdd.Program} {s e1 e2 : Nat}
        (he1 : s + loadRSubLen k rsubProg ≤ e1) (he2 : e1 ≤ e2)
        (h1 : Fin e1 → Bool) (h2 : Fin e2 → Bool)
        (hpr : ∀ j : Fin e1, h2 (Fin.castLE he2 j) = h1 j) :
        (loadRSubRefs k rsubProg s e1 he1).map h1 =
        (loadRSubRefs k rsubProg s e2 (he1.trans he2)).map h2 := by
      simp only [loadRSubRefs, List.map_append, List.map_ofFn, Function.comp_def]
      apply congrArg₂ List.append
      · apply congrArg₂ List.append
        · apply congrArg List.ofFn; funext i; exact (hpr ⟨s + ss2Fin k + i.val, by unfold loadRSubLen at he1; omega⟩).symm
        · apply congrArg List.ofFn; funext i; exact (hpr ⟨s + ss2Fin k + 588 + ss3Fin k + i.val, by unfold loadRSubLen at he1; omega⟩).symm
      · apply congrArg List.ofFn; funext i; exact (hpr ⟨s + ss2Fin k + 588 + ss3Fin k + 420 + compileProgLen rsubProg + i.val, by unfold loadRSubLen at he1; omega⟩).symm
    have hloadX (f : PointField) (s' : Nat) (h' : Fin s' → Bool) :
        CatHistSim yWire read (loadRSubClear256 hk f lowQXRSub s') h'
          (fun _ => True)
          (fun _ t =>
            CleanOutside1355 t ∧
            ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
            boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), f, i⟩)) < ECDSAAdd.p)
          (fun _ t =>
            let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), f, i⟩))
            setRegVal pointX ((A + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) t)
          (fun h'' t =>
            portParity1355 (clearPorts256 k f)
              ((loadRSubRefs k lowQXRSub s' (s' + loadRSubLen k lowQXRSub) (le_refl _)).map h'')
              read (tableAddressValue (bitsW k) t)) :=
      loadRSubClear256_sim hk f false s' read h'
    have hloadY (f : PointField) (s' : Nat) (h' : Fin s' → Bool) :
        CatHistSim yWire read (loadRSubClear256 hk f lowQYRSub s') h'
          (fun _ => True)
          (fun _ t =>
            CleanOutside1355 t ∧
            ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧
            boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), f, i⟩)) < ECDSAAdd.p)
          (fun _ t =>
            let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), f, i⟩))
            setRegVal pointY ((A + ECDSAAdd.p - ECDSAAdd.regValue pointY t) % ECDSAAdd.p) t)
          (fun h'' t =>
            portParity1355 (clearPorts256 k f)
              ((loadRSubRefs k lowQYRSub s' (s' + loadRSubLen k lowQYRSub) (le_refl _)).map h'')
              read (tableAddressValue (bitsW k) t)) :=
      loadRSubClear256_sim hk f true s' read h'
    -- Stage 2: `loadRSubClear256 .x lowQXRSub` -> `(X1, yP')`, phase = `port1`
    have hS2 := CatHistSim.seq hS1
      (fun h1 _ _ => hloadX .x s1 h1)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (yP'_of t).val t)
      (Pout := ph1 s2 (le_refl _))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        refine ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.1]; exact ZMod.val_lt _⟩)
      (fun h1 h2 t _ _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hA : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (xP_of t).val (yP'_of t).val t)), .x, i⟩)) = (xC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.1, ha.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨?_, by dsimp only [ph1]; rw [hstXY_bits]; exact Bool.false_xor _⟩
        dsimp only
        rw [hstXY_setX, hA, hstXY_regX _ _ (ZMod.val_lt _), hsub_mod])
    -- Stage 3: `loadRSubClear256 .y lowQYRSub` -> `(X1, Y1)`, phase = `port1 ^^ port2`
    have hS3 := CatHistSim.seq hS2
      (fun h2 _ _ => hloadY .y s2 h2)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (Y1_of t).val t)
      (Pout := fun h3 t => ph1 s3 (by omega) h3 t ^^ ph2 s3 (le_refl _) h3 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        refine ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.2.1]; exact ZMod.val_lt _⟩)
      (fun h2 h3 t _ hpr23 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hA : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X1_of t).val (yP'_of t).val t)), .y, i⟩)) = (yC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.1, ha.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hA, hstXY_regY _ _ (ZMod.val_lt _), hsub_mod]
        · dsimp only [ph1, ph2]; rw [hstXY_bits, hr_congr (le_refl _) (by omega) h2 h3 hpr23])
    -- Stage 4: `yBlindDivPre (k1, k01)` -> `(X1, k1 * X1 - Y1)`
    have hS4 := CatHistSim.seq hS3
      (fun h3 hpr03 _ => yBlindDivPre_sim qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry
        ybCout ybCin ybZpad (by decide) (by decide) (by decide) pointX_len ybTmp_len pointY_len ybCarry_len yb_nodup
        (castVec (by omega) k1) (castVec (by omega) k01) read h3
        (by rw [clVecVal_castVec _ k1 h h3 hpr03]; exact hk1_lt)
        (by rw [clVecVal_castVec _ k01 h h3 hpr03]; exact hk01_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val) t)
      (Pout := fun h4 t => ph1 s4 (by omega) h4 t ^^ ph2 s4 (by omega) h4 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h3 _ t hpr03 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, hgb1, _, _, _, _, _, _⟩ := hAlg t hv
        have hcl' := hyb_clean _ (hstXY_cl (X1_of t).val (Y1_of t).val t hv.1.1)
        refine ⟨hcl'.1, hcl'.2.1, hcl'.2.2.1, hcl'.2.2.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1,
          hcl'.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _, ?_⟩
        rw [clVecVal_castVec _ k1 h h3 hpr03, clVecVal_castVec _ k01 h h3 hpr03, hstXY_regY _ _ (ZMod.val_lt _)]
        have hgc_eq : GoodYBlindDivPre ybFK ybFW pointX (clVecVal k1 h) (clVecVal k01 h) (Y1_of t).val (stXY (X1_of t).val (Y1_of t).val t) ↔
            GoodYBlindDivPre ybFK ybFW pointX (clVecVal k1 h) (clVecVal k01 h) (Y1_of t).val (setRegVal pointX (X1_of t).val t) := by
          unfold GoodYBlindDivPre; dsimp only
          have hx_eq : ECDSAAdd.regValue pointX (stXY (X1_of t).val (Y1_of t).val t) = ECDSAAdd.regValue pointX (setRegVal pointX (X1_of t).val t) :=
            hreg_x_setY _ _
          have hch_eq : GoodChunks ybFK ybFW (split6_4 pointX) (clVecVal k1 h)
              ((clVecVal k01 h + ECDSAAdd.p - (Y1_of t).val) % ECDSAAdd.p) (stXY (X1_of t).val (Y1_of t).val t) ↔
              GoodChunks ybFK ybFW (split6_4 pointX) (clVecVal k1 h)
              ((clVecVal k01 h + ECDSAAdd.p - (Y1_of t).val) % ECDSAAdd.p) (setRegVal pointX (X1_of t).val t) := by
            have haux : ∀ (l : List (Wire × List Wire)), (∀ ch ∈ l, ∀ w ∈ ch.1 :: ch.2, w ∉ pointY) →
                ∀ bVal yVal, GoodChunks ybFK ybFW l bVal yVal (setRegVal pointY (Y1_of t).val (setRegVal pointX (X1_of t).val t)) ↔
                  GoodChunks ybFK ybFW l bVal yVal (setRegVal pointX (X1_of t).val t) := by
              intro l; induction l with
              | nil => intros; simp only [GoodChunks]
              | cons ch tl ih =>
                intro hdisj bVal yVal
                have hm := msbVal_congr (ch.1 :: ch.2)
                  (setRegVal pointY (Y1_of t).val (setRegVal pointX (X1_of t).val t))
                  (setRegVal pointX (X1_of t).val t)
                  (fun w hw => setRegVal_outside pointY (Y1_of t).val (setRegVal pointX (X1_of t).val t) w (hdisj ch List.mem_cons_self w hw))
                simp only [GoodChunks, hm]; exact and_congr_right (fun _ => ih (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) _ _)
            exact haux (split6_4 pointX) (fun ch hch w hw hwy => by
              have h1 := (split6_4_chunk_props pointX ch hch).2 w; have h2 := List.count_pos_iff.mpr hw
              have hwx := List.count_pos_iff.mp (show 0 < pointX.count w by omega)
              rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hwx; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hwy; omega) _ _
          rw [hx_eq, hch_eq]
        exact hgc_eq.mpr hgb1)
      (fun h3 h4 t hpr03 hpr34 _ _ hv => by
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _),
              clVecVal_castVec _ k1 h h3 hpr03, hmul_sub_mod]
        · dsimp only [ph1, ph2]; simp only [Bool.xor_false]
          rw [hr_congr (by omega) (by omega) h3 h4 hpr34, hr_congr (le_refl _) (by omega) h3 h4 hpr34])
    -- Stage 5: `pmDivPhys` -> `(X1, k1 - lam)`
    have hS5 := CatHistSim.seq hS4
      (fun h4 _ _ => compileProgFixed_sim pmDivPhys hdiv_nq hdiv_ny pmDivMulPhys_physical.1 s4 read h4
        (fun st => CleanOutside1355 st ∧ 0 < ECDSAAdd.regValue pointX st ∧ ECDSAAdd.regValue pointX st < ECDSAAdd.p ∧
          0 < ECDSAAdd.regValue pointY st ∧ ECDSAAdd.regValue pointY st < ECDSAAdd.p ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (ECDSAAdd.regValue pointX st)) ∧
          GoodPMDivWalk pmCK pmFK pmFW (oddLiftNat (ECDSAAdd.regValue pointX st))
            ((ECDSAAdd.regValue pointY st : ECDSAAdd.Fp) / (ECDSAAdd.regValue pointX st : ECDSAAdd.Fp)))
        (fun st => setRegVal pointY (((ECDSAAdd.regValue pointY st : ECDSAAdd.Fp) / (ECDSAAdd.regValue pointX st : ECDSAAdd.Fp)).val) st)
        (fun st m ⟨hcl, hx0, hxlt, hy0, hylt, he, hp⟩ =>
          pmDivPhys_correct _ _ hx0 hxlt hy0 hylt he hp ⟨false, st⟩ m rfl rfl (cleanOutside_cleanPool823 hcl)))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t).val) t)
      (Pout := fun h5 t => ph1 s5 (by omega) h5 t ^^ ph2 s5 (by omega) h5 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hX1_pos, _, _, _, he1, _, hc1, _, _, hgp1, _, _, _, _, _⟩ := hAlg t hv
        have hcl' := hstXY_cl (X1_of t).val (((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val) t hv.1.1
        have hqy := cleanOutside_qy hcl'
        have hX1_ne : X1_of t ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hX1_pos; omega
        have hY_pos : 0 < ((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val :=
          Nat.pos_of_ne_zero (fun h0 => hc1 ((ZMod.val_eq_zero _).mp h0))
        have hdiv_eq : (((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val : ECDSAAdd.Fp) / ((X1_of t).val : ECDSAAdd.Fp) =
            (clVecVal k1 h : ECDSAAdd.Fp) - lam_of t := by
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp only [lam_of]; field_simp [hX1_ne]
        refine ⟨hqy.1, hqy.2, hcl',
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact hX1_pos,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact hY_pos,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact he1,
          by rw [hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), hdiv_eq]; exact hgp1⟩)
      (fun h4 h5 t _ hpr45 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hX1_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hAlg t hv
        have hX1_ne : X1_of t ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hX1_pos; omega
        have hdiv_eq : (((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val : ECDSAAdd.Fp) / ((X1_of t).val : ECDSAAdd.Fp) =
            (clVecVal k1 h : ECDSAAdd.Fp) - lam_of t := by
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp only [lam_of]; field_simp [hX1_ne]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), hdiv_eq]
        · dsimp only [ph1, ph2]; simp only [Bool.xor_false]
          rw [hr_congr (by omega) (by omega) h4 h5 hpr45, hr_congr (by omega) (by omega) h4 h5 hpr45])
    -- Stage 6: `yBlindExactRSub k1` -> `(X1, lam)`
    have hS6 := CatHistSim.seq hS5
      (fun h5 hpr05 _ => yBlindExactRSub_sim qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len pointY_len ybCarry_len
        (castVec (by omega) k1) hnd_win read h5 (by rw [clVecVal_castVec _ k1 h h5 hpr05]; exact hk1_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (lam_of t).val t)
      (Pout := fun h6 t => ph1 s6 (by omega) h6 t ^^ ph2 s6 (by omega) h6 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        have hcl' := hyb_clean _ (hstXY_cl (X1_of t).val (((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t).val) t hv.1.1)
        exact ⟨hcl'.1, hcl'.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _⟩)
      (fun h5 h6 t hpr05 hpr56 _ _ hv => by
        have hsub : (clVecVal k1 h + ECDSAAdd.p - ((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t).val) % ECDSAAdd.p = (lam_of t).val := by
          have h1 := hsub_mod (clVecVal k1 h : ECDSAAdd.Fp) ((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t)
          rw [ZMod.val_natCast_of_lt hk1_lt] at h1; rw [h1]; exact congrArg ZMod.val (by ring)
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, clVecVal_castVec _ k1 h h5 hpr05, hstXY_regY _ _ (ZMod.val_lt _), hsub]
        · dsimp only [ph1, ph2]; simp only [Bool.xor_false]
          rw [hr_congr (by omega) (by omega) h5 h6 hpr56, hr_congr (by omega) (by omega) h5 h6 hpr56])
    -- Stage 7: `lowQSquare` -> `(X1 + lam^2, lam)`
    have hS7 := CatHistSim.seq hS6 (fun h6 _ _ => hsq_sim s6 h6)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t + lam_of t * lam_of t).val (lam_of t).val t)
      (Pout := fun h7 t => ph1 s7 (by omega) h7 t ^^ ph2 s7 (by omega) h7 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
        by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _⟩)
      (fun h6 h7 t _ hpr67 _ _ hv => by
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setX, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        · dsimp only [ph1, ph2]; simp only [Bool.xor_false]
          rw [hr_congr (by omega) (by omega) h6 h7 hpr67, hr_congr (by omega) (by omega) h6 h7 hpr67])
    -- Stage 8: `loadRSubClear256 .tripleX lowQXRSub` -> `(X2, lam)`, phase = `port1 ^^ port2 ^^ port3`
    have hS8 := CatHistSim.seq hS7 (fun h7 _ _ => hloadX .tripleX s7 h7)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X2_of t).val (lam_of t).val t)
      (Pout := fun h8 t => (ph1 s8 (by omega) h8 t ^^ ph2 s8 (by omega) h8 t) ^^ ph3 s8 (le_refl _) h8 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        refine ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.2.2.1]; exact ZMod.val_lt _⟩)
      (fun h7 h8 t _ hpr78 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hA : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X1_of t + lam_of t * lam_of t).val (lam_of t).val t)), .tripleX, i⟩)) = (txC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setX, hA, hstXY_regX _ _ (ZMod.val_lt _), hsub_mod]
        · dsimp only [ph1, ph2, ph3]; rw [hstXY_bits]
          rw [hr_congr (by omega) (by omega) h7 h8 hpr78, hr_congr (by omega) (by omega) h7 h8 hpr78])
    -- Stage 9: `yBlindExactRSub k2` -> `(X2, k2 - lam)`
    have hS9 := CatHistSim.seq hS8
      (fun h8 hpr08 _ => yBlindExactRSub_sim qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len pointY_len ybCarry_len
        (castVec (by omega) k2) hnd_win read h8 (by rw [clVecVal_castVec _ k2 h h8 hpr08]; exact hk2_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t).val) t)
      (Pout := fun h9 t => (ph1 s9 (by omega) h9 t ^^ ph2 s9 (by omega) h9 t) ^^ ph3 s9 (by omega) h9 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        have hcl' := hyb_clean _ (hstXY_cl (X2_of t).val (lam_of t).val t hv.1.1)
        exact ⟨hcl'.1, hcl'.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _⟩)
      (fun h8 h9 t hpr08 hpr89 _ _ hv => by
        have hsub : (clVecVal k2 h + ECDSAAdd.p - (lam_of t).val) % ECDSAAdd.p = ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t).val := by
          have h1 := hsub_mod (clVecVal k2 h : ECDSAAdd.Fp) (lam_of t)
          rwa [ZMod.val_natCast_of_lt hk2_lt] at h1
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, clVecVal_castVec _ k2 h h8 hpr08, hstXY_regY _ _ (ZMod.val_lt _), hsub]
        · dsimp only [ph1, ph2, ph3]; simp only [Bool.xor_false]
          rw [hr_congr (by omega) (by omega) h8 h9 hpr89, hr_congr (by omega) (by omega) h8 h9 hpr89,
              hr_congr (le_refl _) (by omega) h8 h9 hpr89])
    -- Stage 10: `pmMulPhys` -> `(X2, (k2 - lam) * X2)`
    have hS10 := CatHistSim.seq hS9
      (fun h9 _ _ => compileProgFixed_sim pmMulPhys hmul_nq hmul_ny pmDivMulPhys_physical.2 s9 read h9
        (fun st => CleanOutside1355 st ∧ 0 < ECDSAAdd.regValue pointX st ∧ ECDSAAdd.regValue pointX st < ECDSAAdd.p ∧
          0 < ECDSAAdd.regValue pointY st ∧ ECDSAAdd.regValue pointY st < ECDSAAdd.p ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (ECDSAAdd.regValue pointX st)) ∧
          GoodPMMulWalk pmCK pmFK pmFW (oddLiftNat (ECDSAAdd.regValue pointX st))
            (if ECDSAAdd.regValue pointX st % 2 = 0 then -(ECDSAAdd.regValue pointY st : ECDSAAdd.Fp)
             else (ECDSAAdd.regValue pointY st : ECDSAAdd.Fp)))
        (fun st => setRegVal pointY (((ECDSAAdd.regValue pointY st : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointX st : ECDSAAdd.Fp)).val) st)
        (fun st m ⟨hcl, hx0, hxlt, hy0, hylt, he, hp⟩ =>
          pmMulPhys_correct _ _ hx0 hxlt hy0 hylt he hp ⟨false, st⟩ m rfl rfl (cleanOutside_cleanPool823 hcl)))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) t)
      (Pout := fun h10 t => (ph1 s10 (by omega) h10 t ^^ ph2 s10 (by omega) h10 t) ^^ ph3 s10 (by omega) h10 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, hX2_pos, _, _, _, he2, _, hc2, _, _, hgp2, _, _, _, _⟩ := hAlg t hv
        have hcl' := hstXY_cl (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t).val) t hv.1.1
        have hqy := cleanOutside_qy hcl'
        have hY_pos : 0 < ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t).val :=
          Nat.pos_of_ne_zero (fun h0 => hc2 ((ZMod.val_eq_zero _).mp h0))
        refine ⟨hqy.1, hqy.2, hcl',
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact hX2_pos,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact hY_pos,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact he2,
          by rw [hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val]; exact hgp2⟩)
      (fun h9 h10 t _ hpr910 _ _ hv => by
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          rw [show ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t) * X2_of t =
              (clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t by ring]
        · dsimp only [ph1, ph2, ph3]; simp only [Bool.xor_false]
          rw [hr_congr (by omega) (by omega) h9 h10 hpr910, hr_congr (by omega) (by omega) h9 h10 hpr910,
              hr_congr (by omega) (by omega) h9 h10 hpr910])
    -- Stage 11: `yBlindMulPost (k2, k02)` -> `(X2, lam * X2)`
    have hS11 := CatHistSim.seq hS10
      (fun h10 hpr010 _ => yBlindMulPost_sim qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry
        ybCout ybCin ybZpad (by decide) (by decide) (by decide) pointX_len ybTmp_len pointY_len ybCarry_len yb_nodup
        (castVec (by omega) k2) (castVec (by omega) k02) read h10
        (by rw [clVecVal_castVec _ k2 h h10 hpr010]; exact hk2_lt)
        (by rw [clVecVal_castVec _ k02 h h10 hpr010]; exact hk02_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X2_of t).val (lam_of t * X2_of t).val t)
      (Pout := fun h11 t => (ph1 s11 (by omega) h11 t ^^ ph2 s11 (by omega) h11 t) ^^ ph3 s11 (by omega) h11 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h10 _ t hpr010 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, hgb2, _, _, _⟩ := hAlg t hv
        have hcl' := hyb_clean _ (hstXY_cl (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) t hv.1.1)
        refine ⟨hcl'.1, hcl'.2.1, hcl'.2.2.1, hcl'.2.2.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1,
          hcl'.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _, ?_⟩
        rw [clVecVal_castVec _ k2 h h10 hpr010, clVecVal_castVec _ k02 h h10 hpr010, hstXY_regY _ _ (ZMod.val_lt _)]
        have hgc_eq : GoodYBlindMulPost ybFK ybFW pointX (clVecVal k2 h) (clVecVal k02 h)
              (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val)
              (stXY (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) t) ↔
            GoodYBlindMulPost ybFK ybFW pointX (clVecVal k2 h) (clVecVal k02 h)
              (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val)
              (setRegVal pointX (X2_of t).val t) := by
          unfold GoodYBlindMulPost; dsimp only
          have hch_eq : ∀ (bVal yVal : Nat), GoodChunks ybFK ybFW (split6_4 pointX) bVal yVal
                (setRegVal pointY (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) (setRegVal pointX (X2_of t).val t)) ↔
              GoodChunks ybFK ybFW (split6_4 pointX) bVal yVal (setRegVal pointX (X2_of t).val t) := by
            have haux : ∀ (l : List (Wire × List Wire)), (∀ ch ∈ l, ∀ w ∈ ch.1 :: ch.2, w ∉ pointY) →
                ∀ bVal yVal, GoodChunks ybFK ybFW l bVal yVal
                  (setRegVal pointY (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) (setRegVal pointX (X2_of t).val t)) ↔
                  GoodChunks ybFK ybFW l bVal yVal (setRegVal pointX (X2_of t).val t) := by
              intro l; induction l with
              | nil => intros; simp only [GoodChunks]
              | cons ch tl ih =>
                intro hdisj bVal yVal
                have hm := msbVal_congr (ch.1 :: ch.2)
                  (setRegVal pointY (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) (setRegVal pointX (X2_of t).val t))
                  (setRegVal pointX (X2_of t).val t)
                  (fun w hw => setRegVal_outside pointY (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) (setRegVal pointX (X2_of t).val t) w (hdisj ch List.mem_cons_self w hw))
                simp only [GoodChunks, hm]; exact and_congr_right (fun _ => ih (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) _ _)
            exact haux (split6_4 pointX) (fun ch hch w hw hwy => by
              have h1 := (split6_4_chunk_props pointX ch hch).2 w; have h2 := List.count_pos_iff.mpr hw
              have hwx := List.count_pos_iff.mp (show 0 < pointX.count w by omega)
              rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hwx; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hwy; omega)
          exact and_congr_right (fun _ => hch_eq _ _)
        exact hgc_eq.mpr hgb2)
      (fun h10 h11 t hpr010 hpr1011 _ _ hv => by
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _),
              clVecVal_castVec _ k2 h h10 hpr010, hmul_sub_mod]
          rw [show (clVecVal k2 h : ECDSAAdd.Fp) * X2_of t -
              ((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t) = lam_of t * X2_of t by ring]
        · dsimp only [ph1, ph2, ph3]; simp only [Bool.xor_false]
          rw [hr_congr (by omega) (by omega) h10 h11 hpr1011, hr_congr (by omega) (by omega) h10 h11 hpr1011,
              hr_congr (by omega) (by omega) h10 h11 hpr1011])
    -- Stage 12: `loadRSubClear256 .x lowQXRSub` -> `(xR, lam * X2)`
    have hS12 := CatHistSim.seq hS11 (fun h11 _ _ => hloadX .x s11 h11)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (xR_of t).val (lam_of t * X2_of t).val t)
      (Pout := fun h12 t => ((ph1 s12 (by omega) h12 t ^^ ph2 s12 (by omega) h12 t) ^^ ph3 s12 (by omega) h12 t) ^^ ph4 s12 (le_refl _) h12 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        refine ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.1]; exact ZMod.val_lt _⟩)
      (fun h11 h12 t _ hpr1112 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hA : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X2_of t).val (lam_of t * X2_of t).val t)), .x, i⟩)) = (xC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.1, ha.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setX, hA, hstXY_regX _ _ (ZMod.val_lt _), hsub_mod]
        · dsimp only [ph1, ph2, ph3, ph4]; rw [hstXY_bits]
          rw [hr_congr (by omega) (by omega) h11 h12 hpr1112, hr_congr (by omega) (by omega) h11 h12 hpr1112,
              hr_congr (by omega) (by omega) h11 h12 hpr1112])
    -- Stage 13: `loadRSubClear256 .y lowQYRSub` -> `(xR, -yR)` with all 5 `portParity1355` XORed!
    have hS13 := CatHistSim.seq hS12 (fun h12 _ _ => hloadY .y s12 h12)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (xR_of t).val (negYR_of t).val t)
      (Pout := fun h13 t => (((ph1 s13 (by omega) h13 t ^^ ph2 s13 (by omega) h13 t) ^^ ph3 s13 (by omega) h13 t) ^^ ph4 s13 (by omega) h13 t) ^^ ph5 s13 (le_refl _) h13 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        refine ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.2.1]; exact ZMod.val_lt _⟩)
      (fun h12 h13 t _ hpr1213 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hA : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (xR_of t).val (lam_of t * X2_of t).val t)), .y, i⟩)) = (yC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.1, ha.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hA, hstXY_regY _ _ (ZMod.val_lt _), hsub_mod]
        · dsimp only [ph1, ph2, ph3, ph4, ph5]; rw [hstXY_bits]
          rw [hr_congr (by omega) (by omega) h12 h13 hpr1213, hr_congr (by omega) (by omega) h12 h13 hpr1213,
              hr_congr (by omega) (by omega) h12 h13 hpr1213, hr_congr (le_refl _) (by omega) h12 h13 hpr1213])
    -- Stage 14: `fixupBackend` cancels ALL 5 `portParity1355` phases to `false`!
    let refs : List (Fin s13) :=
      loadRSubRefs k lowQXRSub s1 s13 (by omega) ++
      loadRSubRefs k lowQYRSub s2 s13 (by omega) ++
      loadRSubRefs k lowQXRSub s7 s13 (by omega) ++
      loadRSubRefs k lowQXRSub s11 s13 (by omega) ++
      loadRSubRefs k lowQYRSub s12 s13 (by omega)
    have hrefs_len : refs.length = 6320 := by simp [refs, loadRSubRefs_len]
    have hS14 := CatHistSim.seq hS13 (fun h13 _ _ => hfix_sim s13 refs hrefs_len h13)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (xR_of t).val (negYR_of t).val t)
      (Pout := fun _ _ => false)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => hstXY_cl _ _ t hv.1.1)
      (fun h13 _ t _ _ _ _ hv => by
        refine ⟨rfl, ?_⟩
        dsimp only [ph1, ph2, ph3, ph4, ph5]
        rw [hstXY_bits]
        have hcat : portParity1355 (allClearPorts k) (refs.map h13) read (tableAddressValue (bitsW k) t) =
            ((((portParity1355 (clearPorts256 k .x) ((loadRSubRefs k lowQXRSub s1 s13 (by omega)).map h13) read (tableAddressValue (bitsW k) t) ^^
                portParity1355 (clearPorts256 k .y) ((loadRSubRefs k lowQYRSub s2 s13 (by omega)).map h13) read (tableAddressValue (bitsW k) t)) ^^
                portParity1355 (clearPorts256 k .tripleX) ((loadRSubRefs k lowQXRSub s7 s13 (by omega)).map h13) read (tableAddressValue (bitsW k) t)) ^^
                portParity1355 (clearPorts256 k .x) ((loadRSubRefs k lowQXRSub s11 s13 (by omega)).map h13) read (tableAddressValue (bitsW k) t)) ^^
                portParity1355 (clearPorts256 k .y) ((loadRSubRefs k lowQYRSub s12 s13 (by omega)).map h13) read (tableAddressValue (bitsW k) t)) := by
          unfold allClearPorts refs
          simp only [List.map_append]
          rw [portParity1355_append _ _ _ _ (by simp only [List.length_append, List.length_map, clearPorts256_len, loadRSubRefs_len]),
              portParity1355_append _ _ _ _ (by simp only [List.length_append, List.length_map, clearPorts256_len, loadRSubRefs_len]),
              portParity1355_append _ _ _ _ (by simp only [List.length_append, List.length_map, clearPorts256_len, loadRSubRefs_len]),
              portParity1355_append _ _ _ _ (by simp only [List.length_append, List.length_map, clearPorts256_len, loadRSubRefs_len])]
        rw [hcat, Bool.xor_self])
    -- Stage 15: post-sign `[.X (signW k)] ; lowQCondNegY (signW k) ; [.X (signW k)]` -> `(xR, yFinal)`!
    have hS15_step (h14 : Fin s14 → Bool) :
        CatHistSim yWire read
          (((Straight.gate (n := 2 ^ k) (start := s14) (.literal (.X (signW k))) .done).append
            (compileProgFixed (lowQCondNegY (signW k)) s14)).append
            (.gate (.literal (.X (signW k))) .done)) h14
          (fun _ => True)
          (fun _ st => CleanOutside1355 st ∧ 0 < ECDSAAdd.regValue pointY st ∧ ECDSAAdd.regValue pointY st < ECDSAAdd.p)
          (fun _ st =>
            let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY st : ECDSAAdd.Fp)
            setRegVal pointY (if st (signW k) then Y.val else (-Y).val) st)
          (fun _ _ => false) := by
      have hsy_ne : yWire ∉ gateWires (.X (signW k)) := by
        simp only [gateWires, List.mem_singleton, yWire, signW]
        intro he; change (1 : Nat) = 855 + k at he; rcases hk with rfl | rfl <;> omega
      have hX1 := CatHistSim.ofLitGate yWire (.X (signW k)) hsy_ne read h14
        (fun st => upd st (signW k) (!st (signW k))) (fun _ => false) (fun _ => True)
        (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul])
      have h12 := CatHistSim.seq hX1 (fun h14' _ _ => hnegY_sim s14 h14')
        (Hout := fun _ => True)
        (Vout := fun _ st => CleanOutside1355 st ∧ 0 < ECDSAAdd.regValue pointY st ∧ ECDSAAdd.regValue pointY st < ECDSAAdd.p)
        (Fout := fun _ st =>
          let st1 := upd st (signW k) (!st (signW k))
          let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY st1 : ECDSAAdd.Fp)
          setRegVal pointY (if st1 (signW k) then (-Y).val else Y.val) st1)
        (Pout := fun _ _ => false)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
        (fun _ _ st _ _ _ ⟨hcl, hy0, hylt⟩ => by
          have hcl' : CleanOutside1355 (upd st (signW k) (!st (signW k))) := fun w h1 h2 h3 => by
            rw [upd, if_neg (fun e => h3 (by subst e; exact hsign))]; exact hcl w h1 h2 h3
          have hry' : ECDSAAdd.regValue pointY (upd st (signW k) (!st (signW k))) = ECDSAAdd.regValue pointY st :=
            ECDSAAdd.Arithmetic.regValue_congr pointY _ _ (fun w hw => by
              rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw
              rw [upd, if_neg (fun he => by subst he; dsimp only [signW] at hw; rcases hk with rfl | rfl <;> omega)])
          exact ⟨hcl', hry'.symm ▸ hy0, hry'.symm ▸ hylt⟩)
        (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
      refine CatHistSim.seq h12 (fun h15 _ _ => CatHistSim.ofLitGate yWire (.X (signW k)) hsy_ne read h15
          (fun st => upd st (signW k) (!st (signW k))) (fun _ => false) (fun _ => True)
          (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
        (Pout := fun _ _ => false)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
        (fun _ _ st _ _ _ _ _ => ?_)
      have hry' : ECDSAAdd.regValue pointY (upd st (signW k) (!st (signW k))) = ECDSAAdd.regValue pointY st :=
        ECDSAAdd.Arithmetic.regValue_congr pointY _ _ (fun w hw => by
          rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw
          rw [upd, if_neg (fun he => by subst he; dsimp only [signW] at hw; rcases hk with rfl | rfl <;> omega)])
      have hsn_ny : signW k ∉ pointY := by
        rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; simp only [signW]; rcases hk with rfl | rfl <;> omega
      refine ⟨?_, rfl⟩
      dsimp only
      rw [hry']
      have hst1_s : upd st (signW k) (!st (signW k)) (signW k) = !st (signW k) := by simp [upd]
      rw [hst1_s]
      funext w
      by_cases hws : w = signW k
      · subst hws
        rw [upd, if_pos rfl, setRegVal_outside pointY _ _ (signW k) hsn_ny, hst1_s, Bool.not_not,
          setRegVal_outside pointY _ st (signW k) hsn_ny]
      · rw [upd, if_neg hws]
        by_cases hwy : w ∈ pointY
        · cases st (signW k) <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
            exact setRegVal_mem_indep pointY _ _ st w hwy
        · rw [setRegVal_outside pointY _ _ w hwy, setRegVal_outside pointY _ st w hwy, upd, if_neg hws]
    unfold bodyDet1355
    refine CatHistSim.castEnd _ (CatHistSim.seq hS14 (fun h14 _ _ => hS15_step h14)
      (Hout := fun _ => True)
      (Vout := fun _ t => V0 t)
      (Fout := fun _ t =>
        let a := tableAddressValue (bitsW k) t
        let C := constantPoint Q (coeffs (rows1355 k a))
        let P := match pointStateCoordinates t with
          | (true, _, _) => (0 : Point)
          | (false, x, y) =>
            if hns : curve.toAffine.Nonsingular x y then WeierstrassCurve.Affine.Point.some hns else 0
        let R := if t (signW k) then P - C else P + C
        phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState))
      (Pout := fun _ _ => false)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, hnegYR_pos, _, _, _, _, _, _, _, _, _, _, _⟩ := hAlg t hv
        exact ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact hnegYR_pos,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _⟩)
      (fun _ _ t _ _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, hfin, ht_eq, hC_eq⟩ := hAlg t hv
        refine ⟨?_, rfl⟩
        dsimp only
        rw [hstXY_setY, hstXY_sign, hstXY_regY _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val]
        have hyfin_eq : (if t (signW k) then (negYR_of t).val else (-(negYR_of t)).val) = (yFinal_of t).val := by
          dsimp only [yFinal_of]; split_ifs <;> rfl
        rw [hyfin_eq]
        have hpsc : pointStateCoordinates t = fig14PointEncoding (WeierstrassCurve.Affine.Point.some hP) := by
          have hbank_disj_pt : ∀ w ∈ bankW k, w ∉ pointLogicalWires := fun w hw hm => by
            rw [bankW, List.mem_range'_1] at hw
            simp [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_range'_1] at hm
            rcases hm with h1 | h1 | h1
            · rcases hk with rfl | rfl <;> omega
            · rcases hk with rfl | rfl <;> omega
            · subst h1; rcases hk with rfl | rfl <;> omega
          have hread_pt : ∀ w ∈ pointLogicalWires, t w = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState w := fun w hw => by
            rw [ht_eq]
            exact phaseWordState_frame (bankW k) _ _ w (fun hb => hbank_disj_pt w hb hw)
          have hx : wireValues (List.range' 263 256) t = wireValues (List.range' 263 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) :=
            List.map_congr_left (fun w hw => hread_pt w (by simp [pointLogicalWires, pointCorrectionX, hw]))
          have hy : wireValues (List.range' 580 256) t = wireValues (List.range' 580 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) :=
            List.map_congr_left (fun w hw => hread_pt w (by simp [pointLogicalWires, pointCorrectionYInf, hw]))
          have h8 : t 838 = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState 838 :=
            hread_pt 838 (by simp [pointLogicalWires, pointCorrectionYInf])
          have hpt_eq : pointStateCoordinates t = pointStateCoordinates (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) := by
            simp only [pointStateCoordinates, hx, hy, h8]
          exact hpt_eq.trans (pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hP) zeroBasisState)
        rw [hpsc, hC_eq]
        simp only [fig14PointEncoding, hP, ↓reduceDIte]
        exact hfin))
  · -- Vacuous case (`k1, k01, k2, k02` not all `< p`): `V` is always `False`!
    obtain ⟨cs, hlen, hsum⟩ := zero_unit_weights ((bodyDet1355 k hk s0 k1 k01 k2 k02).instantiate read h).run
      (straight_run_nonempty _ read h)
    refine ⟨cs, ?_, hsum⟩
    refine List.forall₂_iff_get.mpr ⟨hlen.symm, fun idx h1 h2 => ?_⟩
    refine ⟨straight_branch_history_len _ read h _ (List.getElem_mem h1), fun _ => trivial, fun t ⟨_, hco⟩ => ?_⟩
    exact absurd ⟨hco.1, hco.2.1, hco.2.2.1, hco.2.2.2.1⟩ hcoins_lt

/-- Exact coin-failure fraction bound over uniform `1024`-bit coin strings `c ∈ fourierOutcomes 1024`:
    for ANY `s` satisfying `GoodDet1355`, the fraction of `1024`-bit coins violating `GoodCoins1355`
    is at most `170 / 10^9` (`1.70 × 10^{-7}`)! -/
theorem goodCoins1355_avg_le (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point)
    (s : BasisState) (hdet : GoodDet1355 k coeffs Q s) :
    ((fourierOutcomes 1024).map (fun c =>
      let k1 := boolWordToNat (c.take 256)
      let k01 := boolWordToNat ((c.drop 256).take 256)
      let k2 := boolWordToNat ((c.drop 512).take 256)
      let k02 := boolWordToNat ((c.drop 768).take 256)
      if GoodCoins1355 k coeffs Q k1 k01 k2 k02 s then (0 : ℝ) else 1)).sum ≤
      (2 ^ 1024 : ℝ) * (170 / 1000000000 : ℝ) := by
  classical
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  obtain ⟨hcl, P, ht_eq, hgp⟩ := hdet
  cases P with
  | zero => exfalso; have := hgp.1; cases hs : s (signW k) <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_zero] at this <;> exact this rfl
  | @some xP yP hP =>
    cases hC_eq : constantPoint Q (coeffs (rows1355 k (tableAddressValue (bitsW k) s))) with
    | zero => exfalso; exact hgp.2.1 hC_eq
    | @some xC yC hC =>
      -- Every `(xP', yP', xC', yC')` in `GoodCoins1355` is uniquely fixed to `(xP, yP, xC, yC)`!
      let yP' : ShorECDLP.Fp := if s (signW k) then -yP else yP
      let X1 : ECDSAAdd.Fp := ((xC - xP).val : ECDSAAdd.Fp)
      let Y1 : ECDSAAdd.Fp := ((yC - yP').val : ECDSAAdd.Fp)
      let lam : ECDSAAdd.Fp := Y1 / X1
      let X2 : ECDSAAdd.Fp := ((xC - Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp)
      have hP'_ns : curve.toAffine.Nonsingular xP yP' := by
        dsimp only [yP']; cases s (signW k); exact hP
        simpa [WeierstrassCurve.Affine.negY, curve] using (curve.toAffine.nonsingular_neg _ _).mpr hP
      have hP'_eq : (if s (signW k) then -(WeierstrassCurve.Affine.Point.some hP) else WeierstrassCurve.Affine.Point.some hP) = WeierstrassCurve.Affine.Point.some hP'_ns := by
        cases hs : s (signW k)
        · simp [yP', hs]
        · simp [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.negY, curve, yP', hs]
      have hxP_ne_xC : xP ≠ xC := by
        intro hxe
        have heq1 : yP' ^ 2 = xP ^ 3 + 7 := by
          have h1 := (curve.toAffine.equation_iff _ _).mp hP'_ns.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
        have heq2 : yC ^ 2 = xC ^ 3 + 7 := by
          have h1 := (curve.toAffine.equation_iff _ _).mp hC.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
        rw [hxe] at heq1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
        · apply hgp.2.2.1; rw [hP'_eq, hC_eq]; simp [WeierstrassCurve.Affine.Point.some.injEq, hxe, hy1]
        · apply hgp.2.2.2.1; rw [hP'_eq, hC_eq, WeierstrassCurve.Affine.Point.neg_some]
          simp [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, hxe, hy2]
      have hns_sum := curve.toAffine.nonsingular_add hP'_ns hC (fun hxy => hxP_ne_xC hxy.1)
      have hsum_eq : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = WeierstrassCurve.Affine.Point.some hns_sum :=
        WeierstrassCurve.Affine.Point.add_of_X_ne hxP_ne_xC
      have haddX_eq : curve.toAffine.addX xP xC (curve.toAffine.slope xP xC yP' yC) =
          Secp256k1.genericX xP yP' xC yC := by
        rw [curve.toAffine.slope_of_X_ne hxP_ne_xC]
        unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
        simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
        have hne1 : xP - xC ≠ 0 := sub_ne_zero.mpr hxP_ne_xC
        have hne2 : xC - xP ≠ 0 := sub_ne_zero.mpr hxP_ne_xC.symm
        field_simp [hne1, hne2]; ring
      have haddY_eq : curve.toAffine.addY xP xC yP' (curve.toAffine.slope xP xC yP' yC) =
          Secp256k1.genericY xP yP' xC yC := by
        rw [curve.toAffine.slope_of_X_ne hxP_ne_xC]
        unfold Secp256k1.genericY Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
          curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
        have hne1 : xP - xC ≠ 0 := sub_ne_zero.mpr hxP_ne_xC
        have hne2 : xC - xP ≠ 0 := sub_ne_zero.mpr hxP_ne_xC.symm
        field_simp [hne1, hne2]; ring
      have hnsR : curve.toAffine.Nonsingular (Secp256k1.genericX xP yP' xC yC) (Secp256k1.genericY xP yP' xC yC) := by
        rw [← haddX_eq, ← haddY_eq]; exact hns_sum
      have hxR_ne_xC : Secp256k1.genericX xP yP' xC yC ≠ xC := by
        intro hxe
        have heq1 : (Secp256k1.genericY xP yP' xC yC) ^ 2 = (Secp256k1.genericX xP yP' xC yC) ^ 3 + 7 := by
          have h1 := (curve.toAffine.equation_iff _ _).mp hnsR.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
        have heq2 : yC ^ 2 = xC ^ 3 + 7 := by
          have h1 := (curve.toAffine.equation_iff _ _).mp hC.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
        rw [hxe] at heq1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
        · apply hgp.1
          have hs : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = WeierstrassCurve.Affine.Point.some hC := by
            rw [hsum_eq]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨haddX_eq.trans hxe, haddY_eq.trans hy1⟩
          rw [hP'_eq]; exact add_right_cancel (hs.trans (zero_add _).symm)
        · apply hgp.2.2.2.2.1
          have hs : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = -(WeierstrassCurve.Affine.Point.some hC) := by
            rw [hsum_eq, WeierstrassCurve.Affine.Point.neg_some]
            simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, curveA, curveB,
              Nat.cast_zero, zero_mul, sub_zero]
            exact ⟨haddX_eq.trans hxe, haddY_eq.trans hy2⟩
          rw [hP'_eq, hC_eq]; have := eq_sub_of_add_eq hs; simpa [sub_eq_add_neg, neg_add] using this
      have hX1_nz : X1 ≠ 0 := by
        intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (ZMod.val_lt _), ZMod.val_zero] at hv
        exact hxP_ne_xC.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hv))
      have hX2_nz : X2 ≠ 0 := by
        intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (ZMod.val_lt _), ZMod.val_zero] at hv
        exact hxR_ne_xC.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hv))
      have hX1_pos : 0 < X1.val := Nat.pos_of_ne_zero (fun h0 => hX1_nz ((ZMod.val_eq_zero _).mp h0))
      have hX2_pos : 0 < X2.val := Nat.pos_of_ne_zero (fun h0 => hX2_nz ((ZMod.val_eq_zero _).mp h0))
      -- Decompose `GoodCoins1355` into `Good1 (k1, k01) ∧ Good2 (k2, k02)`!
      let Good1 (p : Fin (2 ^ 256) × Fin (2 ^ 256)) : Prop :=
        p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
        ((p.1.val : ECDSAAdd.Fp) * X1 - Y1) ≠ 0 ∧
        GoodYBlindDivPre ybFK ybFW pointX p.1.val p.2.val Y1.val (setRegVal pointX X1.val s) ∧
        GoodPMDivWalk pmCK pmFK pmFW (oddLiftNat X1.val) ((p.1.val : ECDSAAdd.Fp) - lam)
      let Good2 (p : Fin (2 ^ 256) × Fin (2 ^ 256)) : Prop :=
        p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
        ((p.1.val : ECDSAAdd.Fp) - lam) ≠ 0 ∧
        GoodPMMulWalk pmCK pmFK pmFW (oddLiftNat X2.val)
          (if X2.val % 2 = 0 then -((p.1.val : ECDSAAdd.Fp) - lam) else ((p.1.val : ECDSAAdd.Fp) - lam)) ∧
        GoodYBlindMulPost ybFK ybFW pointX p.1.val p.2.val
          (((p.1.val : ECDSAAdd.Fp) * X2 - lam * X2).val) (setRegVal pointX X2.val s)
      have hGood_of (p1 p2 : Fin (2 ^ 256) × Fin (2 ^ 256)) (h1 : Good1 p1) (h2 : Good2 p2) :
          GoodCoins1355 k coeffs Q p1.1.val p1.2.val p2.1.val p2.2.val s := by
        refine ⟨h1.1, h1.2.1, h2.1, h2.2.1, fun xP2 yP2 xC2 yC2 hP2 hC2 hs2 hC2_eq => ?_⟩
        -- Show `Point.some hP2 = WeierstrassCurve.Affine.Point.some hP` and `Point.some hC2 = WeierstrassCurve.Affine.Point.some hC`!
        have hP_eq : (WeierstrassCurve.Affine.Point.some hP2 : Point) = WeierstrassCurve.Affine.Point.some hP := by
          have heq := hs2.symm.trans ht_eq
          have hpt : pointStateCoordinates (pointWrite (WeierstrassCurve.Affine.Point.some hP2) zeroBasisState) =
              pointStateCoordinates (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) := by
            have hbd : ∀ w ∈ bankW k, w ∉ pointLogicalWires := fun w hw hm => by
              rw [bankW, List.mem_range'_1] at hw
              simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hm
              rcases hm with h | h | rfl <;> omega
            have hfr (w : Wire) (hw : w ∈ pointLogicalWires) :
                pointWrite (WeierstrassCurve.Affine.Point.some hP2) zeroBasisState w = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState w := by
              have h1 := congrFun heq w
              rwa [phaseWordState_frame (bankW k) _ _ w (fun hb => hbd w hb hw),
                   phaseWordState_frame (bankW k) _ _ w (fun hb => hbd w hb hw)] at h1
            simp only [pointStateCoordinates,
              show wireValues (List.range' 263 256) _ = wireValues (List.range' 263 256) _ from
                List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionX, hw])),
              show wireValues (List.range' 580 256) _ = wireValues (List.range' 580 256) _ from
                List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionYInf, hw])),
              hfr 838 (by simp [pointLogicalWires, pointCorrectionYInf])]
          rw [pointWrite_coordinates, pointWrite_coordinates] at hpt
          simp only [fig14PointEncoding, Prod.mk.injEq] at hpt
          simp only [WeierstrassCurve.Affine.Point.some.injEq, hpt.2.1, hpt.2.2, and_self]
        have hC_eq' : (WeierstrassCurve.Affine.Point.some hC2 : Point) = WeierstrassCurve.Affine.Point.some hC := hC2_eq.symm.trans hC_eq
        cases hP_eq; cases hC_eq'
        exact ⟨h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.2.1, h2.2.2.2.2⟩
      -- Bound `|Bad1|` and `|Bad2|` in `Fin (2^256) × Fin (2^256)`!
      have hregX1 : ECDSAAdd.regValue pointX (setRegVal pointX X1.val s) = X1.val := by
        rw [setRegVal_regValue pointX List.nodup_range', pointX_len, Nat.mod_eq_of_lt (X1.val_lt.trans p_lt_two256)]
      have hregX2 : ECDSAAdd.regValue pointX (setRegVal pointX X2.val s) = X2.val := by
        rw [setRegVal_regValue pointX List.nodup_range', pointX_len, Nat.mod_eq_of_lt (X2.val_lt.trans p_lt_two256)]
      have hodd1 := oddLiftNat_odd hX1_pos X1.val_lt
      have hodd2 := oddLiftNat_odd hX2_pos X2.val_lt
      have hBad1_le : (Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ¬ Good1 p)).card ≤
          ((2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
           (1 + 3 * cNat * 2 ^ 170 + 453 * (2 * 2 ^ (256 - pmCK) + 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 9 * cNat))) * 2 ^ 256 := by
        let A := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
          ¬ (p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧ GoodYBlindDivPre ybFK ybFW pointX p.1.val p.2.val Y1.val (setRegVal pointX X1.val s)))
        let B := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ((k1.val : ECDSAAdd.Fp) * X1 - Y1) = 0)
        let C := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ¬ GoodPMDivWalk pmCK pmFK pmFW (oddLiftNat X1.val) ((k1.val : ECDSAAdd.Fp) - lam))
        have hsub : Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ¬ Good1 p) ⊆
            A ∪ (B ×ˢ Finset.univ) ∪ (C ×ˢ Finset.univ) := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_union, Finset.mem_product, A, B, C, Good1] at hp ⊢
          by_cases h1 : p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧ GoodYBlindDivPre ybFK ybFW pointX p.1.val p.2.val Y1.val (setRegVal pointX X1.val s)
          · by_cases h2 : ((p.1.val : ECDSAAdd.Fp) * X1 - Y1) = 0
            · left; right; exact ⟨h1.1, h2⟩
            · right; exact ⟨h1.1, fun h3 => hp ⟨h1.1, h1.2.1, h2, h1.2.2, h3⟩⟩
          · left; left; exact h1
        have hA := yBlindDivPre_bad_card (fk := ybFK) (fw := ybFW) (by decide) (by decide) pointX Y1.val Y1.val_lt (setRegVal pointX X1.val s)
          (by rw [hregX1, ZMod.natCast_zmod_val]; exact hX1_nz)
        have hB : B.card ≤ 1 := by
          refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 : (a.val : ECDSAAdd.Fp) * X1 = (b.val : ECDSAAdd.Fp) * X1 := (sub_eq_zero.mp ha.2).trans (sub_eq_zero.mp hb.2).symm
          have h2 := mul_right_cancel₀ hX1_nz h1
          have hv := congrArg ZMod.val h2
          rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv; exact Fin.ext hv
        have hC : C.card ≤ 3 * cNat * 2 ^ 170 + 453 * (2 * 2 ^ (256 - pmCK) + 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 9 * cNat) := by
          let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k1 => (k1.val : ECDSAAdd.Fp) - lam
          have hinj : Set.InjOn f (C : Set (Fin (2 ^ 256))) := fun a ha b hb heq => by
            simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have h1 := congrArg ZMod.val (sub_left_inj.mp heq)
            rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at h1; exact Fin.ext h1
          have hmaps : Set.MapsTo f (C : Set (Fin (2 ^ 256))) (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMDivWalk pmCK pmFK pmFW (oddLiftNat X1.val) κ) : Set ECDSAAdd.Fp) :=
            fun a ha => by simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
            (goodPMDivWalk_bad_card (by decide) (by decide) (by decide) (by decide) (oddLiftNat X1.val) hodd1.1 hodd1.2.2)
        have hB' : (B ×ˢ (Finset.univ : Finset (Fin (2 ^ 256)))).card ≤ 1 * 2 ^ 256 := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ hB
        have hC' : (C ×ˢ (Finset.univ : Finset (Fin (2 ^ 256)))).card ≤
            (3 * cNat * 2 ^ 170 + 453 * (2 * 2 ^ (256 - pmCK) + 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 9 * cNat)) * 2 ^ 256 := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ hC
        have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB')) hC'))
        set P256 : Nat := 2 ^ 256
        rw [Nat.add_assoc, ← Nat.add_mul _ _ P256, ← Nat.add_mul _ _ P256] at htot; exact htot
      have hBad2_le : (Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ¬ Good2 p)).card ≤
          ((2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
           (1 + 3 * cNat * 2 ^ 170 + 453 * (4 * 2 ^ (256 - pmCK) + 2 * 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 12 * cNat))) * 2 ^ 256 := by
        let A := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) =>
          ¬ (p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
             GoodYBlindMulPost ybFK ybFW pointX p.1.val p.2.val
               ((ECDSAAdd.regValue pointX (setRegVal pointX X2.val s) * p.1.val + ECDSAAdd.p - (lam * X2).val) % ECDSAAdd.p)
               (setRegVal pointX X2.val s)))
        let B := Finset.univ.filter (fun k2 : Fin (2 ^ 256) => k2.val < ECDSAAdd.p ∧ ((k2.val : ECDSAAdd.Fp) - lam) = 0)
        let C := Finset.univ.filter (fun k2 : Fin (2 ^ 256) => k2.val < ECDSAAdd.p ∧
          ¬ GoodPMMulWalk pmCK pmFK pmFW (oddLiftNat X2.val)
              (if X2.val % 2 = 0 then -((k2.val : ECDSAAdd.Fp) - lam) else ((k2.val : ECDSAAdd.Fp) - lam)))
        have hyin_eq (k2 : Nat) :
            (ECDSAAdd.regValue pointX (setRegVal pointX X2.val s) * k2 + ECDSAAdd.p - (lam * X2).val) % ECDSAAdd.p =
            ((k2 : ECDSAAdd.Fp) * X2 - lam * X2).val := by
          rw [hregX2]
          have hcast : ((X2.val * k2 + ECDSAAdd.p - (lam * X2).val : Nat) : ECDSAAdd.Fp) = (k2 : ECDSAAdd.Fp) * X2 - lam * X2 := by
            rw [Nat.cast_sub (by have := (lam * X2).val_lt; omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          exact (ZMod.val_natCast ECDSAAdd.p (X2.val * k2 + ECDSAAdd.p - (lam * X2).val)).symm.trans (congrArg ZMod.val hcast)
        have hsub : Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ¬ Good2 p) ⊆
            A ∪ (B ×ˢ Finset.univ) ∪ (C ×ˢ Finset.univ) := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_union, Finset.mem_product, A, B, C, Good2] at hp ⊢
          by_cases h1 : p.1.val < ECDSAAdd.p ∧ p.2.val < ECDSAAdd.p ∧
              GoodYBlindMulPost ybFK ybFW pointX p.1.val p.2.val (((p.1.val : ECDSAAdd.Fp) * X2 - lam * X2).val) (setRegVal pointX X2.val s)
          · by_cases h2 : ((p.1.val : ECDSAAdd.Fp) - lam) = 0
            · left; right; exact ⟨h1.1, h2⟩
            · right; exact ⟨h1.1, fun h3 => hp ⟨h1.1, h1.2.1, h2, h3, h1.2.2⟩⟩
          · left; left; rwa [hyin_eq]
        have hA := yBlindMulPost_bad_card (fk := ybFK) (fw := ybFW) (by decide) (by decide) pointX (lam * X2).val (lam * X2).val_lt (setRegVal pointX X2.val s)
          (by rw [hregX2, ZMod.natCast_zmod_val]; exact hX2_nz)
        have hB : B.card ≤ 1 := by
          refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 := (sub_eq_zero.mp ha.2).trans (sub_eq_zero.mp hb.2).symm
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv; exact Fin.ext hv
        have hC : C.card ≤ 3 * cNat * 2 ^ 170 + 453 * (4 * 2 ^ (256 - pmCK) + 2 * 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 12 * cNat) := by
          let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k2 =>
            if X2.val % 2 = 0 then -((k2.val : ECDSAAdd.Fp) - lam) else ((k2.val : ECDSAAdd.Fp) - lam)
          have hinj : Set.InjOn f (C : Set (Fin (2 ^ 256))) := fun a ha b hb heq => by
            simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            dsimp only [f] at heq
            have h1 : (a.val : ECDSAAdd.Fp) = (b.val : ECDSAAdd.Fp) := by
              split_ifs at heq
              · exact sub_left_inj.mp (neg_inj.mp heq)
              · exact sub_left_inj.mp heq
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv; exact Fin.ext hv
          have hmaps : Set.MapsTo f (C : Set (Fin (2 ^ 256))) (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMMulWalk pmCK pmFK pmFW (oddLiftNat X2.val) κ) : Set ECDSAAdd.Fp) :=
            fun a ha => by simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
            (goodPMMulWalk_bad_card (by decide) (by decide) (by decide) (by decide) (oddLiftNat X2.val) hodd2.1 hodd2.2.2)
        have hB' : (B ×ˢ (Finset.univ : Finset (Fin (2 ^ 256)))).card ≤ 1 * 2 ^ 256 := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ hB
        have hC' : (C ×ˢ (Finset.univ : Finset (Fin (2 ^ 256)))).card ≤
            (3 * cNat * 2 ^ 170 + 453 * (4 * 2 ^ (256 - pmCK) + 2 * 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 12 * cNat)) * 2 ^ 256 := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ hC
        have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB')) hC'))
        set P256 : Nat := 2 ^ 256
        rw [Nat.add_assoc, ← Nat.add_mul _ _ P256, ← Nat.add_mul _ _ P256] at htot; exact htot
      -- Biject `fourierOutcomes 1024` with `(Fin (2^256) × Fin (2^256)) × (Fin (2^256) × Fin (2^256))`!
      have hbw_lt (l : List Bool) (hl : l.length = 256) : boolWordToNat l < 2 ^ 256 := by
        have haux : ∀ (xs : List Bool), boolWordToNat xs < 2 ^ xs.length := by
          intro xs; induction xs with
          | nil => simp [boolWordToNat]
          | cons b bs ih =>
            simp only [boolWordToNat, List.length_cons, pow_succ']
            cases b <;> simp [Bool.toNat] <;> omega
        exact hl ▸ haux l
      let phi (c : List Bool) : (Fin (2 ^ 256) × Fin (2 ^ 256)) × (Fin (2 ^ 256) × Fin (2 ^ 256)) :=
        if hc : c.length = 1024 then
          ((⟨boolWordToNat (c.take 256), hbw_lt _ (by simp [hc])⟩,
            ⟨boolWordToNat ((c.drop 256).take 256), hbw_lt _ (by simp [hc])⟩),
           (⟨boolWordToNat ((c.drop 512).take 256), hbw_lt _ (by simp [hc])⟩,
            ⟨boolWordToNat ((c.drop 768).take 256), hbw_lt _ (by simp [hc])⟩))
        else ((⟨0, by positivity⟩, ⟨0, by positivity⟩), (⟨0, by positivity⟩, ⟨0, by positivity⟩))
      have hbw_inj : ∀ (a b : List Bool), a.length = b.length → boolWordToNat a = boolWordToNat b → a = b := by
        intro a; induction a with
        | nil => intro b hl _; exact (List.eq_nil_of_length_eq_zero hl.symm).symm
        | cons x xs ih =>
          intro b hl heq; cases b with
          | nil => simp at hl
          | cons y ys =>
            simp only [boolWordToNat] at heq
            have hxy : x = y := by cases x <;> cases y <;> simp [Bool.toNat] at heq ⊢ <;> omega
            subst hxy
            have hrest : boolWordToNat xs = boolWordToNat ys := by cases x <;> simp [Bool.toNat] at heq <;> omega
            exact congrArg (x :: ·) (ih ys (by simpa using hl) hrest)
      have hphi_inj : ∀ a ∈ fourierOutcomes 1024, ∀ b ∈ fourierOutcomes 1024, phi a = phi b → a = b := by
        intro a ha b hb heq
        have hla := (fourierOutcomes_mem 1024 a).mp ha
        have hlb := (fourierOutcomes_mem 1024 b).mp hb
        simp only [phi, hla, hlb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
        have h1 := hbw_inj _ _ (by simp [hla, hlb]) heq.1.1
        have h2 := hbw_inj _ _ (by simp [hla, hlb]) heq.1.2
        have h3 := hbw_inj _ _ (by simp [hla, hlb]) heq.2.1
        have h4 := hbw_inj _ _ (by simp [hla, hlb]) heq.2.2
        have hsplit (l : List Bool) (hl : l.length = 1024) :
            l = l.take 256 ++ (l.drop 256).take 256 ++ (l.drop 512).take 256 ++ (l.drop 768).take 256 := by
          have htk : (l.drop 768).take 256 = l.drop 768 := List.take_of_length_le (by simp [hl])
          rw [htk, List.append_assoc, List.append_assoc]
          have h34 : (l.drop 512).take 256 ++ l.drop 768 = l.drop 512 := by
            rw [show (768 : Nat) = 512 + 256 by rfl, ← List.drop_drop, List.take_append_drop]
          have h234 : (l.drop 256).take 256 ++ l.drop 512 = l.drop 256 := by
            rw [show (512 : Nat) = 256 + 256 by rfl, ← List.drop_drop, List.take_append_drop]
          rw [h34, h234, List.take_append_drop]
        rw [hsplit a hla, hsplit b hlb, h1, h2, h3, h4]
      have hnd1024 : (fourierOutcomes 1024).Nodup := by
        have haux : ∀ m : Nat, (fourierOutcomes m).Nodup := by
          intro m; induction m with
          | zero => unfold fourierOutcomes; simp
          | succ m ih =>
            unfold fourierOutcomes
            refine List.nodup_append.mpr ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
              ih.map (fun _ _ h => List.cons.inj h |>.2), fun a ha b hb => ?_⟩
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
            simp
        exact haux 1024
      let BadAll := Finset.univ.filter (fun p : (Fin (2 ^ 256) × Fin (2 ^ 256)) × (Fin (2 ^ 256) × Fin (2 ^ 256)) =>
        ¬ Good1 p.1 ∨ ¬ Good2 p.2)
      have hsum_nat : ((fourierOutcomes 1024).map (fun c =>
          if GoodCoins1355 k coeffs Q (boolWordToNat (c.take 256)) (boolWordToNat ((c.drop 256).take 256))
             (boolWordToNat ((c.drop 512).take 256)) (boolWordToNat ((c.drop 768).take 256)) s
          then (0 : ℝ) else 1)).sum ≤ (BadAll.card : ℝ) := by
        let S := (fourierOutcomes 1024).toFinset.filter (fun c =>
          ¬ GoodCoins1355 k coeffs Q (boolWordToNat (c.take 256)) (boolWordToNat ((c.drop 256).take 256))
             (boolWordToNat ((c.drop 512).take 256)) (boolWordToNat ((c.drop 768).take 256)) s)
        have hle_S : ((fourierOutcomes 1024).map (fun c =>
            if GoodCoins1355 k coeffs Q (boolWordToNat (c.take 256)) (boolWordToNat ((c.drop 256).take 256))
               (boolWordToNat ((c.drop 512).take 256)) (boolWordToNat ((c.drop 768).take 256)) s
            then (0 : ℝ) else 1)).sum = (S.card : ℝ) := by
          have h1 : ∀ (l : List (List Bool)) (P : List Bool → Prop) [DecidablePred P], l.Nodup →
              (l.map (fun c => if P c then (0 : ℝ) else 1)).sum = ((l.toFinset.filter (fun c => ¬ P c)).card : ℝ) := by
            intro l P _ hnd; induction l with
            | nil => simp
            | cons x xs ih =>
              obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.sum_cons, ih hxs, List.toFinset_cons]
              by_cases hpx : P x
              · simp [hpx, Finset.filter_insert, hx]
              · have hnx : x ∉ xs.toFinset.filter (fun c => ¬ P c) := fun hm => hx (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
                simp [hpx, Finset.filter_insert, hnx]; ring
          exact h1 _ _ hnd1024
        rw [hle_S]
        have hcard_le : S.card ≤ BadAll.card := Finset.card_le_card_of_injOn phi
          (fun c hc => by
            simp only [Finset.mem_coe, S, Finset.mem_filter, List.mem_toFinset] at hc
            have hlc := (fourierOutcomes_mem 1024 c).mp hc.1
            simp only [Finset.mem_coe, BadAll, Finset.mem_filter, Finset.mem_univ, true_and, phi, hlc, ↓reduceDIte]
            by_contra hboth; push_neg at hboth; exact hc.2 (hGood_of _ _ hboth.1 hboth.2))
          (fun a ha b hb heq => hphi_inj a (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
            b (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1) heq)
        exact_mod_cast hcard_le
      have hBadAll_le : BadAll.card ≤
          (Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ¬ Good1 p)).card * 2 ^ 512 +
          2 ^ 512 * (Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ¬ Good2 p)).card := by
        have hsub : BadAll ⊆ (Finset.univ.filter (fun p => ¬ Good1 p) ×ˢ Finset.univ) ∪
            (Finset.univ ×ˢ Finset.univ.filter (fun p => ¬ Good2 p)) := by
          intro p hp; simp only [BadAll, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_union, Finset.mem_product] at hp ⊢
          exact hp
        have hcard_u : (Finset.univ : Finset (Fin (2 ^ 256) × Fin (2 ^ 256))).card = 2 ^ 512 := by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_add]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
          rw [Finset.card_product, Finset.card_product, hcard_u]))
      -- Final arithmetic: `(B1 + B2) * 2^768 ≤ 2^1024 * (170 / 10^9)`!
      have hNum : ((2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
          (1 + 3 * cNat * 2 ^ 170 + 453 * (2 * 2 ^ (256 - pmCK) + 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 9 * cNat)) +
          ((2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
           (1 + 3 * cNat * 2 ^ 170 + 453 * (4 * 2 ^ (256 - pmCK) + 2 * 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 12 * cNat)))) * 1000000000 ≤
          170 * 2 ^ 256 := by
        norm_num [cNat, ybFK, ybFW, pmCK, pmFK, pmFW]
      have hcard_final : BadAll.card * 1000000000 ≤ 170 * 2 ^ 1024 := by
        have h1 : BadAll.card ≤
            (((2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
              (1 + 3 * cNat * 2 ^ 170 + 453 * (2 * 2 ^ (256 - pmCK) + 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 9 * cNat))) +
             ((2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
              (1 + 3 * cNat * 2 ^ 170 + 453 * (4 * 2 ^ (256 - pmCK) + 2 * 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 12 * cNat)))) * 2 ^ 768 := by
          have hmul1 := Nat.mul_le_mul_right (2 ^ 512) hBad1_le
          have hmul2 := Nat.mul_le_mul_left (2 ^ 512) hBad2_le
          have hp768 : 2 ^ 256 * 2 ^ 512 = 2 ^ 768 := by rw [← pow_add]
          have hp768' : 2 ^ 512 * 2 ^ 256 = 2 ^ 768 := by rw [← pow_add]
          set A1 : Nat := (2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
              (1 + 3 * cNat * 2 ^ 170 + 453 * (2 * 2 ^ (256 - pmCK) + 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 9 * cNat))
          set A2 : Nat := (2 * cNat + 44 * (cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
              (1 + 3 * cNat * 2 ^ 170 + 453 * (4 * 2 ^ (256 - pmCK) + 2 * 2 ^ (256 - pmFK) + 6 * cNat * 2 ^ (256 - pmFW) + 12 * cNat))
          have hEq1 : A1 * 2 ^ 256 * 2 ^ 512 = A1 * 2 ^ 768 := by rw [mul_assoc, hp768]
          have hEq2 : 2 ^ 512 * (A2 * 2 ^ 256) = A2 * 2 ^ 768 := by rw [← mul_assoc, mul_comm (2 ^ 512), mul_assoc, hp768']
          calc BadAll.card ≤ _ := hBadAll_le
            _ ≤ _ := Nat.add_le_add hmul1 hmul2
            _ = (A1 + A2) * 2 ^ 768 := by rw [hEq1, hEq2, ← add_mul]
        have hpow : 2 ^ 1024 = 2 ^ 256 * 2 ^ 768 := by rw [← pow_add]
        rw [hpow]
        calc BadAll.card * 1000000000
            ≤ _ * 2 ^ 768 * 1000000000 := Nat.mul_le_mul_right _ h1
          _ = _ * 1000000000 * 2 ^ 768 := by rw [mul_right_comm]
          _ ≤ 170 * 2 ^ 256 * 2 ^ 768 := Nat.mul_le_mul_right _ hNum
          _ = 170 * (2 ^ 256 * 2 ^ 768) := by rw [mul_assoc]
      refine hsum_nat.trans ?_
      have hreal : (BadAll.card : ℝ) * 1000000000 ≤ 170 * (2 : ℝ) ^ 1024 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hcard_final
      have hdiv : (BadAll.card : ℝ) ≤ (2 : ℝ) ^ 1024 * (170 / 1000000000 : ℝ) := by
        rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)]
        exact hreal.trans_eq (mul_comm _ _)
      exact hdiv

end
end ShorECDLP.Entrant.BodyWindow
end MergePart_BodyWindow

section MergePart_R0Blinding
namespace ShorECDLP.Entrant.R0Blinding
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
noncomputable section

attribute [local instance] Classical.propDecidable
local instance : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] clAddModP clNegModP clMuxVecP clConstVecP clNopP clAddModPOut clNegModPOut

/-! ## Section 1. Classical Zero-T Modular Arithmetic (`clSubModP`, `clMulModP`, `clPowConstModP`, `clInvModP`) -/

theorem ecdsaP_eq_shorP : ECDSAAdd.p = ShorECDLP.p := rfl

private theorem clVecVal_snoc {m s : Nat} (v : ClVec (m + 1) s) (h : Fin s → Bool) :
    clVecVal v h = (if h (v ⟨m, by omega⟩) then 2 ^ m else 0) +
      clVecVal (fun i : Fin m => v ⟨i.val, by omega⟩) h := by
  induction m with
  | zero =>
    simp only [clVecVal, pow_zero, Nat.mul_zero, add_zero]
    have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0]; cases h (v 0) <;> rfl
  | succ k ih =>
    change (h (v 0)).toNat + 2 * clVecVal (fun i : Fin (k + 1) => v i.succ) h =
      (if h (v ⟨k + 1, by omega⟩) then 2 ^ (k + 1) else 0) +
        ((h (v 0)).toNat + 2 * clVecVal (fun i : Fin k => v ⟨i.val + 1, by omega⟩) h)
    rw [ih (fun i : Fin (k + 1) => v i.succ)]
    have heq1 : v (⟨k, by omega⟩ : Fin (k + 1)).succ = v ⟨k + 1, by omega⟩ := rfl
    have heq2 : (fun i : Fin k => v (⟨i.val, by omega⟩ : Fin (k + 1)).succ) =
        (fun i : Fin k => v ⟨i.val + 1, by omega⟩) := rfl
    rw [heq1, heq2, pow_succ']
    cases h (v ⟨k + 1, by omega⟩)
    · simp
    · simp; ring

private theorem clVecVal_lt_two_pow {m s : Nat} (v : ClVec m s) (h : Fin s → Bool) :
    clVecVal v h < 2 ^ m := by
  induction m with
  | zero => simp [clVecVal]
  | succ k ih =>
    rw [clVecVal_snoc]
    have h1 := ih (fun i => v ⟨i.val, by omega⟩)
    cases h (v ⟨k, by omega⟩) <;> simp [pow_succ'] <;> omega

private theorem clVecVal_bit_decomp {m s : Nat} (v : ClVec m s) (h : Fin s → Bool)
    (k : Nat) (hk : k < m) :
    clVecVal v h % 2 ^ (k + 1) =
      (if h (v ⟨k, hk⟩) then 2 ^ k else 0) + clVecVal v h % 2 ^ k := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [clVecVal_snoc]
    have hlo : clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h < 2 ^ n := clVecVal_lt_two_pow _ h
    by_cases hkn : k = n
    · subst hkn
      cases h (v ⟨k, hk⟩)
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.mod_eq_of_lt (hlo.trans (Nat.pow_lt_pow_right (by omega) (by omega))), Nat.mod_eq_of_lt hlo]
      · simp only [↓reduceIte]
        have hlt2 : 2 ^ k + clVecVal (fun j : Fin k => v ⟨j.val, by omega⟩) h < 2 ^ (k + 1) := by
          rw [pow_succ']; omega
        rw [Nat.mod_eq_of_lt hlt2, Nat.add_mod_left, Nat.mod_eq_of_lt hlo]
    · have hklt : k < n := by omega
      have hdiv1 : 2 ^ (k + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      have hdiv2 : 2 ^ k ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      have hmod1 : ((if h (v ⟨n, by omega⟩) then 2 ^ n else 0) +
          clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h) % 2 ^ (k + 1) =
          clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h % 2 ^ (k + 1) := by
        cases h (v ⟨n, by omega⟩)
        · simp
        · simp only [↓reduceIte]; obtain ⟨q, hq⟩ := hdiv1; rw [hq, Nat.mul_add_mod]
      have hmod2 : ((if h (v ⟨n, by omega⟩) then 2 ^ n else 0) +
          clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h) % 2 ^ k =
          clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h % 2 ^ k := by
        cases h (v ⟨n, by omega⟩)
        · simp
        · simp only [↓reduceIte]; obtain ⟨q, hq⟩ := hdiv2; rw [hq, Nat.mul_add_mod]
      rw [hmod1, hmod2]
      exact ih (fun j => v ⟨j.val, by omega⟩) hklt

attribute [local irreducible] clVecVal

/-- Classical modular subtraction `a - b mod p` (`6,919` measurements, `0` T-gates). -/
def clSubModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a b : ClVec 256 s) : Straight n s (s + 6919) :=
  let s1 := s + 3330
  let p1 : Straight n s s1 := clNegModP cl0 cl1 s b
  let p2 : Straight n s1 (s1 + 3589) := clAddModP cl0 cl1 s1 (castVec (by omega) a) (clNegModPOut s)
  castStraight (by omega) (p1.append p2)

def clSubModPOut (s : Nat) : ClVec 256 (s + 6919) :=
  fun i => Fin.cast (by omega) (clAddModPOut (s + 3330) i)

theorem clSubModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a b : ClVec 256 s) :
    ClSpec cl0 cl1 (clSubModP (n := n) cl0 cl1 s a b) (fun h h' =>
      clVecVal a h < ECDSAAdd.p → clVecVal b h < ECDSAAdd.p →
      clVecVal (clSubModPOut s) h' = ((clVecVal a h : ShorECDLP.Fp) - (clVecVal b h : ShorECDLP.Fp)).val ∧
      clVecVal (clSubModPOut s) h' < ECDSAAdd.p) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  unfold clSubModP
  refine (ClSpec.castEnd (by omega)
    ((clNegModP_spec (n := n) cl0 cl1 hne s b).seq
      (clAddModP_spec (n := n) cl0 cl1 hne (s + 3330) (castVec (by omega) a) (clNegModPOut s)))).weaken ?_
  intro h h' _ ⟨h1, hpr1, hpr2, hneg, hadd⟩ ha hb
  have hneg' := hneg hb
  have hneg_lt : clVecVal (clNegModPOut s) h1 < ECDSAAdd.p := by
    rw [hneg']; split_ifs with hz; exact p_pos; omega
  have ha1 : clVecVal (castVec (by omega) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hpr1
  have hadd' := hadd (ha1 ▸ ha) hneg_lt
  have hout : clVecVal (clSubModPOut s) h' = clVecVal (clAddModPOut (s + 3330)) (fun i => h' (Fin.cast (by omega) i)) := by
    apply clVecVal_congr_end; intro i; rfl
  rw [hout, hadd', ha1, hneg']
  have hlt : (clVecVal a h + if clVecVal b h = 0 then 0 else ECDSAAdd.p - clVecVal b h) % ECDSAAdd.p < ECDSAAdd.p :=
    Nat.mod_lt _ p_pos
  refine ⟨?_, hlt⟩
  have hcast : (((clVecVal a h + if clVecVal b h = 0 then 0 else ECDSAAdd.p - clVecVal b h) : Nat) : ShorECDLP.Fp) =
      (clVecVal a h : ShorECDLP.Fp) - (clVecVal b h : ShorECDLP.Fp) := by
    rw [Nat.cast_add]
    split_ifs with hz
    · simp [hz]
    · rw [Nat.cast_sub (le_of_lt hb), show ((ECDSAAdd.p : Nat) : ShorECDLP.Fp) = 0 from ZMod.natCast_self ShorECDLP.p]
      ring
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hv

attribute [local irreducible] clSubModP clSubModPOut

/-- Single MSB-to-LSB double-and-add step for `clMulModP` (`7,946` measurements). -/
def clMulStep {n : Nat} (cl0 cl1 : Wire) (s : Nat) (bit : Fin s) (a acc : ClVec 256 s) :
    Straight n s (s + 7946) :=
  let s1 := s + 3589
  let p1 : Straight n s s1 := clAddModP cl0 cl1 s acc acc
  let acc2 := clAddModPOut s
  let s2 := s1 + 3589
  let p2 : Straight n s1 s2 := clAddModP cl0 cl1 s1 acc2 (castVec (by omega) a)
  let accPlus := clAddModPOut s1
  let p3 : Straight n s2 (s2 + 768) :=
    clMuxVecP cl0 cl1 256 s2 (Fin.castLE (by omega) bit) accPlus (castVec (by omega) acc2)
  castStraight (by omega) ((p1.append p2).append p3)

def clMulStepOut (s : Nat) : ClVec 256 (s + 7946) :=
  fun i => Fin.cast (by omega) (slotVec 256 (s + 7178) 2 3 (s + 7178 + 3 * 256) (fun j => by omega) i)

theorem clMulStep_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat)
    (bit : Fin s) (a acc : ClVec 256 s) :
    ClSpec cl0 cl1 (clMulStep (n := n) cl0 cl1 s bit a acc) (fun h h' =>
      clVecVal a h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
      clVecVal (clMulStepOut s) h' = (2 * clVecVal acc h + if h bit then clVecVal a h else 0) % ECDSAAdd.p ∧
      clVecVal (clMulStepOut s) h' < ECDSAAdd.p) := by
  unfold clMulStep
  refine (ClSpec.castEnd (by omega)
    (((clAddModP_spec (n := n) cl0 cl1 hne s acc acc).seq
      (clAddModP_spec (n := n) cl0 cl1 hne (s + 3589) (clAddModPOut s) (castVec (by omega) a))).seq
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 (s + 3589 + 3589) (Fin.castLE (by omega) bit)
        (clAddModPOut (s + 3589)) (castVec (by omega) (clAddModPOut s))))).weaken ?_
  intro h h' _ ⟨h2, hpr12, hpr3, ⟨h1, hpr1, hpr2, hadd1, hadd2⟩, hmux⟩ ha hacc
  have hv1 : clVecVal (clAddModPOut s) h1 = (clVecVal acc h + clVecVal acc h) % ECDSAAdd.p :=
    hadd1 hacc hacc
  have hv1_lt : clVecVal (clAddModPOut s) h1 < ECDSAAdd.p := by rw [hv1]; exact Nat.mod_lt _ p_pos
  have ha1 : clVecVal (castVec (by omega) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hpr1
  have hv2 : clVecVal (clAddModPOut (s + 3589)) h2 =
      (clVecVal (clAddModPOut s) h1 + clVecVal a h) % ECDSAAdd.p := by
    rw [← ha1]; exact hadd2 hv1_lt (ha1 ▸ ha)
  have hbit2 : h2 (Fin.castLE (by omega) bit) = h bit := by
    have h12 : h2 (Fin.castLE (by omega : s + 3589 ≤ s + 3589 + 3589) (Fin.castLE (by omega : s ≤ s + 3589) bit)) =
        h1 (Fin.castLE (by omega : s ≤ s + 3589) bit) := hpr2 _
    have h01 : h1 (Fin.castLE (by omega : s ≤ s + 3589) bit) = h bit := hpr1 bit
    simpa only [Fin.castLE_castLE] using h12.trans h01
  have hv1_2 : clVecVal (castVec (by omega) (clAddModPOut s)) h2 = clVecVal (clAddModPOut s) h1 :=
    clVecVal_castVec _ _ h1 h2 hpr2
  have hout : clVecVal (clMulStepOut s) h' =
      clVecVal (slotVec 256 (s + 3589 + 3589) 2 3 (s + 3589 + 3589 + 3 * 256) (fun j => by omega))
        (fun i => h' (Fin.cast (by omega) i)) := by
    apply clVecVal_congr_end; intro i; rfl
  rw [hout, hmux, hbit2, hv2, hv1_2, hv1]
  cases h bit
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, two_mul]
    exact ⟨trivial, Nat.mod_lt _ p_pos⟩
  · simp only [↓reduceIte, Nat.mod_add_mod, two_mul]
    exact ⟨trivial, Nat.mod_lt _ p_pos⟩

attribute [local irreducible] clMulStep clMulStepOut

/-- Recursive `k`-bit MSB-to-LSB multiplication loop (`7,946 * k` measurements). -/
def clMulLoop {n s0 : Nat} (cl0 cl1 : Wire) (a b : ClVec 256 s0) :
    (k : Nat) → (hk : k ≤ 256) → (s : Nat) → (hs0 : s0 ≤ s) → ClVec 256 s → Straight n s (s + 7946 * k)
  | 0, _, s, _, _ => castStraight (by omega) (clNopP s)
  | k + 1, hk, s, hs0, acc =>
    let bitIdx : Fin 256 := ⟨k, by omega⟩
    let s1 := s + 7946
    let p1 : Straight n s s1 := clMulStep cl0 cl1 s (Fin.castLE hs0 (b bitIdx)) (castVec hs0 a) acc
    let p2 : Straight n s1 (s1 + 7946 * k) :=
      clMulLoop cl0 cl1 a b k (by omega) s1 (by omega) (clMulStepOut s)
    castStraight (by omega) (p1.append p2)

def clMulLoopOut (k s : Nat) (acc : ClVec 256 s) : ClVec 256 (s + 7946 * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (acc i)
  | k + 1 => fun i => Fin.cast (by omega) (clMulStepOut (s + 7946 * k) i)

private theorem clMulLoop_spec {n s0 : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (a b : ClVec 256 s0) :
    ∀ (k : Nat) (hk : k ≤ 256) (s : Nat) (hs0 : s0 ≤ s) (acc : ClVec 256 s),
      ClSpec cl0 cl1 (clMulLoop (n := n) cl0 cl1 a b k hk s hs0 acc) (fun h h' =>
        clVecVal (castVec hs0 a) h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
        clVecVal (clMulLoopOut k s acc) h' =
          (2 ^ k * clVecVal acc h + clVecVal (castVec hs0 a) h * (clVecVal (castVec hs0 b) h % 2 ^ k)) % ECDSAAdd.p ∧
        clVecVal (clMulLoopOut k s acc) h' < ECDSAAdd.p) := by
  intro k
  induction k with
  | zero =>
    intro hk s hs0 acc
    unfold clMulLoop
    refine (ClSpec.castEnd (show s = s + 7946 * 0 by omega) (clNopP_spec (n := n) cl0 cl1 s)).weaken ?_
    intro h h' hpr _ _ hacc
    have hout : clVecVal (clMulLoopOut 0 s acc) h' = clVecVal acc h := by
      apply clVecVal_congr_end; intro i; exact hpr (acc i)
    rw [hout]
    simp [Nat.mod_one, Nat.mod_eq_of_lt hacc, hacc]
  | succ k ih =>
    intro hk s hs0 acc
    unfold clMulLoop
    refine (ClSpec.castEnd (by omega)
      ((clMulStep_spec (n := n) cl0 cl1 hne s (Fin.castLE hs0 (b ⟨k, by omega⟩)) (castVec hs0 a) acc).seq
        (ih (by omega) (s + 7946) (by omega) (clMulStepOut s)))).weaken ?_
    intro h h' _ ⟨h1, hpr1, hpr2, hstep, hrec⟩ ha hacc
    have hst := hstep ha hacc
    have ha1 : clVecVal (castVec (by omega : s0 ≤ s + 7946) a) h1 = clVecVal (castVec hs0 a) h := by
      apply clVecVal_congr_end; intro i
      have := hpr1 (Fin.castLE hs0 (a i))
      simpa only [castVec, Fin.castLE_castLE] using this
    have hb1 : clVecVal (castVec (by omega : s0 ≤ s + 7946) b) h1 = clVecVal (castVec hs0 b) h := by
      apply clVecVal_congr_end; intro i
      have := hpr1 (Fin.castLE hs0 (b i))
      simpa only [castVec, Fin.castLE_castLE] using this
    have hr := hrec (ha1 ▸ ha) hst.2
    have hout : clVecVal (clMulLoopOut (k + 1) s acc) h' =
        clVecVal (clMulLoopOut k (s + 7946) (clMulStepOut s)) (fun i => h' (Fin.cast (by omega) i)) := by
      apply clVecVal_congr_end; intro i
      apply congrArg h'; apply Fin.ext
      have hstep_val : ∀ {a b : Nat} (heq : a = b), (clMulStepOut a i).val = (clMulStepOut b i).val := by
        intro a b heq; subst heq; rfl
      cases k with
      | zero =>
        simp only [clMulLoopOut, Fin.val_cast]
        exact hstep_val (by omega)
      | succ j =>
        simp only [clMulLoopOut, Fin.val_cast]
        exact hstep_val (by omega)
    rw [hout, hr.1, ha1, hb1, hst.1]
    refine ⟨?_, Nat.mod_lt _ p_pos⟩
    have hdec := clVecVal_bit_decomp (castVec hs0 b) h k (by omega)
    rw [hdec]
    have hbit : h (castVec hs0 b ⟨k, by omega⟩) = h (Fin.castLE hs0 (b ⟨k, by omega⟩)) := rfl
    rw [hbit]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1
    cases h (Fin.castLE hs0 (b ⟨k, by omega⟩)) <;> simp only [Bool.false_eq_true, ↓reduceIte, pow_succ'] <;> ring

/-- Full 256-bit modular multiplication `a * b mod p` (`2,034,432` measurements, `0` T-gates). -/
def clMulModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a b : ClVec 256 s) : Straight n s (s + 2034432) :=
  let s1 := s + 256
  let p0 : Straight n s s1 := clConstVecP cl0 256 s 0
  let acc0 : ClVec 256 s1 := slotVec 256 s 0 1 s1 (fun i => by omega)
  let pLoop : Straight n s1 (s1 + 7946 * 256) := clMulLoop cl0 cl1 a b 256 (le_refl 256) s1 (by omega) acc0
  castStraight (by omega) (p0.append pLoop)

def clMulModPOut (s : Nat) : ClVec 256 (s + 2034432) :=
  fun i => ⟨s + 2033664 + 2 + 3 * i.val, by omega⟩

theorem clMulModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a b : ClVec 256 s) :
    ClSpec cl0 cl1 (clMulModP (n := n) cl0 cl1 s a b) (fun h h' =>
      clVecVal a h < ECDSAAdd.p → clVecVal b h < ECDSAAdd.p →
      clVecVal (clMulModPOut s) h' = ((clVecVal a h : ShorECDLP.Fp) * (clVecVal b h : ShorECDLP.Fp)).val ∧
      clVecVal (clMulModPOut s) h' < ECDSAAdd.p) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  unfold clMulModP
  refine (ClSpec.castEnd (by omega)
    ((clConstVecP_spec (n := n) cl0 cl1 256 s 0).seq
      (clMulLoop_spec (n := n) cl0 cl1 hne a b 256 (le_refl 256) (s + 256) (by omega)
        (slotVec 256 s 0 1 (s + 256) (fun j => by omega))))).weaken ?_
  intro h h' _ ⟨h1, hpr1, hpr2, h0, hlp⟩ ha hb
  have ha1 : clVecVal (castVec (by omega : s ≤ s + 256) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hpr1
  have hb1 : clVecVal (castVec (by omega : s ≤ s + 256) b) h1 = clVecVal b h := clVecVal_castVec _ b h h1 hpr1
  have h0' : clVecVal (slotVec 256 s 0 1 (s + 256) (fun j => by omega)) h1 = 0 := by
    simpa [Nat.zero_mod] using h0
  have hr := hlp (ha1 ▸ ha) (by rw [h0']; exact p_pos)
  have hout : clVecVal (clMulModPOut s) h' =
      clVecVal (clMulLoopOut 256 (s + 256) (slotVec 256 s 0 1 (s + 256) (fun j => by omega)))
        (fun i => h' (Fin.cast (by omega) i)) := by
    apply clVecVal_congr_end; intro i
    apply congrArg h'; apply Fin.ext
    simp only [clMulModPOut, clMulLoopOut, clMulStepOut, slotVec, Fin.val_cast]
    omega
  rw [hout, hr.1, ha1, hb1, h0']
  have hb_lt256 : clVecVal b h < 2 ^ 256 := clVecVal_lt_two_pow b h
  rw [mul_zero, zero_add, Nat.mod_eq_of_lt hb_lt256]
  refine ⟨?_, Nat.mod_lt _ p_pos⟩
  have hcast : ((clVecVal a h * clVecVal b h : Nat) : ShorECDLP.Fp) =
      (clVecVal a h : ShorECDLP.Fp) * (clVecVal b h : ShorECDLP.Fp) := Nat.cast_mul _ _
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hv

theorem clMulModPOut_val (s : Nat) (i : Fin 256) :
    (clMulModPOut s i).val = s + 2033664 + 2 + 3 * i.val := rfl

attribute [local irreducible] clMulModP clMulModPOut

/-- Constant-exponent square-and-multiply length (always `≤ 512 * 2034432`). -/
def clPowStepLen (e : Nat) (k : Nat) : Nat :=
  if e.testBit k then 4068864 else 2034432

def clPowLen (e : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => clPowStepLen e k + clPowLen e k

theorem clPowLen_le (e : Nat) : ∀ k, clPowLen e k ≤ 4068864 * k
  | 0 => by simp [clPowLen]
  | k + 1 => by
    have ih := clPowLen_le e k
    simp only [clPowLen, clPowStepLen]
    split_ifs <;> omega

private theorem add_2034432_eq (s : Nat) :
    s + 2034432 + 2034432 = s + (if true = true then 4068864 else 2034432) :=
  (Nat.add_assoc s 2034432 2034432).trans
    (congrArg (s + ·) (by decide : 2034432 + 2034432 = if true = true then 4068864 else 2034432))

/-- One square-and-optional-multiply step for constant exponent bit `b`. -/
def clPowStep {n : Nat} (cl0 cl1 : Wire) (s : Nat) (bit : Bool) (z acc : ClVec 256 s) :
    Straight n s (s + if bit then 4068864 else 2034432) :=
  match bit with
  | true =>
    let s1 := s + 2034432
    let p1 : Straight n s s1 := clMulModP cl0 cl1 s acc acc
    let p2 : Straight n s1 (s1 + 2034432) := clMulModP cl0 cl1 s1 (clMulModPOut s) (castVec (by omega) z)
    castStraight (add_2034432_eq s) (p1.append p2)
  | false =>
    clMulModP cl0 cl1 s acc acc

def clPowStepOut (s : Nat) (bit : Bool) : ClVec 256 (s + if bit then 4068864 else 2034432) :=
  match bit with
  | true => fun i => Fin.cast (add_2034432_eq s) (clMulModPOut (s + 2034432) i)
  | false => clMulModPOut s

theorem clPowStep_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat)
    (bit : Bool) (z acc : ClVec 256 s) :
    ClSpec cl0 cl1 (clPowStep (n := n) cl0 cl1 s bit z acc) (fun h h' =>
      clVecVal z h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
      clVecVal (clPowStepOut s bit) h' =
        (((clVecVal acc h : ShorECDLP.Fp) ^ 2 * if bit then (clVecVal z h : ShorECDLP.Fp) else 1).val) ∧
      clVecVal (clPowStepOut s bit) h' < ECDSAAdd.p) := by
  cases bit with
  | true =>
    dsimp only [clPowStep]
    refine (ClSpec.castEnd (add_2034432_eq s)
      ((clMulModP_spec (n := n) cl0 cl1 hne s acc acc).seq
        (clMulModP_spec (n := n) cl0 cl1 hne (s + 2034432) (clMulModPOut s) (castVec (by omega) z)))).weaken ?_
    intro h h' _ ⟨h1, hpr1, hpr2, hm1, hm2⟩ hz hacc
    have hsq := hm1 hacc hacc
    have hz1 : clVecVal (castVec (by omega) z) h1 = clVecVal z h := clVecVal_castVec _ z h h1 hpr1
    have hmul := hm2 hsq.2 (hz1 ▸ hz)
    have hout : clVecVal (clPowStepOut s true) h' =
        clVecVal (clMulModPOut (s + 2034432))
          (fun i => h' (Fin.cast (add_2034432_eq s) i)) := by
      apply clVecVal_congr_end; intro i; rfl
    refine ⟨?_, by rw [hout]; exact hmul.2⟩
    rw [hout, hmul.1, hz1, hsq.1]
    simp only [↓reduceIte, ZMod.natCast_zmod_val, sq]
  | false =>
    dsimp only [clPowStep]
    refine (clMulModP_spec (n := n) cl0 cl1 hne s acc acc).weaken ?_
    intro h h' _ hm1 _ hacc
    have hsq := hm1 hacc hacc
    have hout : clVecVal (clPowStepOut s false) h' = clVecVal (clMulModPOut s) h' := rfl
    refine ⟨?_, by rw [hout]; exact hsq.2⟩
    rw [hout, hsq.1]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, sq]

attribute [local irreducible] clPowStep clPowStepOut

/-- Recursive `k`-bit constant-exponent powering loop (`e` fixed classically). -/
def clPowLoop {n s0 : Nat} (cl0 cl1 : Wire) (e : Nat) (z : ClVec 256 s0) :
    (k : Nat) → (s : Nat) → (hs0 : s0 ≤ s) → ClVec 256 s → Straight n s (s + clPowLen e k)
  | 0, s, _, _ => castStraight (by simp [clPowLen]) (clNopP s)
  | k + 1, s, hs0, acc =>
    let s1 := s + clPowStepLen e k
    let p1 : Straight n s s1 := clPowStep cl0 cl1 s (e.testBit k) (castVec hs0 z) acc
    let p2 : Straight n s1 (s1 + clPowLen e k) :=
      clPowLoop cl0 cl1 e z k s1 (by omega) (clPowStepOut s (e.testBit k))
    castStraight (by simp [clPowLen]; omega) (p1.append p2)

private theorem clPowLen_ge_bit0 (e : Nat) : ∀ k, clPowStepLen e 0 ≤ clPowLen e (k + 1)
  | 0 => by simp [clPowLen]
  | k + 1 => (clPowLen_ge_bit0 e k).trans (Nat.le_add_left _ _)

def clPowLoopOut (e k s : Nat) (acc : ClVec 256 s) : ClVec 256 (s + clPowLen e k) :=
  match k with
  | 0 => fun i => Fin.cast (by simp [clPowLen]) (acc i)
  | k + 1 => fun i =>
      Fin.cast (by have := clPowLen_ge_bit0 e k; simp only [clPowStepLen] at this ⊢; omega)
        (clPowStepOut (s + (clPowLen e (k + 1) - clPowStepLen e 0)) (e.testBit 0) i)

private theorem clPowLoop_spec {n s0 : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (e : Nat) (z : ClVec 256 s0) :
    ∀ (k s : Nat) (hs0 : s0 ≤ s) (acc : ClVec 256 s),
      ClSpec cl0 cl1 (clPowLoop (n := n) cl0 cl1 e z k s hs0 acc) (fun h h' =>
        clVecVal (castVec hs0 z) h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
        clVecVal (clPowLoopOut e k s acc) h' =
          ((clVecVal acc h : ShorECDLP.Fp) ^ (2 ^ k) *
            (clVecVal (castVec hs0 z) h : ShorECDLP.Fp) ^ (e % 2 ^ k)).val ∧
        clVecVal (clPowLoopOut e k s acc) h' < ECDSAAdd.p) := by
  intro k; induction k with
  | zero =>
    intro s hs0 acc
    unfold clPowLoop
    refine (ClSpec.castEnd (show s = s + clPowLen e 0 by simp [clPowLen]) (clNopP_spec (n := n) cl0 cl1 s)).weaken ?_
    intro h h' hpr _ _ hacc
    have hout : clVecVal (clPowLoopOut e 0 s acc) h' = clVecVal acc h := by
      apply clVecVal_congr_end; intro i; exact hpr (acc i)
    have hacc' : clVecVal acc h < ShorECDLP.p := ecdsaP_eq_shorP ▸ hacc
    rw [hout]; simp only [pow_zero, pow_one, Nat.mod_one, mul_one, ZMod.val_natCast_of_lt hacc']
    exact ⟨trivial, hacc⟩
  | succ k ih =>
    intro s hs0 acc
    unfold clPowLoop
    refine (ClSpec.castEnd (by simp [clPowLen]; omega)
      ((clPowStep_spec (n := n) cl0 cl1 hne s (e.testBit k) (castVec hs0 z) acc).seq
        (ih (s + clPowStepLen e k) (by omega) (clPowStepOut s (e.testBit k))))).weaken ?_
    intro h h' _ ⟨h1, hpr1, hpr2, hstep, hrec⟩ hz hacc
    have hst := hstep hz hacc
    have hz1 : clVecVal (castVec (by omega : s0 ≤ s + clPowStepLen e k) z) h1 = clVecVal (castVec hs0 z) h := by
      apply clVecVal_congr_end; intro i
      have := hpr1 (Fin.castLE hs0 (z i))
      simpa only [castVec, Fin.castLE_castLE] using this
    have hr := hrec (hz1 ▸ hz) hst.2
    have hout : clVecVal (clPowLoopOut e (k + 1) s acc) h' =
        clVecVal (clPowLoopOut e k (s + clPowStepLen e k) (clPowStepOut s (e.testBit k)))
          (fun i => h' (Fin.cast (by simp [clPowLen]; omega) i)) := by
      apply clVecVal_congr_end; intro i
      apply congrArg h'; apply Fin.ext
      have hstep_val : ∀ {a b : Nat} (heq : a = b) (bit : Bool),
          (clPowStepOut a bit i).val = (clPowStepOut b bit i).val := by
        intro a b heq _; subst heq; rfl
      cases k with
      | zero =>
        simp only [clPowLoopOut, Fin.val_cast]
        exact hstep_val (by simp [clPowLen]) (e.testBit 0)
      | succ j =>
        simp only [clPowLoopOut, Fin.val_cast]
        have hge := clPowLen_ge_bit0 e j
        exact hstep_val (by rw [clPowLen]; omega) (e.testBit 0)
    refine ⟨?_, by rw [hout]; exact hr.2⟩
    rw [hout, hr.1, hz1, hst.1, ZMod.natCast_zmod_val]
    apply congrArg ZMod.val
    have hdecomp : e % 2 ^ (k + 1) = (if e.testBit k then 2 ^ k else 0) + e % 2 ^ k := by
      have hdiv : e % 2 ^ (k + 1) = 2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k := by
        have hlt : 2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k < 2 ^ (k + 1) := by
          have h1 : (e / 2 ^ k) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
          have h2 : e % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          rw [pow_succ]
          calc 2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k
              ≤ 2 ^ k * 1 + e % 2 ^ k := Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
            _ < 2 ^ k * 1 + 2 ^ k := Nat.add_lt_add_left h2 _
            _ = 2 ^ k * 2 := by ring
        have heq : e = 2 ^ (k + 1) * ((e / 2 ^ k) / 2) + (2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k) := by
          rw [pow_succ]
          calc e = 2 ^ k * (e / 2 ^ k) + e % 2 ^ k := (Nat.div_add_mod e (2 ^ k)).symm
            _ = 2 ^ k * (2 * ((e / 2 ^ k) / 2) + (e / 2 ^ k) % 2) + e % 2 ^ k := by
                rw [Nat.div_add_mod (e / 2 ^ k) 2]
            _ = 2 ^ k * 2 * ((e / 2 ^ k) / 2) + (2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k) := by ring
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
      have hlt2 : (e / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hb : (e / 2 ^ k) % 2 = 1
      · simp [hb]
      · have h0 : (e / 2 ^ k) % 2 = 0 := by omega
        simp [h0]
    rw [hdecomp, pow_add, mul_pow, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']]
    cases e.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_pow, pow_zero, zero_add, one_mul, pow_one, ← pow_succ]
    · simp only [↓reduceIte]; ring

/-- Classical modular inversion `z⁻¹ = z^(p - 2) mod p` (`≤ 1.042B` measurements, `0` T-gates). -/
def clInvLen : Nat := 256 + clPowLen (ECDSAAdd.p - 2) 256

theorem clInvLen_le : clInvLen ≤ 1041629440 := by
  unfold clInvLen
  have := clPowLen_le (ECDSAAdd.p - 2) 256
  omega

def clInvModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (z : ClVec 256 s) : Straight n s (s + clInvLen) :=
  let s1 := s + 256
  let p0 : Straight n s s1 := clConstVecP cl0 256 s 1
  let acc0 : ClVec 256 s1 := slotVec 256 s 0 1 s1 (fun i => by omega)
  let pLoop : Straight n s1 (s1 + clPowLen (ECDSAAdd.p - 2) 256) :=
    clPowLoop cl0 cl1 (ECDSAAdd.p - 2) z 256 s1 (by omega) acc0
  castStraight (by unfold clInvLen; omega) (p0.append pLoop)

def clInvModPOut (s : Nat) : ClVec 256 (s + clInvLen) :=
  fun i => Fin.cast (by unfold clInvLen; omega)
    (clPowLoopOut (ECDSAAdd.p - 2) 256 (s + 256) (slotVec 256 s 0 1 (s + 256) (fun j => by omega)) i)

theorem clInvModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (z : ClVec 256 s) :
    ClSpec cl0 cl1 (clInvModP (n := n) cl0 cl1 s z) (fun h h' =>
      clVecVal z h < ECDSAAdd.p → (clVecVal z h : ShorECDLP.Fp) ≠ 0 →
      clVecVal (clInvModPOut s) h' = ((clVecVal z h : ShorECDLP.Fp)⁻¹).val ∧
      clVecVal (clInvModPOut s) h' < ECDSAAdd.p) := by
  unfold clInvModP
  refine (ClSpec.castEnd (show s + 256 + clPowLen (ECDSAAdd.p - 2) 256 = s + clInvLen by unfold clInvLen; omega)
    ((clConstVecP_spec (n := n) cl0 cl1 256 s 1).seq
      (clPowLoop_spec (n := n) cl0 cl1 hne (ECDSAAdd.p - 2) z 256 (s + 256) (by omega)
        (slotVec 256 s 0 1 (s + 256) (fun j => by omega))))).weaken ?_
  intro h h' _ ⟨h1, hpr1, hpr2, h1c, hlp⟩ hz hznz
  have hz1 : clVecVal (castVec (by omega : s ≤ s + 256) z) h1 = clVecVal z h := clVecVal_castVec _ z h h1 hpr1
  have h1' : clVecVal (slotVec 256 s 0 1 (s + 256) (fun j => by omega)) h1 = 1 := by
    rw [h1c]; exact Nat.mod_eq_of_lt (by decide)
  have h1_lt : clVecVal (slotVec 256 s 0 1 (s + 256) (fun j => by omega)) h1 < ECDSAAdd.p := by
    rw [h1']; exact by norm_num [ECDSAAdd.p]
  have hr := hlp (hz1 ▸ hz) h1_lt
  have hout : clVecVal (clInvModPOut s) h' =
      clVecVal (clPowLoopOut (ECDSAAdd.p - 2) 256 (s + 256) (slotVec 256 s 0 1 (s + 256) (fun j => by omega)))
        (fun i => h' (Fin.cast (by unfold clInvLen; omega) i)) := by
    apply clVecVal_congr_end; intro i; rfl
  refine ⟨?_, by rw [hout]; exact hr.2⟩
  rw [hout, hr.1, hz1, h1']
  apply congrArg ZMod.val
  have hmod : (ECDSAAdd.p - 2) % 2 ^ 256 = ShorECDLP.p - 2 :=
    Nat.mod_eq_of_lt (by have := p_lt_two256; omega)
  rw [Nat.cast_one, one_pow, one_mul, hmod]
  have hflt : (clVecVal z h : ShorECDLP.Fp) ^ (ShorECDLP.p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hznz
  have hpow : (clVecVal z h : ShorECDLP.Fp) * (clVecVal z h : ShorECDLP.Fp) ^ (ShorECDLP.p - 2) = 1 := by
    rw [← pow_succ', show ShorECDLP.p - 2 + 1 = ShorECDLP.p - 1 by norm_num [ShorECDLP.p], hflt]
  exact mul_left_cancel₀ hznz (hpow.trans (mul_inv_cancel₀ hznz).symm)

attribute [local irreducible] clInvLen clInvModP clInvModPOut

/-! ## Section 2. Branch-Free Jacobian Mixed Addition (`clJacMixAdd`) & Soundness -/

/-- Pure Jacobian mixed addition algebra `(X1, Y1, Z1) + (x2, y2, 1)` over `Fp` (for `Z1 ≠ 0`, `x2 * Z1^2 ≠ X1`). -/
theorem jacMixAdd_affine_sound (X1 Y1 Z1 x2 y2
    Z1Z1 U2 Z1Z1Z1 S2 H R HH HHH V X3 Y3 Z3 : ShorECDLP.Fp)
    (hZ1 : Z1 ≠ 0) (hx_ne : X1 / Z1 ^ 2 ≠ x2)
    (h1 : Z1Z1 = Z1 * Z1) (h2 : U2 = x2 * Z1Z1) (h3 : Z1Z1Z1 = Z1 * Z1Z1)
    (h4 : S2 = y2 * Z1Z1Z1) (h5 : H = U2 - X1) (h6 : R = S2 - Y1)
    (h7 : HH = H * H) (h8 : HHH = H * HH) (h9 : V = X1 * HH)
    (h10 : X3 = R * R - HHH - (V + V)) (h11 : Y3 = R * (V - X3) - Y1 * HHH)
    (h12 : Z3 = Z1 * H) :
    Z3 ≠ 0 ∧
    X3 / Z3 ^ 2 = Secp256k1.genericX (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) x2 y2 ∧
    Y3 / Z3 ^ 3 = Secp256k1.genericY (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) x2 y2 := by
  subst h12; subst h11; subst h10; subst h9; subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
  have hZ1_2 : Z1 ^ 2 ≠ 0 := pow_ne_zero 2 hZ1
  have hZ1_3 : Z1 ^ 3 ≠ 0 := pow_ne_zero 3 hZ1
  set x1 : ShorECDLP.Fp := X1 / Z1 ^ 2
  set y1 : ShorECDLP.Fp := Y1 / Z1 ^ 3
  have hX1 : X1 = x1 * Z1 ^ 2 := (div_mul_cancel₀ X1 hZ1_2).symm
  have hY1 : Y1 = y1 * Z1 ^ 3 := (div_mul_cancel₀ Y1 hZ1_3).symm
  have hden : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
  have hden' : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have hH_eq : x2 * (Z1 * Z1) - X1 = (x2 - x1) * Z1 ^ 2 := by rw [hX1]; ring
  have hH : x2 * (Z1 * Z1) - X1 ≠ 0 := by rw [hH_eq]; exact mul_ne_zero hden' hZ1_2
  have hZ3 : Z1 * (x2 * (Z1 * Z1) - X1) ≠ 0 := mul_ne_zero hZ1 hH
  refine ⟨hZ3, ?_, ?_⟩
  · unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
    rw [hX1, hY1]
    have hZ3' : Z1 * (x2 * (Z1 * Z1) - x1 * Z1 ^ 2) ≠ 0 := by rw [← hX1]; exact hZ3
    field_simp [hZ1, hden, hden', hZ3']
    ring
  · unfold Secp256k1.genericY Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
    rw [hX1, hY1]
    have hZ3' : Z1 * (x2 * (Z1 * Z1) - x1 * Z1 ^ 2) ≠ 0 := by rw [← hX1]; exact hZ3
    field_simp [hZ1, hden, hden', hZ3']
    ring

/-- Fixed measurement increment for one conditional Jacobian mixed addition (`22,426,671` measurements). -/
def jacStepLen : Nat := 22426671

/-- Classical conditional Jacobian mixed addition: if `sel` is `true`, updates `(X1, Y1, Z1)` by
    adding constant affine `(x2, y2)`; if `sel` is `false`, preserves `(X1, Y1, Z1)`. -/
def clJacMixAdd {n : Nat} (cl0 cl1 : Wire) (s : Nat) (sel : Fin s)
    (X1 Y1 Z1 : ClVec 256 s) (x2 y2 : Nat) : Straight n s (s + jacStepLen) :=
  -- 0. Load constants x2, y2 (+512)
  let s0a := s + 256
  let p0a : Straight n s s0a := clConstVecP cl0 256 s x2
  let vX2 : ClVec 256 s0a := slotVec 256 s 0 1 s0a (fun i => by omega)
  let s0b := s0a + 256
  let p0b : Straight n s0a s0b := clConstVecP cl0 256 s0a y2
  let vY2 : ClVec 256 s0b := slotVec 256 s0a 0 1 s0b (fun i => by omega)
  -- 1. Z1Z1 = Z1 * Z1
  let s1 := s0b + 2034432
  let p1 : Straight n s0b s1 := clMulModP cl0 cl1 s0b (castVec (by omega) Z1) (castVec (by omega) Z1)
  let vZ1Z1 := clMulModPOut s0b
  -- 2. U2 = x2 * Z1Z1
  let s2 := s1 + 2034432
  let p2 : Straight n s1 s2 := clMulModP cl0 cl1 s1 (castVec (by omega) vX2) vZ1Z1
  let vU2 := clMulModPOut s1
  -- 3. Z1Z1Z1 = Z1 * Z1Z1
  let s3 := s2 + 2034432
  let p3 : Straight n s2 s3 := clMulModP cl0 cl1 s2 (castVec (by omega) Z1) (castVec (by omega) vZ1Z1)
  let vZ1Z1Z1 := clMulModPOut s2
  -- 4. S2 = y2 * Z1Z1Z1
  let s4 := s3 + 2034432
  let p4 : Straight n s3 s4 := clMulModP cl0 cl1 s3 (castVec (by omega) vY2) vZ1Z1Z1
  let vS2 := clMulModPOut s3
  -- 5. H = U2 - X1
  let s5 := s4 + 6919
  let p5 : Straight n s4 s5 := clSubModP cl0 cl1 s4 (castVec (by omega) vU2) (castVec (by omega) X1)
  let vH := clSubModPOut s4
  -- 6. R = S2 - Y1
  let s6 := s5 + 6919
  let p6 : Straight n s5 s6 := clSubModP cl0 cl1 s5 (castVec (by omega) vS2) (castVec (by omega) Y1)
  let vR := clSubModPOut s5
  -- 7. HH = H * H
  let s7 := s6 + 2034432
  let p7 : Straight n s6 s7 := clMulModP cl0 cl1 s6 (castVec (by omega) vH) (castVec (by omega) vH)
  let vHH := clMulModPOut s6
  -- 8. HHH = H * HH
  let s8 := s7 + 2034432
  let p8 : Straight n s7 s8 := clMulModP cl0 cl1 s7 (castVec (by omega) vH) vHH
  let vHHH := clMulModPOut s7
  -- 9. V = X1 * HH
  let s9 := s8 + 2034432
  let p9 : Straight n s8 s9 := clMulModP cl0 cl1 s8 (castVec (by omega) X1) (castVec (by omega) vHH)
  let vV := clMulModPOut s8
  -- 10. RR = R * R
  let s10 := s9 + 2034432
  let p10 : Straight n s9 s10 := clMulModP cl0 cl1 s9 (castVec (by omega) vR) (castVec (by omega) vR)
  let vRR := clMulModPOut s9
  -- 11. twoV = V + V
  let s11 := s10 + 3589
  let p11 : Straight n s10 s11 := clAddModP cl0 cl1 s10 (castVec (by omega) vV) (castVec (by omega) vV)
  let v2V := clAddModPOut s10
  -- 12. X3a = RR - HHH
  let s12 := s11 + 6919
  let p12 : Straight n s11 s12 := clSubModP cl0 cl1 s11 (castVec (by omega) vRR) (castVec (by omega) vHHH)
  let vX3a := clSubModPOut s11
  -- 13. X3 = X3a - twoV
  let s13 := s12 + 6919
  let p13 : Straight n s12 s13 := clSubModP cl0 cl1 s12 vX3a (castVec (by omega) v2V)
  let vX3 := clSubModPOut s12
  -- 14. VmX3 = V - X3
  let s14 := s13 + 6919
  let p14 : Straight n s13 s14 := clSubModP cl0 cl1 s13 (castVec (by omega) vV) vX3
  let vVmX3 := clSubModPOut s13
  -- 15. RVmX3 = R * VmX3
  let s15 := s14 + 2034432
  let p15 : Straight n s14 s15 := clMulModP cl0 cl1 s14 (castVec (by omega) vR) vVmX3
  let vRVmX3 := clMulModPOut s14
  -- 16. Y1HHH = Y1 * HHH
  let s16 := s15 + 2034432
  let p16 : Straight n s15 s16 := clMulModP cl0 cl1 s15 (castVec (by omega) Y1) (castVec (by omega) vHHH)
  let vY1HHH := clMulModPOut s15
  -- 17. Y3 = RVmX3 - Y1HHH
  let s17 := s16 + 6919
  let p17 : Straight n s16 s17 := clSubModP cl0 cl1 s16 (castVec (by omega) vRVmX3) vY1HHH
  let vY3 := clSubModPOut s16
  -- 18. Z3 = Z1 * H
  let s18 := s17 + 2034432
  let p18 : Straight n s17 s18 := clMulModP cl0 cl1 s17 (castVec (by omega) Z1) (castVec (by omega) vH)
  let vZ3 := clMulModPOut s17
  -- 19-21. Conditional mux on `sel` (+2304)
  let s19 := s18 + 3 * 256
  let p19 : Straight n s18 s19 := clMuxVecP cl0 cl1 256 s18 (Fin.castLE (by omega) sel) (castVec (by omega) vX3) (castVec (by omega) X1)
  let s20 := s19 + 3 * 256
  let p20 : Straight n s19 s20 := clMuxVecP cl0 cl1 256 s19 (Fin.castLE (by omega) sel) (castVec (by omega) vY3) (castVec (by omega) Y1)
  let s21 := s20 + 3 * 256
  let p21 : Straight n s20 s21 := clMuxVecP cl0 cl1 256 s20 (Fin.castLE (by omega) sel) (castVec (by omega) vZ3) (castVec (by omega) Z1)
  let pA := (((((p0a.append p0b).append p1).append p2).append p3).append p4).append p5
  let pB := (((((p6.append p7).append p8).append p9).append p10).append p11).append p12
  let pC := (((((((p13.append p14).append p15).append p16).append p17).append p18).append p19).append p20).append p21
  castStraight (by unfold jacStepLen; omega) ((pA.append pB).append pC)

def clJacOutX (s : Nat) : ClVec 256 (s + jacStepLen) :=
  fun i => Fin.cast (by unfold jacStepLen; omega)
    (Fin.castLE (by omega : s + 22424367 + 3 * 256 ≤ s + 22426671)
      (slotVec 256 (s + 22424367) 2 3 (s + 22424367 + 3 * 256) (fun j => by omega) i))

def clJacOutY (s : Nat) : ClVec 256 (s + jacStepLen) :=
  fun i => Fin.cast (by unfold jacStepLen; omega)
    (Fin.castLE (by omega : s + 22425135 + 3 * 256 ≤ s + 22426671)
      (slotVec 256 (s + 22425135) 2 3 (s + 22425135 + 3 * 256) (fun j => by omega) i))

def clJacOutZ (s : Nat) : ClVec 256 (s + jacStepLen) :=
  fun i => Fin.cast (by unfold jacStepLen; omega)
    (slotVec 256 (s + 22425903) 2 3 (s + 22425903 + 3 * 256) (fun j => by omega) i)

/-- Jacobian representation predicate: `(X, Y, Z)` are `< p`, `Z ≠ 0`, and `(X/Z^2, Y/Z^3) = affine(P)`. -/
def JacRep (X Y Z : Nat) (P : Point) : Prop :=
  X < ECDSAAdd.p ∧ Y < ECDSAAdd.p ∧ Z < ECDSAAdd.p ∧
  (Z : ShorECDLP.Fp) ≠ 0 ∧
  Secp256k1.coordinates P = some ((X : ShorECDLP.Fp) / (Z : ShorECDLP.Fp) ^ 2,
                                  (Y : ShorECDLP.Fp) / (Z : ShorECDLP.Fp) ^ 3)

/-- Flat non-branching `ClSpec` sequencer avoiding exponential `hp.hle` / `Exists` blowup. -/
private theorem ClSpec.seqWith {n s m e : Nat} {cl0 cl1 : Wire}
    {p : Straight n s m} {q : Straight n m e}
    {P : (Fin s → Bool) → (Fin m → Bool) → Prop}
    {Q : (Fin m → Bool) → (Fin e → Bool) → Prop}
    {R : (Fin s → Bool) → (Fin e → Bool) → Prop}
    (hsm : s ≤ m) (hme : m ≤ e)
    (hp : ClSpec cl0 cl1 p P) (hq : ClSpec cl0 cl1 q Q)
    (himp : ∀ h h1 h2,
      (∀ i : Fin s, h1 (Fin.castLE hsm i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE hme j) = h1 j) →
      P h h1 → Q h1 h2 → R h h2) :
    ClSpec cl0 cl1 (p.append q) R := by
  obtain ⟨ev1, hsd1, hpr1, hP1⟩ := hp.exists_eval
  obtain ⟨ev2, hsd2, hpr2, hQ2⟩ := hq.exists_eval
  let a : ClOp n cl0 cl1 s m := ⟨hsm, p, ev1, hpr1, hsd1⟩
  let b : ClOp n cl0 cl1 m e := ⟨hme, q, ev2, hpr2, hsd2⟩
  let ab := a.seq b
  have hslots : (p.append q).gateSlots ≤ 6 * (e - s) := by
    rw [straight_append_gateSlots]; have := hp.slots; have := hq.slots; omega
  exact ⟨ab.hle, hslots, ab.eval, ab.sound, ab.pres,
    fun h => himp h (ev1 h) (ev2 (ev1 h)) (hpr1 h) (hpr2 (ev1 h)) (hP1 h) (hQ2 (ev1 h))⟩

private theorem ClSpec.castEndWith {n s e e' : Nat} {cl0 cl1 : Wire}
    {p : Straight n s e} {P : (Fin s → Bool) → (Fin e → Bool) → Prop}
    {Q : (Fin s → Bool) → (Fin e' → Bool) → Prop}
    (heq : e = e') (hp : ClSpec cl0 cl1 p P)
    (himp : ∀ h (h' : Fin e' → Bool),
      P h (fun i => h' (Fin.cast heq i)) → Q h h') :
    ClSpec cl0 cl1 (castStraight heq p) Q := by
  subst heq
  exact hp.weaken (fun h h' _ hP => himp h h' hP)

set_option maxHeartbeats 2500000 in
theorem clJacMixAdd_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat)
    (sel : Fin s) (X1 Y1 Z1 : ClVec 256 s) (P Q : Point)
    (x2 y2 : Nat) (hx2 : x2 < ECDSAAdd.p) (hy2 : y2 < ECDSAAdd.p)
    (hQ : Secp256k1.coordinates Q = some ((x2 : ShorECDLP.Fp), (y2 : ShorECDLP.Fp)))
    (hPQ_ne : P ≠ Q) (hPQ_neg : P ≠ -Q) :
    ClSpec cl0 cl1 (clJacMixAdd (n := n) cl0 cl1 s sel X1 Y1 Z1 x2 y2) (fun h h' =>
      JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
      JacRep (clVecVal (clJacOutX s) h') (clVecVal (clJacOutY s) h') (clVecVal (clJacOutZ s) h')
        (if h sel then P + Q else P)) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  unfold clJacMixAdd
  let s0a := s + 256
  let vX2 : ClVec 256 s0a := slotVec 256 s 0 1 s0a (fun i => by omega)
  let s0b := s0a + 256
  let vY2 : ClVec 256 s0b := slotVec 256 s0a 0 1 s0b (fun i => by omega)
  let s1 := s0b + 2034432; let vZ1Z1 := clMulModPOut s0b
  let s2 := s1 + 2034432; let vU2 := clMulModPOut s1
  let s3 := s2 + 2034432; let vZ1Z1Z1 := clMulModPOut s2
  let s4 := s3 + 2034432; let vS2 := clMulModPOut s3
  let s5 := s4 + 6919; let vH := clSubModPOut s4
  let s6 := s5 + 6919; let vR := clSubModPOut s5
  let s7 := s6 + 2034432; let vHH := clMulModPOut s6
  let s8 := s7 + 2034432; let vHHH := clMulModPOut s7
  let s9 := s8 + 2034432; let vV := clMulModPOut s8
  let s10 := s9 + 2034432; let vRR := clMulModPOut s9
  let s11 := s10 + 3589; let v2V := clAddModPOut s10
  let s12 := s11 + 6919; let vX3a := clSubModPOut s11
  let s13 := s12 + 6919; let vX3 := clSubModPOut s12
  let s14 := s13 + 6919; let vVmX3 := clSubModPOut s13
  let s15 := s14 + 2034432; let vRVmX3 := clMulModPOut s14
  let s16 := s15 + 2034432; let vY1HHH := clMulModPOut s15
  let s17 := s16 + 6919; let vY3 := clSubModPOut s16
  let s18 := s17 + 2034432; let vZ3 := clMulModPOut s17
  let s19 := s18 + 3 * 256
  let s20 := s19 + 3 * 256
  let s21 := s20 + 3 * 256
  -- Helper for transporting `castVec` across a single step prefix
  have htr : ∀ {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (v : ClVec 256 a)
      (hb : Fin b → Bool) (hc : Fin c → Bool),
      (∀ j : Fin b, hc (Fin.castLE hbc j) = hb j) →
      clVecVal (castVec (hab.trans hbc) v) hc = clVecVal (castVec hab v) hb := by
    intro a b c hab hbc v hb hc hpr
    apply clVecVal_congr_end; intro i
    simpa only [castVec, Fin.castLE_castLE] using hpr (Fin.castLE hab (v i))
  -- Block A (`s -> s5`): computes `vS2` and `vH`
  have hA0b : ClSpec cl0 cl1
      ((clConstVecP (n := n) cl0 256 s x2).append (clConstVecP cl0 256 s0a y2))
      (fun _ h0b => clVecVal (castVec (by omega) vX2) h0b = x2 ∧ clVecVal vY2 h0b = y2) :=
    ClSpec.seqWith (by omega) (by omega)
      (clConstVecP_spec (n := n) cl0 cl1 256 s x2)
      (clConstVecP_spec (n := n) cl0 cl1 256 s0a y2)
      (fun _ h0a h0b _ hpr e0a e0b =>
        ⟨by rw [clVecVal_castVec _ _ h0a h0b hpr, e0a]; exact Nat.mod_eq_of_lt (hx2.trans p_lt_two256),
         by rw [e0b]; exact Nat.mod_eq_of_lt (hy2.trans p_lt_two256)⟩)
  have hA1 : ClSpec cl0 cl1 _
      (fun h h1 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vX2) h1 = x2 ∧
        clVecVal (castVec (by omega) vY2) h1 = y2 ∧
        clVecVal vZ1Z1 h1 < ECDSAAdd.p ∧
        (clVecVal vZ1Z1 h1 : ShorECDLP.Fp) = (clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hA0b
      (clMulModP_spec (n := n) cl0 cl1 hne s0b (castVec (by omega) Z1) (castVec (by omega) Z1))
      (fun h h0b h1 hp1 hp2 e0 e1 hr => by
        have hZ : clVecVal (castVec (by omega) Z1) h0b = clVecVal Z1 h := clVecVal_castVec _ _ h h0b hp1
        have hm := e1 (hZ ▸ hr.2.2.1) (hZ ▸ hr.2.2.1)
        exact ⟨(htr (by omega) (by omega) vX2 h0b h1 hp2).trans e0.1,
               (clVecVal_castVec _ _ h0b h1 hp2).trans e0.2,
               hm.2, by rw [hm.1, hZ, ZMod.natCast_zmod_val]⟩)
  have hA2 : ClSpec cl0 cl1 _
      (fun h h2 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vY2) h2 = y2 ∧
        clVecVal (castVec (by omega) vZ1Z1) h2 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vZ1Z1) h2 : ShorECDLP.Fp) = (clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp) ∧
        clVecVal vU2 h2 < ECDSAAdd.p ∧
        (clVecVal vU2 h2 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hA1
      (clMulModP_spec (n := n) cl0 cl1 hne s1 (castVec (by omega) vX2) vZ1Z1)
      (fun h h1 h2 _ hp2 e1 e2 hr => by
        obtain ⟨hx, hy, hzz_lt, hzz_fp⟩ := e1 hr
        have hm := e2 (hx ▸ hx2) hzz_lt
        have hzz2 := clVecVal_castVec (by omega : s1 ≤ s2) vZ1Z1 h1 h2 hp2
        exact ⟨(htr (by omega) (by omega) vY2 h1 h2 hp2).trans hy,
               hzz2 ▸ hzz_lt, by rw [hzz2, hzz_fp],
               hm.2, by rw [hm.1, hx, ZMod.natCast_zmod_val, hzz_fp]⟩)
  have hA3 : ClSpec cl0 cl1 _
      (fun h h3 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vY2) h3 = y2 ∧
        clVecVal (castVec (by omega) vU2) h3 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vU2) h3 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) ∧
        clVecVal vZ1Z1Z1 h3 < ECDSAAdd.p ∧
        (clVecVal vZ1Z1Z1 h3 : ShorECDLP.Fp) = (clVecVal Z1 h : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hA2
      (clMulModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) Z1) (castVec (by omega) vZ1Z1))
      (fun h h2 h3 hp1 hp2 e2 e3 hr => by
        obtain ⟨hy, hzz_lt, hzz_fp, hu_lt, hu_fp⟩ := e2 hr
        have hZ : clVecVal (castVec (by omega) Z1) h2 = clVecVal Z1 h := clVecVal_castVec _ _ h h2 hp1
        have hm := e3 (hZ ▸ hr.2.2.1) hzz_lt
        have hu3 := clVecVal_castVec (by omega : s2 ≤ s3) vU2 h2 h3 hp2
        exact ⟨(htr (by omega) (by omega) vY2 h2 h3 hp2).trans hy,
               hu3 ▸ hu_lt, by rw [hu3, hu_fp],
               hm.2, by rw [hm.1, hZ, ZMod.natCast_zmod_val, hzz_fp]⟩)
  have hA4 : ClSpec cl0 cl1 _
      (fun h h4 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vU2) h4 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vU2) h4 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) ∧
        clVecVal vS2 h4 < ECDSAAdd.p ∧
        (clVecVal vS2 h4 : ShorECDLP.Fp) = (y2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)))) :=
    ClSpec.seqWith (by omega) (by omega) hA3
      (clMulModP_spec (n := n) cl0 cl1 hne s3 (castVec (by omega) vY2) vZ1Z1Z1)
      (fun h h3 h4 _ hp2 e3 e4 hr => by
        obtain ⟨hy, hu_lt, hu_fp, hzzz_lt, hzzz_fp⟩ := e3 hr
        have hm := e4 (hy ▸ hy2) hzzz_lt
        have hu4 := htr (by omega) (by omega) vU2 h3 h4 hp2
        exact ⟨hu4 ▸ hu_lt, by rw [hu4, hu_fp],
               hm.2, by rw [hm.1, hy, ZMod.natCast_zmod_val, hzzz_fp]⟩)
  have hA : ClSpec cl0 cl1 _
      (fun h h5 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) = (y2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp))) ∧
        clVecVal vH h5 < ECDSAAdd.p ∧
        (clVecVal vH h5 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) - (clVecVal X1 h : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hA4
      (clSubModP_spec (n := n) cl0 cl1 hne s4 (castVec (by omega) vU2) (castVec (by omega) X1))
      (fun h h4 h5 hp1 hp2 e4 e5 hr => by
        obtain ⟨hu_lt, hu_fp, hs2_lt, hs2_fp⟩ := e4 hr
        have hX : clVecVal (castVec (by omega) X1) h4 = clVecVal X1 h := clVecVal_castVec _ _ h h4 hp1
        have hm := e5 hu_lt (hX ▸ hr.1)
        have hs25 := clVecVal_castVec (by omega : s4 ≤ s5) vS2 h4 h5 hp2
        exact ⟨hs25 ▸ hs2_lt, by rw [hs25, hs2_fp],
               hm.2, by rw [hm.1, hX, ZMod.natCast_zmod_val, hu_fp]⟩)
  -- Block B (`s5 -> s12`): computes `vR, vHHH, vV, v2V, vX3a`
  have hB7 : ClSpec cl0 cl1 _
      (fun h5 h7 =>
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h7 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h7 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal vHH h7 < ECDSAAdd.p ∧
        (clVecVal vHH h7 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega)
      (clSubModP_spec (n := n) cl0 cl1 hne s5 (castVec (by omega) vS2) (castVec (by omega) Y1))
      (clMulModP_spec (n := n) cl0 cl1 hne s6 (castVec (by omega) vH) (castVec (by omega) vH))
      (fun h5 h6 h7 hp1 hp2 e6 e7 hs2 hy hh => by
        have hm6 := e6 hs2 hy
        have hH6 : clVecVal (castVec (by omega) vH) h6 = clVecVal vH h5 := clVecVal_castVec _ _ h5 h6 hp1
        have hm7 := e7 (hH6 ▸ hh) (hH6 ▸ hh)
        have hR7 := clVecVal_castVec (by omega : s6 ≤ s7) vR h6 h7 hp2
        exact ⟨hR7 ▸ hm6.2, by rw [hR7, hm6.1, ZMod.natCast_zmod_val],
               hm7.2, by rw [hm7.1, hH6, ZMod.natCast_zmod_val]⟩)
  have hB8 : ClSpec cl0 cl1 _
      (fun h5 h8 =>
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h8 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h8 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHH) h8 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHH) h8 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp) ∧
        clVecVal vHHH h8 < ECDSAAdd.p ∧
        (clVecVal vHHH h8 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hB7
      (clMulModP_spec (n := n) cl0 cl1 hne s7 (castVec (by omega) vH) vHH)
      (fun h5 h7 h8 hp1 hp2 e7 e8 hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhh_lt, hhh_fp⟩ := e7 hs2 hy hh
        have hH7 : clVecVal (castVec (by omega) vH) h7 = clVecVal vH h5 := clVecVal_castVec _ _ h5 h7 hp1
        have hm := e8 (hH7 ▸ hh) hhh_lt
        have hR8 := htr (by omega) (by omega) vR h7 h8 hp2
        have hHH8 := clVecVal_castVec (by omega : s7 ≤ s8) vHH h7 h8 hp2
        exact ⟨hR8 ▸ hr_lt, by rw [hR8, hr_fp], hHH8 ▸ hhh_lt, by rw [hHH8, hhh_fp],
               hm.2, by rw [hm.1, hH7, ZMod.natCast_zmod_val, hhh_fp]⟩)
  have hB9 : ClSpec cl0 cl1 _
      (fun h5 h9 =>
        clVecVal (castVec (by omega) X1) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h9 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h9 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h9 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h9 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal vV h9 < ECDSAAdd.p ∧
        (clVecVal vV h9 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) X1) h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hB8
      (clMulModP_spec (n := n) cl0 cl1 hne s8 (castVec (by omega) X1) (castVec (by omega) vHH))
      (fun h5 h8 h9 hp1 hp2 e8 e9 hx hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhh_lt, hhh_fp, hhhh_lt, hhhh_fp⟩ := e8 hs2 hy hh
        have hX8 := htr (by omega) (by omega) X1 h5 h8 hp1
        have hm := e9 (hX8 ▸ hx) hhh_lt
        have hR9 := htr (by omega) (by omega) vR h8 h9 hp2
        have hHHH9 := clVecVal_castVec (by omega : s8 ≤ s9) vHHH h8 h9 hp2
        exact ⟨hR9 ▸ hr_lt, by rw [hR9, hr_fp], hHHH9 ▸ hhhh_lt, by rw [hHHH9, hhhh_fp],
               hm.2, by rw [hm.1, hX8, ZMod.natCast_zmod_val, hhh_fp]⟩)
  have hB10 : ClSpec cl0 cl1 _
      (fun h5 h10 =>
        clVecVal (castVec (by omega) X1) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h10 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h10 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h10 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h10 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vV) h10 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vV) h10 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) X1) h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal vRR h10 < ECDSAAdd.p ∧
        (clVecVal vRR h10 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h10 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vR) h10 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hB9
      (clMulModP_spec (n := n) cl0 cl1 hne s9 (castVec (by omega) vR) (castVec (by omega) vR))
      (fun h5 h9 h10 _ hp2 e9 e10 hx hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp⟩ := e9 hx hs2 hy hh
        have hm := e10 hr_lt hr_lt
        have hR10 := htr (by omega) (by omega) vR h9 h10 hp2
        have hHHH10 := htr (by omega) (by omega) vHHH h9 h10 hp2
        have hV10 := clVecVal_castVec (by omega : s9 ≤ s10) vV h9 h10 hp2
        exact ⟨hR10 ▸ hr_lt, by rw [hR10, hr_fp], hHHH10 ▸ hhhh_lt, by rw [hHHH10, hhhh_fp],
               hV10 ▸ hv_lt, by rw [hV10, hv_fp], hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hR10]⟩)
  have hB11 : ClSpec cl0 cl1 _
      (fun h5 h11 =>
        clVecVal (castVec (by omega) X1) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h11 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h11 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h11 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h11 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vV) h11 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vV) h11 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) X1) h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vRR) h11 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vRR) h11 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h11 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vR) h11 : ShorECDLP.Fp) ∧
        clVecVal v2V h11 < ECDSAAdd.p ∧
        (clVecVal v2V h11 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vV) h11 : ShorECDLP.Fp) + (clVecVal (castVec (by omega) vV) h11 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hB10
      (clAddModP_spec (n := n) cl0 cl1 hne s10 (castVec (by omega) vV) (castVec (by omega) vV))
      (fun h5 h10 h11 _ hp2 e10 e11 hx hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp, hrr_lt, hrr_fp⟩ := e10 hx hs2 hy hh
        have hm := e11 hv_lt hv_lt
        have hR11 := htr (by omega) (by omega) vR h10 h11 hp2
        have hHHH11 := htr (by omega) (by omega) vHHH h10 h11 hp2
        have hV11 := htr (by omega) (by omega) vV h10 h11 hp2
        have hRR11 := clVecVal_castVec (by omega : s10 ≤ s11) vRR h10 h11 hp2
        exact ⟨hR11 ▸ hr_lt, by rw [hR11, hr_fp], hHHH11 ▸ hhhh_lt, by rw [hHHH11, hhhh_fp],
               hV11 ▸ hv_lt, by rw [hV11, hv_fp], hRR11 ▸ hrr_lt, by rw [hRR11, hR11, hrr_fp],
               by rw [hm]; exact Nat.mod_lt _ p_pos,
               by rw [hm, ZMod.natCast_mod, Nat.cast_add, hV11]⟩)
  have hB : ClSpec cl0 cl1 _
      (fun h5 h12 =>
        clVecVal (castVec (by omega) X1) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) X1) h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) + (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) ∧
        clVecVal vX3a h12 < ECDSAAdd.p ∧
        (clVecVal vX3a h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hB11
      (clSubModP_spec (n := n) cl0 cl1 hne s11 (castVec (by omega) vRR) (castVec (by omega) vHHH))
      (fun h5 h11 h12 _ hp2 e11 e12 hx hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp, hrr_lt, hrr_fp, h2v_lt, h2v_fp⟩ := e11 hx hs2 hy hh
        have hm := e12 hrr_lt hhhh_lt
        have hR12 := htr (by omega) (by omega) vR h11 h12 hp2
        have hHHH12 := htr (by omega) (by omega) vHHH h11 h12 hp2
        have hV12 := htr (by omega) (by omega) vV h11 h12 hp2
        have h2V12 := clVecVal_castVec (by omega : s11 ≤ s12) v2V h11 h12 hp2
        exact ⟨hR12 ▸ hr_lt, by rw [hR12, hr_fp], hHHH12 ▸ hhhh_lt, by rw [hHHH12, hhhh_fp],
               hV12 ▸ hv_lt, by rw [hV12, hv_fp], h2V12 ▸ h2v_lt, by rw [h2V12, hV12, h2v_fp],
               hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hrr_fp, hR12, hHHH12]⟩)
  -- Block C (`s12 -> s21`): computes `vX3, vY3, vZ3` and muxes into `(s18, s19, s20)`
  have hC14 : ClSpec cl0 cl1 _
      (fun h12 h14 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h14 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h14 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal vVmX3 h14 < ECDSAAdd.p ∧
        (clVecVal vVmX3 h14 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h14 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega)
      (clSubModP_spec (n := n) cl0 cl1 hne s12 vX3a (castVec (by omega) v2V))
      (clSubModP_spec (n := n) cl0 cl1 hne s13 (castVec (by omega) vV) vX3)
      (fun h12 h13 h14 hp1 hp2 e13 e14 hx3a h2v hv => by
        have hm13 := e13 hx3a h2v
        have hV13 := htr (by omega) (by omega) vV h12 h13 hp1
        have hm14 := e14 (hV13 ▸ hv) hm13.2
        have hX3_14 := clVecVal_castVec (by omega : s13 ≤ s14) vX3 h13 h14 hp2
        exact ⟨hX3_14 ▸ hm13.2, by rw [hX3_14, hm13.1, ZMod.natCast_zmod_val],
               hm14.2, by rw [hm14.1, hV13, ZMod.natCast_zmod_val, hX3_14]⟩)
  have hC15 : ClSpec cl0 cl1 _
      (fun h12 h15 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h15 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h15 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal vRVmX3 h15 < ECDSAAdd.p ∧
        (clVecVal vRVmX3 h15 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h15 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hC14
      (clMulModP_spec (n := n) cl0 cl1 hne s14 (castVec (by omega) vR) vVmX3)
      (fun h12 h14 h15 hp1 hp2 e14 e15 hx3a h2v hv hr => by
        obtain ⟨hx3_lt, hx3_fp, hvm_lt, hvm_fp⟩ := e14 hx3a h2v hv
        have hR14 := htr (by omega) (by omega) vR h12 h14 hp1
        have hm := e15 (hR14 ▸ hr) hvm_lt
        have hX3_15 := htr (by omega) (by omega) vX3 h14 h15 hp2
        exact ⟨hX3_15 ▸ hx3_lt, by rw [hX3_15, hx3_fp],
               hm.2, by rw [hm.1, hR14, ZMod.natCast_zmod_val, hvm_fp, hX3_15]⟩)
  have hC16 : ClSpec cl0 cl1 _
      (fun h12 h16 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h16 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h16 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vRVmX3) h16 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vRVmX3) h16 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h16 : ShorECDLP.Fp)) ∧
        clVecVal vY1HHH h16 < ECDSAAdd.p ∧
        (clVecVal vY1HHH h16 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hC15
      (clMulModP_spec (n := n) cl0 cl1 hne s15 (castVec (by omega) Y1) (castVec (by omega) vHHH))
      (fun h12 h15 h16 hp1 hp2 e15 e16 hx3a h2v hv hr hy hhhh => by
        obtain ⟨hx3_lt, hx3_fp, hrv_lt, hrv_fp⟩ := e15 hx3a h2v hv hr
        have hY15 := htr (by omega) (by omega) Y1 h12 h15 hp1
        have hHHH15 := htr (by omega) (by omega) vHHH h12 h15 hp1
        have hm := e16 (hY15 ▸ hy) (hHHH15 ▸ hhhh)
        have hX3_16 := htr (by omega) (by omega) vX3 h15 h16 hp2
        have hRV16 := clVecVal_castVec (by omega : s15 ≤ s16) vRVmX3 h15 h16 hp2
        exact ⟨hX3_16 ▸ hx3_lt, by rw [hX3_16, hx3_fp], hRV16 ▸ hrv_lt, by rw [hRV16, hX3_16, hrv_fp],
               hm.2, by rw [hm.1, hY15, hHHH15, ZMod.natCast_zmod_val]⟩)
  have hC17 : ClSpec cl0 cl1 _
      (fun h12 h17 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h17 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h17 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal vY3 h17 < ECDSAAdd.p ∧
        (clVecVal vY3 h17 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h17 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hC16
      (clSubModP_spec (n := n) cl0 cl1 hne s16 (castVec (by omega) vRVmX3) vY1HHH)
      (fun h12 h16 h17 _ hp2 e16 e17 hx3a h2v hv hr hy hhhh => by
        obtain ⟨hx3_lt, hx3_fp, hrv_lt, hrv_fp, hyh_lt, hyh_fp⟩ := e16 hx3a h2v hv hr hy hhhh
        have hm := e17 hrv_lt hyh_lt
        have hX3_17 := htr (by omega) (by omega) vX3 h16 h17 hp2
        exact ⟨hX3_17 ▸ hx3_lt, by rw [hX3_17, hx3_fp],
               hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hrv_fp, hyh_fp, hX3_17]⟩)
  have hC18 : ClSpec cl0 cl1 _
      (fun h12 h18 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Z1) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h18 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h18 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vY3) h18 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vY3) h18 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h18 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) ∧
        clVecVal vZ3 h18 < ECDSAAdd.p ∧
        (clVecVal vZ3 h18 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Z1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hC17
      (clMulModP_spec (n := n) cl0 cl1 hne s17 (castVec (by omega) Z1) (castVec (by omega) vH))
      (fun h12 h17 h18 hp1 hp2 e17 e18 hx3a h2v hv hr hy hhhh hz hh => by
        obtain ⟨hx3_lt, hx3_fp, hy3_lt, hy3_fp⟩ := e17 hx3a h2v hv hr hy hhhh
        have hZ17 := htr (by omega) (by omega) Z1 h12 h17 hp1
        have hH17 := htr (by omega) (by omega) vH h12 h17 hp1
        have hm := e18 (hZ17 ▸ hz) (hH17 ▸ hh)
        have hX3_18 := htr (by omega) (by omega) vX3 h17 h18 hp2
        have hY3_18 := clVecVal_castVec (by omega : s17 ≤ s18) vY3 h17 h18 hp2
        exact ⟨hX3_18 ▸ hx3_lt, by rw [hX3_18, hx3_fp], hY3_18 ▸ hy3_lt, by rw [hY3_18, hX3_18, hy3_fp],
               hm.2, by rw [hm.1, hZ17, hH17, ZMod.natCast_zmod_val]⟩)
  let mX : ClVec 256 s19 := slotVec 256 s18 2 3 s19 (fun j => by omega)
  let mY : ClVec 256 s20 := slotVec 256 s19 2 3 s20 (fun j => by omega)
  let mZ : ClVec 256 s21 := slotVec 256 s20 2 3 s21 (fun j => by omega)
  have hC19 : ClSpec cl0 cl1 _
      (fun h12 h19 =>
        (clVecVal vX3a h12 < ECDSAAdd.p → clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Z1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vX3) h19 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vX3) h19 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vY3) h19 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vY3) h19 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h19 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vZ3) h19 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vZ3) h19 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Z1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal mX h19 = if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vX3) h19 else clVecVal (castVec (by omega) X1) h12) :=
    ClSpec.seqWith (by omega) (by omega) hC18
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s18 (Fin.castLE (by omega) sel) (castVec (by omega) vX3) (castVec (by omega) X1))
      (fun h12 h18 h19 hp1 hp2 e18 e19 => by
        have hX3_19 := htr (by omega) (by omega) vX3 h18 h19 hp2
        have hY3_19 := htr (by omega) (by omega) vY3 h18 h19 hp2
        have hZ3_19 := clVecVal_castVec (by omega : s18 ≤ s19) vZ3 h18 h19 hp2
        have hX18 := htr (by omega) (by omega) X1 h12 h18 hp1
        have hsel18 : h18 (Fin.castLE (by omega) sel) = h12 (Fin.castLE (by omega) sel) := by
          simpa only [Fin.castLE_castLE] using hp1 (Fin.castLE (by omega) sel)
        refine ⟨fun hx3a h2v hv hr hy hhhh hz hh => ?_, ?_⟩
        · obtain ⟨a, b, c, d, e, f⟩ := e18 hx3a h2v hv hr hy hhhh hz hh
          exact ⟨hX3_19 ▸ a, by rw [hX3_19, b], hY3_19 ▸ c, by rw [hY3_19, hX3_19, d], hZ3_19 ▸ e, by rw [hZ3_19, f]⟩
        · rw [e19, hsel18, hX3_19, hX18])
  have hC20 : ClSpec cl0 cl1 _
      (fun h12 h20 =>
        (clVecVal vX3a h12 < ECDSAAdd.p → clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Z1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vX3) h20 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vX3) h20 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vY3) h20 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vY3) h20 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h20 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vZ3) h20 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vZ3) h20 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Z1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) mX) h20 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vX3) h20 else clVecVal (castVec (by omega) X1) h12) ∧
        clVecVal mY h20 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vY3) h20 else clVecVal (castVec (by omega) Y1) h12)) :=
    ClSpec.seqWith (by omega) (by omega) hC19
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s19 (Fin.castLE (by omega) sel) (castVec (by omega) vY3) (castVec (by omega) Y1))
      (fun h12 h19 h20 hp1 hp2 e19 e20 => by
        have hX3_20 := htr (by omega) (by omega) vX3 h19 h20 hp2
        have hY3_20 := htr (by omega) (by omega) vY3 h19 h20 hp2
        have hZ3_20 := htr (by omega) (by omega) vZ3 h19 h20 hp2
        have hmX20 := clVecVal_castVec (by omega : s19 ≤ s20) mX h19 h20 hp2
        have hY19 := htr (by omega) (by omega) Y1 h12 h19 hp1
        have hsel19 : h19 (Fin.castLE (by omega) sel) = h12 (Fin.castLE (by omega) sel) := by
          simpa only [Fin.castLE_castLE] using hp1 (Fin.castLE (by omega) sel)
        refine ⟨fun hx3a h2v hv hr hy hhhh hz hh => ?_, by rw [hmX20, e19.2, hX3_20], by rw [e20, hsel19, hY3_20, hY19]⟩
        obtain ⟨a, b, c, d, e, f⟩ := e19.1 hx3a h2v hv hr hy hhhh hz hh
        exact ⟨hX3_20 ▸ a, by rw [hX3_20, b], hY3_20 ▸ c, by rw [hY3_20, hX3_20, d], hZ3_20 ▸ e, by rw [hZ3_20, f]⟩)
  have hC : ClSpec cl0 cl1 _
      (fun h12 h21 =>
        (clVecVal vX3a h12 < ECDSAAdd.p → clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Z1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vX3) h21 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vX3) h21 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vY3) h21 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vY3) h21 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h21 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vZ3) h21 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vZ3) h21 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Z1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) mX) h21 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vX3) h21 else clVecVal (castVec (by omega) X1) h12) ∧
        clVecVal (castVec (by omega) mY) h21 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vY3) h21 else clVecVal (castVec (by omega) Y1) h12) ∧
        clVecVal mZ h21 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vZ3) h21 else clVecVal (castVec (by omega) Z1) h12)) :=
    ClSpec.seqWith (by omega) (by omega) hC20
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s20 (Fin.castLE (by omega) sel) (castVec (by omega) vZ3) (castVec (by omega) Z1))
      (fun h12 h20 h21 hp1 hp2 e20 e21 => by
        have hX3_21 := htr (by omega) (by omega) vX3 h20 h21 hp2
        have hY3_21 := htr (by omega) (by omega) vY3 h20 h21 hp2
        have hZ3_21 := htr (by omega) (by omega) vZ3 h20 h21 hp2
        have hmX21 := htr (by omega) (by omega) mX h20 h21 hp2
        have hmY21 := clVecVal_castVec (by omega : s20 ≤ s21) mY h20 h21 hp2
        have hZ20 := htr (by omega) (by omega) Z1 h12 h20 hp1
        have hsel20 : h20 (Fin.castLE (by omega) sel) = h12 (Fin.castLE (by omega) sel) := by
          simpa only [Fin.castLE_castLE] using hp1 (Fin.castLE (by omega) sel)
        refine ⟨fun hx3a h2v hv hr hy hhhh hz hh => ?_,
          by rw [hmX21, e20.2.1, hX3_21], by rw [hmY21, e20.2.2, hY3_21], by rw [e21, hsel20, hZ3_21, hZ20]⟩
        obtain ⟨a, b, c, d, e, f⟩ := e20.1 hx3a h2v hv hr hy hhhh hz hh
        exact ⟨hX3_21 ▸ a, by rw [hX3_21, b], hY3_21 ▸ c, by rw [hY3_21, hX3_21, d], hZ3_21 ▸ e, by rw [hZ3_21, f]⟩)
  -- Combine `hA`, `hB`, `hC` cleanly via just 2 `seqWith` calls!
  have hAB : ClSpec cl0 cl1 _
      (fun h h12 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) - (clVecVal X1 h : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) = (y2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp))) - (clVecVal Y1 h : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) = (clVecVal X1 h : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) + (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) ∧
        clVecVal vX3a h12 < ECDSAAdd.p ∧
        (clVecVal vX3a h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hA hB
      (fun h h5 h12 hp1 hp2 eA eB hr => by
        obtain ⟨hs2_lt, hs2_fp, hh_lt, hh_fp⟩ := eA hr
        have hX5 := clVecVal_castVec (by omega : s ≤ s5) X1 h h5 hp1
        have hY5 := clVecVal_castVec (by omega : s ≤ s5) Y1 h h5 hp1
        obtain ⟨hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp, h2v_lt, h2v_fp, hx3a_lt, hx3a_fp⟩ :=
          eB (hX5 ▸ hr.1) hs2_lt (hY5 ▸ hr.2.1) hh_lt
        have hH12 := clVecVal_castVec (by omega : s5 ≤ s12) vH h5 h12 hp2
        exact ⟨hH12 ▸ hh_lt, by rw [hH12, hh_fp],
               hr_lt, by rw [hr_fp, hs2_fp, hY5],
               hhhh_lt, by rw [hhhh_fp, hH12],
               hv_lt, by rw [hv_fp, hX5, hH12],
               h2v_lt, h2v_fp, hx3a_lt, hx3a_fp⟩)
  have hs18_eq : s18 = s + 22424367 := by
    change (((((((((((((((((((s + 256) + 256) + 2034432) + 2034432) + 2034432) + 2034432) + 6919) + 6919) + 2034432) + 2034432) + 2034432) + 2034432) + 3589) + 6919) + 6919) + 6919) + 2034432) + 2034432) + 6919) + 2034432 = s + 22424367
    omega
  have hs21_eq : s21 = s + jacStepLen := by
    change ((s18 + 3 * 256) + 3 * 256) + 3 * 256 = s + jacStepLen
    rw [hs18_eq]; unfold jacStepLen; omega
  have hABC : ClSpec cl0 cl1 _
      (fun h h21 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        JacRep (clVecVal (castVec (by omega) mX) h21) (clVecVal (castVec (by omega) mY) h21)
          (clVecVal mZ h21) (if h sel then P + Q else P)) :=
    ClSpec.seqWith (by omega) (by omega) hAB hC
    (fun h h12 h21 hp1 _ eAB eC hr => by
      obtain ⟨hX1_lt, hY1_lt, hZ1_lt, hZ1_nz, hP_coord⟩ := hr
      obtain ⟨hh_lt, hh_fp, hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp, h2v_lt, h2v_fp, hx3a_lt, hx3a_fp⟩ := eAB ⟨hX1_lt, hY1_lt, hZ1_lt, hZ1_nz, hP_coord⟩
      have hX12 := clVecVal_castVec (by omega : s ≤ s12) X1 h h12 hp1
      have hY12 := clVecVal_castVec (by omega : s ≤ s12) Y1 h h12 hp1
      have hZ12 := clVecVal_castVec (by omega : s ≤ s12) Z1 h h12 hp1
      have hsel12 : h12 (Fin.castLE (by omega) sel) = h sel := hp1 sel
      obtain ⟨hx3_lt, hx3_fp, hy3_lt, hy3_fp, hz3_lt, hz3_fp⟩ :=
        eC.1 hx3a_lt h2v_lt hv_lt hr_lt (hY12 ▸ hY1_lt) hhhh_lt (hZ12 ▸ hZ1_lt) hh_lt
      have hmX : clVecVal (castVec (by omega) mX) h21 = if h sel then clVecVal (castVec (by omega) vX3) h21 else clVecVal X1 h := by
        rw [eC.2.1, hsel12, hX12]
      have hmY : clVecVal (castVec (by omega) mY) h21 = if h sel then clVecVal (castVec (by omega) vY3) h21 else clVecVal Y1 h := by
        rw [eC.2.2.1, hsel12, hY12]
      have hmZ : clVecVal mZ h21 = if h sel then clVecVal (castVec (by omega) vZ3) h21 else clVecVal Z1 h := by
        rw [eC.2.2.2, hsel12, hZ12]
      rw [hmX, hmY, hmZ]
      cases h sel
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hX1_lt, hY1_lt, hZ1_lt, hZ1_nz, hP_coord⟩
      · simp only [↓reduceIte]
        cases P with
        | zero => simp [Secp256k1.coordinates] at hP_coord
        | @some xP yP hP =>
          cases Q with
          | zero => simp [Secp256k1.coordinates] at hQ
          | @some xQ yQ hQns =>
            simp only [Secp256k1.coordinates_some, Option.some.injEq, Prod.mk.injEq] at hP_coord hQ
            obtain ⟨hxP, hyP⟩ := hP_coord
            obtain ⟨hxQ, hyQ⟩ := hQ
            let fX1 : ShorECDLP.Fp := (clVecVal X1 h : ShorECDLP.Fp)
            let fY1 : ShorECDLP.Fp := (clVecVal Y1 h : ShorECDLP.Fp)
            let fZ1 : ShorECDLP.Fp := (clVecVal Z1 h : ShorECDLP.Fp)
            let fx2 : ShorECDLP.Fp := (x2 : ShorECDLP.Fp)
            let fy2 : ShorECDLP.Fp := (y2 : ShorECDLP.Fp)
            have hx_ne : fX1 / fZ1 ^ 2 ≠ fx2 := by
              intro heq
              have hx_eq : xP = xQ := hxP.trans (heq.trans hxQ.symm)
              have hsq : yP ^ 2 = yQ ^ 2 := by
                have h1 := (Secp256k1.curve.toAffine.equation_iff xP yP).mp hP.left
                have h2 := (Secp256k1.curve.toAffine.equation_iff xQ yQ).mp hQns.left
                simp only [Secp256k1.curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1 h2
                rw [hx_eq] at h1; exact h1.trans h2.symm
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy_eq | hy_neg
              · apply hPQ_ne; apply Secp256k1.coordinates_injective
                simp [Secp256k1.coordinates_some, hx_eq, hy_eq]
              · apply hPQ_neg; apply Secp256k1.coordinates_injective
                simp [Secp256k1.coordinates_some, hx_eq, hy_neg, WeierstrassCurve.Affine.Point.neg_some,
                  Secp256k1.negY_eq_neg, Secp256k1.curve, curveA, curveB]
            have hsound := jacMixAdd_affine_sound fX1 fY1 fZ1 fx2 fy2
              (fZ1 * fZ1) (fx2 * (fZ1 * fZ1)) (fZ1 * (fZ1 * fZ1)) (fy2 * (fZ1 * (fZ1 * fZ1)))
              (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp)
              ((clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp))
              (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vX3) h21 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vY3) h21 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vZ3) h21 : ShorECDLP.Fp)
              hZ1_nz hx_ne rfl rfl rfl rfl hh_fp hr_fp rfl hhhh_fp hv_fp
              (by rw [hx3_fp, hx3a_fp, h2v_fp])
              (by rw [hy3_fp, hY12])
              (by rw [hz3_fp, hZ12])
            have hadd_coord : Secp256k1.coordinates ((.some hP : Point) + (.some hQns : Point)) =
                some (Secp256k1.genericX (fX1 / fZ1 ^ 2) (fY1 / fZ1 ^ 3) fx2 fy2,
                      Secp256k1.genericY (fX1 / fZ1 ^ 2) (fY1 / fZ1 ^ 3) fx2 fy2) := by
              have hne' : xP ≠ xQ := fun h => hx_ne (hxP.symm.trans (h.trans hxQ))
              rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne', Secp256k1.coordinates_some]
              congr 1; apply Prod.ext
              · rw [← Secp256k1.genericX_eq_mathlib hne', hxP, hyP, hxQ, hyQ]
              · rw [← Secp256k1.genericY_eq_mathlib hne', hxP, hyP, hxQ, hyQ]
            refine ⟨hx3_lt, hy3_lt, hz3_lt, hsound.1, ?_⟩
            rw [hadd_coord]
            exact congrArg some (Prod.ext hsound.2.1.symm hsound.2.2.symm))
  refine ClSpec.castEndWith hs21_eq hABC ?_
  intro h h' hrep_end hr
  have houtX : clVecVal (clJacOutX s) h' = clVecVal (castVec (by omega) mX) (fun i => h' (Fin.cast hs21_eq i)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [clJacOutX, mX, castVec, slotVec, Fin.val_cast, Fin.val_castLE]; rw [hs18_eq]))
  have houtY : clVecVal (clJacOutY s) h' = clVecVal (castVec (by omega) mY) (fun i => h' (Fin.cast hs21_eq i)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [clJacOutY, mY, castVec, slotVec, Fin.val_cast, Fin.val_castLE, s19]; rw [hs18_eq]))
  have houtZ : clVecVal (clJacOutZ s) h' = clVecVal mZ (fun i => h' (Fin.cast hs21_eq i)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [clJacOutZ, mZ, slotVec, Fin.val_cast, s20, s19]; rw [hs18_eq]))
  rw [houtX, houtY, houtZ]
  exact hrep_end hr

attribute [local irreducible] jacStepLen clJacMixAdd clJacOutX clJacOutY clJacOutZ

/-! ## Section 3. 256-Bit Near-Uniform `R_0` Classical Synthesis & Loader -/

def r0Scalar (r0 k : Nat) : Nat := 2 ^ 254 + 1 + r0 % 2 ^ k
def r0PointAt (r0 k : Nat) : Point := (r0Scalar r0 k) • G

def r0Scalar255 (r0 : Nat) : Nat :=
  if (r0 / 2 ^ 254) % 2 = 1 then 1 + r0 % 2 ^ 254 else 2 ^ 254 + 1 + r0 % 2 ^ 254

def r0Point255 (r0 : Nat) : Point := (r0Scalar255 r0) • G

def r0Point (r0 : Nat) : Point :=
  if (r0 / 2 ^ 255) % 2 = 1 then -(r0Point255 r0) else r0Point255 r0

def pow2GenX (i : Nat) : Nat := ((Secp256k1.coordinates ((2 ^ i) • G)).getD (0, 0)).1.val
def pow2GenY (i : Nat) : Nat := ((Secp256k1.coordinates ((2 ^ i) • G)).getD (0, 0)).2.val

def negPow254X : Nat := ((Secp256k1.coordinates (-((2 ^ 254) • G))).getD (0, 0)).1.val
def negPow254Y : Nat := ((Secp256k1.coordinates (-((2 ^ 254) • G))).getD (0, 0)).2.val

def baseR0X : Nat := ((Secp256k1.coordinates ((2 ^ 254 + 1) • G)).getD (0, 0)).1.val
def baseR0Y : Nat := ((Secp256k1.coordinates ((2 ^ 254 + 1) • G)).getD (0, 0)).2.val

theorem nsmul_G_ne_zero {m : Nat} (hm0 : 0 < m) (hm : m < order) : m • G ≠ 0 := by
  intro h
  have hdvd : order ∣ m := by
    rw [← Secp256k1.generator_order]
    exact addOrderOf_dvd_of_nsmul_eq_zero h
  have := Nat.le_of_dvd hm0 hdvd
  omega

theorem r0Scalar255_bounds (r0 : Nat) : 1 ≤ r0Scalar255 r0 ∧ r0Scalar255 r0 ≤ 2 ^ 255 := by
  have hlt := Nat.mod_lt r0 (show 0 < 2 ^ 254 by positivity)
  unfold r0Scalar255; split_ifs <;> omega

theorem r0Scalar255_mod (r0 : Nat) : r0Scalar255 (r0 % 2 ^ 255) = r0Scalar255 r0 := by
  have hmod1 : (r0 % 2 ^ 255) % 2 ^ 254 = r0 % 2 ^ 254 :=
    Nat.mod_mod_of_dvd r0 (Nat.pow_dvd_pow 2 (by decide))
  have hdiv : ((r0 % 2 ^ 255) / 2 ^ 254) % 2 = (r0 / 2 ^ 254) % 2 := by
    have hq : r0 = (r0 / 2 ^ 255) * (2 * 2 ^ 254) + r0 % 2 ^ 255 := by
      have := Nat.div_add_mod r0 (2 ^ 255)
      rw [show (2 ^ 255 : Nat) = 2 * 2 ^ 254 by norm_num] at this; omega
    have h2 : r0 / 2 ^ 254 = (r0 / 2 ^ 255) * 2 + (r0 % 2 ^ 255) / 2 ^ 254 := by
      conv_lhs => rw [hq, show (r0 / 2 ^ 255) * (2 * 2 ^ 254) = 2 ^ 254 * ((r0 / 2 ^ 255) * 2) by ring]
      rw [Nat.mul_add_div (by positivity : 0 < 2 ^ 254)]
    rw [h2, Nat.mul_add_mod_self_right]
  unfold r0Scalar255; rw [hmod1, hdiv]

theorem r0Scalar255_inj : ∀ a b : Fin (2 ^ 255), r0Scalar255 a.val = r0Scalar255 b.val → a = b := by
  intro a b h
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have ha_mod := Nat.mod_lt a.val (show 0 < 2 ^ 254 by positivity)
  have hb_mod := Nat.mod_lt b.val (show 0 < 2 ^ 254 by positivity)
  have ha_div := Nat.div_add_mod a.val (2 ^ 254)
  have hb_div := Nat.div_add_mod b.val (2 ^ 254)
  have ha_d : a.val / 2 ^ 254 = 0 ∨ a.val / 2 ^ 254 = 1 := by omega
  have hb_d : b.val / 2 ^ 254 = 0 ∨ b.val / 2 ^ 254 = 1 := by omega
  unfold r0Scalar255 at h
  rcases ha_d with ha | ha <;> rcases hb_d with hb | hb <;>
    simp only [ha, hb, Nat.zero_mod, Nat.one_mod, zero_ne_one, ↓reduceIte] at h <;>
    exact Fin.ext (by omega)

theorem r0Point255_injective : ∀ a b : Fin (2 ^ 255), r0Point255 a.val = r0Point255 b.val → a = b := by
  intro a b h
  have h1 : r0Scalar255 a.val < order := by have := (r0Scalar255_bounds a.val).2; unfold order; omega
  have h2 : r0Scalar255 b.val < order := by have := (r0Scalar255_bounds b.val).2; unfold order; omega
  have hmod : r0Scalar255 a.val ≡ r0Scalar255 b.val [MOD order] := by
    rw [← Secp256k1.generator_order, ← nsmul_eq_nsmul_iff_modEq]; exact h
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact r0Scalar255_inj a b hmod

theorem r0Point_low_eq (a : Fin (2 ^ 255)) : r0Point a.val = r0Point255 a.val := by
  unfold r0Point
  have h0 : a.val / 2 ^ 255 = 0 := Nat.div_eq_of_lt a.isLt
  simp only [h0, Nat.zero_mod, zero_ne_one, ↓reduceIte]

theorem r0Point_high_eq (a : Fin (2 ^ 255)) : r0Point (2 ^ 255 + a.val) = -(r0Point255 a.val) := by
  unfold r0Point
  have h1 : (2 ^ 255 + a.val) / 2 ^ 255 = 1 := by
    rw [Nat.add_div_left _ (by positivity : 0 < 2 ^ 255), Nat.div_eq_of_lt a.isLt]
  have hm : (2 ^ 255 + a.val) % 2 ^ 255 = a.val := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
  simp only [h1, Nat.one_mod, ↓reduceIte, r0Point255]
  rw [← r0Scalar255_mod (2 ^ 255 + a.val), hm]

theorem r0Point_low_inj : ∀ a b : Fin (2 ^ 255), r0Point a.val = r0Point b.val → a = b := by
  intro a b h
  rw [r0Point_low_eq, r0Point_low_eq] at h
  exact r0Point255_injective a b h

theorem r0Point_high_inj : ∀ a b : Fin (2 ^ 255),
    r0Point (2 ^ 255 + a.val) = r0Point (2 ^ 255 + b.val) → a = b := by
  intro a b h
  rw [r0Point_high_eq, r0Point_high_eq] at h
  exact r0Point255_injective a b (neg_injective h)

def r0OverlapSet : Finset Point :=
  (Finset.Icc (order - 2 ^ 255) (2 ^ 255)).image (· • G)

theorem r0OverlapSet_card : r0OverlapSet.card ≤ 2 ^ 129 := by
  have h1 : r0OverlapSet.card ≤ (Finset.Icc (order - 2 ^ 255) (2 ^ 255)).card := Finset.card_image_le
  rw [Nat.card_Icc] at h1
  unfold order at h1; omega

theorem r0Point_both_mem_overlap (a b : Fin (2 ^ 255))
    (h : r0Point a.val = r0Point (2 ^ 255 + b.val)) :
    r0Point a.val ∈ r0OverlapSet := by
  rw [r0Point_low_eq, r0Point_high_eq] at h
  have hsum : (r0Scalar255 a.val + r0Scalar255 b.val) • G = 0 := by
    rw [add_nsmul]; change r0Point255 a.val + r0Point255 b.val = 0
    rw [h, neg_add_cancel]
  have hdvd : order ∣ (r0Scalar255 a.val + r0Scalar255 b.val) := by
    rw [← Secp256k1.generator_order]
    exact addOrderOf_dvd_of_nsmul_eq_zero hsum
  obtain ⟨q, hq⟩ := hdvd
  have ha := r0Scalar255_bounds a.val
  have hb := r0Scalar255_bounds b.val
  have hq1 : q = 1 := by unfold order at hq; omega
  have heq : r0Scalar255 a.val + r0Scalar255 b.val = order := by rw [hq, hq1, mul_one]
  rw [r0Point_low_eq]
  exact Finset.mem_image.mpr ⟨r0Scalar255 a.val, Finset.mem_Icc.mpr ⟨by omega, ha.2⟩, rfl⟩

theorem r0Point_ne_zero (r0 : Nat) : r0Point r0 ≠ 0 := by
  have hne : r0Point255 r0 ≠ 0 := nsmul_G_ne_zero (r0Scalar255_bounds r0).1
    (by have := (r0Scalar255_bounds r0).2; unfold order; omega)
  unfold r0Point; split_ifs
  · exact neg_ne_zero.mpr hne
  · exact hne

private theorem negPow254_coords :
    negPow254X < ECDSAAdd.p ∧ negPow254Y < ECDSAAdd.p ∧
    Secp256k1.coordinates (-((2 ^ 254) • G)) = some ((negPow254X : ShorECDLP.Fp), (negPow254Y : ShorECDLP.Fp)) := by
  have hne : -((2 ^ 254) • G) ≠ 0 := neg_ne_zero.mpr (nsmul_G_ne_zero (by positivity) (by unfold order; omega))
  cases hc : Secp256k1.coordinates (-((2 ^ 254) • G)) with
  | none => exact absurd ((Secp256k1.coordinates_eq_none_iff _).mp hc) hne
  | some xy =>
    have hx : negPow254X = xy.1.val := by simp only [negPow254X, hc, Option.getD_some]
    have hy : negPow254Y = xy.2.val := by simp only [negPow254Y, hc, Option.getD_some]
    rw [hx, hy]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _, by simp [ZMod.natCast_zmod_val]⟩

private theorem r0Step_ne_pm (r0 k : Nat) (hk : k < 255) :
    r0PointAt r0 k ≠ (2 ^ k) • G ∧ r0PointAt r0 k ≠ -((2 ^ k) • G) := by
  have hlt := Nat.mod_lt r0 (show 0 < 2 ^ k by positivity)
  have hpow : 2 ^ k ≤ 2 ^ 254 := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · intro heq
    have h1 : r0Scalar r0 k < order := by unfold r0Scalar order; omega
    have h2 : 2 ^ k < order := by unfold order; omega
    have hmod : r0Scalar r0 k ≡ 2 ^ k [MOD order] := by
      rw [← Secp256k1.generator_order, ← nsmul_eq_nsmul_iff_modEq]; exact heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    unfold r0Scalar at hmod; omega
  · intro heq
    have hsum : (r0Scalar r0 k + 2 ^ k) • G = 0 := by
      rw [add_nsmul, show (r0Scalar r0 k) • G = r0PointAt r0 k from rfl, heq, neg_add_cancel]
    have hlt_ord : r0Scalar r0 k + 2 ^ k < order := by unfold r0Scalar order; omega
    exact nsmul_G_ne_zero (by unfold r0Scalar; positivity) hlt_ord hsum

private theorem pow2Gen_coords (i : Nat) (hi : i < 255) :
    pow2GenX i < ECDSAAdd.p ∧ pow2GenY i < ECDSAAdd.p ∧
    Secp256k1.coordinates ((2 ^ i) • G) = some ((pow2GenX i : ShorECDLP.Fp), (pow2GenY i : ShorECDLP.Fp)) := by
  have hne : (2 ^ i) • G ≠ 0 := nsmul_G_ne_zero (by positivity) (by
    have : 2 ^ i ≤ 2 ^ 254 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold order; omega)
  cases hc : Secp256k1.coordinates ((2 ^ i) • G) with
  | none => exact absurd ((Secp256k1.coordinates_eq_none_iff _).mp hc) hne
  | some xy =>
    have hx : pow2GenX i = xy.1.val := by simp [pow2GenX, hc]
    have hy : pow2GenY i = xy.2.val := by simp [pow2GenY, hc]
    rw [hx, hy]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _, by simp [ZMod.natCast_zmod_val]⟩

def r0LoopOutX (k s : Nat) (X : ClVec 256 s) : ClVec 256 (s + jacStepLen * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (X i)
  | k + 1 => fun i => Fin.cast (by rw [Nat.mul_succ]; omega) (clJacOutX (s + jacStepLen * k) i)

def r0LoopOutY (k s : Nat) (Y : ClVec 256 s) : ClVec 256 (s + jacStepLen * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (Y i)
  | k + 1 => fun i => Fin.cast (by rw [Nat.mul_succ]; omega) (clJacOutY (s + jacStepLen * k) i)

def r0LoopOutZ (k s : Nat) (Z : ClVec 256 s) : ClVec 256 (s + jacStepLen * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (Z i)
  | k + 1 => fun i => Fin.cast (by rw [Nat.mul_succ]; omega) (clJacOutZ (s + jacStepLen * k) i)

/-- 255-step Jacobian loop accumulating `∑_{i=0}^{k-1} r0[i] * (2^i • G)` onto `(2^254 + 1) • G`. -/
def r0Loop {n s0 : Nat} (cl0 cl1 : Wire) (r0Vec : ClVec 255 s0) :
    (k : Nat) → (hk : k ≤ 255) → (s : Nat) → (hs0 : s0 ≤ s) →
    (X Y Z : ClVec 256 s) → Straight n s (s + jacStepLen * k)
  | 0, _, s, _, _, _, _ => castStraight (by omega) (clNopP s)
  | k + 1, hk, s, hs0, X, Y, Z =>
    let pLoop : Straight n s (s + jacStepLen * k) := r0Loop cl0 cl1 r0Vec k (by omega) s hs0 X Y Z
    let s1 := s + jacStepLen * k
    let X1 := r0LoopOutX k s X
    let Y1 := r0LoopOutY k s Y
    let Z1 := r0LoopOutZ k s Z
    let pStep : Straight n s1 (s1 + jacStepLen) :=
      clJacMixAdd cl0 cl1 s1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) X1 Y1 Z1 (pow2GenX k) (pow2GenY k)
    castStraight (by rw [Nat.mul_succ]; omega) (pLoop.append pStep)

private theorem r0Loop_spec {n s0 : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (r0Vec : ClVec 255 s0) :
    ∀ (k : Nat) (hk : k ≤ 255) (s : Nat) (hs0 : s0 ≤ s) (X Y Z : ClVec 256 s),
      ClSpec cl0 cl1 (r0Loop (n := n) cl0 cl1 r0Vec k hk s hs0 X Y Z) (fun h h' =>
        JacRep (clVecVal X h) (clVecVal Y h) (clVecVal Z h) ((2 ^ 254 + 1) • G) →
        JacRep (clVecVal (r0LoopOutX k s X) h')
               (clVecVal (r0LoopOutY k s Y) h')
               (clVecVal (r0LoopOutZ k s Z) h')
               (r0PointAt (clVecVal (castVec hs0 r0Vec) h) k)) := by
  intro k; induction k with
  | zero =>
    intro hk s hs0 X Y Z
    unfold r0Loop
    refine (ClSpec.castEnd (show s = s + jacStepLen * 0 by simp) (clNopP_spec (n := n) cl0 cl1 s)).weaken ?_
    intro h h' hpr _ hrep
    have hX : clVecVal (r0LoopOutX 0 s X) h' = clVecVal X h := by
      apply clVecVal_congr_end; intro i; exact hpr (X i)
    have hY : clVecVal (r0LoopOutY 0 s Y) h' = clVecVal Y h := by
      apply clVecVal_congr_end; intro i; exact hpr (Y i)
    have hZ : clVecVal (r0LoopOutZ 0 s Z) h' = clVecVal Z h := by
      apply clVecVal_congr_end; intro i; exact hpr (Z i)
    rw [hX, hY, hZ]
    simpa [r0PointAt, r0Scalar, Nat.mod_one] using hrep
  | succ k ih =>
    intro hk s hs0 X Y Z
    unfold r0Loop
    let s1 := s + jacStepLen * k
    have hq := pow2Gen_coords k (by omega)
    -- Use `ClSpec.exists_eval` via `seq` inside a pointwise quantification over `r0`!
    obtain ⟨evL, hsdL, hprL, hPL⟩ := (ih (by omega) s hs0 X Y Z).exists_eval
    -- Since `clJacMixAdd` does NOT depend on `P`, apply `clJacMixAdd_spec` per `h`? Better: prove `ClSpec` directly!
    have hStepRaw : ∃ evS : (Fin s1 → Bool) → (Fin (s1 + jacStepLen) → Bool),
        ClSound cl0 cl1 (clJacMixAdd (n := n) cl0 cl1 s1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
          (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z) (pow2GenX k) (pow2GenY k)) evS ∧
        (∀ h1 i, evS h1 (Fin.castLE (by omega) i) = h1 i) ∧
        ∀ (r0 : Nat) (h1 : Fin s1 → Bool),
          JacRep (clVecVal (r0LoopOutX k s X) h1)
                 (clVecVal (r0LoopOutY k s Y) h1)
                 (clVecVal (r0LoopOutZ k s Z) h1) (r0PointAt r0 k) →
          JacRep (clVecVal (clJacOutX s1) (evS h1))
                 (clVecVal (clJacOutY s1) (evS h1))
                 (clVecVal (clJacOutZ s1) (evS h1))
                 (if h1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) then r0PointAt r0 k + (2 ^ k) • G else r0PointAt r0 k) := by
      -- Pick `evS` from `clJacMixAdd_spec` instantiated at `P = r0PointAt 0 k` (since `ClSound` is unique on `evS`!)
      have h0ne := r0Step_ne_pm 0 k (by omega)
      obtain ⟨evS, hsdS, hprS, _⟩ := (clJacMixAdd_spec (n := n) cl0 cl1 hne s1
        (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
        (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z)
        (r0PointAt 0 k) ((2 ^ k) • G) (pow2GenX k) (pow2GenY k) hq.1 hq.2.1 hq.2.2 h0ne.1 h0ne.2).exists_eval
      refine ⟨evS, hsdS, hprS, fun r0 h1 hrep1 => ?_⟩
      have hne_r := r0Step_ne_pm r0 k (by omega)
      obtain ⟨evS', hsdS', _, hPS'⟩ := (clJacMixAdd_spec (n := n) cl0 cl1 hne s1
        (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
        (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z)
        (r0PointAt r0 k) ((2 ^ k) • G) (pow2GenX k) (pow2GenY k) hq.1 hq.2.1 hq.2.2 hne_r.1 hne_r.2).exists_eval
      -- `ClSound` determines `evS h1` uniquely (since `hsdS` and `hsdS'` both satisfy the same `run_ok`!)
      have hev_eq : evS h1 = evS' h1 := by
        obtain ⟨cs1, hal1, hsum1⟩ := hsdS.run_ok (fun _ => false) h1
        obtain ⟨cs2, hal2, hsum2⟩ := hsdS'.run_ok (fun _ => false) h1
        have hnz : ∃ i : Fin cs1.length, cs1[i] ≠ 0 := by
          by_contra hall
          push_neg at hall
          have hz : (cs1.map Complex.normSq).sum = 0 := by
            have haux : ∀ (l : List ℂ), (∀ x ∈ l, x = 0) → (l.map Complex.normSq).sum = 0 := by
              intro l; induction l with
              | nil => intro _; simp
              | cons a tl iht =>
                intro ha; simp [ha a List.mem_cons_self, iht (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
            exact haux cs1 (fun x hx => by obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx; exact hall ⟨idx, hidx⟩)
          linarith
        obtain ⟨⟨i, hi⟩, hci⟩ := hnz
        have h1' := List.forall₂_iff_get.mp hal1
        have h2' := List.forall₂_iff_get.mp hal2
        have hb1 := (h1'.2 i (h1'.1.symm ▸ hi) hi).1 hci
        have hkr1 := (h1'.2 i (h1'.1.symm ▸ hi) hi).2 (ket zeroBasisState) (fun u hu => by
          simp only [ket, Finsupp.single_apply] at hu; split_ifs at hu with heq
          · subst heq; exact ⟨rfl, rfl⟩
          · exact absurd rfl hu)
        have hkr2 := (h2'.2 i (h1'.1.symm ▸ hi) (h2'.1.symm.trans h1'.1 ▸ hi)).2 (ket zeroBasisState) (fun u hu => by
          simp only [ket, Finsupp.single_apply] at hu; split_ifs at hu with heq
          · subst heq; exact ⟨rfl, rfl⟩
          · exact absurd rfl hu)
        have hc2_nz : cs2[i]'(h2'.1.symm.trans h1'.1 ▸ hi) ≠ 0 := by
          intro hcz
          have heq_k : cs1[i] • ket zeroBasisState = cs2[i]'(h2'.1.symm.trans h1'.1 ▸ hi) • ket zeroBasisState :=
            hkr1.symm.trans hkr2
          rw [hcz, zero_smul] at heq_k
          have := congrArg (fun φ : State => φ zeroBasisState) heq_k
          simp [ket] at this; exact hci this
        have hb2 := (h2'.2 i (h1'.1.symm ▸ hi) (h2'.1.symm.trans h1'.1 ▸ hi)).1 hc2_nz
        exact hb1.symm.trans hb2
      rw [hev_eq]; exact hPS' h1 hrep1
    obtain ⟨evS, hsdS, hprS, hPS⟩ := hStepRaw
    have hStepSpec : ClSpec cl0 cl1
        (clJacMixAdd (n := n) cl0 cl1 s1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
          (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z) (pow2GenX k) (pow2GenY k))
        (fun h1 h2 => ∀ r0,
          JacRep (clVecVal (r0LoopOutX k s X) h1)
                 (clVecVal (r0LoopOutY k s Y) h1)
                 (clVecVal (r0LoopOutZ k s Z) h1) (r0PointAt r0 k) →
          JacRep (clVecVal (clJacOutX s1) h2) (clVecVal (clJacOutY s1) h2) (clVecVal (clJacOutZ s1) h2)
            (if h1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) then r0PointAt r0 k + (2 ^ k) • G else r0PointAt r0 k)) := by
      have h0ne := r0Step_ne_pm 0 k (by omega)
      have hsl := (clJacMixAdd_spec (n := n) cl0 cl1 hne s1
        (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
        (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z)
        (r0PointAt 0 k) ((2 ^ k) • G) (pow2GenX k) (pow2GenY k) hq.1 hq.2.1 hq.2.2 h0ne.1 h0ne.2).slots
      exact ⟨by omega, hsl, evS, hsdS, hprS, fun h1 r0 hr => hPS r0 h1 hr⟩
    refine (ClSpec.castEnd (by rw [Nat.mul_succ]; omega) ((ih (by omega) s hs0 X Y Z).seq hStepSpec)).weaken ?_
    intro h h' _ ⟨h1, hpr1, hpr2, hL, hS⟩ hrep
    have hL' := hL hrep
    have hS' := hS (clVecVal (castVec hs0 r0Vec) h) hL'
    have hbit : h1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) = h (castVec hs0 r0Vec ⟨k, by omega⟩) := by
      have := hpr1 (Fin.castLE hs0 (r0Vec ⟨k, by omega⟩))
      simpa only [castVec, Fin.castLE_castLE] using this
    have hpt : (if h1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) then
        r0PointAt (clVecVal (castVec hs0 r0Vec) h) k + (2 ^ k) • G
        else r0PointAt (clVecVal (castVec hs0 r0Vec) h) k) =
        r0PointAt (clVecVal (castVec hs0 r0Vec) h) (k + 1) := by
      rw [hbit]
      have hdec := clVecVal_bit_decomp (castVec hs0 r0Vec) h k (by omega)
      unfold r0PointAt r0Scalar
      rw [hdec]
      cases h (castVec hs0 r0Vec ⟨k, by omega⟩)
      · simp
      · simp only [↓reduceIte, ← add_nsmul]
        exact congrArg (· • G) (by omega)
    rw [hpt] at hS'
    have hX : clVecVal (r0LoopOutX (k + 1) s X) h' =
        clVecVal (clJacOutX s1) (fun i => h' (Fin.cast (by dsimp only [s1]; rw [Nat.mul_succ]; omega) i)) := by
      apply clVecVal_congr_end; intro i; rfl
    have hY : clVecVal (r0LoopOutY (k + 1) s Y) h' =
        clVecVal (clJacOutY s1) (fun i => h' (Fin.cast (by dsimp only [s1]; rw [Nat.mul_succ]; omega) i)) := by
      apply clVecVal_congr_end; intro i; rfl
    have hZ : clVecVal (r0LoopOutZ (k + 1) s Z) h' =
        clVecVal (clJacOutZ s1) (fun i => h' (Fin.cast (by dsimp only [s1]; rw [Nat.mul_succ]; omega) i)) := by
      apply clVecVal_congr_end; intro i; rfl
    rw [hX, hY, hZ]; exact hS'

attribute [local irreducible] r0Loop r0LoopOutX r0LoopOutY r0LoopOutZ

/-- Affine `R_0` synthesis length before conditional Y-negation. -/
def r0AffLen : Nat := 768 + jacStepLen * 255 + clInvLen + 4 * 2034432

/-- Total classical measurement count of `r0Compute` (`≤ 6.77B` measurements, `0` T-gates). -/
def r0ComputeLen : Nat := r0AffLen + 3330 + 768

theorem r0ComputeLen_le : r0ComputeLen ≤ 6768605000 := by
  unfold r0ComputeLen r0AffLen jacStepLen
  have := clInvLen_le
  omega

/-- Part 1 of `r0Compute`: affine `(x, y)` of `r0Point255 (clVecVal r0Vec h)`. -/
def r0ComputeAff {n : Nat} (cl0 cl1 : Wire) (s : Nat) (r0Vec : ClVec 256 s) :
    Straight n s (s + r0AffLen) :=
  let r0Lo : ClVec 255 s := fun i => r0Vec ⟨i.val, by omega⟩
  let s0a := s + 256
  let p0a : Straight n s s0a := clConstVecP cl0 256 s baseR0X
  let vX0 : ClVec 256 s0a := slotVec 256 s 0 1 s0a (fun i => by omega)
  let s0b := s0a + 256
  let p0b : Straight n s0a s0b := clConstVecP cl0 256 s0a baseR0Y
  let vY0 : ClVec 256 s0b := slotVec 256 s0a 0 1 s0b (fun i => by omega)
  let s0c := s0b + 256
  let p0c : Straight n s0b s0c := clConstVecP cl0 256 s0b 1
  let vZ0 : ClVec 256 s0c := slotVec 256 s0b 0 1 s0c (fun i => by omega)
  let s1a := s0c + jacStepLen * 254
  let pLoop : Straight n s0c s1a :=
    r0Loop cl0 cl1 r0Lo 254 (by decide) s0c (by omega)
      (castVec (by omega) vX0) (castVec (by omega) vY0) vZ0
  let vXa := r0LoopOutX 254 s0c (castVec (by omega) vX0)
  let vYa := r0LoopOutY 254 s0c (castVec (by omega) vY0)
  let vZa := r0LoopOutZ 254 s0c vZ0
  let s1 := s1a + jacStepLen
  let pStep254 : Straight n s1a s1 :=
    clJacMixAdd cl0 cl1 s1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) vXa vYa vZa negPow254X negPow254Y
  let vX := clJacOutX s1a
  let vY := clJacOutY s1a
  let vZ := clJacOutZ s1a
  let s2 := s1 + clInvLen
  let pInv : Straight n s1 s2 := clInvModP cl0 cl1 s1 vZ
  let vZinv := clInvModPOut s1
  let s3 := s2 + 2034432
  let p3 : Straight n s2 s3 := clMulModP cl0 cl1 s2 vZinv vZinv
  let vZinv2 := clMulModPOut s2
  let s4 := s3 + 2034432
  let p4 : Straight n s3 s4 := clMulModP cl0 cl1 s3 vZinv2 (castVec (by omega) vZinv)
  let vZinv3 := clMulModPOut s3
  let s5 := s4 + 2034432
  let p5 : Straight n s4 s5 := clMulModP cl0 cl1 s4 (castVec (by omega) vX) (castVec (by omega) vZinv2)
  let s6 := s5 + 2034432
  let p6 : Straight n s5 s6 := clMulModP cl0 cl1 s5 (castVec (by omega) vY) (castVec (by omega) vZinv3)
  castStraight (by unfold r0AffLen; omega)
    (((((((((p0a.append p0b).append p0c).append pLoop).append pStep254).append pInv).append p3).append p4).append p5).append p6)

def r0AffOutX (s : Nat) : ClVec 256 (s + r0AffLen) :=
  fun i => ⟨s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 + 2033664 + 2 + 3 * i.val,
    by unfold r0AffLen; omega⟩

def r0AffOutY (s : Nat) : ClVec 256 (s + r0AffLen) :=
  fun i => ⟨s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 + 2034432 + 2033664 + 2 + 3 * i.val,
    by unfold r0AffLen; omega⟩

/-- Part 2 of `r0Compute`: conditional negation of `y` controlled by `sel`. -/
def r0CondNegY {n : Nat} (cl0 cl1 : Wire) (s : Nat) (sel : Fin s) (yVec : ClVec 256 s) :
    Straight n s (s + 4098) :=
  let s1 := s + 3330
  let p1 : Straight n s s1 := clNegModP cl0 cl1 s yVec
  let p2 : Straight n s1 (s1 + 768) :=
    clMuxVecP cl0 cl1 256 s1 (Fin.castLE (by omega) sel) (clNegModPOut s) (castVec (by omega) yVec)
  castStraight (by omega) (p1.append p2)

def r0CondNegYOut (s : Nat) : ClVec 256 (s + 4098) :=
  fun i => ⟨s + 3330 + 2 + 3 * i.val, by omega⟩

/-- Classical computation of affine `(x(r0Point r0), y(r0Point r0))` from 256 uniform coin bits `r0Vec`. -/
def r0Compute {n : Nat} (cl0 cl1 : Wire) (s : Nat) (r0Vec : ClVec 256 s) :
    Straight n s (s + r0ComputeLen) :=
  let s1 := s + r0AffLen
  let p1 : Straight n s s1 := r0ComputeAff cl0 cl1 s r0Vec
  let p2 : Straight n s1 (s1 + 4098) :=
    r0CondNegY cl0 cl1 s1 (Fin.castLE (by omega) (r0Vec ⟨255, by decide⟩)) (r0AffOutY s)
  castStraight (by unfold r0ComputeLen; omega) (p1.append p2)

def r0OutX (s : Nat) : ClVec 256 (s + r0ComputeLen) :=
  fun i => ⟨s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 + 2033664 + 2 + 3 * i.val,
    by unfold r0ComputeLen r0AffLen; omega⟩

def r0OutY (s : Nat) : ClVec 256 (s + r0ComputeLen) :=
  fun i => ⟨s + r0AffLen + 3330 + 2 + 3 * i.val, by unfold r0ComputeLen; omega⟩

private theorem clVecVal_bit_extract {m s : Nat} (v : ClVec m s) (h : Fin s → Bool)
    (k : Nat) (hk : k < m) :
    (clVecVal v h / 2 ^ k) % 2 = if h (v ⟨k, hk⟩) then 1 else 0 := by
  have hd := clVecVal_bit_decomp v h k hk
  have hmod_lt : clVecVal v h % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hq : clVecVal v h = 2 ^ k * ((clVecVal v h / 2 ^ (k + 1)) * 2) + clVecVal v h % 2 ^ (k + 1) := by
    have h1 := (Nat.div_add_mod (clVecVal v h) (2 ^ (k + 1))).symm
    have h2 : 2 ^ (k + 1) * (clVecVal v h / 2 ^ (k + 1)) = 2 ^ k * ((clVecVal v h / 2 ^ (k + 1)) * 2) := by
      rw [pow_succ']; ring
    omega
  have hdiv : clVecVal v h / 2 ^ k = (clVecVal v h / 2 ^ (k + 1)) * 2 + (clVecVal v h % 2 ^ (k + 1)) / 2 ^ k := by
    conv_lhs => rw [hq]
    rw [Nat.mul_add_div (by positivity : 0 < 2 ^ k)]
  rw [hdiv, Nat.mul_add_mod_self_right, hd]
  cases h (v ⟨k, hk⟩)
  · simp [Nat.div_eq_of_lt hmod_lt]
  · simp only [↓reduceIte, Nat.add_div_left _ (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt hmod_lt,
      add_zero, Nat.one_mod]

private theorem clVecVal_prefix_mod {m k s : Nat} (hk : k ≤ m) (v : ClVec m s) (h : Fin s → Bool) :
    clVecVal (fun i : Fin k => v ⟨i.val, by omega⟩) h = clVecVal v h % 2 ^ k := by
  induction k with
  | zero => simp [clVecVal, Nat.mod_one]
  | succ j ih =>
    rw [clVecVal_snoc, ih (by omega), clVecVal_bit_decomp v h j (by omega)]

private theorem coordinates_neg {P : Point} {x y : ShorECDLP.Fp}
    (hc : Secp256k1.coordinates P = some (x, y)) :
    Secp256k1.coordinates (-P) = some (x, -y) := by
  cases P with
  | zero => simp [Secp256k1.coordinates] at hc
  | @some px py hns =>
    simp only [Secp256k1.coordinates_some, Option.some.injEq, Prod.mk.injEq] at hc
    rw [WeierstrassCurve.Affine.Point.neg_some, Secp256k1.coordinates_some]
    simp only [Option.some.injEq, Prod.mk.injEq, WeierstrassCurve.Affine.negY, curve, curveA, curveB,
      Nat.cast_zero, zero_mul, sub_zero, hc.1, hc.2, and_self]

private theorem r0ComputeAff_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (r0Vec : ClVec 256 s) :
    ClSpec cl0 cl1 (r0ComputeAff (n := n) cl0 cl1 s r0Vec) (fun h h' =>
      clVecVal (r0AffOutX s) h' < ECDSAAdd.p ∧ clVecVal (r0AffOutY s) h' < ECDSAAdd.p ∧
      Secp256k1.coordinates (r0Point255 (clVecVal r0Vec h)) =
        some ((clVecVal (r0AffOutX s) h' : ShorECDLP.Fp), (clVecVal (r0AffOutY s) h' : ShorECDLP.Fp))) := by
  unfold r0ComputeAff
  let r0Lo : ClVec 255 s := fun i => r0Vec ⟨i.val, by omega⟩
  let s0a := s + 256
  let vX0 : ClVec 256 s0a := slotVec 256 s 0 1 s0a (fun i => by omega)
  let s0b := s0a + 256
  let vY0 : ClVec 256 s0b := slotVec 256 s0a 0 1 s0b (fun i => by omega)
  let s0c := s0b + 256
  let vZ0 : ClVec 256 s0c := slotVec 256 s0b 0 1 s0c (fun i => by omega)
  let s1a := s0c + jacStepLen * 254
  let vXa := r0LoopOutX 254 s0c (castVec (by omega) vX0)
  let vYa := r0LoopOutY 254 s0c (castVec (by omega) vY0)
  let vZa := r0LoopOutZ 254 s0c vZ0
  let s1 := s1a + jacStepLen
  let vX := clJacOutX s1a
  let vY := clJacOutY s1a
  let vZ := clJacOutZ s1a
  let s2 := s1 + clInvLen
  let vZinv := clInvModPOut s1
  let s3 := s2 + 2034432
  let vZinv2 := clMulModPOut s2
  let s4 := s3 + 2034432
  let vZinv3 := clMulModPOut s3
  let s5 := s4 + 2034432
  let s6 := s5 + 2034432
  have htr : ∀ {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (v : ClVec 256 a)
      (hb : Fin b → Bool) (hc : Fin c → Bool),
      (∀ j : Fin b, hc (Fin.castLE hbc j) = hb j) →
      clVecVal (castVec (hab.trans hbc) v) hc = clVecVal (castVec hab v) hb := by
    intro a b c hab hbc v hb hc hpr
    apply clVecVal_congr_end; intro i
    simpa only [castVec, Fin.castLE_castLE] using hpr (Fin.castLE hab (v i))
  have hbase_ne : (2 ^ 254 + 1) • G ≠ 0 :=
    nsmul_G_ne_zero (by positivity) (by unfold order; omega)
  have hbase_coords : baseR0X < ECDSAAdd.p ∧ baseR0Y < ECDSAAdd.p ∧
      Secp256k1.coordinates ((2 ^ 254 + 1) • G) = some ((baseR0X : ShorECDLP.Fp), (baseR0Y : ShorECDLP.Fp)) := by
    cases hc : Secp256k1.coordinates ((2 ^ 254 + 1) • G) with
    | none => exact absurd ((Secp256k1.coordinates_eq_none_iff _).mp hc) hbase_ne
    | some xy =>
      have hx : baseR0X = xy.1.val := by simp only [baseR0X, hc, Option.getD_some]
      have hy : baseR0Y = xy.2.val := by simp only [baseR0Y, hc, Option.getD_some]
      rw [hx, hy]; exact ⟨ZMod.val_lt _, ZMod.val_lt _, by simp [ZMod.natCast_zmod_val]⟩
  have hsp1 : ClSpec cl0 cl1 _
      (fun _ h0b => clVecVal (castVec (by omega) vX0) h0b = baseR0X ∧ clVecVal vY0 h0b = baseR0Y) :=
    ClSpec.seqWith (by omega) (by omega)
      (clConstVecP_spec (n := n) cl0 cl1 256 s baseR0X)
      (clConstVecP_spec (n := n) cl0 cl1 256 s0a baseR0Y)
      (fun _ h0a h0b _ hp2 e0a e0b =>
        ⟨by rw [clVecVal_castVec _ _ h0a h0b hp2, e0a]; exact Nat.mod_eq_of_lt (hbase_coords.1.trans p_lt_two256),
         by rw [e0b]; exact Nat.mod_eq_of_lt (hbase_coords.2.1.trans p_lt_two256)⟩)
  have hsp2 : ClSpec cl0 cl1 _
      (fun _ h0c => JacRep (clVecVal (castVec (by omega) vX0) h0c)
        (clVecVal (castVec (by omega) vY0) h0c) (clVecVal vZ0 h0c) ((2 ^ 254 + 1) • G)) :=
    ClSpec.seqWith (by omega) (by omega) hsp1
      (clConstVecP_spec (n := n) cl0 cl1 256 s0b 1)
      (fun _ h0b h0c _ hp2 e1 e0c => by
        have hX0 : clVecVal (castVec (by omega) vX0) h0c = baseR0X := (htr (by omega) (by omega) vX0 h0b h0c hp2).trans e1.1
        have hY0 : clVecVal (castVec (by omega) vY0) h0c = baseR0Y := (clVecVal_castVec _ _ h0b h0c hp2).trans e1.2
        have hZ0 : clVecVal vZ0 h0c = 1 := by rw [e0c]; exact Nat.mod_eq_of_lt (by decide)
        rw [hX0, hY0, hZ0]
        refine ⟨hbase_coords.1, hbase_coords.2.1, by norm_num [ECDSAAdd.p], one_ne_zero, ?_⟩
        simpa only [Nat.cast_one, one_pow, div_one] using hbase_coords.2.2)
  have hsp3a : ClSpec cl0 cl1 _
      (fun h h1a => JacRep (clVecVal vXa h1a) (clVecVal vYa h1a) (clVecVal vZa h1a)
        (r0PointAt (clVecVal r0Vec h) 254)) :=
    ClSpec.seqWith (by omega) (by omega) hsp2
      (r0Loop_spec (n := n) cl0 cl1 hne r0Lo 254 (by decide) s0c (by omega)
        (castVec (by omega) vX0) (castVec (by omega) vY0) vZ0)
      (fun h h0c h1a hp1 _ e0 eLoop => by
        have hr0 : clVecVal (castVec (by omega : s ≤ s0c) r0Lo) h0c = clVecVal r0Lo h := clVecVal_castVec _ _ h h0c hp1
        have hrep := eLoop e0
        rw [hr0] at hrep
        have hmod : clVecVal r0Lo h % 2 ^ 254 = clVecVal r0Vec h % 2 ^ 254 := by
          have hp := clVecVal_prefix_mod (by decide : 255 ≤ 256) r0Vec h
          change clVecVal r0Lo h = clVecVal r0Vec h % 2 ^ 255 at hp
          rw [hp]
          exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))
        simpa only [r0PointAt, r0Scalar, hmod] using hrep)
  have hStep254Spec : ClSpec cl0 cl1
      (clJacMixAdd (n := n) cl0 cl1 s1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩))
        vXa vYa vZa negPow254X negPow254Y)
      (fun h1a h1 => ∀ r0,
        JacRep (clVecVal vXa h1a) (clVecVal vYa h1a) (clVecVal vZa h1a) (r0PointAt r0 254) →
        JacRep (clVecVal vX h1) (clVecVal vY h1) (clVecVal vZ h1)
          (if h1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) then
            r0PointAt r0 254 + (-((2 ^ 254) • G)) else r0PointAt r0 254)) := by
    have hq := negPow254_coords
    have h0ne := r0Step_ne_pm 0 254 (by decide)
    have h0spec := clJacMixAdd_spec (n := n) cl0 cl1 hne s1a
      (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) vXa vYa vZa
      (r0PointAt 0 254) (-((2 ^ 254) • G)) negPow254X negPow254Y hq.1 hq.2.1 hq.2.2
      h0ne.2 (by simpa only [neg_neg] using h0ne.1)
    obtain ⟨evS, hsdS, hprS, _⟩ := h0spec.exists_eval
    refine ⟨by omega, h0spec.slots, evS, hsdS, hprS, fun h1a r0 hrep => ?_⟩
    have hne_r := r0Step_ne_pm r0 254 (by decide)
    obtain ⟨evS', hsdS', _, hPS'⟩ := (clJacMixAdd_spec (n := n) cl0 cl1 hne s1a
      (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) vXa vYa vZa
      (r0PointAt r0 254) (-((2 ^ 254) • G)) negPow254X negPow254Y hq.1 hq.2.1 hq.2.2
      hne_r.2 (by simpa only [neg_neg] using hne_r.1)).exists_eval
    have hev_eq : evS h1a = evS' h1a := by
      obtain ⟨cs1, hal1, hsum1⟩ := hsdS.run_ok (fun _ => false) h1a
      obtain ⟨cs2, hal2, _⟩ := hsdS'.run_ok (fun _ => false) h1a
      have hnz : ∃ i : Fin cs1.length, cs1[i] ≠ 0 := by
        by_contra hall; push_neg at hall
        have hz : (cs1.map Complex.normSq).sum = 0 := by
          have haux : ∀ (l : List ℂ), (∀ x ∈ l, x = 0) → (l.map Complex.normSq).sum = 0 := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a tl iht => intro ha; simp [ha a List.mem_cons_self, iht (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
          exact haux cs1 (fun x hx => by obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx; exact hall ⟨idx, hidx⟩)
        linarith
      obtain ⟨⟨i, hi⟩, hci⟩ := hnz
      have h1' := List.forall₂_iff_get.mp hal1
      have h2' := List.forall₂_iff_get.mp hal2
      have hb1 := (h1'.2 i (h1'.1.symm ▸ hi) hi).1 hci
      have hkr1 := (h1'.2 i (h1'.1.symm ▸ hi) hi).2 (ket zeroBasisState) (fun u hu => by
        simp only [ket, Finsupp.single_apply] at hu; split_ifs at hu with heq
        · subst heq; exact ⟨rfl, rfl⟩
        · exact absurd rfl hu)
      have hkr2 := (h2'.2 i (h1'.1.symm ▸ hi) (h2'.1.symm.trans h1'.1 ▸ hi)).2 (ket zeroBasisState) (fun u hu => by
        simp only [ket, Finsupp.single_apply] at hu; split_ifs at hu with heq
        · subst heq; exact ⟨rfl, rfl⟩
        · exact absurd rfl hu)
      have hc2_nz : cs2[i]'(h2'.1.symm.trans h1'.1 ▸ hi) ≠ 0 := by
        intro hcz
        have heq_k : cs1[i] • ket zeroBasisState = cs2[i]'(h2'.1.symm.trans h1'.1 ▸ hi) • ket zeroBasisState :=
          hkr1.symm.trans hkr2
        rw [hcz, zero_smul] at heq_k
        have := congrArg (fun φ : State => φ zeroBasisState) heq_k
        simp [ket] at this; exact hci this
      exact hb1.symm.trans ((h2'.2 i (h1'.1.symm ▸ hi) (h2'.1.symm.trans h1'.1 ▸ hi)).1 hc2_nz)
    rw [hev_eq]; exact hPS' h1a hrep
  have hsp3 : ClSpec cl0 cl1 _
      (fun h h1 => JacRep (clVecVal vX h1) (clVecVal vY h1) (clVecVal vZ h1)
        (r0Point255 (clVecVal r0Vec h))) :=
    ClSpec.seqWith (by omega) (by omega) hsp3a hStep254Spec (fun h h1a h1 hp1 _ e3a eS => by
      have hS := eS (clVecVal r0Vec h) e3a
      have hb254 : h1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) = h (r0Vec ⟨254, by decide⟩) :=
        hp1 (r0Vec ⟨254, by decide⟩)
      have hbit := clVecVal_bit_extract r0Vec h 254 (by decide)
      have hpt : (if h1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) then
          r0PointAt (clVecVal r0Vec h) 254 + (-((2 ^ 254) • G)) else r0PointAt (clVecVal r0Vec h) 254) =
          r0Point255 (clVecVal r0Vec h) := by
        rw [hb254]
        unfold r0Point255 r0Scalar255 r0PointAt r0Scalar
        rw [hbit]
        cases h (r0Vec ⟨254, by decide⟩)
        · simp
        · simp only [↓reduceIte]
          rw [show 2 ^ 254 + 1 + clVecVal r0Vec h % 2 ^ 254 =
            (1 + clVecVal r0Vec h % 2 ^ 254) + 2 ^ 254 by omega, add_nsmul, add_neg_cancel_right]
      rwa [hpt] at hS)
  have hsp4 : ClSpec cl0 cl1 _
      (fun h h2 =>
        JacRep (clVecVal (castVec (by omega) vX) h2) (clVecVal (castVec (by omega) vY) h2)
          (clVecVal (castVec (by omega) vZ) h2) (r0Point255 (clVecVal r0Vec h)) ∧
        clVecVal vZinv h2 < ECDSAAdd.p ∧
        (clVecVal vZinv h2 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vZ) h2 : ShorECDLP.Fp)⁻¹) :=
    ClSpec.seqWith (by omega) (by omega) hsp3
      (clInvModP_spec (n := n) cl0 cl1 hne s1 vZ)
      (fun h h1 h2 _ hp2 eLoop eInv => by
        have hX2 := clVecVal_castVec (by omega : s1 ≤ s2) vX h1 h2 hp2
        have hY2 := clVecVal_castVec (by omega : s1 ≤ s2) vY h1 h2 hp2
        have hZ2 := clVecVal_castVec (by omega : s1 ≤ s2) vZ h1 h2 hp2
        have hi := eInv eLoop.2.2.1 eLoop.2.2.2.1
        refine ⟨by rw [hX2, hY2, hZ2]; exact eLoop, hi.2, by rw [hi.1, ZMod.natCast_zmod_val, hZ2]⟩)
  have hsp5 : ClSpec cl0 cl1 _
      (fun h h3 =>
        JacRep (clVecVal (castVec (by omega) vX) h3) (clVecVal (castVec (by omega) vY) h3)
          (clVecVal (castVec (by omega) vZ) h3) (r0Point255 (clVecVal r0Vec h)) ∧
        clVecVal (castVec (by omega) vZinv) h3 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vZinv) h3 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vZ) h3 : ShorECDLP.Fp)⁻¹ ∧
        clVecVal vZinv2 h3 < ECDSAAdd.p ∧
        (clVecVal vZinv2 h3 : ShorECDLP.Fp) = ((clVecVal (castVec (by omega) vZ) h3 : ShorECDLP.Fp) ^ 2)⁻¹) :=
    ClSpec.seqWith (by omega) (by omega) hsp4
      (clMulModP_spec (n := n) cl0 cl1 hne s2 vZinv vZinv)
      (fun h h2 h3 _ hp2 e4 e3 => by
        obtain ⟨hrep, hzi_lt, hzi_fp⟩ := e4
        have hm := e3 hzi_lt hzi_lt
        have hX3 := htr (by omega) (by omega) vX h2 h3 hp2
        have hY3 := htr (by omega) (by omega) vY h2 h3 hp2
        have hZ3 := htr (by omega) (by omega) vZ h2 h3 hp2
        have hZi3 := clVecVal_castVec (by omega : s2 ≤ s3) vZinv h2 h3 hp2
        refine ⟨by rw [hX3, hY3, hZ3]; exact hrep, hZi3 ▸ hzi_lt, by rw [hZi3, hZ3, hzi_fp],
          hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hzi_fp, hZ3, sq, mul_inv]⟩)
  have hsp6 : ClSpec cl0 cl1 _
      (fun h h4 =>
        JacRep (clVecVal (castVec (by omega) vX) h4) (clVecVal (castVec (by omega) vY) h4)
          (clVecVal (castVec (by omega) vZ) h4) (r0Point255 (clVecVal r0Vec h)) ∧
        clVecVal (castVec (by omega) vZinv2) h4 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vZinv2) h4 : ShorECDLP.Fp) = ((clVecVal (castVec (by omega) vZ) h4 : ShorECDLP.Fp) ^ 2)⁻¹ ∧
        clVecVal vZinv3 h4 < ECDSAAdd.p ∧
        (clVecVal vZinv3 h4 : ShorECDLP.Fp) = ((clVecVal (castVec (by omega) vZ) h4 : ShorECDLP.Fp) ^ 3)⁻¹) :=
    ClSpec.seqWith (by omega) (by omega) hsp5
      (clMulModP_spec (n := n) cl0 cl1 hne s3 vZinv2 (castVec (by omega) vZinv))
      (fun h h3 h4 _ hp2 e5 e4 => by
        obtain ⟨hrep, hzi_lt, hzi_fp, hz2_lt, hz2_fp⟩ := e5
        have hm := e4 hz2_lt hzi_lt
        have hX4 := htr (by omega) (by omega) vX h3 h4 hp2
        have hY4 := htr (by omega) (by omega) vY h3 h4 hp2
        have hZ4 := htr (by omega) (by omega) vZ h3 h4 hp2
        have hZ2_4 := clVecVal_castVec (by omega : s3 ≤ s4) vZinv2 h3 h4 hp2
        refine ⟨by rw [hX4, hY4, hZ4]; exact hrep, hZ2_4 ▸ hz2_lt, by rw [hZ2_4, hZ4, hz2_fp],
          hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hz2_fp, hzi_fp, hZ4, ← mul_inv, ← pow_succ]⟩)
  have hsp7 : ClSpec cl0 cl1 _
      (fun h h5 =>
        JacRep (clVecVal (castVec (by omega) vX) h5) (clVecVal (castVec (by omega) vY) h5)
          (clVecVal (castVec (by omega) vZ) h5) (r0Point255 (clVecVal r0Vec h)) ∧
        clVecVal (castVec (by omega) vZinv3) h5 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vZinv3) h5 : ShorECDLP.Fp) = ((clVecVal (castVec (by omega) vZ) h5 : ShorECDLP.Fp) ^ 3)⁻¹ ∧
        clVecVal (clMulModPOut s4) h5 < ECDSAAdd.p ∧
        (clVecVal (clMulModPOut s4) h5 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vX) h5 : ShorECDLP.Fp) / (clVecVal (castVec (by omega) vZ) h5 : ShorECDLP.Fp) ^ 2) :=
    ClSpec.seqWith (by omega) (by omega) hsp6
      (clMulModP_spec (n := n) cl0 cl1 hne s4 (castVec (by omega) vX) (castVec (by omega) vZinv2))
      (fun h h4 h5 _ hp2 e6 e5 => by
        obtain ⟨hrep, hz2_lt, hz2_fp, hz3_lt, hz3_fp⟩ := e6
        have hm := e5 hrep.1 hz2_lt
        have hX5 := htr (by omega) (by omega) vX h4 h5 hp2
        have hY5 := htr (by omega) (by omega) vY h4 h5 hp2
        have hZ5 := htr (by omega) (by omega) vZ h4 h5 hp2
        have hZ3_5 := clVecVal_castVec (by omega : s4 ≤ s5) vZinv3 h4 h5 hp2
        refine ⟨by rw [hX5, hY5, hZ5]; exact hrep, hZ3_5 ▸ hz3_lt, by rw [hZ3_5, hZ5, hz3_fp],
          hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hz2_fp, hX5, hZ5, div_eq_mul_inv]⟩)
  have hsp : ClSpec cl0 cl1 _
      (fun h h6 =>
        clVecVal (castVec (by omega : s5 ≤ s6) (clMulModPOut s4)) h6 < ECDSAAdd.p ∧
        clVecVal (clMulModPOut s5) h6 < ECDSAAdd.p ∧
        Secp256k1.coordinates (r0Point255 (clVecVal r0Vec h)) =
          some ((clVecVal (castVec (by omega : s5 ≤ s6) (clMulModPOut s4)) h6 : ShorECDLP.Fp),
                (clVecVal (clMulModPOut s5) h6 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hsp7
      (clMulModP_spec (n := n) cl0 cl1 hne s5 (castVec (by omega) vY) (castVec (by omega) vZinv3))
      (fun h h5 h6 _ hp2 e7 e6 => by
        obtain ⟨hrep, hz3_lt, hz3_fp, hox_lt, hox_fp⟩ := e7
        have hm := e6 hrep.2.1 hz3_lt
        have hox6 := clVecVal_castVec (by omega : s5 ≤ s6) (clMulModPOut s4) h5 h6 hp2
        refine ⟨hox6 ▸ hox_lt, hm.2, ?_⟩
        rw [hrep.2.2.2.2, hox6, hox_fp, hm.1, ZMod.natCast_zmod_val, hz3_fp]
        simp only [div_eq_mul_inv])
  have hs0c_eq : s0c = s + 768 := by change ((s + 256) + 256) + 256 = s + 768; omega
  have hs1_eq : s1 = s + 768 + jacStepLen * 255 := by change (s0c + jacStepLen * 254) + jacStepLen = _; rw [hs0c_eq]; omega
  have hs4_eq : s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 = s4 := by
    change _ = s1 + clInvLen + 2034432 + 2034432; rw [hs1_eq]
  have hs5_eq : s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 + 2034432 = s5 := by
    change _ = s4 + 2034432; rw [hs4_eq]
  have hs6_eq : s6 = s + r0AffLen := by change s5 + 2034432 = _; rw [← hs5_eq]; unfold r0AffLen; omega
  refine ClSpec.castEndWith hs6_eq hsp (fun h h' hres => ?_)
  have houtX : clVecVal (r0AffOutX s) h' =
      clVecVal (castVec (by omega : s5 ≤ s6) (clMulModPOut s4)) (fun j => h' (Fin.cast hs6_eq j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0AffOutX, castVec, Fin.val_cast, Fin.val_castLE, clMulModPOut_val]; rw [hs4_eq]))
  have houtY : clVecVal (r0AffOutY s) h' =
      clVecVal (clMulModPOut s5) (fun j => h' (Fin.cast hs6_eq j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0AffOutY, Fin.val_cast, clMulModPOut_val]; rw [hs5_eq]))
  rw [houtX, houtY]; exact hres

private theorem r0CondNegY_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat)
    (sel : Fin s) (yVec : ClVec 256 s) :
    ClSpec cl0 cl1 (r0CondNegY (n := n) cl0 cl1 s sel yVec) (fun h h' =>
      clVecVal yVec h < ECDSAAdd.p →
      clVecVal (r0CondNegYOut s) h' < ECDSAAdd.p ∧
      (clVecVal (r0CondNegYOut s) h' : ShorECDLP.Fp) =
        if h sel then -(clVecVal yVec h : ShorECDLP.Fp) else (clVecVal yVec h : ShorECDLP.Fp)) := by
  unfold r0CondNegY
  let s1 := s + 3330
  have hsp : ClSpec cl0 cl1 _ (fun h h2 =>
      clVecVal yVec h < ECDSAAdd.p →
      clVecVal (slotVec 256 s1 2 3 (s1 + 768) (fun i => by omega)) h2 < ECDSAAdd.p ∧
      (clVecVal (slotVec 256 s1 2 3 (s1 + 768) (fun i => by omega)) h2 : ShorECDLP.Fp) =
        if h sel then -(clVecVal yVec h : ShorECDLP.Fp) else (clVecVal yVec h : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega)
      (clNegModP_spec (n := n) cl0 cl1 hne s yVec)
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s1 (Fin.castLE (by omega) sel) (clNegModPOut s) (castVec (by omega) yVec))
      (fun h h1 h2 hp1 _ eNeg eMux hy_lt => by
        have hneg := eNeg hy_lt
        have hsel : h1 (Fin.castLE (by omega) sel) = h sel := hp1 sel
        have hy1 : clVecVal (castVec (by omega) yVec) h1 = clVecVal yVec h := clVecVal_castVec _ _ h h1 hp1
        have hneg_lt : clVecVal (clNegModPOut s) h1 < ECDSAAdd.p := by rw [hneg]; split_ifs; exact p_pos; omega
        have hneg_fp : (clVecVal (clNegModPOut s) h1 : ShorECDLP.Fp) = -(clVecVal yVec h : ShorECDLP.Fp) := by
          rw [hneg]; split_ifs with hz
          · simp [hz]
          · rw [Nat.cast_sub (le_of_lt hy_lt), show ((ECDSAAdd.p : Nat) : ShorECDLP.Fp) = 0 from ZMod.natCast_self ShorECDLP.p]; ring
        rw [eMux, hsel, hy1]
        cases h sel
        · simp [hy_lt]
        · simp [hneg_lt, hneg_fp])
  refine ClSpec.castEndWith (show s1 + 768 = s + 4098 from rfl) hsp (fun h h' hres hy_lt => ?_)
  have hout : clVecVal (r0CondNegYOut s) h' =
      clVecVal (slotVec 256 s1 2 3 (s1 + 768) (fun i => by omega)) (fun j => h' (Fin.cast (show s1 + 768 = s + 4098 from rfl) j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0CondNegYOut, slotVec, Fin.val_cast, s1]; omega))
  rw [hout]; exact hres hy_lt

attribute [local irreducible] r0AffLen r0ComputeAff r0AffOutX r0AffOutY r0CondNegY r0CondNegYOut

theorem r0Compute_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (r0Vec : ClVec 256 s) :
    ClSpec cl0 cl1 (r0Compute (n := n) cl0 cl1 s r0Vec) (fun h h' =>
      clVecVal (r0OutX s) h' < ECDSAAdd.p ∧ clVecVal (r0OutY s) h' < ECDSAAdd.p ∧
      Secp256k1.coordinates (r0Point (clVecVal r0Vec h)) =
        some ((clVecVal (r0OutX s) h' : ShorECDLP.Fp), (clVecVal (r0OutY s) h' : ShorECDLP.Fp))) := by
  unfold r0Compute
  let s1 := s + r0AffLen
  have hsp : ClSpec cl0 cl1 _ (fun h h2 =>
      clVecVal (castVec (by omega : s1 ≤ s1 + 4098) (r0AffOutX s)) h2 < ECDSAAdd.p ∧
      clVecVal (r0CondNegYOut s1) h2 < ECDSAAdd.p ∧
      Secp256k1.coordinates (r0Point (clVecVal r0Vec h)) =
        some ((clVecVal (castVec (by omega : s1 ≤ s1 + 4098) (r0AffOutX s)) h2 : ShorECDLP.Fp),
              (clVecVal (r0CondNegYOut s1) h2 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega)
      (r0ComputeAff_spec (n := n) cl0 cl1 hne s r0Vec)
      (r0CondNegY_spec (n := n) cl0 cl1 hne s1 (Fin.castLE (by omega) (r0Vec ⟨255, by decide⟩)) (r0AffOutY s))
      (fun h h1 h2 hp1 hp2 eAff eNeg => by
        obtain ⟨hx_lt, hy_lt, hcoord⟩ := eAff
        obtain ⟨hy2_lt, hy2_fp⟩ := eNeg hy_lt
        have hx2 := clVecVal_castVec (by omega : s1 ≤ s1 + 4098) (r0AffOutX s) h1 h2 hp2
        have hb255 : h1 (Fin.castLE (by omega) (r0Vec ⟨255, by decide⟩)) = h (r0Vec ⟨255, by decide⟩) :=
          hp1 (r0Vec ⟨255, by decide⟩)
        have hbit := clVecVal_bit_extract r0Vec h 255 (by decide)
        rw [hx2, hy2_fp, hb255]
        unfold r0Point; rw [hbit]
        cases h (r0Vec ⟨255, by decide⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one]; exact ⟨hx_lt, hy2_lt, hcoord⟩
        · simp only [↓reduceIte]; exact ⟨hx_lt, hy2_lt, coordinates_neg hcoord⟩)
  have hs_eq : s1 + 4098 = s + r0ComputeLen := by dsimp only [s1]; unfold r0ComputeLen; omega
  refine ClSpec.castEndWith hs_eq hsp (fun h h' hres => ?_)
  have houtX : clVecVal (r0OutX s) h' =
      clVecVal (castVec (by omega : s1 ≤ s1 + 4098) (r0AffOutX s)) (fun j => h' (Fin.cast hs_eq j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0OutX, r0AffOutX, castVec, Fin.val_cast, Fin.val_castLE]))
  have houtY : clVecVal (r0OutY s) h' =
      clVecVal (r0CondNegYOut s1) (fun j => h' (Fin.cast hs_eq j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0OutY, r0CondNegYOut, Fin.val_cast, s1]))
  rw [houtX, houtY]; exact hres

attribute [local irreducible] r0ComputeLen r0Compute r0OutX r0OutY

/-! ## Section 4. Full `r0Prepare` (`sampleUniformBits 256 ; r0Compute ; clLoadWord X/Y`) -/

def r0TotalLen : Nat := 256 + r0ComputeLen

theorem r0TotalLen_le : r0TotalLen ≤ 6768606000 := by
  unfold r0TotalLen; have := r0ComputeLen_le; omega

/-- Full 256-bit near-uniform `R_0` preparation program on `(pointX, pointY)` (`0` T-gates, `0` edge cases!). -/
def r0Prepare {n : Nat} (cl0 cl1 : Wire) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat) :
    Straight n start (start + r0TotalLen) :=
  let s1 := start + 256
  let pSample : Straight n start s1 := sampleUniformBits cl0 256 start
  let r0Vec : ClVec 256 s1 := slotVec 256 start 0 1 s1 (fun i => by omega)
  let s2 := s1 + r0ComputeLen
  let pComp : Straight n s1 s2 := r0Compute cl0 cl1 s1 r0Vec
  let xVec : ClVec pointX.length s2 := fun i => r0OutX s1 ⟨i.val, hx ▸ i.isLt⟩
  let yVec : ClVec pointY.length s2 := fun i => r0OutY s1 ⟨i.val, hy ▸ i.isLt⟩
  let pLoad : Straight n s2 s2 := (clLoadWord pointX xVec).append (clLoadWord pointY yVec)
  castStraight (by unfold r0TotalLen; omega) ((pSample.append pComp).append pLoad)

theorem r0Prepare_wf {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat) :
    (r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start).WellFormed := by
  unfold r0Prepare
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1), p.WellFormed → (castStraight heq p).WellFormed := by
    intro e1 e2 heq p hp; subst heq; exact hp
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256) _).exists_eval
  exact hcast _ _ (straight_append_wf
    (straight_append_wf (sampleUniformBits_wellFormed cl0 256 start) hsd.wf)
    (straight_append_wf (clLoadWord_wf pointX _) (clLoadWord_wf pointY _)))

theorem r0Prepare_tCount {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start).instantiate read h).tCount = 0 := by
  unfold r0Prepare
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  let r0Vec : ClVec 256 (start + 256) := slotVec 256 start 0 1 (start + 256) (fun i => by omega)
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256) r0Vec).exists_eval
  have h1 := sampleUniformBits_tCount (n := n) cl0 256 start read h
  have h2 : ∀ h1, ((r0Compute (n := n) cl0 cl1 (start + 256) r0Vec).instantiate read h1).tCount ≤ 0 := fun h1 => by
    rw [hsd.t0]
  have h3 : ∀ h2, (((clLoadWord (n := n) pointX (fun i => r0OutX (start + 256) ⟨i.val, hx ▸ i.isLt⟩)).append
      (clLoadWord pointY (fun i => r0OutY (start + 256) ⟨i.val, hy ▸ i.isLt⟩))).instantiate read h2).tCount ≤ 0 := fun h2 =>
    straight_append_tCount_le _ _ read h2 0 0 (le_of_eq (clLoadWord_tCount _ _ _ _)) (fun _ => le_of_eq (clLoadWord_tCount _ _ _ _))
  have h12 := straight_append_tCount_le _ _ read h 0 0 (le_of_eq h1) h2
  have h123 := straight_append_tCount_le _ _ read h 0 0 h12 h3
  exact Nat.eq_zero_of_le_zero h123

theorem r0Prepare_removed {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat) :
    removed 21 (r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start) = 0 := by
  unfold r0Prepare
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1),
      removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  let r0Vec : ClVec 256 (start + 256) := slotVec 256 start 0 1 (start + 256) (fun i => by omega)
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256) r0Vec).exists_eval
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, sampleUniformBits_removed, hsd.rem0,
    clLoadWord_removed, clLoadWord_removed]

theorem r0Prepare_slots {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat) :
    (r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start).gateSlots ≤ 41000000000 := by
  unfold r0Prepare
  dsimp only
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1),
      (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
  have h1 := sampleUniformBits_slots (n := n) cl0 256 start
  have h2 := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256)
    (slotVec 256 start 0 1 (start + 256) (fun i => by omega))).slots
  have h3 : (clLoadWord (n := n) pointX (fun i => r0OutX (start + 256) ⟨i.val, hx ▸ i.isLt⟩)).gateSlots = 256 :=
    (clLoadWord_slots (n := n) pointX _).trans hx
  have h4 : (clLoadWord (n := n) pointY (fun i => r0OutY (start + 256) ⟨i.val, hy ▸ i.isLt⟩)).gateSlots = 256 :=
    (clLoadWord_slots (n := n) pointY _).trans hy
  have hlen := r0ComputeLen_le
  rw [h1, h3, h4]
  omega

theorem r0Prepare_wires {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY S : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat)
    (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (hxS : pointX ⊆ S) (hyS : pointY ⊆ S) :
    ChallengeMigration.straightWires (r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start) ⊆ S := by
  unfold r0Prepare
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  let r0Vec : ClVec 256 (start + 256) := slotVec 256 start 0 1 (start + 256) (fun i => by omega)
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256) r0Vec).exists_eval
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · have hm := sampleUniformBits_wires (n := n) cl0 256 start hu
      simp only [List.mem_singleton] at hm; exact hm ▸ hcl0
    · have hm := hsd.wires hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> assumption
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hxS (clLoadWord_wires pointX _ hu)
    · exact hyS (clLoadWord_wires pointY _ hu)

/-- Bridge connecting `xorWordBasis` on `(List.range' 263 256, List.range' 580 256)` to `pointWrite P zeroBasisState`. -/
theorem xorXY_eq_pointWrite {s : Nat} (xVec yVec : ClVec 256 s) (h : Fin s → Bool) (P : Point)
    (hx : clVecVal xVec h < ECDSAAdd.p) (hy : clVecVal yVec h < ECDSAAdd.p)
    (hcoord : Secp256k1.coordinates P = some ((clVecVal xVec h : ShorECDLP.Fp), (clVecVal yVec h : ShorECDLP.Fp))) :
    xorWordBasis true (List.range' 580 256) yVec h
      (xorWordBasis true (List.range' 263 256) xVec h zeroBasisState) = pointWrite P zeroBasisState := by
  set t := xorWordBasis true (List.range' 580 256) yVec h
    (xorWordBasis true (List.range' 263 256) xVec h zeroBasisState)
  have hXnd : (List.range' 263 256 : List Wire).Nodup := List.nodup_range'
  have hYnd : (List.range' 580 256 : List Wire).Nodup := List.nodup_range'
  have hdisj : ∀ w ∈ (List.range' 263 256 : List Wire), w ∉ (List.range' 580 256 : List Wire) := fun w h1 h2 => by
    simp only [List.mem_range'_1] at h1 h2; omega
  have ht_outside : ∀ w, w ∉ pointLogicalWires → t w = zeroBasisState w := by
    intro w hw
    have hnX : w ∉ (List.range' 263 256 : List Wire) := fun hm => hw (by
      simp only [pointLogicalWires, pointCorrectionX, List.mem_append]; exact Or.inl hm)
    have hnY : w ∉ (List.range' 580 256 : List Wire) := fun hm => hw (by
      simp only [pointLogicalWires, pointCorrectionYInf, List.mem_append]; exact Or.inr (Or.inl hm))
    dsimp only [t]
    rw [xorWordBasis_outside true (List.range' 580 256) yVec h _ w hnY,
        xorWordBasis_outside true (List.range' 263 256) xVec h _ w hnX]
  have ht_838 : t 838 = false := by
    have hnX : (838 : Wire) ∉ (List.range' 263 256 : List Wire) := by simp [List.mem_range'_1]
    have hnY : (838 : Wire) ∉ (List.range' 580 256 : List Wire) := by simp [List.mem_range'_1]
    dsimp only [t]
    rw [xorWordBasis_outside true (List.range' 580 256) yVec h _ 838 hnY,
        xorWordBasis_outside true (List.range' 263 256) xVec h _ 838 hnX]; rfl
  have hreg_x : ECDSAAdd.regValue (List.range' 263 256) t = clVecVal xVec h := by
    have heq : ECDSAAdd.regValue (List.range' 263 256) t =
        ECDSAAdd.regValue (List.range' 263 256) (xorWordBasis true (List.range' 263 256) xVec h zeroBasisState) :=
      ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw => xorWordBasis_outside true (List.range' 580 256) yVec h _ w (hdisj w hw))
    rw [heq]
    exact xorWordBasis_clean_regValue (List.range' 263 256) hXnd s xVec h zeroBasisState (fun _ _ => rfl)
  have hreg_y : ECDSAAdd.regValue (List.range' 580 256) t = clVecVal yVec h := by
    apply xorWordBasis_clean_regValue (List.range' 580 256) hYnd s yVec h _
    intro w hw; rw [xorWordBasis_outside true (List.range' 263 256) xVec h _ w (fun hx' => hdisj w hx' hw)]; rfl
  -- Show `boolWordToNat (wireValues R st) = ECDSAAdd.regValue R st` for any `R`
  have hbw_eq_reg : ∀ (R : List Wire) (st : BasisState), boolWordToNat (wireValues R st) = ECDSAAdd.regValue R st := by
    intro R st; induction R with
    | nil => simp [wireValues, boolWordToNat, ECDSAAdd.regValue]
    | cons w ws ih =>
      simp only [wireValues] at ih ⊢
      simp only [List.map_cons, boolWordToNat_cons, ecdsa_regValue_cons, ih]
      cases st w <;> simp [Bool.toNat]
  have hvalid : Secp256k1ZeroAllowedInputValid t := by
    refine ⟨fun (w : Nat) hw => ?_, ?_, ?_, ?_⟩
    · exact ht_outside w (fun hm => by
        simp only [List.mem_append, List.mem_range'_1] at hw
        simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
          List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hw with hw | hw <;> rcases hm with hm | hm | rfl <;> omega)
    · exact ht_outside 837 (fun hm => by
        simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
          List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm
        · omega
        · omega
        · exact absurd hm (by decide))
    · rw [hbw_eq_reg, hreg_x]; exact ecdsaP_eq_shorP ▸ hx
    · rw [hbw_eq_reg, hreg_y]; exact ecdsaP_eq_shorP ▸ hy
  -- Now compare `pointStateCoordinates t` with `fig14PointEncoding P`!
  have hpsc : pointStateCoordinates t = fig14PointEncoding P := by
    cases P with
    | zero => simp [Secp256k1.coordinates] at hcoord
    | @some x y hP =>
      simp only [Secp256k1.coordinates_some, Option.some.injEq, Prod.mk.injEq] at hcoord
      have hx' : ((boolWordToNat (wireValues (List.range' 263 256) t) : Nat) : ShorECDLP.Fp) = x := by
        rw [hbw_eq_reg, hreg_x, hcoord.1]
      have hy' : ((boolWordToNat (wireValues (List.range' 580 256) t) : Nat) : ShorECDLP.Fp) = y := by
        rw [hbw_eq_reg, hreg_y, hcoord.2]
      simp only [pointStateCoordinates, fig14PointEncoding, ht_838, hx', hy']
  have hword : wireValues pointLogicalWires t = pointCoordinateWord (fig14PointEncoding P) :=
    (pointStateCoordinates_word t hvalid).trans (congrArg pointCoordinateWord hpsc)
  funext w
  by_cases hm : w ∈ pointLogicalWires
  · simp only [pointWrite, if_pos hm]
    have hp := wordPattern_read pointLogicalWires (pointCoordinateWord (fig14PointEncoding P))
      pointLogicalWires_nodup (by simp)
    have he : wireValues pointLogicalWires t =
        wireValues pointLogicalWires (wordPattern pointLogicalWires (pointCoordinateWord (fig14PointEncoding P))) :=
      hword.trans hp.symm
    exact List.map_inj_left.mp he w hm
  · simp only [pointWrite, if_neg hm]; exact ht_outside w hm

/-- Exact post-`r0Prepare` simulation: after sampling `256` uniform coins `r0`, the quantum body
    maps `Prep y (ket zeroBasisState)` cleanly onto `Prep y (ket (pointWrite (r0Point (clVecVal r0Vec h1)) zeroBasisState))`! -/
theorem r0Prepare_body_sim {n : Nat} (y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (hcl0y : cl0 ≠ y) (hcl1y : cl1 ≠ y)
    (hyX : y ∉ (List.range' 263 256 : List Wire)) (hyY : y ∉ (List.range' 580 256 : List Wire))
    (start : Nat) (read : ConstantBit n → Bool) (h1 : Fin (start + 256) → Bool) :
    let r0Vec : ClVec 256 (start + 256) := slotVec 256 start 0 1 (start + 256) (fun i => by omega)
    let s1 := start + 256
    let s2 := s1 + r0ComputeLen
    let body : Straight n s1 s2 :=
      (r0Compute cl0 cl1 s1 r0Vec).append
        ((clLoadWord (List.range' 263 256) (fun i => r0OutX s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩)).append
         (clLoadWord (List.range' 580 256) (fun i => r0OutY s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩)))
    ∃ cs : List ℂ,
      List.Forall₂ (fun b c =>
        b.history.length = r0ComputeLen ∧
        b.kraus (Prep y (ket zeroBasisState)) =
          c • Prep y (ket (pointWrite (r0Point (clVecVal r0Vec h1)) zeroBasisState)))
        ((body.instantiate read h1).run) cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  intro r0Vec s1 s2 body
  have hcomp := CatHistSim.ofClSpec (y := y) hcl0y hcl1y
    (r0Compute_spec (n := n) cl0 cl1 hne s1 r0Vec) read h1
  have hloadX := fun (h2 : Fin s2 → Bool) =>
    clLoadWord_sim (n := n) y (List.range' 263 256) hyX
      (fun i => r0OutX s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) read h2
  have hloadY := fun (h2 : Fin s2 → Bool) =>
    clLoadWord_sim (n := n) y (List.range' 580 256) hyY
      (fun i => r0OutY s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) read h2
  have hload := fun (h2 : Fin s2 → Bool) =>
    CatHistSim.seq (hloadX h2) (fun h3 _ heq => heq ▸ hloadY h2)
      (Vout := fun _ _ => True)
      (Fout := fun h4 t =>
        xorWordBasis true (List.range' 580 256) (fun i => r0OutY s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) h4
          (xorWordBasis true (List.range' 263 256) (fun i => r0OutX s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) h4 t))
      (Pout := fun _ _ => false)
      (fun _ h3 _ _ h23 h33 => h33.trans h23)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun h3 h4 t _ _ h23 h34 _ => by subst h23; subst h34; exact ⟨rfl, rfl⟩)
  have hfull := CatHistSim.seq hcomp (fun h2 _ _ => hload h2)
    (Vout := fun _ t => t cl0 = false ∧ t cl1 = false)
    (Fout := fun h3 t =>
      xorWordBasis true (List.range' 580 256) (fun i => r0OutY s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) h3
        (xorWordBasis true (List.range' 263 256) (fun i => r0OutX s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) h3 t))
    (Pout := fun _ _ => false)
    (fun h2 h3 _ _ hP h23 => h23 ▸ hP)
    (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h2 h3 t _ _ _ h23 _ => by subst h23; exact ⟨rfl, rfl⟩)
  obtain ⟨cs, hal, hsum⟩ := hfull
  refine ⟨cs, ?_, hsum⟩
  have hm := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hm.1, fun idx hi1 hi2 => ?_⟩
  obtain ⟨hlen, hP_imp, hact⟩ := hm.2 idx hi1 hi2
  refine ⟨by dsimp only [body, s2, s1] at hlen ⊢; omega, ?_⟩
  by_cases hc : cs.get ⟨idx, hi2⟩ = 0
  · have hzero := hact zeroBasisState ⟨rfl, rfl⟩
    dsimp only [body] at hzero ⊢
    simp only [hc, zero_smul] at hzero ⊢; exact hzero
  · obtain ⟨hx_lt, hy_lt, hcoord⟩ := hP_imp hc
    have hact0 := hact zeroBasisState ⟨rfl, rfl⟩
    dsimp only [body] at hact0 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul] at hact0
    rw [hact0]
    congr 3
    exact xorXY_eq_pointWrite (r0OutX s1) (r0OutY s1) _ (r0Point (clVecVal r0Vec h1)) hx_lt hy_lt hcoord

end
end ShorECDLP.Entrant.R0Blinding
end MergePart_R0Blinding

section MergePart_Schedule27Core
/-! ## Section 1. Odd-Input `env460` Bad-Stack Cardinality (`BadStackOdd460`, `BadDenom460`, `badList460`) -/

namespace ShorECDLP.Entrant.BadStackOdd460
open ECDSAAdd ECDSAAdd.SkywalkNat ShorECDLP.Entrant.SkywalkTail485
open ShorECDLP.Entrant.Env460Walk ShorECDLP.Entrant.PMFusedStep1
open ShorECDLP.Entrant.BodyWindow ShorECDLP.Secp256k1 ShorECDLP.Challenge
open scoped Classical
noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Nat.iterate pathsOf

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-- Odd inputs in `(0, p)` violating `Env460Walk.GoodStack Env460Walk.env460`. -/
def badStackOdd460 : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => x % 2 = 1 ∧ ¬ Env460Walk.GoodStack Env460Walk.env460 x)

/-- All nonzero denominators in `(0, p)` whose `oddLiftNat` violates `Env460Walk.GoodStack env460`. -/
def BadDenom460 : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => ¬ Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat x))

private theorem badStackOdd_of_dyadic (S : Nat) (pw : Nat → Nat)
    (hS1 : S ≤ 512) (hS2 : 1 + 226 ≤ S)
    (hS_eq : Env460Walk.env460.S = S) (hpw_eq : Env460Walk.env460.postW = pw)
    (hdrops_ok : ∀ i, 1 ≤ i → i < S → pw i < (if i = 0 then 258 else pw (i - 1)) → pw i < S - i + 1 →
      2 ≤ i ∧ 2 ≤ pw i ∧ pw i ≤ 257)
    (num den : Nat) (hden : 0 < den)
    (hle : ((evalK0Zero S 7 8 226 508).add (evalBadDropRange S pw S)).leRat num den = true) :
    ((badStackOdd460).card : ℝ) ≤ (num : ℝ) / (den : ℝ) * (2 : ℝ) ^ 256 := by
  let dropIdx := (Finset.range S).filter (fun i =>
    1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1)
  let Senv := dropIdx.biUnion (fun i => BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i)))
  have hcov : badStackOdd460 ⊆ BadS_k0 S 0 ∪ Senv := by
    intro x hx
    obtain ⟨hxI, hxOdd, hng⟩ := Finset.mem_filter.mp hx
    by_cases hterm : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u = 0
    · apply Finset.mem_union_right
      have hne : ¬ ∀ i, 1 ≤ i → i < Env460Walk.env460.S →
          Env460Walk.env460.postW i < Env460Walk.env460.preW i →
          Env460Walk.env460.postW i < Env460Walk.env460.S - i + 1 →
          (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
          (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (Env460Walk.env460.postW i - 1) :=
        fun hall => hng ⟨hS_eq.symm ▸ hterm, hall⟩
      push_neg at hne
      have hpre_eq : ∀ j, Env460Walk.env460.preW j = if j = 0 then 258 else pw (j - 1) := fun j => by
        simp [Env460Walk.EnvSchedule.preW, Env460Walk.EnvSchedule.stageW, hpw_eq]
      let viol : Nat → Prop := fun i => 1 ≤ i ∧ i < S ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧
        pw i < S - i + 1 ∧
        2 ^ (pw i - 1) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
          (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v
      have hex : ∃ i, viol i := by
        obtain ⟨i, hi1, hi2, hdrop, hramp, hge⟩ := hne
        rw [hS_eq] at hi2 hramp; rw [hpw_eq, hpre_eq] at hdrop; rw [hpw_eq] at hramp hge
        exact ⟨i, hi1, hi2, hdrop, hramp, hge⟩
      obtain ⟨hi1, hi2, hdrop, hramp, hge⟩ := Nat.find_spec hex
      have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
      set i := Nat.find hex
      have hok := hdrops_ok i hi1 hi2 hdrop hramp
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hi1, hdrop, hramp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxI, ?_⟩, ?_⟩⟩
      · rwa [show 256 - (257 - pw i) = pw i - 1 by omega]
      · rcases dropGap_spec S pw i (257 - pw i) with h0 | hspec
        · rw [h0]; rfl
        · set g := dropGap S pw i (257 - pw i)
          obtain ⟨hg1, hg2, _, _, hpwg, hchk⟩ := hspec
          have hnv := hmin (i - g) (by omega)
          have hlt : (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)).u +
              (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (pw i) := by
            by_contra hcon; push_neg at hcon
            exact hnv ⟨hchk.1, hchk.2.1, hchk.2.2.1, hchk.2.2.2, by rw [hpwg]; simpa using hcon⟩
          rcases allE_or_halves x (i - g) g with hE | hH
          · exact hE
          · exfalso
            rw [show i - g + g = i by omega] at hH
            have h2p : 2 * 2 ^ (pw i - 1) = 2 ^ (pw i) := by rw [← pow_succ']; congr 1; omega
            omega
    · apply Finset.mem_union_left
      have hbad : x ∈ BadS S := Finset.mem_filter.mpr ⟨hxI, hterm⟩
      exact Finset.mem_filter.mpr ⟨hbad, by simp, by rwa [pow_zero, Nat.div_one]⟩
  have hcard_split : ((badStackOdd460).card : ℝ) ≤
      ((BadS_k0 S 0).card : ℝ) +
      (∑ i ∈ dropIdx, ((BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card : ℝ)) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := dropIdx) (t := fun i => BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i)))
    have hnat : badStackOdd460.card ≤ (BadS_k0 S 0).card +
        ∑ i ∈ dropIdx, (BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card := by
      dsimp only [Senv] at h1; omega
    exact_mod_cast hnat
  have hk0_le : ((BadS_k0 S 0).card : ℝ) ≤ (evalK0Zero S 7 8 226 508).toReal * (2 : ℝ) ^ 256 :=
    evalK0Zero_sound S 7 8 226 508 hS1 hS2 (by decide) (by decide)
  have hdrop_bound : ∀ n ≤ S,
      (∑ i ∈ (Finset.range n).filter (fun i =>
        1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1),
        ((BadDropE i (257 - pw i) (dropGap S pw i (257 - pw i))).card : ℝ)) ≤
      (evalBadDropRange S pw n).toReal * (2 : ℝ) ^ 256 := by
    intro n hn; induction n with
    | zero => simp [evalBadDropRange, DyadicHi.toReal_zero]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, evalBadDropRange]
      have hih := ih (by omega)
      by_cases h1 : 1 ≤ n ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1
      · have h2 : 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 :=
          ⟨h1.1, by omega, h1.2.1, h1.2.2⟩
        rw [if_pos h1, if_pos h2, Finset.sum_insert (by simp)]
        have hok := hdrops_ok n h1.1 (by omega) h1.2.1 h1.2.2
        have hstep := evalBadDropStep_sound S pw n (257 - pw n) hok.1 (by omega) (by omega)
        have hadd := add_le_add hih hstep
        rw [← add_mul] at hadd
        have hdy := mul_le_mul_of_nonneg_right
          (DyadicHi.add_sound (evalBadDropRange S pw n) (evalBadDropStep S pw n (257 - pw n)))
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
        linarith
      · have h2 : ¬ (1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1) :=
          fun h => h1 ⟨h.1, h.2.2.1, h.2.2.2⟩
        rw [if_neg h1, if_neg h2]; exact hih
  have hSenv_le := hdrop_bound S (le_refl S)
  have htot := hcard_split.trans (add_le_add hk0_le hSenv_le)
  rw [← add_mul] at htot
  have hdy := mul_le_mul_of_nonneg_right
    (DyadicHi.add_sound (evalK0Zero S 7 8 226 508) (evalBadDropRange S pw S))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  have hrat := mul_le_mul_of_nonneg_right
    (DyadicHi.leRat_sound _ num den hden hle)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  exact htot.trans (hdy.trans hrat)

theorem badStackOdd460_card :
    ((badStackOdd460).card : ℝ) ≤ (81130000 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256 := by
  have h := badStackOdd_of_dyadic 455 Env460Walk.env460PostW (by decide) (by decide) rfl rfl
    (fun i hi1 hi2 hdrop hramp =>
      (by decide +kernel : ∀ i < 455, 1 ≤ i →
        Env460Walk.env460PostW i < (if i = 0 then 258 else Env460Walk.env460PostW (i - 1)) →
        Env460Walk.env460PostW i < 455 - i + 1 →
        2 ≤ i ∧ 2 ≤ Env460Walk.env460PostW i ∧ Env460Walk.env460PostW i ≤ 257) i hi2 hi1 hdrop hramp)
    81130000 (10 ^ 15) (by decide) (by decide +kernel)
  simpa only [Nat.cast_ofNat, Nat.cast_pow] using h

theorem badDenom460_card : BadDenom460.card ≤ 2 * badStackOdd460.card := by
  have hp_odd : ECDSAAdd.p % 2 = 1 := by decide
  have hsub : BadDenom460 ⊆ badStackOdd460 ∪ badStackOdd460.image (fun z => ECDSAAdd.p - z) := by
    intro x hx
    obtain ⟨hxI, hng⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hxI
    by_cases hpar : x % 2 = 1
    · apply Finset.mem_union_left
      have hod : oddLiftNat x = x := by unfold oddLiftNat; rw [if_neg (by omega)]
      rw [hod] at hng
      exact Finset.mem_filter.mpr ⟨hxI, hpar, hng⟩
    · apply Finset.mem_union_right
      have hod : oddLiftNat x = ECDSAAdd.p - x := by unfold oddLiftNat; rw [if_pos (by omega)]
      rw [hod] at hng
      refine Finset.mem_image.mpr ⟨ECDSAAdd.p - x, ?_, by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega, hng⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := badStackOdd460) (f := fun z => ECDSAAdd.p - z)
  omega

private def pointsListWithX (x : ShorECDLP.Fp) : List Point :=
  if h : ∃ y : ShorECDLP.Fp, curve.toAffine.Nonsingular x y then
    let hns := Classical.choose_spec h
    (WeierstrassCurve.Affine.Point.some hns : Point) :: -(WeierstrassCurve.Affine.Point.some hns : Point) :: List.nil
  else List.nil

private theorem pointsListWithX_length_le (x : ShorECDLP.Fp) : (pointsListWithX x).length ≤ 2 := by
  unfold pointsListWithX; split_ifs <;> simp

private theorem mem_pointsListWithX {x y : ShorECDLP.Fp} (hns : curve.toAffine.Nonsingular x y) :
    (WeierstrassCurve.Affine.Point.some hns : Point) ∈ pointsListWithX x := by
  have hex : ∃ y' : ShorECDLP.Fp, curve.toAffine.Nonsingular x y' := ⟨y, hns⟩
  unfold pointsListWithX; rw [dif_pos hex]
  set y' := Classical.choose hex
  have hns' : curve.toAffine.Nonsingular x y' := Classical.choose_spec hex
  have heq1 : y ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y).mp hns.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  have heq2 : y' ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y').mp hns'.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with rfl | rfl
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [List.mem_singleton, WeierstrassCurve.Affine.Point.neg_some]
    congr 1; simp [WeierstrassCurve.Affine.negY, curve, y']

/-- Explicit list of all points `P` where `GoodPointEnv460 P C` can fail for a given `C ≠ 0`. -/
def badList460 (C : Point) : List Point :=
  match C with
  | .zero => 0 :: List.nil
  | .some (x := cx) _ =>
    (0 :: C :: -C :: -(C + C) :: List.nil) ++
    BadDenom460.toList.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : ShorECDLP.Fp))) ++
    BadDenom460.toList.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C))

private theorem flatMap_length_le_two {α β : Type*} (xs : List α) (f : α → List β)
    (hf : ∀ a, (f a).length ≤ 2) : (xs.flatMap f).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; have := hf a; omega

theorem badList460_length_le (C : Point) :
    (badList460 C).length ≤ 4 + 8 * badStackOdd460.card := by
  cases C with
  | zero => simp [badList460]; omega
  | @some cx cy hnsC =>
    let C' : Point := .some hnsC
    change ((0 :: C' :: -C' :: -(C' + C') :: List.nil) ++
      BadDenom460.toList.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : ShorECDLP.Fp))) ++
      BadDenom460.toList.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C'))).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 := flatMap_length_le_two BadDenom460.toList (fun b => pointsListWithX (cx - (b : ShorECDLP.Fp)))
      (fun b => pointsListWithX_length_le _)
    have h2 := flatMap_length_le_two BadDenom460.toList
      (fun b => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C'))
      (fun b => by rw [List.length_map]; exact pointsListWithX_length_le _)
    have hlen : BadDenom460.toList.length = BadDenom460.card := Finset.length_toList _
    have hbd := badDenom460_card
    omega

theorem not_goodPointEnv460_mem_badList460 {P C : Point} (hC_ne : C ≠ 0)
    (hnb : ¬ GoodPointEnv460 P C) : P ∈ badList460 C := by
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  have hp_eq : ShorECDLP.p = ECDSAAdd.p := rfl
  cases C with
  | zero => exact absurd rfl hC_ne
  | @some cx cy hnsC =>
    let C' : Point := .some hnsC
    change P ∈ (0 :: C' :: -C' :: -(C' + C') :: List.nil) ++
      BadDenom460.toList.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : ShorECDLP.Fp))) ++
      BadDenom460.toList.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C'))
    by_cases h0 : P = 0; · subst h0; simp
    by_cases h1 : P = C'; · subst h1; simp
    by_cases h2 : P = -C'; · subst h2; simp
    by_cases h3 : P = -(C' + C'); · subst h3; simp
    cases hP : P with
    | zero => exact absurd hP h0
    | @some x y hnsP =>
      let P' : Point := .some hnsP
      have hx_ne : x ≠ cx := by
        intro hxe
        have heq1 : y ^ 2 = x ^ 3 + 7 := by
          have h := (curve.toAffine.equation_iff x y).mp hnsP.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
        have heq2 : cy ^ 2 = cx ^ 3 + 7 := by
          have h := (curve.toAffine.equation_iff cx cy).mp hnsC.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
        rw [hxe] at heq1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
        · exact h1 (by rw [hP]; simp [C', WeierstrassCurve.Affine.Point.some.injEq, hxe, hy1])
        · exact h2 (by rw [hP, WeierstrassCurve.Affine.Point.neg_some]; simp [C', WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, hxe, hy2])
      have hnsS := curve.toAffine.nonsingular_add hnsP hnsC (fun hxy => hx_ne hxy.1)
      have hadd : P' + C' = .some hnsS := WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne
      have haddX : curve.toAffine.addX x cx (curve.toAffine.slope x cx y cy) =
          Secp256k1.genericX x y cx cy := by
        rw [curve.toAffine.slope_of_X_ne hx_ne]
        unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
        simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
        have hne1 : x - cx ≠ 0 := sub_ne_zero.mpr hx_ne
        have hne2 : cx - x ≠ 0 := sub_ne_zero.mpr hx_ne.symm
        field_simp [hne1, hne2]; ring
      have hgx_ne : Secp256k1.genericX x y cx cy ≠ cx := by
        intro hgx
        have hgy_sq : (curve.toAffine.addY x cx y (curve.toAffine.slope x cx y cy)) ^ 2 = cy ^ 2 := by
          have h1' : (curve.toAffine.addY x cx y (curve.toAffine.slope x cx y cy)) ^ 2 =
              (curve.toAffine.addX x cx (curve.toAffine.slope x cx y cy)) ^ 3 + 7 := by
            have h := (curve.toAffine.equation_iff _ _).mp hnsS.1
            simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
          have h2' : cy ^ 2 = cx ^ 3 + 7 := by
            have h := (curve.toAffine.equation_iff cx cy).mp hnsC.1
            simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
          rw [haddX, hgx] at h1'; exact h1'.trans h2'.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hgy_sq with hy1 | hy2
        · have hSC : P' + C' = 0 + C' := by
            rw [zero_add, hadd]; simp only [C', WeierstrassCurve.Affine.Point.some.injEq, haddX, hgx, hy1, and_self]
          exact h0 (by rw [hP]; exact add_right_cancel hSC)
        · have hSnegC : P' + C' = -C' := by
            rw [hadd, WeierstrassCurve.Affine.Point.neg_some]
            simp only [C', WeierstrassCurve.Affine.Point.some.injEq]
            refine ⟨haddX.trans hgx, ?_⟩
            have hny : curve.toAffine.negY cx cy = -cy := by
              simp [WeierstrassCurve.Affine.negY, curve, curveA]
            rw [hny]; exact hy2
          have hP_eq : P' = -(C' + C') := by
            have := congrArg (· - C') hSnegC; simpa [sub_eq_add_neg, add_assoc] using this
          exact h3 (by rw [hP]; exact hP_eq)
      have hnot_both : ¬ (Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (cx - x).val) ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (cx - Secp256k1.genericX x y cx cy).val)) := by
        rintro ⟨hg1, hg2⟩
        apply hnb
        refine ⟨h0, hC_ne, h1, h2, h3, fun x' y' cx' cy' hP' hC' hPe hCe => ?_⟩
        rw [hP] at hPe; cases hPe; cases hCe; exact ⟨hg1, hg2⟩
      by_cases hf1 : Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (cx - x).val)
      · have hnf2 : ¬ Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (cx - Secp256k1.genericX x y cx cy).val) :=
          fun hf2 => hnot_both ⟨hf1, hf2⟩
        set b : Nat := (cx - Secp256k1.genericX x y cx cy).val
        have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun hb0 => sub_ne_zero.mpr hgx_ne.symm ((ZMod.val_eq_zero _).mp hb0))
        have hb_lt : b < ECDSAAdd.p := hp_eq ▸ ZMod.val_lt _
        have hb_mem : b ∈ BadDenom460.toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb_pos, hb_lt⟩, hnf2⟩)
        have hcx_sub : cx - (b : ShorECDLP.Fp) = Secp256k1.genericX x y cx cy := by
          dsimp only [b]; rw [ZMod.natCast_zmod_val]; ring
        have hP'_mem : P' + C' ∈ pointsListWithX (cx - (b : ShorECDLP.Fp)) := by
          rw [hcx_sub, ← haddX, hadd]; exact mem_pointsListWithX hnsS
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb_mem,
          List.mem_map.mpr ⟨P' + C', hP'_mem, add_sub_cancel_right P' C'⟩⟩)
      · set b : Nat := (cx - x).val
        have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun hb0 => sub_ne_zero.mpr hx_ne.symm ((ZMod.val_eq_zero _).mp hb0))
        have hb_lt : b < ECDSAAdd.p := hp_eq ▸ ZMod.val_lt _
        have hb_mem : b ∈ BadDenom460.toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb_pos, hb_lt⟩, hf1⟩)
        have hcx_sub : cx - (b : ShorECDLP.Fp) = x := by dsimp only [b]; rw [ZMod.natCast_zmod_val]; ring
        have hP'_mem : P' ∈ pointsListWithX (cx - (b : ShorECDLP.Fp)) := by
          rw [hcx_sub]; exact mem_pointsListWithX hnsP
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb_mem, hP'_mem⟩))

end
end ShorECDLP.Entrant.BadStackOdd460

/-! ## Section 2. Coin-Randomized Minkowski `ℓ^2` `CoinApproxCat` Propagation -/

namespace ShorECDLP.Entrant.CoinApproxCat
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Single Single.Distribution LocalFour Trim18 CatAxis ApproxCat YBlinding YBlindingQrom
open scoped BigOperators Classical
noncomputable section

attribute [local instance 10] Classical.propDecidable
local instance coinApproxBody : Single.WindowBody := PathShare.bodyCF
local instance coinApproxRes : Single.ProducerResources coinApproxBody :=
  Single.ProducerResources.ofBody PathShare.bodyCF
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; simp [resetWires])
    (by change (1 : Wire) ∈ resetWires; simp [resetWires])

private theorem bornMass_flatMap {α : Type} (xs : List α) (g : α → Instrument) (ψ : State) :
    Instrument.bornMass (xs.flatMap g) ψ = (xs.map (fun x => (g x).bornMass ψ)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Instrument.bornMass, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    exact congrArg _ ih

private theorem bornMass_map_seq (a : InstrumentBranch) (xs : Instrument) (ψ : State) :
    Instrument.bornMass (xs.map a.seq) ψ = xs.bornMass (a.kraus ψ) := by
  simp [Instrument.bornMass, InstrumentBranch.seq, List.map_map, Function.comp_def]

private theorem prepareOuterBank_run {n s e : Nat} (ws : List Wire) (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((prepareOuterBank ws p).instantiate read h).run =
      (p.instantiate read h).run.map (fun a => ({ history := List.nil, kraus := Quantum.run (ws.map Gate.H) } : InstrumentBranch).seq a) := by
  induction ws with
  | nil =>
    have h1 : ∀ b : InstrumentBranch,
        ({ history := List.nil, kraus := Quantum.run ([] : Circuit) } : InstrumentBranch).seq b = b := by
      intro ⟨bh, bk⟩; simp [InstrumentBranch.seq, Quantum.run]
    simp [prepareOuterBank, h1]
  | cons u us ih =>
    have hstep : ((prepareOuterBank (u :: us) p).instantiate read h).run =
        AdaptiveCircuit.run (AdaptiveCircuit.seq (.unitary [Gate.H u] .done) ((prepareOuterBank us p).instantiate read h)) := rfl
    rw [hstep, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_unitary_done, ih]
    simp only [Instrument.seq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_map, Function.comp_def, List.map_cons]
    apply List.map_congr_left; intro ⟨ah, ak⟩ _
    simp only [InstrumentBranch.seq, List.nil_append, Quantum.run, LinearMap.id_comp, LinearMap.comp_assoc]

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

attribute [local irreducible] fourierOutcomes

private theorem list_sum_map_mul_left {α : Type} (xs : List α) (r : ℝ) (f : α → ℝ) :
    (xs.map (fun x => r * f x)).sum = r * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem bornMass_smul_real (I : Instrument) (c : ℂ) (ψ : State) :
    I.bornMass (c • ψ) = Complex.normSq c * I.bornMass ψ := by
  induction I with
  | nil => simp [Instrument.bornMass]
  | cons b bs ih =>
    change normSq (b.kraus (c • ψ)) + Instrument.bornMass bs (c • ψ) =
      Complex.normSq c * (normSq (b.kraus ψ) + Instrument.bornMass bs ψ)
    rw [map_smul, normSq_smul, ih]; ring

private theorem list_sum_forall2_normSq_ge {α : Type} (xs : List α) (cs : List ℂ) (f : α → ℝ) (R : ℝ)
    {P : α → ℂ → Prop} (hal : List.Forall₂ P xs cs)
    (hf : ∀ a ∈ xs, ∀ c, P a c → f a ≤ Complex.normSq c * R)
    (hmass : (cs.map Complex.normSq).sum = 1) :
    (xs.map f).sum ≤ R := by
  have h : (xs.map f).sum ≤ (cs.map Complex.normSq).sum * R := by
    clear hmass
    induction hal with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact add_le_add (hf _ List.mem_cons_self _ hd)
        (ih (fun a ha c hp => hf a (List.mem_cons_of_mem _ ha) c hp))
  rwa [hmass, one_mul] at h

private theorem sqrt2_inv_pow_normSq (m : Nat) :
    Complex.normSq (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ m) = ((1 : ℝ) / (2 : ℝ) ^ m) := by
  rw [map_pow, Complex.normSq_ofReal]
  have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [h1, one_div, inv_pow, one_div]

private theorem fourierOutcomes_length_eq (m : Nat) : (fourierOutcomes m).length = 2 ^ m :=
  fourierOutcomes_length m

/-- A coin-randomized approximate catalyst window: runs `pre`, then `sampleUniformBits coinWire coinLen`,
    then deterministic `detCore` whose coherence holds on `goodDet s ∧ goodCoin c s`. -/
structure CoinApproxWindow {n : Nat} (y : Wire) (read : ConstantBit n → Bool) where
  model : WindowModel read
  catPhys : Single.Window n
  pre : Circuit
  coinWire : Wire
  coinLen : Nat
  detLen : Nat
  count_eq : coinLen + detLen = catPhys.count
  detCore : (start : Nat) → Straight n (start + coinLen) (start + coinLen + detLen)
  prog_eq : ∀ start, catPhys.program start =
    (ConditionalCatalyst.compile y (literalProgram pre)).append
      (castFinish (by omega : start + coinLen + detLen = start + catPhys.count)
        ((sampleUniformBits coinWire coinLen start).append (detCore start)))
  pre_noY : y ∉ circuitWires pre
  pre_wf : CircuitWellFormed pre
  coinWire_ne_y : coinWire ≠ y
  core_ideal : State →ₗ[ℂ] State
  ideal_eq : model.ideal = core_ideal.comp (Quantum.run pre)
  wires_eq : catPhys.wires = model.physical.wires
  noY : y ∉ model.physical.wires
  goodDet : BasisState → Prop
  goodCoin : List Bool → BasisState → Prop
  coinBadFrac : ℝ
  coinBadFrac_nn : 0 ≤ coinBadFrac
  detCoherent : ∀ (start : Nat) (history : Fin start → Bool) (c : List Bool), c ∈ fourierOutcomes coinLen →
    CatCoherent y
      ((detCore start).instantiate read (Single.historyAfter (start + coinLen) history c))
      core_ideal (fun s => goodDet s ∧ goodCoin c s)
  coinAvg : ∀ s, goodDet s →
    ((fourierOutcomes coinLen).map (fun c => if goodCoin c s then (0 : ℝ) else 1)).sum ≤
      (2 ^ coinLen : ℝ) * coinBadFrac
  core_idealY : ∀ ψ, SupportedOn (fun s => s y = false) ψ →
    SupportedOn (fun s => s y = false) (core_ideal ψ)
  detCore_wf : ∀ start, (detCore start).WellFormed

def coinTaggedAxis {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (CoinApproxWindow y read) → (start : Nat) → (Fin start → Bool) → List (Fin start) →
      List (List Bool × InstrumentBranch)
  | [], _, history, prior => [(prior.map history, ⟨[], LinearMap.id⟩)]
  | w :: ws, start, history, prior =>
      (((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).flatMap
        (fun a => (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (coinTaggedAxis ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)).map
            (fun b => (b.1, (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq b.2))))

def coinSelectedAxisDep {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (terminal : List Bool → List Bool → Instrument) : Instrument :=
  (coinTaggedAxis ws start history prior).flatMap (fun a => (terminal a.2.history a.1).map a.2.seq)

def coinPhysicalAxes {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool) : Instrument :=
  (((axisCat y (left.map CoinApproxWindow.catPhys) start List.nil).append
    (axisCat y (right.map CoinApproxWindow.catPhys) (start + Single.axisCount (left.map CoinApproxWindow.catPhys)) List.nil)).instantiate
    read history).run

def coinTaggedTwoAxes {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool) :
    List ((List Bool × List Bool) × InstrumentBranch) :=
  (coinTaggedAxis left start history List.nil).flatMap (fun l =>
    (coinTaggedAxis right (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
      (Single.historyAfter _ history l.2.history) List.nil).map
      (fun r => ((l.1, r.1), l.2.seq r.2)))

def coinSelectedTwoAxes {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (terminal : List Bool → List Bool → Instrument) : Instrument :=
  (coinTaggedTwoAxes left right start history).flatMap (fun a => (terminal a.1.1 a.1.2).map a.2.seq)

theorem axisCat_run_coinTagged {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) :
    ((axisCat y (ws.map CoinApproxWindow.catPhys) start prior).instantiate read history).run =
      (coinTaggedAxis ws start history prior).map Prod.snd := by
  induction ws generalizing start with
  | nil => simp [axisCat, coinTaggedAxis, Straight.instantiate, AdaptiveCircuit.run]
  | cons w ws ih =>
    simp only [List.map_cons, axisCat, castFinish_instantiate]
    rw [Single.append_run_history]
    simp only [coinTaggedAxis, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro a _
    rw [Single.append_run_history]
    simp only [castFinish_instantiate]
    rw [compile_fourierProgram_run, bankPrior_map]
    simp only [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro bits _
    rw [ih]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left; intro x _
    rcases a with ⟨ah, ak⟩; rcases x with ⟨xt, xh, xk⟩
    simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]

theorem coinTaggedAxis_transcript {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ coinTaggedAxis ws start history prior) :
    ∃ bits, Transcript (ws.map (fun w => (w.catPhys.count, w.catPhys.wires.length)))
        tagged.2.history bits ∧ tagged.1 = bits.reverse ++ prior.map history := by
  induction ws generalizing start tagged with
  | nil =>
    simp only [coinTaggedAxis, List.mem_singleton] at ht; subst tagged
    exact ⟨[], Transcript.nil, rfl⟩
  | cons w ws ih =>
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨bits, hb, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨b, hbt, rfl⟩ := List.mem_map.mp ht
    obtain ⟨out, htrans, htag⟩ := ih _ _ _ b hbt
    have hla : a.history.length = w.catPhys.count := by
      have h := straight_history_length _ read history a ha; omega
    have hlb := (fourierOutcomes_mem _ _).mp hb
    refine ⟨bits ++ out, ?_, ?_⟩
    · simpa only [List.map_cons, InstrumentBranch.seq, List.append_assoc] using
        Transcript.cons w.catPhys.count w.catPhys.wires.length _ a.history bits b.2.history out hla hlb htrans
    · rw [htag, nextPrior_map _ _ _ _ _ _ hla hlb]
      simp only [List.reverse_append, List.append_assoc]

theorem coinTaggedAxis_readWord {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ coinTaggedAxis ws start history List.nil) (after : List Bool) :
    ShorECDLP.Challenge.readWord (List.ofFn history ++ tagged.2.history ++ after)
      (Single.axisPositions (ws.map CoinApproxWindow.catPhys) start) =
        some (fourierWordLSB tagged.1.reverse) := by
  obtain ⟨bits, htrans, htag⟩ := coinTaggedAxis_transcript ws start history List.nil tagged ht
  rw [htag]
  simpa only [List.map_nil, List.append_nil, List.reverse_reverse, List.length_ofFn,
    Single.axisPositions, List.map_map, Function.comp_def] using htrans.readWord (List.ofFn history) after

theorem coinTaggedAxis_history_length {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ coinTaggedAxis ws start history prior) :
    tagged.2.history.length = Single.axisCount (ws.map CoinApproxWindow.catPhys) := by
  have hb : tagged.2 ∈ ((axisCat y (ws.map CoinApproxWindow.catPhys) start prior).instantiate read history).run := by
    rw [axisCat_run_coinTagged]; exact List.mem_map.mpr ⟨tagged, ht, rfl⟩
  have h := straight_history_length _ read history tagged.2 hb; omega

theorem coinTwoAxes_run_tagged {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool) :
    coinPhysicalAxes left right start history =
      (coinTaggedTwoAxes left right start history).map Prod.snd := by
  unfold coinPhysicalAxes
  rw [Single.append_run_history, axisCat_run_coinTagged]
  simp only [coinTaggedTwoAxes, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr; intro a _
  rw [axisCat_run_coinTagged]; simp only [List.map_map, Function.comp_def]

/-- Generalized two-axis filter equivalence starting at ANY prefix cursor `start` and `history`! -/
theorem coinSelectedTwoAxes_fixed_filter {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (J : Instrument) (accept : Nat → Nat → Bool) :
    coinSelectedTwoAxes left right start history (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then J else List.nil) =
      ((coinPhysicalAxes left right start history).seq J).filter (fun b =>
        pairAccept (Single.axisPositions (left.map CoinApproxWindow.catPhys) start)
          (Single.axisPositions (right.map CoinApproxWindow.catPhys)
            (start + Single.axisCount (left.map CoinApproxWindow.catPhys)))
          accept (List.ofFn history ++ b.history)) := by
  have hconst : coinSelectedTwoAxes left right start history (fun _ _ => J) =
      (coinPhysicalAxes left right start history).seq J := by
    rw [coinTwoAxes_run_tagged]
    simp only [coinSelectedTwoAxes, Instrument.seq, List.flatMap_map]
  rw [← hconst, coinSelectedTwoAxes, coinSelectedTwoAxes, List.filter_flatMap]
  apply List.flatMap_congr; intro a ha
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  have hp (b : InstrumentBranch) :
      pairAccept (Single.axisPositions (left.map CoinApproxWindow.catPhys) start)
        (Single.axisPositions (right.map CoinApproxWindow.catPhys)
          (start + Single.axisCount (left.map CoinApproxWindow.catPhys)))
        accept (List.ofFn history ++ ((l.2.seq r.2).seq b).history) =
          accept (fourierWordLSB l.1.reverse) (fourierWordLSB r.1.reverse) := by
    have hleft := coinTaggedAxis_readWord left start history l hl (r.2.history ++ b.history)
    have hright := coinTaggedAxis_readWord right _ _ r hr b.history
    have hlen := coinTaggedAxis_history_length left start history List.nil l hl
    rw [Single.historyAfter_list history l.2.history (by omega)] at hright
    simp only [InstrumentBranch.seq, List.append_assoc] at hleft hright ⊢
    simp only [pairAccept, hleft, hright, Option.bind_some, Option.map_some, Option.getD_some]
  rw [List.filter_map]; simp only [Function.comp_def, hp]; split <;> simp_all

theorem coinSelectedTwoAxes_expand {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (terminal : List Bool → List Bool → Instrument) :
    coinSelectedTwoAxes left right start history terminal =
      coinSelectedAxisDep left start history List.nil (fun lHist lhs =>
        coinSelectedAxisDep right (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
          (Single.historyAfter _ history lHist) List.nil (fun _ rhs => terminal lhs rhs)) := by
  simp only [coinSelectedTwoAxes, coinTaggedTwoAxes, coinSelectedAxisDep, List.flatMap_assoc,
    List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr; intro l _
  apply List.flatMap_congr; intro r _
  apply List.map_congr_left; intro b _
  rcases l with ⟨lt, lh, lk⟩; rcases r with ⟨rt, rh, rk⟩; rcases b with ⟨bh, bk⟩
  simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]

theorem coinSelectedAxisDep_subUnital {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (terminal : List Bool → List Bool → Instrument)
    (hterm : ∀ h tag, SubUnital (terminal h tag)) :
    SubUnital (coinSelectedAxisDep ws start history prior terminal) := by
  induction ws generalizing start history prior terminal with
  | nil =>
    intro φ
    simpa [coinSelectedAxisDep, coinTaggedAxis, Instrument.bornMass] using hterm [] (prior.map history) φ
  | cons w ws ih =>
    intro φ
    have hstep : ∀ a ∈ ((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run,
        ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => terminal (a.history ++ bits ++ hRest) tag)).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus φ)))).sum ≤
          normSq (a.kraus φ) := by
      intro a _
      have h1 : ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => terminal (a.history ++ bits ++ hRest) tag)).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus φ)))).sum ≤
          ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            normSq (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus φ)))).sum :=
        list_sum_map_le _ _ _ (fun bits _ =>
          ih _ _ _ (fun hRest tag => terminal (a.history ++ bits ++ hRest) tag)
            (fun _ _ => hterm _ _) _)
      exact h1.trans_eq (normSq_list_sum_compileFourierBranch y .inverse w.catPhys.wires
        (w.wires_eq ▸ w.noY) (prior.map history) _)
    have hmass : (coinSelectedAxisDep (w :: ws) start history prior terminal).bornMass φ =
        ((((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).map (fun a =>
          ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
            let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
            (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
              (fun hRest tag => terminal (a.history ++ bits ++ hRest) tag)).bornMass
                (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus φ)))).sum)).sum := by
      conv_lhs => unfold coinSelectedAxisDep coinTaggedAxis
      simp only [List.flatMap_assoc, List.flatMap_map]
      rw [bornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro a _
      rw [bornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro bits _
      rw [bornMass_flatMap]; conv_rhs => unfold coinSelectedAxisDep
      rw [bornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro b _
      rw [bornMass_map_seq, bornMass_map_seq]
      simp only [InstrumentBranch.seq, LinearMap.comp_apply]
    rw [hmass]
    have hle := list_sum_map_le _ _ _ hstep
    have hpre_wf : (ConditionalCatalyst.compile y (literalProgram (n := n) (s := start) w.pre)).WellFormed :=
      ConditionalCatalyst.compile_wellFormed y _
        (LocalFour.fresh_of_not_mem_straightWires y _ (fun hm => w.pre_noY (Schedule26Bridge.literalProgram_straightWires w.pre hm)))
        (literalProgram_wellFormed w.pre w.pre_wf)
    have hprog_wf : (w.catPhys.program start).WellFormed := by
      rw [w.prog_eq start]
      refine straight_append_wellFormed _ _ hpre_wf ?_
      rw [castFinish_wellFormed]
      exact straight_append_wellFormed _ _ (sampleUniformBits_wellFormed w.coinWire w.coinLen start) (w.detCore_wf start)
    have hprep_wf : (prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).WellFormed := by
      clear hstep hmass hle hpre_wf
      induction w.catPhys.wires.reverse with
      | nil => exact hprog_wf
      | cons _ _ ihw => exact ⟨trivial, ihw⟩
    exact hle.trans_eq (AdaptiveCircuit.run_preservesBornMass _
      ((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate_wellFormed read history hprep_wf) φ)

/-- Coin-averaged Minkowski `ℓ^2` error recursion across a `CoinApproxWindow` list. -/
def coinAxisSqrtErr {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (CoinApproxWindow y read) → List Bool → (List Bool → State → ℝ) → State → ℝ
  | List.nil, prior, baseErr, ψ => baseErr prior ψ
  | w :: ws, prior, baseErr, ψ =>
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)
      2 * Real.sqrt (normSq (restrictState (fun s => ¬ w.goodDet s) χ) + w.coinBadFrac * normSq χ) +
      Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
        (coinAxisSqrtErr ws (bits.reverse ++ prior) baseErr (w.model.step prior bits ψ)) ^ 2)).sum)

theorem coinAxisSqrtErr_nonneg {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (prior : List Bool) (baseErr : List Bool → State → ℝ)
    (hbase : ∀ pr φ, 0 ≤ baseErr pr φ) (ψ : State) :
    0 ≤ coinAxisSqrtErr ws prior baseErr ψ := by
  cases ws with
  | nil => exact hbase prior ψ
  | cons w ws =>
    dsimp only [coinAxisSqrtErr]
    exact add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem list_sqrt_coinAxisSqrtErr_cons {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (w : CoinApproxWindow y read) (ws : List (CoinApproxWindow y read))
    (baseErr : List Bool → State → ℝ) (S : List (List Bool × State)) :
    Real.sqrt ((S.map (fun x => (coinAxisSqrtErr (w :: ws) x.1 baseErr x.2) ^ 2)).sum) ≤
      2 * Real.sqrt ((S.map (fun x =>
        let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2)
        normSq (restrictState (fun s => ¬ w.goodDet s) χ) + w.coinBadFrac * normSq χ)).sum) +
      Real.sqrt ((S.map (fun x =>
        ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
          (coinAxisSqrtErr ws (bits.reverse ++ x.1) baseErr (w.model.step x.1 bits x.2)) ^ 2)).sum)).sum) := by
  dsimp only [coinAxisSqrtErr]
  have h := list_sqrt_sum_sq_add S
    (fun x =>
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2)
      2 * Real.sqrt (normSq (restrictState (fun s => ¬ w.goodDet s) χ) + w.coinBadFrac * normSq χ))
    (fun x => Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
      (coinAxisSqrtErr ws (bits.reverse ++ x.1) baseErr (w.model.step x.1 bits x.2)) ^ 2)).sum))
    (fun _ _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (fun _ _ => Real.sqrt_nonneg _)
  have hf_eq : (S.map (fun x =>
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2)
      (2 * Real.sqrt (normSq (restrictState (fun s => ¬ w.goodDet s) χ) + w.coinBadFrac * normSq χ)) ^ 2)).sum =
      4 * (S.map (fun x =>
        let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) x.2)
        normSq (restrictState (fun s => ¬ w.goodDet s) χ) + w.coinBadFrac * normSq χ)).sum := by
    rw [← list_sum_map_mul_left]
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    rw [mul_pow, Real.sq_sqrt (add_nonneg (ApproximatePhase34.mass_nonneg _) (mul_nonneg w.coinBadFrac_nn (ApproximatePhase34.mass_nonneg _)))]
    norm_num
  have hg_eq : (S.map (fun x => (Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
      (coinAxisSqrtErr ws (bits.reverse ++ x.1) baseErr (w.model.step x.1 bits x.2)) ^ 2)).sum)) ^ 2)).sum =
      (S.map (fun x => ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
        (coinAxisSqrtErr ws (bits.reverse ++ x.1) baseErr (w.model.step x.1 bits x.2)) ^ 2)).sum)).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro x _
    exact Real.sq_sqrt (List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _))
  rw [hf_eq, hg_eq, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  exact h

/-- Key averaging lemma: over `c ∈ fourierOutcomes coinLen`, the average `normSq` of
    `restrictState (fun s => ¬ (goodDet s ∧ goodCoin c s)) χ` is bounded by
    `normSq (restrictState (fun s => ¬ goodDet s) χ) + coinBadFrac * normSq χ`! -/
private theorem coinAvg_badMass_le (coinLen : Nat) (goodDet : BasisState → Prop)
    (goodCoin : List Bool → BasisState → Prop) (coinBadFrac : ℝ) (hnn : 0 ≤ coinBadFrac)
    (havg : ∀ s, goodDet s →
      ((fourierOutcomes coinLen).map (fun c => if goodCoin c s then (0 : ℝ) else 1)).sum ≤
        (2 ^ coinLen : ℝ) * coinBadFrac)
    (χ : State) :
    ((1 : ℝ) / (2 : ℝ) ^ coinLen) *
      ((fourierOutcomes coinLen).map (fun c =>
        normSq (restrictState (fun s => ¬ (goodDet s ∧ goodCoin c s)) χ))).sum ≤
      normSq (restrictState (fun s => ¬ goodDet s) χ) + coinBadFrac * normSq χ := by
  classical
  have hnorm_sum (P : BasisState → Prop) [DecidablePred P] :
      normSq (restrictState P χ) = ∑ s ∈ χ.support, if P s then Complex.normSq (χ s) else 0 := by
    have hsub : (restrictState P χ).support ⊆ χ.support := by
      intro s hs; have hne := Finsupp.mem_support_iff.mp hs
      rw [restrictState_apply] at hne; split_ifs at hne
      · exact Finsupp.mem_support_iff.mpr hne
      · exact absurd rfl hne
    rw [ApproximatePhase34.mass_on (restrictState P χ) χ.support hsub]
    apply Finset.sum_congr rfl; intro s _
    rw [restrictState_apply]; split_ifs <;> simp
  have hnorm_full : normSq χ = ∑ s ∈ χ.support, Complex.normSq (χ s) := by
    rw [ApproximatePhase34.mass_on χ χ.support (Finset.Subset.refl _)]
  have hswap : ∀ (cs : List (List Bool)) (f : List Bool → BasisState → ℝ),
      (cs.map (fun c => ∑ s ∈ χ.support, f c s)).sum =
      ∑ s ∈ χ.support, (cs.map (fun c => f c s)).sum := by
    intro cs f; induction cs with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have h1 : ((fourierOutcomes coinLen).map (fun c =>
      normSq (restrictState (fun s => ¬ (goodDet s ∧ goodCoin c s)) χ))).sum =
      ∑ s ∈ χ.support, ((fourierOutcomes coinLen).map (fun c =>
        if ¬ (goodDet s ∧ goodCoin c s) then Complex.normSq (χ s) else 0)).sum := by
    rw [← hswap]
    apply congrArg List.sum; apply List.map_congr_left; intro c _
    exact hnorm_sum (fun s => ¬ (goodDet s ∧ goodCoin c s))
  rw [h1, hnorm_sum (fun s => ¬ goodDet s), hnorm_full, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro s _
  have hper_s : ((fourierOutcomes coinLen).map (fun c =>
      if ¬ (goodDet s ∧ goodCoin c s) then Complex.normSq (χ s) else 0)).sum ≤
      (2 : ℝ) ^ coinLen * ((if ¬ goodDet s then Complex.normSq (χ s) else 0) + coinBadFrac * Complex.normSq (χ s)) := by
    by_cases hd : goodDet s
    · simp only [hd, true_and, not_true_eq_false, ↓reduceIte, zero_add]
      have hfac : ((fourierOutcomes coinLen).map (fun c =>
          if ¬ goodCoin c s then Complex.normSq (χ s) else 0)).sum =
          ((fourierOutcomes coinLen).map (fun c => if goodCoin c s then (0 : ℝ) else 1)).sum * Complex.normSq (χ s) := by
        clear havg
        induction fourierOutcomes coinLen with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          by_cases hc : goodCoin c s <;> simp [hc, add_mul]
      rw [hfac, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (havg s hd) (Complex.normSq_nonneg _)
    · simp only [hd, false_and, not_false_eq_true, ↓reduceIte]
      have hconst : ((fourierOutcomes coinLen).map (fun _ => Complex.normSq (χ s))).sum =
          (2 : ℝ) ^ coinLen * Complex.normSq (χ s) := by
        have hrep : (fourierOutcomes coinLen).map (fun _ => Complex.normSq (χ s)) =
            List.replicate (fourierOutcomes coinLen).length (Complex.normSq (χ s)) := by simp [List.map_const']
        rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq]; push_cast; rfl
      rw [hconst]
      have hterm_nn : 0 ≤ coinBadFrac * Complex.normSq (χ s) := mul_nonneg hnn (Complex.normSq_nonneg (χ s))
      nlinarith [Complex.normSq_nonneg (χ s), show (0 : ℝ) ≤ (2 : ℝ) ^ coinLen by positivity]
  have h2 := mul_le_mul_of_nonneg_left hper_s (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ coinLen)
  refine h2.trans_eq ?_
  have hp : (2 : ℝ) ^ coinLen ≠ 0 := by positivity
  field_simp [hp]

/-- Two-level coin-randomized Minkowski `ℓ^2` upper bound on physical event mass across any `CoinApproxWindow` list! -/
theorem coinSelectedAxisDep_sqrt_upper {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start))
    (physTerm : List Bool → List Bool → Instrument) (idealTerm : List Bool → Instrument)
    (baseErr : List Bool → State → ℝ) (hbase_nn : ∀ pr φ, 0 ≤ baseErr pr φ)
    (Inv : State → Prop)
    (hstep_inv : ∀ w ∈ ws, ∀ pr bits φ, Inv φ → Inv (w.model.step pr bits φ))
    (hcoin_clean : ∀ w ∈ ws, ∀ φ, Inv φ →
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) φ)
      SupportedOn (fun s => s w.coinWire = false) χ)
    (hbad_iso : ∀ w ∈ ws, ∀ c φ, Inv φ →
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) φ)
      normSq (w.core_ideal (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ)) ≤
        normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))
    (hphys_sub : ∀ h tag, SubUnital (physTerm h tag))
    (hterm : ∀ h tag φ, Inv φ → SupportedOn (fun s => s y = false) φ →
      Real.sqrt ((physTerm h tag).bornMass (Prep y φ)) ≤
        Real.sqrt ((idealTerm tag).bornMass φ) + baseErr tag φ)
    (ψ : State) (hψ_inv : Inv ψ) (hψY : SupportedOn (fun s => s y = false) ψ) :
    Real.sqrt ((coinSelectedAxisDep ws start history prior physTerm).bornMass (Prep y ψ)) ≤
      Real.sqrt ((idealAxis (ws.map CoinApproxWindow.model) (prior.map history) idealTerm).bornMass ψ) +
      coinAxisSqrtErr ws (prior.map history) baseErr ψ := by
  induction ws generalizing start history prior physTerm ψ with
  | nil =>
    simpa [coinSelectedAxisDep, coinTaggedAxis, idealAxis, coinAxisSqrtErr, Instrument.bornMass] using
      hterm List.nil (prior.map history) ψ hψ_inv hψY
  | cons w ws ih =>
    have hH_nw : y ∉ circuitWires (w.model.physical.wires.reverse.map Gate.H) := by
      intro hm
      simp only [circuitWires, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨g, ⟨v, hv, rfl⟩, hwg⟩ := hm
      simp only [gateWires, List.mem_singleton] at hwg
      exact w.noY (List.mem_reverse.mp (hwg ▸ hv))
    let χ : State := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)
    have hχY : SupportedOn (fun s => s y = false) χ :=
      LocalFour.circuit_frame y w.pre w.pre_noY _ (LocalFour.circuit_frame y _ hH_nw ψ hψY)
    have hχCoin : SupportedOn (fun s => s w.coinWire = false) χ :=
      hcoin_clean w List.mem_cons_self ψ hψ_inv
    have hPrepCoin : SupportedOn (fun s => s w.coinWire = false) (Prep y χ) := by
      unfold LocalFour.Prep
      refine Support.linear (fun s => s w.coinWire = false) (fun s => s w.coinWire = false)
        (Quantum.run (Catalyst.prepare y)) (fun t ht => ?_) χ hχCoin
      exact Schedule26Bridge.circuit_preserves_pred (Catalyst.prepare y) (fun s => s w.coinWire = false)
        (fun u v b hv hu => by
          have hvy : v = y := by
            simp only [Catalyst.prepare, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
              List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> rfl
          subst hvy; simp [upd, w.coinWire_ne_y, hu]) t ht
    have hpreH_prep : Quantum.run (compileCircuit y w.pre)
        (Quantum.run (w.catPhys.wires.reverse.map Gate.H) (Prep y ψ)) = Prep y χ := by
      rw [w.wires_eq, prep_circuit y _ hH_nw ψ,
        compileCircuit_prep y w.pre w.pre_noY _ (LocalFour.circuit_frame y _ hH_nw ψ hψY)]
    -- Expand `coinSelectedAxisDep (w :: ws)` through `prepareOuterBank`, `compile pre`, `sampleUniformBits`, `detCore`!
    have hprog_run : ((w.catPhys.program start).instantiate read history).run =
        (((sampleUniformBits w.coinWire w.coinLen start).append (w.detCore start)).instantiate read history).run.map
          (fun a => ({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq a) := by
      rw [w.prog_eq start, Single.append_run_history, CatAxis.compile_literalProgram_eq]
      have hlit_eq : ∀ (gs : Circuit), AndGadget.literals gs (.done : Straight n start start) = literalProgram gs := by
        intro gs; induction gs with
        | nil => rfl
        | cons g gs ihg =>
          change Straight.gate (.literal g) (AndGadget.literals gs (.done : Straight n start start)) =
            Straight.gate (.literal g) (literalProgram gs)
          rw [ihg]
      have hlit : ((AndGadget.literals (compileCircuit y w.pre) (.done : Straight n start start)).instantiate read history).run =
          [{ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) }] := by
        rw [hlit_eq, ChallengeMigration.literalProgram_run]
        change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run (compileCircuit y w.pre)) }] : Instrument) = _
        simp
      rw [hlit]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hhist0 : Single.historyAfter start history List.nil = history := by
        funext i; simp [Single.historyAfter, List.ofFn_getElem]
      rw [hhist0, castFinish_instantiate]
    let tailPhys (a : InstrumentBranch) (bits : List Bool) : Instrument :=
      let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
      let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
      coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
        (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)
    let detInstr (c : List Bool) : Instrument :=
      (((w.detCore start).instantiate read (Single.historyAfter (start + w.coinLen) history c)).run).flatMap (fun b =>
        (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
          let a : InstrumentBranch := ⟨c ++ b.history, b.kraus⟩
          (tailPhys a bits).map (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq))
    have houter_mass : (coinSelectedAxisDep (w :: ws) start history prior physTerm).bornMass (Prep y ψ) =
        ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
          ((fourierOutcomes w.coinLen).map (fun c => (detInstr c).bornMass (Prep y χ))).sum := by
      have hcons : coinSelectedAxisDep (w :: ws) start history prior physTerm =
          (((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).flatMap
            (fun a => (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
              (tailPhys a bits).map (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq)) := by
        simp only [coinSelectedAxisDep, coinTaggedAxis, tailPhys, List.flatMap_assoc, List.flatMap_map,
          List.map_flatMap, List.map_map, Function.comp_def]
        apply List.flatMap_congr; intro a _
        apply List.flatMap_congr; intro bits _
        apply List.flatMap_congr; intro b _
        apply List.map_congr_left; intro c _
        rcases a with ⟨ah, ak⟩; rcases b with ⟨tag, bh, bk⟩; rcases c with ⟨ch, ck⟩
        simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]
      rw [hcons, prepareOuterBank_run, hprog_run, Single.append_run_history, bornMass_flatMap]
      have hsamp := sampleUniformBits_run (n := n) w.coinWire w.coinLen start read history
      rw [← list_sum_map_mul_left]
      have hsum_eq : ∀ (bs : List InstrumentBranch) (cs : List (List Bool)),
          List.Forall₂ (fun b c =>
            b.history = c ∧
            ∀ φ : State, SupportedOn (fun s => s w.coinWire = false) φ →
              b.kraus φ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ w.coinLen) • φ) bs cs →
          ((bs.flatMap (fun sBr =>
            ((w.detCore start).instantiate read (Single.historyAfter (start + w.coinLen) history sBr.history)).run.map
              (fun dBr =>
                ({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq
                  (({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq
                    (sBr.seq dBr))))).map (fun a =>
            Instrument.bornMass ((fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
              (tailPhys a bits).map (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq)) (Prep y ψ))).sum =
          (cs.map (fun c => ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) * (detInstr c).bornMass (Prep y χ))).sum := by
        intro bs cs hal
        induction hal with
        | nil => simp
        | cons hhd htl ih_l =>
          rename_i sBr c bs' cs'
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih_l]
          congr 1
          rw [hhd.1]
          dsimp only [detInstr]
          rw [bornMass_flatMap, ← list_sum_map_mul_left, List.map_map]
          apply congrArg List.sum; apply List.map_congr_left; intro dBr _
          simp only [Function.comp_def, bornMass_flatMap, List.map_map]
          rw [← list_sum_map_mul_left]
          apply congrArg List.sum; apply List.map_congr_left; intro bits _
          rw [bornMass_map_seq, bornMass_map_seq]
          have hhist_eq : (({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq
              (({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq
                (sBr.seq dBr))).history = c ++ dBr.history := by
            simp [InstrumentBranch.seq, hhd.1]
          have htp_eq : tailPhys
              (({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq
                (({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq
                  (sBr.seq dBr))) bits =
              tailPhys ⟨c ++ dBr.history, dBr.kraus⟩ bits := by
            simp only [tailPhys, hhist_eq]
          rw [htp_eq]
          simp only [InstrumentBranch.seq, LinearMap.comp_apply]
          rw [hpreH_prep, hhd.2 (Prep y χ) hPrepCoin, map_smul, map_smul, bornMass_smul_real, sqrt2_inv_pow_normSq]
      have hflat_eq :
          (((sampleUniformBits w.coinWire w.coinLen start).instantiate read history).run.flatMap (fun a =>
            ((w.detCore start).instantiate read (Single.historyAfter (start + w.coinLen) history a.history)).run.map a.seq)).map
            (fun a =>
              ({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq
                (({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq a)) =
          ((sampleUniformBits w.coinWire w.coinLen start).instantiate read history).run.flatMap (fun sBr =>
            ((w.detCore start).instantiate read (Single.historyAfter (start + w.coinLen) history sBr.history)).run.map
              (fun dBr =>
                ({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq
                  (({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq
                    (sBr.seq dBr)))) := by
        rw [List.map_flatMap]; apply List.flatMap_congr; intro sBr _; rw [List.map_map]; rfl
      have hmap2 : (((sampleUniformBits w.coinWire w.coinLen start).instantiate read history).run.flatMap (fun a =>
          ((w.detCore start).instantiate read (Single.historyAfter (start + w.coinLen) history a.history)).run.map a.seq)).map
          (fun a =>
            ({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq
              (({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq a)) =
          (((((sampleUniformBits w.coinWire w.coinLen start).instantiate read history).run.flatMap (fun a =>
            ((w.detCore start).instantiate read (Single.historyAfter (start + w.coinLen) history a.history)).run.map a.seq)).map
            (fun a => ({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq a)).map
            (fun a => ({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq a)) := by
        rw [List.map_map]; rfl
      rw [← hmap2, hflat_eq]
      exact hsum_eq _ _ hsamp
    -- Now bound `(detInstr c).bornMass (Prep y χ)` for EACH fixed coin branch `c ∈ fourierOutcomes w.coinLen`!
    let I_rt : ℝ := Real.sqrt ((idealAxis ((w :: ws).map CoinApproxWindow.model) (prior.map history) idealTerm).bornMass ψ)
    let E_rt : ℝ := Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
      (coinAxisSqrtErr ws (bits.reverse ++ prior.map history) baseErr (w.model.step (prior.map history) bits ψ)) ^ 2)).sum)
    have hper_coin : ∀ c ∈ fourierOutcomes w.coinLen,
        Real.sqrt ((detInstr c).bornMass (Prep y χ)) ≤
          I_rt + E_rt + 2 * Real.sqrt (normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ)) := by
      intro c hc
      let χ_good := restrictState (fun s => w.goodDet s ∧ w.goodCoin c s) χ
      let χ_bad := restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ
      have hχ_split : χ = χ_good + χ_bad := (restrictState_add_compl _ χ).symm
      have hgood_sup : SupportedOn (fun s => w.goodDet s ∧ w.goodCoin c s) χ_good := restrictState_supportedOn _ χ
      have hgoodY : SupportedOn (fun s => s y = false) χ_good := restrictState_preserves _ _ χ hχY
      have hdet_sub : SubUnital (detInstr c) := by
        intro φ
        dsimp only [detInstr]; rw [bornMass_flatMap]
        have h1 : ∀ b ∈ ((w.detCore start).instantiate read (Single.historyAfter (start + w.coinLen) history c)).run,
            Instrument.bornMass ((fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
              (tailPhys ⟨c ++ b.history, b.kraus⟩ bits).map
                ((⟨c ++ b.history, b.kraus⟩ : InstrumentBranch).seq
                  ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq)) φ ≤
            normSq (b.kraus φ) := by
          intro b _
          rw [bornMass_flatMap]
          have hle : ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
              Instrument.bornMass ((tailPhys ⟨c ++ b.history, b.kraus⟩ bits).map
                ((⟨c ++ b.history, b.kraus⟩ : InstrumentBranch).seq
                  ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq) φ)).sum ≤
              ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
                normSq (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (b.kraus φ)))).sum :=
            list_sum_map_le _ _ _ (fun bits _ => by
              rw [bornMass_map_seq]
              exact coinSelectedAxisDep_subUnital ws _ _ _ _ (fun _ tag => hphys_sub _ tag) _)
          exact hle.trans_eq (normSq_list_sum_compileFourierBranch y .inverse w.catPhys.wires
            (w.wires_eq ▸ w.noY) (prior.map history) _)
        exact (list_sum_map_le _ _ _ h1).trans_eq
          (AdaptiveCircuit.run_preservesBornMass _
            ((w.detCore start).instantiate_wellFormed read _ (w.detCore_wf start)) φ)
      have hfull_to_good : Real.sqrt ((detInstr c).bornMass (Prep y χ)) ≤
          Real.sqrt ((detInstr c).bornMass (Prep y χ_good)) + Real.sqrt (normSq χ_bad) := by
        rw [hχ_split, map_add]
        have hu := instrument_sqrt_add (detInstr c) (Prep y χ_good) (Prep y χ_bad)
        have hsub := Real.sqrt_le_sqrt (hdet_sub (Prep y χ_bad))
        rw [LocalFour.normSq_prep] at hsub
        linarith
      obtain ⟨cs, hal, hmass⟩ := w.detCoherent start history c hc
      let fI : List Bool → ℝ := fun bits =>
        Real.sqrt ((idealAxis (ws.map CoinApproxWindow.model) (bits.reverse ++ prior.map history) idealTerm).bornMass
          (w.model.step (prior.map history) bits ψ))
      let fE : List Bool → ℝ := fun bits =>
        coinAxisSqrtErr ws (bits.reverse ++ prior.map history) baseErr (w.model.step (prior.map history) bits ψ)
      let fB : List Bool → ℝ := fun bits =>
        Real.sqrt (normSq (fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ_bad)))
      have hgood_sq : (detInstr c).bornMass (Prep y χ_good) ≤
          ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits + fE bits + fB bits) ^ 2)).sum := by
        dsimp only [detInstr]; rw [bornMass_flatMap]
        have hper_b : ∀ b ∈ ((w.detCore start).instantiate read (Single.historyAfter (start + w.coinLen) history c)).run,
            ∀ z : ℂ,
            (∀ s, (w.goodDet s ∧ w.goodCoin c s) → b.kraus (Prep y (ket s)) = z • Prep y (w.core_ideal (ket s))) →
            Instrument.bornMass ((fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
              (tailPhys ⟨c ++ b.history, b.kraus⟩ bits).map
                ((⟨c ++ b.history, b.kraus⟩ : InstrumentBranch).seq
                  ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq)) (Prep y χ_good) ≤
            Complex.normSq z *
              ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits + fE bits + fB bits) ^ 2)).sum := by
          intro b hb_mem z hb
          have hb_len : (c ++ b.history).length = w.catPhys.count := by
            have hc_len : c.length = w.coinLen := (fourierOutcomes_mem _ _).mp hc
            have hbl := straight_history_length _ read _ b hb_mem
            rw [List.length_append]; have := w.count_eq; omega
          have hb_good : b.kraus (Prep y χ_good) = z • Prep y (w.core_ideal χ_good) :=
            catBranch_on_supported hb χ_good hgood_sup
          rw [bornMass_flatMap]
          have hper_bits : ∀ bits ∈ fourierOutcomes w.model.physical.wires.length,
              Instrument.bornMass ((tailPhys ⟨c ++ b.history, b.kraus⟩ bits).map
                ((⟨c ++ b.history, b.kraus⟩ : InstrumentBranch).seq
                  ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq) (Prep y χ_good) ≤
              Complex.normSq z * (fI bits + fE bits + fB bits) ^ 2 := by
            intro bits hbits
            rw [bornMass_map_seq]
            let φ_full := w.model.step (prior.map history) bits ψ
            let φ_good := fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ_good)
            let φ_bad := fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ_bad)
            have hφ_eq : φ_full = φ_good + φ_bad := by
              change fourierBranch .inverse w.model.physical.wires (prior.map history) bits
                  (w.model.ideal (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)) = _
              rw [w.ideal_eq]; change fourierBranch _ _ _ _ (w.core_ideal χ) = _
              rw [hχ_split, map_add, map_add]
            have hφY : SupportedOn (fun s => s y = false) φ_full := by
              have h1 := compileFourierBranch_prep y .inverse w.model.physical.wires w.noY
                (prior.map history) bits (w.core_ideal χ) (w.core_idealY χ hχY)
              change SupportedOn _ (fourierBranch _ _ _ _ (w.model.ideal _))
              rw [w.ideal_eq]; exact h1.2
            have hih := ih (start + w.catPhys.count + w.catPhys.wires.length)
              (Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length)
                (Single.historyAfter (start + w.catPhys.count) history (c ++ b.history)) bits)
              (nextPrior w.catPhys.count w.catPhys.wires.length prior)
              (fun hRest tag => physTerm ((c ++ b.history) ++ bits ++ hRest) tag)
              (fun v hv => hstep_inv v (List.mem_cons_of_mem _ hv))
              (fun v hv => hcoin_clean v (List.mem_cons_of_mem _ hv))
              (fun v hv => hbad_iso v (List.mem_cons_of_mem _ hv))
              (fun _ tag => hphys_sub _ tag)
              (fun _ tag => hterm _ tag)
              φ_full (hstep_inv w List.mem_cons_self _ bits ψ hψ_inv) hφY
            have hnp : (nextPrior w.catPhys.count w.catPhys.wires.length prior).map
                (Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length)
                  (Single.historyAfter (start + w.catPhys.count) history (c ++ b.history)) bits) =
                bits.reverse ++ prior.map history :=
              nextPrior_map _ _ _ _ _ _ hb_len (w.wires_eq ▸ (fourierOutcomes_mem _ _).mp hbits)
            rw [hnp] at hih
            have hsplit_good : Real.sqrt ((tailPhys ⟨c ++ b.history, b.kraus⟩ bits).bornMass (Prep y φ_good)) ≤
                Real.sqrt ((tailPhys ⟨c ++ b.history, b.kraus⟩ bits).bornMass (Prep y φ_full)) + fB bits := by
              have hgs : φ_good = φ_full + (-φ_bad) := by rw [hφ_eq]; abel
              rw [hgs, map_add, map_neg]
              have hu := instrument_sqrt_add (tailPhys ⟨c ++ b.history, b.kraus⟩ bits) (Prep y φ_full) (-(Prep y φ_bad))
              rw [instrument_mass_neg] at hu
              have hsub_mass : (tailPhys ⟨c ++ b.history, b.kraus⟩ bits).bornMass (Prep y φ_bad) ≤ normSq (Prep y φ_bad) :=
                coinSelectedAxisDep_subUnital ws _ _ _ _ (fun _ tag => hphys_sub _ tag) (Prep y φ_bad)
              have hsub := Real.sqrt_le_sqrt hsub_mass
              rw [LocalFour.normSq_prep] at hsub
              exact hu.trans (add_le_add le_rfl hsub)
            have hsqrt_le : Real.sqrt ((tailPhys ⟨c ++ b.history, b.kraus⟩ bits).bornMass (Prep y φ_good)) ≤
                fI bits + fE bits + fB bits := by linarith
            have hmass_le : (tailPhys ⟨c ++ b.history, b.kraus⟩ bits).bornMass (Prep y φ_good) ≤
                (fI bits + fE bits + fB bits) ^ 2 := by
              have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
              rwa [Real.sq_sqrt (instrument_bornMass_nonneg _ _)] at this
            have hcfb : compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                (b.kraus (Prep y χ_good)) = z • Prep y φ_good := by
              rw [hb_good, map_smul, w.wires_eq]
              have hfb := compileFourierBranch_prep y .inverse w.model.physical.wires w.noY
                (prior.map history) bits (w.core_ideal χ_good) (w.core_idealY χ_good hgoodY)
              rw [hfb.1]
            simp only [InstrumentBranch.seq, LinearMap.comp_apply]
            rw [hcfb, bornMass_smul_real]
            exact mul_le_mul_of_nonneg_left hmass_le (Complex.normSq_nonneg z)
          have hs := list_sum_map_le _ _ _ hper_bits
          rw [list_sum_map_mul_left] at hs
          rw [congrArg (fun l => fourierOutcomes l.length) w.wires_eq]
          exact hs
        exact list_sum_forall2_normSq_ge _ cs _ _ hal hper_b hmass
      have hgood_sqrt : Real.sqrt ((detInstr c).bornMass (Prep y χ_good)) ≤
          I_rt + E_rt + Real.sqrt (normSq χ_bad) := by
        have hs1 := Real.sqrt_le_sqrt hgood_sq
        have hm1 := list_sqrt_sum_sq_add (fourierOutcomes w.model.physical.wires.length)
          (fun bits => fI bits + fE bits) fB
          (fun bits _ => add_nonneg (Real.sqrt_nonneg _) (coinAxisSqrtErr_nonneg ws _ baseErr hbase_nn _))
          (fun _ _ => Real.sqrt_nonneg _)
        have hm2 := list_sqrt_sum_sq_add (fourierOutcomes w.model.physical.wires.length) fI fE
          (fun _ _ => Real.sqrt_nonneg _)
          (fun bits _ => coinAxisSqrtErr_nonneg ws _ baseErr hbase_nn _)
        have hI_eq : ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fI bits) ^ 2)).sum =
            (idealAxis ((w :: ws).map CoinApproxWindow.model) (prior.map history) idealTerm).bornMass ψ := by
          simp only [List.map_cons, idealAxis_cons_mass]
          apply congrArg List.sum; apply List.map_congr_left; intro bits _
          exact Real.sq_sqrt (instrument_bornMass_nonneg _ _)
        have hB_le : ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fB bits) ^ 2)).sum ≤ normSq χ_bad := by
          have heq : ((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fB bits) ^ 2)).sum =
              ((fourierOutcomes w.model.physical.wires.length).map (fun bits =>
                normSq (fourierBranch .inverse w.model.physical.wires (prior.map history) bits (w.core_ideal χ_bad)))).sum := by
            apply congrArg List.sum; apply List.map_congr_left; intro bits _
            exact Real.sq_sqrt (ApproximatePhase34.mass_nonneg _)
          rw [heq, normSq_list_sum_fourierBranch]
          exact hbad_iso w List.mem_cons_self c ψ hψ_inv
        have hB_sqrt : Real.sqrt (((fourierOutcomes w.model.physical.wires.length).map (fun bits => (fB bits) ^ 2)).sum) ≤
            Real.sqrt (normSq χ_bad) := Real.sqrt_le_sqrt hB_le
        rw [hI_eq] at hm2
        linarith
      linarith
    -- Now average the squared bounds over `c ∈ fourierOutcomes w.coinLen` via `list_sqrt_sum_sq_add`!
    have hsq_sum : ((fourierOutcomes w.coinLen).map (fun c => (detInstr c).bornMass (Prep y χ))).sum ≤
        ((fourierOutcomes w.coinLen).map (fun c =>
          ((I_rt + E_rt) + 2 * Real.sqrt (normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))) ^ 2)).sum := by
      apply list_sum_map_le; intro c hc
      have hpc := hper_coin c hc
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hpc 2
      rwa [Real.sq_sqrt (instrument_bornMass_nonneg _ _)] at hsq
    have hmink := list_sqrt_sum_sq_add (fourierOutcomes w.coinLen)
      (fun _ => I_rt + E_rt)
      (fun c => 2 * Real.sqrt (normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ)))
      (fun _ _ => add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (fun _ _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have hIE_sum : Real.sqrt (((fourierOutcomes w.coinLen).map (fun _ => (I_rt + E_rt) ^ 2)).sum) =
        Real.sqrt ((2 : ℝ) ^ w.coinLen) * (I_rt + E_rt) := by
      have hrep : (fourierOutcomes w.coinLen).map (fun _ => (I_rt + E_rt) ^ 2) =
          List.replicate (fourierOutcomes w.coinLen).length ((I_rt + E_rt) ^ 2) := by simp [List.map_const']
      rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq, Nat.cast_pow, Nat.cast_ofNat,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hBad_sum : Real.sqrt (((fourierOutcomes w.coinLen).map (fun c =>
        (2 * Real.sqrt (normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))) ^ 2)).sum) =
        2 * Real.sqrt (((fourierOutcomes w.coinLen).map (fun c =>
          normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))).sum) := by
      have h4 : ((fourierOutcomes w.coinLen).map (fun c =>
          (2 * Real.sqrt (normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))) ^ 2)).sum =
          4 * ((fourierOutcomes w.coinLen).map (fun c =>
            normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))).sum := by
        rw [← list_sum_map_mul_left]
        apply congrArg List.sum; apply List.map_congr_left; intro c _
        rw [mul_pow, Real.sq_sqrt (ApproximatePhase34.mass_nonneg _)]; norm_num
      rw [h4, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hIE_sum, hBad_sum] at hmink
    have hrt_outer : Real.sqrt ((coinSelectedAxisDep (w :: ws) start history prior physTerm).bornMass (Prep y ψ)) ≤
        I_rt + E_rt + 2 * Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
          ((fourierOutcomes w.coinLen).map (fun c =>
            normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))).sum) := by
      rw [houter_mass, Real.sqrt_mul (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hsq_sum).trans hmink) (Real.sqrt_nonneg ((1 : ℝ) / (2 : ℝ) ^ w.coinLen))
      have hcancel : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) * Real.sqrt ((2 : ℝ) ^ w.coinLen) = 1 := by
        rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel (by positivity), Real.sqrt_one]
      have hprod : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) * (2 * Real.sqrt (((fourierOutcomes w.coinLen).map (fun c =>
          normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))).sum)) =
          2 * Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ w.coinLen) * ((fourierOutcomes w.coinLen).map (fun c =>
            normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))).sum) := by
        rw [Real.sqrt_mul (by positivity)]; ring
      have hexp : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
          (Real.sqrt ((2 : ℝ) ^ w.coinLen) * (I_rt + E_rt) +
            2 * Real.sqrt (((fourierOutcomes w.coinLen).map (fun c =>
              normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))).sum)) =
          I_rt + E_rt + 2 * Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
            ((fourierOutcomes w.coinLen).map (fun c =>
              normSq (restrictState (fun s => ¬ (w.goodDet s ∧ w.goodCoin c s)) χ))).sum) := by
        rw [mul_add, ← mul_assoc, hcancel, one_mul, hprod]
      exact h1.trans_eq hexp
    have havg := Real.sqrt_le_sqrt (coinAvg_badMass_le w.coinLen w.goodDet w.goodCoin w.coinBadFrac w.coinBadFrac_nn w.coinAvg χ)
    dsimp only [coinAxisSqrtErr]
    linarith

end
end ShorECDLP.Entrant.CoinApproxCat

/-! ## Section 3. Clifford Sign-Encoded Body Window (`SignWrappedBody`) & `bodyCoreLen_le` -/

namespace ShorECDLP.Entrant.SignWrappedBody
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd ShorECDLP.Entrant.YBlindingEndToEnd
open ShorECDLP.Entrant.LowQPeripherals ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.Width16Schedule ShorECDLP.Entrant.Width16Actual
open WEX
open scoped Classical
noncomputable section

attribute [local instance 10] Classical.propDecidable
local instance signBodyInst : Single.WindowBody := PathShare.bodyCF
local instance signResInst : Single.ProducerResources signBodyInst :=
  Single.ProducerResources.ofBody PathShare.bodyCF
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; simp [resetWires])
    (by change (1 : Wire) ∈ resetWires; simp [resetWires])

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-- Pure-Clifford pre-encoding converting two's-complement signed bank `v ∈ [0, 2^(k+1))`
    into `(signBit = (v < 2^k), addr = if v < 2^k then 2^k - 1 - v else v - 2^k)` (`0` T-gates!). -/
def signEncode (k : Nat) : Circuit :=
  .X (signW k) :: (bitsW k).map (fun w => .CX (signW k) w)

/-- Pure-Clifford post-decoding restoring the bank to its original value `v` (`0` T-gates!). -/
def signDecode (k : Nat) : Circuit :=
  (bitsW k).map (fun w => .CX (signW k) w) ++ [.X (signW k)]

def signFlipState (k : Nat) (s : BasisState) : BasisState :=
  fun w =>
    if w = signW k then !s w
    else if w ∈ bitsW k then s w ^^ (!s (signW k))
    else s w

def signUnflipState (k : Nat) (t : BasisState) : BasisState :=
  fun w =>
    if w = signW k then !t w
    else if w ∈ bitsW k then t w ^^ t (signW k)
    else t w

theorem signUnflip_signFlip (k : Nat) (s : BasisState) :
    signUnflipState k (signFlipState k s) = s := by
  funext w
  simp only [signUnflipState, signFlipState]
  by_cases hws : w = signW k
  · subst hws; simp
  · rw [if_neg hws, if_neg hws]
    by_cases hwb : w ∈ bitsW k
    · rw [if_pos hwb, if_pos hwb]
      simp only [↓reduceIte]
      cases s w <;> cases s (signW k) <;> rfl
    · rw [if_neg hwb, if_neg hwb]

private theorem cxFanout_ket (ctrl : Wire) (ts : List Wire) (hnd : ts.Nodup) (hnc : ctrl ∉ ts) (s : BasisState) :
    Quantum.run (ts.map (fun w => .CX ctrl w)) (ket s) =
      ket (fun w => if w ∈ ts then s w ^^ s ctrl else s w) := by
  induction ts generalizing s with
  | nil => simp [Quantum.run]
  | cons a as ih =>
    obtain ⟨ha_nas, hnd_as⟩ := List.nodup_cons.mp hnd
    have hca : ctrl ≠ a := fun e => hnc (e ▸ List.mem_cons_self)
    have hnc_as : ctrl ∉ as := fun hm => hnc (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, Quantum.run_cons, applyGate_CX_ket]
    rw [ih hnd_as hnc_as]
    congr 1; funext w
    by_cases hwa : w = a
    · subst hwa; simp [ha_nas, upd]
    · by_cases hwas : w ∈ as
      · simp [hwa, hwas, upd, hca]
      · simp [hwa, hwas, upd]

theorem signW_not_mem_bitsW (k : Nat) : signW k ∉ bitsW k := by
  rw [bitsW, List.mem_range'_1]; simp only [signW]; omega

theorem signEncode_ket (k : Nat) (s : BasisState) :
    Quantum.run (signEncode k) (ket s) = ket (signFlipState k s) := by
  unfold signEncode
  rw [Quantum.run_cons, applyGate_X_ket, cxFanout_ket (signW k) (bitsW k) List.nodup_range' (signW_not_mem_bitsW k)]
  congr 1; funext w
  simp only [signFlipState]
  by_cases hws : w = signW k
  · subst hws; simp [signW_not_mem_bitsW k, upd]
  · rw [if_neg hws]
    by_cases hwb : w ∈ bitsW k
    · simp [hwb, upd, hws]
    · simp [hwb, upd, hws]

theorem signDecode_ket (k : Nat) (t : BasisState) :
    Quantum.run (signDecode k) (ket t) = ket (signUnflipState k t) := by
  unfold signDecode
  rw [Quantum.run_append, cxFanout_ket (signW k) (bitsW k) List.nodup_range' (signW_not_mem_bitsW k)]
  simp only [Quantum.run_cons, Quantum.run_nil, applyGate_X_ket]
  congr 1; funext w
  simp only [signUnflipState]
  by_cases hws : w = signW k
  · subst hws; simp [signW_not_mem_bitsW k, upd]
  · rw [if_neg hws]
    by_cases hwb : w ∈ bitsW k
    · simp [hwb, upd, hws]
    · simp [hwb, upd, hws]

theorem signEncode_wf (k : Nat) : CircuitWellFormed (signEncode k) := by
  intro g hg
  simp only [signEncode, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | ⟨w, hw, rfl⟩
  · trivial
  · exact fun he => signW_not_mem_bitsW k (he ▸ hw)

theorem signDecode_wf (k : Nat) : CircuitWellFormed (signDecode k) := by
  intro g hg
  simp only [signDecode, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨w, hw, rfl⟩ | rfl
  · exact fun he => signW_not_mem_bitsW k (he ▸ hw)
  · trivial

theorem signEncode_wires (k : Nat) : circuitWires (signEncode k) ⊆ bankW k := by
  intro w hw
  simp only [signEncode, circuitWires, List.flatMap_cons, List.mem_append, gateWires,
    List.mem_singleton, List.mem_flatMap, List.mem_map] at hw
  rw [bankW, List.mem_range'_1]
  rcases hw with rfl | ⟨g, ⟨u, hu, rfl⟩, hwg⟩
  · simp only [signW]; omega
  · simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
    rw [bitsW, List.mem_range'_1] at hu
    rcases hwg with rfl | rfl
    · simp only [signW]; omega
    · omega

theorem signDecode_wires (k : Nat) : circuitWires (signDecode k) ⊆ bankW k := by
  intro w hw
  simp only [signDecode, circuitWires, List.flatMap_append, List.mem_append, List.mem_flatMap,
    List.mem_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires, List.mem_singleton] at hw
  rw [bankW, List.mem_range'_1]
  rcases hw with ⟨g, ⟨u, hu, rfl⟩, hwg⟩ | rfl
  · simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
    rw [bitsW, List.mem_range'_1] at hu
    rcases hwg with rfl | rfl
    · simp only [signW]; omega
    · omega
  · simp only [signW]; omega

theorem signEncode_tCount (k : Nat) : ShorECDLP.tCount (signEncode k) = 0 := by
  unfold signEncode ShorECDLP.tCount
  simp only [List.map_cons, List.sum_cons, tCost, zero_add]
  have h0 : ∀ l : List Wire, ((l.map (fun w => Gate.CX (signW k) w)).map tCost).sum = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, tCost, zero_add, ih]
  exact h0 _

theorem signDecode_tCount (k : Nat) : ShorECDLP.tCount (signDecode k) = 0 := by
  unfold signDecode ShorECDLP.tCount
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tCost, add_zero]
  have h0 : ∀ l : List Wire, ((l.map (fun w => Gate.CX (signW k) w)).map tCost).sum = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, tCost, zero_add, ih]
  exact h0 _

theorem signEncode_largePhase_false (k : Nat) : ∀ g ∈ signEncode k, largePhase 21 g = false := by
  intro g hg; simp only [signEncode, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | ⟨_, _, rfl⟩ <;> rfl

theorem signDecode_largePhase_false (k : Nat) : ∀ g ∈ signDecode k, largePhase 21 g = false := by
  intro g hg; simp only [signDecode, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨_, _, rfl⟩ | rfl <;> rfl

theorem bankW_eq_bitsW_append_signW (k : Nat) : bankW k = bitsW k ++ [signW k] := by
  unfold bankW bitsW signW
  simpa using (List.range'_append_1 (s := 855) (m := k) (n := 1)).symm

theorem bankW_sub_support1355 {k : Nat} (hk : k = 16 ∨ k = 17) : bankW k ⊆ support1355 := by
  intro w hw; rw [bankW, List.mem_range'_1] at hw; rw [support1355, List.mem_range]
  rcases hk with rfl | rfl <;> omega

theorem yWire_not_mem_bankW (k : Nat) : yWire ∉ bankW k := by
  rw [bankW, List.mem_range'_1]; simp only [yWire]; omega

/-- Sign-wrapped deterministic body: `signEncode k ; bodyDet1355 ; signDecode k`. -/
def signedBodyDet1355 (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k01 k2 k02 : ClVec 256 s0) : Straight (2 ^ k) s0 (s0 + bodyDetLen k hk) :=
  ((literalProgram (signEncode k)).append (bodyDet1355 k hk s0 k1 k01 k2 k02)).append
    (literalProgram (signDecode k))

/-- Sign-wrapped full coin-randomized body on `List.range 1355`. -/
def signedBodyCore1355 (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    Straight (2 ^ k) start (start + bodyCoreLen k hk) :=
  let s0 := start + 1024
  let k1 : ClVec 256 s0 := slotVec 256 start 0 1 s0 (fun i => by omega)
  let k01 : ClVec 256 s0 := slotVec 256 (start + 256) 0 1 s0 (fun i => by omega)
  let k2 : ClVec 256 s0 := slotVec 256 (start + 512) 0 1 s0 (fun i => by omega)
  let k02 : ClVec 256 s0 := slotVec 256 (start + 768) 0 1 s0 (fun i => by omega)
  castFinish (by unfold bodyCoreLen; omega)
    ((sampleUniformBits ybCl0 1024 start).append (signedBodyDet1355 k hk s0 k1 k01 k2 k02))

theorem literalProgram_tCount {n s : Nat} (c : Circuit) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((literalProgram (n := n) (s := s) c).instantiate read h).tCount = ShorECDLP.tCount c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change tCost g + ((literalProgram (n := n) (s := s) gs).instantiate read h).tCount =
      tCost g + ShorECDLP.tCount gs
    rw [ih]

theorem literalProgram_removed {n s : Nat} (c : Circuit) (hc : ∀ g ∈ c, largePhase 21 g = false) :
    removed 21 (literalProgram (n := n) (s := s) c) = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change (largePhase 21 g).toNat + removed 21 (literalProgram (n := n) (s := s) gs) = 0
    rw [hc g List.mem_cons_self, Bool.toNat_false, zero_add]
    exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))

private theorem bodyCore_sum15_le {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Nat}
    (h1 : a1 ≤ 510) (h2 : a2 ≤ 102105) (h3 : a3 ≤ 102105) (h4 : a4 ≤ 13205800)
    (h5 : a5 ≤ 927326) (h6 : a6 ≤ 1600) (h7 : a7 ≤ 202350) (h8 : a8 ≤ 102105)
    (h9 : a9 ≤ 1600) (h10 : a10 ≤ 927326) (h11 : a11 ≤ 13205800) (h12 : a12 ≤ 102105)
    (h13 : a13 ≤ 102105) (h14 : a14 ≤ 1523) (h15 : a15 ≤ 510) :
    1024 + (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15) ≤ 40000000 := by
  omega

private theorem bodyCore_compile_le_of_eq {p : ECDSAAdd.Program} {t m b : Nat}
    (ht : ECDSAAdd.toffoliCount p = t) (hm : ECDSAAdd.measurementCount p = m) (hb : m + t ≤ b) :
    compileProgLen p ≤ b := by
  have h1 := compileProgLen_le p
  rw [ht, hm] at h1
  exact Nat.le_trans h1 hb

private theorem bodyCore_exactRSubMeas_le (tmp yReg carry : List ECDSAAdd.Wire) (cout cin zpad : ECDSAAdd.Wire)
    (ht : tmp.length = 256) (hy : yReg.length = 256) (hc : carry.length = 256) :
    exactRSubMeas tmp yReg carry cout cin zpad ≤ 1600 := by
  unfold exactRSubMeas; dsimp only
  have hw : (rsubLayout tmp yReg carry cout cin zpad).Widths 256 := ⟨ht, hy, by simp [rsubLayout, hc]⟩
  have h1 := exactRSub_counts (rsubLayout tmp yReg carry cout cin zpad) 256 cNat hw (by decide)
  have h2 := ECDSAAdd.Baselines.normalize_toffoli (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
  exact Nat.le_trans (Nat.add_le_add_left h2 _) (by rw [h1.1, h1.2]; decide)

private theorem bodyCore_yBlindPrePost_le (xReg tmp yReg carry : List ECDSAAdd.Wire) (cout cin zpad : ECDSAAdd.Wire)
    (hx : (split6_4 xReg).length ≤ 44)
    (ht : tmp.length = 256) (hy : yReg.length = 256) (hc : carry.length = 256) :
    yBlindDivPreLen ybFK ybFW xReg tmp yReg carry cout cin zpad ≤ 13205800 ∧
    yBlindMulPostLen ybFK ybFW xReg tmp yReg carry cout cin zpad ≤ 13205800 := by
  have hexR := bodyCore_exactRSubMeas_le tmp yReg carry cout cin zpad ht hy hc
  have hwin : winAddMeas ybFK ybFW tmp yReg carry cout cin zpad ≤ 800 := by
    have h := winAddMeas_le (fk := ybFK) (fw := ybFW) tmp yReg carry cout cin zpad
      (by decide) (by decide) (by decide) ht hy hc
    exact h.trans (by unfold ybFK ybFW; decide)
  have hch_step : ∀ r, r ≤ 5 → chunkStepLen ybFK ybFW tmp yReg carry cout cin zpad r ≤ 300000 := by
    intro r hr; unfold chunkStepLen; dsimp only
    have hpow1 : 2 ^ (r + 1) ≤ 64 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show r + 1 ≤ 6 by omega)).trans (by decide)
    have hpow2 : 2 ^ r ≤ 32 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (by decide)
    rw [ht]; omega
  have haux : ∀ (l : List (ECDSAAdd.Wire × List ECDSAAdd.Wire)), (∀ ch ∈ l, ch.2.length ≤ 5) →
      chunksTotalLen ybFK ybFW tmp yReg carry cout cin zpad l ≤ 300000 * l.length := by
    intro l; induction l with
    | nil => intro _; simp [chunksTotalLen]
    | cons ch tl ih =>
      intro hall; simp only [chunksTotalLen, List.length_cons]
      have h1 := hch_step ch.2.length (hall ch List.mem_cons_self)
      have h2 := ih (fun c hc => hall c (List.mem_cons_of_mem _ hc))
      omega
  have hmem : ∀ ch ∈ split6_4 xReg, ch.2.length ≤ 5 := fun ch hch => by
    have := (split6_4_chunk_props xReg ch hch).1; omega
  have hchunks : chunksTotalLen ybFK ybFW tmp yReg carry cout cin zpad (split6_4 xReg) ≤ 13200000 :=
    (haux _ hmem).trans (Nat.le_trans (Nat.mul_le_mul_left 300000 hx) (by decide))
  constructor
  · unfold yBlindDivPreLen; omega
  · unfold yBlindMulPostLen; omega

/-- Tight upper bound `bodyCoreLen k hk ≤ 40,000,000` (`40M` measurement records per window). -/
theorem bodyCoreLen_le (k : Nat) (hk : k = 16 ∨ k = 17) : bodyCoreLen k hk ≤ 40000000 := by
  have hneg : compileProgLen (lowQCondNegY (signW k)) ≤ 510 := by
    have h2 := lowQCondNegY_counts (signW k); exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hxr : compileProgLen lowQXRSub ≤ 1533 := by
    have h2 := lowQXRSub_counts; exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hyr : compileProgLen lowQYRSub ≤ 1533 := by
    have h2 := lowQYRSub_counts; exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hsq : compileProgLen lowQSquare ≤ 202350 := by
    have h2 := lowQSquare_counts; exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hdiv : compileProgLen pmDivPhys ≤ 927326 := by
    have h2 := pmDivMulPhys_counts; exact bodyCore_compile_le_of_eq h2.1 h2.2.1 (by decide)
  have hmul : compileProgLen pmMulPhys ≤ 927326 := by
    have h2 := pmDivMulPhys_counts; exact bodyCore_compile_le_of_eq h2.2.2.1 h2.2.2.2 (by decide)
  have hss2 : ss2Fin k ≤ 66122 := by rcases hk with rfl | rfl <;> decide
  have hss3 : ss3Fin k ≤ 33186 := by rcases hk with rfl | rfl <;> decide
  have hlrX : loadRSubLen k lowQXRSub ≤ 102105 := by
    unfold loadRSubLen; generalize compileProgLen lowQXRSub = c at hxr ⊢; omega
  have hlrY : loadRSubLen k lowQYRSub ≤ 102105 := by
    unfold loadRSubLen; generalize compileProgLen lowQYRSub = c at hyr ⊢; omega
  have hexR : exactRSubMeas ybTmp LowQPeripherals.pointY ybCarry ybCout ybCin ybZpad ≤ 1600 :=
    bodyCore_exactRSubMeas_le ybTmp LowQPeripherals.pointY ybCarry ybCout ybCin ybZpad ybTmp_len pointY_len ybCarry_len
  have hpp := bodyCore_yBlindPrePost_le LowQPeripherals.pointX ybTmp LowQPeripherals.pointY ybCarry ybCout ybCin ybZpad
    (by decide) ybTmp_len pointY_len ybCarry_len
  have hfix : (fixupBackend k hk).fin ≤ 1523 := by
    rcases hk with rfl | rfl <;> simp [fixupBackend, fixupSpec16, fixupSpec17]
  exact bodyCore_sum15_le hneg hlrX hlrY hpp.1 hdiv hexR hsq hlrX hexR hmul hpp.2 hlrX hlrY hfix hneg

section SignBodyStatic
attribute [local irreducible] bodyDet1355 bodyDetLen bodyCoreLen sampleUniformBits

theorem signedBodyDet1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k01 k2 k02 : ClVec 256 s0) :
    (signedBodyDet1355 k hk s0 k1 k01 k2 k02).WellFormed ∧
    removed 21 (signedBodyDet1355 k hk s0 k1 k01 k2 k02) = 0 ∧
    (∀ read h, ((signedBodyDet1355 k hk s0 k1 k01 k2 k02).instantiate read h).tCount ≤
      if k = 16 then 5847752 else 6340292) ∧
    (signedBodyDet1355 k hk s0 k1 k01 k2 k02).gateSlots ≤ 30000010100 ∧
    ChallengeMigration.straightWires (signedBodyDet1355 k hk s0 k1 k01 k2 k02) ⊆ support1355 := by
  have hd := bodyDet1355_static k hk s0 k1 k01 k2 k02
  have hwfE := literalProgram_wellFormed (n := 2 ^ k) (s := s0) (signEncode k) (signEncode_wf k)
  have hwfD := literalProgram_wellFormed (n := 2 ^ k) (s := s0 + bodyDetLen k hk) (signDecode k) (signDecode_wf k)
  refine ⟨straight_append_wf (straight_append_wf hwfE hd.1) hwfD, ?_, ?_, ?_, ?_⟩
  · unfold signedBodyDet1355
    rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      literalProgram_removed _ (signEncode_largePhase_false k),
      literalProgram_removed _ (signDecode_largePhase_false k), hd.2.1]
  · intro read h
    unfold signedBodyDet1355
    have h1 := straight_append_tCount_le (literalProgram (n := 2 ^ k) (s := s0) (signEncode k))
      (bodyDet1355 k hk s0 k1 k01 k2 k02) read h 0 _
      (by rw [literalProgram_tCount, signEncode_tCount])
      (fun h' => bodyDet1355_tCount_bound k hk s0 k1 k01 k2 k02 read h')
    have h2 := straight_append_tCount_le _ (literalProgram (n := 2 ^ k) (s := s0 + bodyDetLen k hk) (signDecode k))
      read h _ 0 h1 (fun h' => by rw [literalProgram_tCount, signDecode_tCount])
    exact h2.trans (by omega)
  · unfold signedBodyDet1355
    rw [straight_append_gateSlots, straight_append_gateSlots,
      ChallengeMigration.literalProgram_slots, ChallengeMigration.literalProgram_slots]
    have hlenE : (signEncode k).length = k + 1 := by simp [signEncode, bitsW_len]
    have hlenD : (signDecode k).length = k + 1 := by simp [signDecode, bitsW_len]
    have hds := hd.2.2.1
    rcases hk with rfl | rfl <;> omega
  · unfold signedBodyDet1355
    rw [straightWires_append, straightWires_append]
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨?_, hd.2.2.2⟩, ?_⟩
    · exact (Schedule26Bridge.literalProgram_straightWires _).trans ((signEncode_wires k).trans (bankW_sub_support1355 hk))
    · exact (Schedule26Bridge.literalProgram_straightWires _).trans ((signDecode_wires k).trans (bankW_sub_support1355 hk))

theorem signedBodyCore1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    (signedBodyCore1355 k hk start).WellFormed ∧
    removed 21 (signedBodyCore1355 k hk start) = 0 ∧
    (∀ read h, ((signedBodyCore1355 k hk start).instantiate read h).tCount ≤
      if k = 16 then 5847752 else 6340292) ∧
    (signedBodyCore1355 k hk start).gateSlots ≤ 30000020000 ∧
    ChallengeMigration.straightWires (signedBodyCore1355 k hk start) ⊆ support1355 := by
  have hd := signedBodyDet1355_static k hk (start + 1024)
    (slotVec 256 start 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 256) 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 512) 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 768) 0 1 (start + 1024) (fun i => by omega))
  unfold signedBodyCore1355
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [castFinish_wellFormed]
    exact straight_append_wf (sampleUniformBits_wellFormed ybCl0 1024 start) hd.1
  · rw [LocalFour.removed_castFinish, YBlindingQrom.straight_append_removed, sampleUniformBits_removed, hd.2.1]
  · intro read h
    rw [castFinish_instantiate]
    have h1 := straight_append_tCount_le (sampleUniformBits (n := 2 ^ k) ybCl0 1024 start) _ read h 0 _
      (le_of_eq (sampleUniformBits_tCount ybCl0 1024 start read h)) (fun h' => hd.2.2.1 read h')
    exact h1.trans (by omega)
  · rw [castFinish_gateSlots, straight_append_gateSlots]
    have hs := sampleUniformBits_slots (n := 2 ^ k) ybCl0 1024 start
    have hds := hd.2.2.2.1; omega
  · rw [straightWires_castFinish, straightWires_append]
    refine List.append_subset.mpr ⟨fun w hw => ?_, hd.2.2.2.2⟩
    have := sampleUniformBits_wires (n := 2 ^ k) ybCl0 1024 start hw
    simp only [List.mem_singleton] at this; subst this
    exact cleanPool823_sub_1355 (List.getElem_mem _)

end SignBodyStatic

attribute [local irreducible] bodyDet1355 bodyDetLen bodyCoreLen sampleUniformBits

/-- Exact signed elliptic-curve increment performed by `signedBodyDet1355` on any `s` whose
    `signFlipState k s` satisfies `GoodDet1355` and `GoodCoins1355`! -/
def signedIdealUpdate (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (t : BasisState) : BasisState :=
  let s' := signFlipState k t
  let a := tableAddressValue (bitsW k) s'
  let C := constantPoint Q (coeffs (rows1355 k a))
  let P := match pointStateCoordinates t with
    | (true, _, _) => (0 : Point)
    | (false, x, y) =>
      if hns : curve.toAffine.Nonsingular x y then WeierstrassCurve.Affine.Point.some hns else 0
  let R := if s' (signW k) then P - C else P + C
  phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState)

theorem signFlipState_pointStateCoordinates (k : Nat) (hk : k = 16 ∨ k = 17) (t : BasisState) :
    pointStateCoordinates (signFlipState k t) = pointStateCoordinates t := by
  have hframe : ∀ w ∈ pointLogicalWires, signFlipState k t w = t w := fun w hw => by
    simp [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_range'_1] at hw
    simp only [signFlipState]
    have hns : w ≠ signW k := fun he => by
      subst he; dsimp only [signW] at hw
      rcases hw with h | h | h
      · rcases hk with rfl | rfl <;> omega
      · rcases hk with rfl | rfl <;> omega
      · rcases hk with rfl | rfl <;> exact absurd h (by decide)
    have hnb : w ∉ bitsW k := fun hb => by
      rw [bitsW, List.mem_range'_1] at hb
      rcases hw with h | h | h
      · rcases hk with rfl | rfl <;> omega
      · rcases hk with rfl | rfl <;> omega
      · subst h; rcases hk with rfl | rfl <;> omega
    rw [if_neg hns, if_neg hnb]
  have hx : wireValues (List.range' 263 256) (signFlipState k t) = wireValues (List.range' 263 256) t :=
    List.map_congr_left (fun w hw => hframe w (by simp [pointLogicalWires, pointCorrectionX, hw]))
  have hy : wireValues (List.range' 580 256) (signFlipState k t) = wireValues (List.range' 580 256) t :=
    List.map_congr_left (fun w hw => hframe w (by simp [pointLogicalWires, pointCorrectionYInf, hw]))
  have h8 : signFlipState k t 838 = t 838 := hframe 838 (by simp [pointLogicalWires, pointCorrectionYInf])
  simp only [pointStateCoordinates, hx, hy, h8]

theorem signUnflip_phaseWord_pointWrite (k : Nat) (hk : k = 16 ∨ k = 17) (t : BasisState) (R : Point) :
    signUnflipState k (phaseWordState (bankW k) (wireValues (bankW k) (signFlipState k t)) (pointWrite R zeroBasisState)) =
      phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState) := by
  have hnd : (bankW k).Nodup := List.nodup_range'
  have hpw_s' : ∀ w ∈ bankW k,
      phaseWordState (bankW k) (wireValues (bankW k) (signFlipState k t)) (pointWrite R zeroBasisState) w =
        signFlipState k t w := fun w hw => by
    have hwr := phaseWordState_word (bankW k) hnd (wireValues (bankW k) (signFlipState k t))
      (List.length_map _) (pointWrite R zeroBasisState)
    exact List.map_inj_left.mp hwr w hw
  have hpw_t : ∀ w ∈ bankW k,
      phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState) w = t w := fun w hw => by
    have hwr := phaseWordState_word (bankW k) hnd (wireValues (bankW k) t)
      (List.length_map _) (pointWrite R zeroBasisState)
    exact List.map_inj_left.mp hwr w hw
  have hsign_mem : signW k ∈ bankW k := by
    rw [bankW, List.mem_range'_1]; simp only [signW]; omega
  have hbits_sub : ∀ w ∈ bitsW k, w ∈ bankW k := fun w hw => by
    rw [bitsW, List.mem_range'_1] at hw; rw [bankW, List.mem_range'_1]; omega
  funext w
  by_cases hwb : w ∈ bankW k
  · rw [hpw_t w hwb]
    simp only [signUnflipState]
    by_cases hws : w = signW k
    · subst hws; rw [if_pos rfl, hpw_s' _ hsign_mem]; simp [signFlipState]
    · rw [if_neg hws]
      have hwb' : w ∈ bitsW k := by
        rw [bankW, List.mem_range'_1] at hwb; rw [bitsW, List.mem_range'_1]
        refine ⟨hwb.1, ?_⟩
        by_contra hge
        apply hws
        exact Nat.le_antisymm (by dsimp only [signW]; omega) (by dsimp only [signW]; omega)
      rw [if_pos hwb', hpw_s' w hwb, hpw_s' _ hsign_mem]
      simp only [signFlipState, if_neg hws, if_pos hwb', if_pos rfl]
      cases t w <;> cases t (signW k) <;> rfl
  · have hns : w ≠ signW k := fun he => hwb (he ▸ hsign_mem)
    have hnb : w ∉ bitsW k := fun hb => hwb (hbits_sub w hb)
    simp only [signUnflipState, if_neg hns, if_neg hnb]
    rw [phaseWordState_frame (bankW k) _ _ w hwb, phaseWordState_frame (bankW k) _ _ w hwb]

private theorem wrap_encode_decode_catCoherent {k s0 fin : Nat} (hk : k = 16 ∨ k = 17)
    (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (h : Fin s0 → Bool)
    (p : Straight (2 ^ k) s0 fin) (P : BasisState → Prop) (F : BasisState → BasisState)
    (hF : ∀ t, P (signFlipState k t) →
      signUnflipState k (F (signFlipState k t)) = signedIdealUpdate k coeffs Q t)
    (hp : ∃ cs : List ℂ,
      List.Forall₂ (fun b c => ∀ t, P t → b.kraus (Prep yWire (ket t)) = c • Prep yWire (ket (F t)))
        (p.instantiate (readConstant coeffs Q) h).run cs ∧
      (cs.map Complex.normSq).sum = 1) :
    CatCoherent yWire
      ((((literalProgram (signEncode k)).append p).append (literalProgram (signDecode k))).instantiate (readConstant coeffs Q) h)
      (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate k coeffs Q))
      (fun t => P (signFlipState k t)) := by
  have hy_nE : yWire ∉ circuitWires (signEncode k) := fun hm => yWire_not_mem_bankW k (signEncode_wires k hm)
  have hy_nD : yWire ∉ circuitWires (signDecode k) := fun hm => yWire_not_mem_bankW k (signDecode_wires k hm)
  obtain ⟨cs, hal, hsum⟩ := hp
  unfold LocalFour.CatCoherent
  rw [Single.append_run_history, Single.append_run_history]
  have hE_run : ((literalProgram (n := 2 ^ k) (s := s0) (signEncode k)).instantiate (readConstant coeffs Q) h).run =
      [{ history := List.nil, kraus := Quantum.run (signEncode k) }] := by
    rw [ChallengeMigration.literalProgram_run]
    change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run (signEncode k)) }] : Instrument) = _
    simp
  have hD_run (h' : Fin fin → Bool) :
      ((literalProgram (n := 2 ^ k) (s := fin) (signDecode k)).instantiate (readConstant coeffs Q) h').run =
      [{ history := List.nil, kraus := Quantum.run (signDecode k) }] := by
    rw [ChallengeMigration.literalProgram_run]
    change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run (signDecode k)) }] : Instrument) = _
    simp
  rw [hE_run]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hhist0 : Single.historyAfter s0 h List.nil = h := by
    funext i; simp [Single.historyAfter, List.ofFn_getElem]
  rw [hhist0]
  simp only [List.flatMap_map, hD_run, List.map_cons, List.map_nil]
  have hflat : ∀ (l : List InstrumentBranch),
      l.flatMap (fun a => [({ history := List.nil, kraus := Quantum.run (signEncode k) } : InstrumentBranch).seq a |>.seq
        { history := List.nil, kraus := Quantum.run (signDecode k) }]) =
      l.map (fun a => (({ history := List.nil, kraus := Quantum.run (signEncode k) } : InstrumentBranch).seq a).seq
        { history := List.nil, kraus := Quantum.run (signDecode k) }) := by
    intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
  rw [hflat]
  refine ⟨cs, List.forall₂_map_left_iff.mpr ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  have hact := hmem.2 idx h1 h2
  intro t hv
  simp only [InstrumentBranch.seq, LinearMap.comp_apply]
  rw [prep_circuit yWire (signEncode k) hy_nE (ket t), signEncode_ket k t,
    hact (signFlipState k t) hv, map_smul, prep_circuit yWire (signDecode k) hy_nD (ket _),
    signDecode_ket k _, Mixed.lmap_ket', hF t hv]

theorem signedBodyDet1355_catCoherent (k : Nat) (hk : k = 16 ∨ k = 17)
    (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s0 : Nat)
    (k1 k01 k2 k02 : ClVec 256 s0) (h : Fin s0 → Bool) :
    CatCoherent yWire
      ((signedBodyDet1355 k hk s0 k1 k01 k2 k02).instantiate (readConstant coeffs Q) h)
      (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate k coeffs Q))
      (fun t => GoodDet1355 k coeffs Q (signFlipState k t) ∧
        GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k01 h) (clVecVal k2 h) (clVecVal k02 h)
          (signFlipState k t)) := by
  unfold signedBodyDet1355
  obtain ⟨cs, hal, hsum⟩ := bodyDet1355_catCoherent k hk coeffs Q s0 k1 k01 k2 k02 h
  refine wrap_encode_decode_catCoherent hk coeffs Q h (bodyDet1355 k hk s0 k1 k01 k2 k02)
    (fun s => GoodDet1355 k coeffs Q s ∧
      GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k01 h) (clVecVal k2 h) (clVecVal k02 h) s)
    (fun s =>
      let a := tableAddressValue (bitsW k) s
      let C := constantPoint Q (coeffs (rows1355 k a))
      let P := match pointStateCoordinates s with
        | (true, _, _) => (0 : Point)
        | (false, x, y) => if hns : curve.toAffine.Nonsingular x y then WeierstrassCurve.Affine.Point.some hns else 0
      let R := if s (signW k) then P - C else P + C
      phaseWordState (bankW k) (wireValues (bankW k) s) (pointWrite R zeroBasisState))
    (fun t _ => by
      dsimp only [signedIdealUpdate]
      rw [signFlipState_pointStateCoordinates k hk t]
      exact signUnflip_phaseWord_pointWrite k hk t _)
    ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  intro t hv
  have hact := (hmem.2 idx h1 h2).2.2 t hv
  simpa only [Bool.false_eq_true, ↓reduceIte, one_smul] using hact

theorem signedGoodCoins_avg_le (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point)
    (s : BasisState) (hdet : GoodDet1355 k coeffs Q (signFlipState k s)) :
    ((fourierOutcomes 1024).map (fun c =>
      let k1 := boolWordToNat (c.take 256)
      let k01 := boolWordToNat ((c.drop 256).take 256)
      let k2 := boolWordToNat ((c.drop 512).take 256)
      let k02 := boolWordToNat ((c.drop 768).take 256)
      if GoodCoins1355 k coeffs Q k1 k01 k2 k02 (signFlipState k s) then (0 : ℝ) else 1)).sum ≤
      (2 ^ 1024 : ℝ) * (170 / 1000000000 : ℝ) :=
  goodCoins1355_avg_le k coeffs Q (signFlipState k s) hdet

end
end ShorECDLP.Entrant.SignWrappedBody
end MergePart_Schedule27Core
