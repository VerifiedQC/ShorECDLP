import ShorECDLP.Submission.«2607_13816».Challenge.B1Count

/-!
# B1.9d: O3s's bad-word count (B1.9 design §4, in Lean)

Layout O3s (`research/notes/B1.9-design.md` §3) runs one round on B1's 855-qubit core. Its left
axis has 265 bits (16 windows of 16 bits, then 9 bits) and its right axis 215 bits (7 bits, then
13 windows of 16 bits); the split window adds a pure 9-bit G addend and then a pure 7-bit Q addend
on one 16-wire bank. This file counts the input words on which O3s's **exact walk** meets an
exceptional point, for B1.9e's loss bound (R20's pattern with `B1BadCountBound`). It concerns
points and scalars only; it uses no program.

## The word and its encoding

A word is `(firstIn, inputsL, mid, inputsR)`, each digit a little-endian `List Bool` read by
`boolWordToNat`; the sums of `o3sBadCount` run over these four lists in this order:
- `firstIn ∈ fourierOutcomes 16`: the first window's digit `x₁₅` (left bits 249–264);
- `inputsL ∈ axisInputWords 15`: left additions `j = 14, …, 0` in program order (left bits
  `16j+9 … 16j+24`); `X = b1LeftValue firstIn inputsL < 2^256` is their value, `firstIn` most
  significant (R21);
- `mid ∈ fourierOutcomes 16`: the split digit `v = boolWordToNat mid` on the bank (wires 855–870);
  `v_L = v / 2^7` (`o3sMidLeft`, left bits 0–8, wires 862–870) and `v_R = v mod 2^7`
  (`o3sMidRight`, right bits 208–214, wires 855–861);
- `inputsR ∈ axisInputWords 13`: right additions `j = 12, …, 0` (right bits `16j … 16j+15`).

The full left value is `X_L = 2^9·X + v_L < 2^265` and the right value `Y = 2^208·v_R + W`, with
`W` the value of `inputsR`. Signed digits are `o_w(u) = 2u + 1 − 2^w = signedTableOdd 2^(w−1) u`.

## The walk (`o3sAddends`, `O3sWalkExceptional`)

With `h = (order+1)/2` and `H = h·G` (`b1H`), the walk starts at `o₁₆(x₁₅)·2^249·H`
(`o3sFirstPoint`) and adds, in program order:
1. left `j = 14, …, 0`: `o₁₆(x_j)·2^(16j+9)·H` (`o3sLeftDigitPoint`): R21's left walk with every
   point multiplied by the unit `2^9`;
2. the 9-bit pure-G addend `o₉(v_L)·H` (`o3sG9Point`);
3. the 7-bit pure-Q addend `o₇(v_R)·2^208·h·Q` (`o3sQ7Point`), tested at the accumulator after 2;
4. R0's 13 right addends `o₁₆(y_j)·2^(16j)·h·Q` (`windowDigitPoint Q (.right j)`).

It ends at `(2·X_L + 1 − 2^265)·H + (2·Y + 1 − 2^215)·h·Q` (`o3sWalkEnd_eq`), A3's scalars.
A step from `P` with addend `C` is exceptional when `P ∈ {0, C, −C, −(C + C)}`
(`fig14ExceptionalPoints C`); in R21's scalar form `a·B ∈ E(c·B) ↔ order ∣ a − e·c` for some
`e ∈ {0, 1, −1, −2}` (`zsmul_mem_fig14ExceptionalPoints_iff`).

## Results

- **Every `Q`, four-point list** (`O3sBadWord`, `o3sBadCount`, `O3sBadCountBound`):
  `o3sBadCount_le : o3sBadCount Q ≤ 2^215·(2^27 + 2^12 + 56·513)`, i.e. review-B1.9's
  `2^265·ε ≤ 2^27 + 2^12 + 56·513`, and `o3sBadCountBound_holds : o3sBadCount Q ≤ 2^243`.
- **Operational count** (`O3sOpBadWord`: a zero addend is also bad), for eligible keys:
  `o3sOpBadCountBound_holds` (`order • Q = 0`, `Q ≠ 0`) and `o3sOpBadCountBound_of_eligible`
  (`Q ≠ 0`, `Q = d • G`). At `Q = O` every word is operationally bad (`o3sOpBadWord_zero`,
  `o3sOpBadCount_zero : o3sOpBadCount 0 = 2^480`, `not_o3sOpBadCountBound_zero`).
- **Sub-bounds** (design §4.1–4.3, review-B1.9 "Independent derivation"):
  - left additions 14..1 are never exceptional (`o3sLeftHigh_not_exceptional`, R21's
    `not_walkExceptional_early` after the rescaling `o3sLeft_exceptional_iff`);
  - the last left addition is exceptional only if `b1LeftZeroBad X`
    (`o3sLeft_lastBad_of_exceptional`), at most `4·2^16` values (R21's `b1LeftZeroBad_card`);
  - the 9-bit addition has at most `2^12` bad pairs `(X, v_L)` (`o3sG9Bad_card`): the slope `2^10`
    is a unit and `X < 2^256 < 2·order`;
  - each right word has at most 56 bad starting points (`o3sRightBadList_length_le`, from R21's
    `walkBadList`), and `X_L ↦ (2·X_L + 1 − 2^265)·H` is at most 513-to-1 on `[0, 2^265)`
    (`o3s_endPoint_fiber_card`; `512·order < 2^265 < 513·order`).
- **For B1.9e**: `o3sBadCount_loss_le` / `o3sOpBadCount_loss_le` (`2·2^-480·#bad ≤ 2^-236`),
  `o3sWalkExceptional_iff` (the four parts, the right one in R20's `walkExceptional` form),
  `o3sAddends_ne_zero`, `o3sLeftDigitPoint_rekey`, `o3sFirstPoint_eq_table`, `o3sWalkEnd_eq`;
  non-vacuity `o3s_exists_good_word`, `o3s_exists_opGood_word`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes axisInputWords
attribute [local instance 10] _root_.Classical.propDecidable

local instance o3c_order_fact : Fact (Nat.Prime order) := ⟨order_prime⟩

/-! ## 1. Walks along a list of addends -/

/-- Some step of the walk from `P` along the addends `Cs` starts on one of the four exceptional
points of its addend (`fig14ExceptionalPoints`, B1-design §1.4): R20's `walkExceptional` with the
addends given directly. -/
def addendWalkExceptional : List Point → Point → Prop
  | [], _ => False
  | C :: Cs, P => P ∈ fig14ExceptionalPoints C ∨ addendWalkExceptional Cs (P + C)

/-- The end point of the walk from `P` along the addends `Cs`. -/
def addendWalkEnd : List Point → Point → Point
  | [], P => P
  | C :: Cs, P => addendWalkEnd Cs (P + C)

theorem addendWalkEnd_eq_add_sum (Cs : List Point) (P : Point) : addendWalkEnd Cs P = P + Cs.sum := by
  induction Cs generalizing P with
  | nil => simp [addendWalkEnd]
  | cons C Cs ih => rw [addendWalkEnd, ih, List.sum_cons, add_assoc]

theorem addendWalkEnd_append (Cs Ds : List Point) (P : Point) :
    addendWalkEnd (Cs ++ Ds) P = addendWalkEnd Ds (addendWalkEnd Cs P) := by
  induction Cs generalizing P with
  | nil => rfl
  | cons C Cs ih => exact ih (P + C)

theorem addendWalkExceptional_append (Cs Ds : List Point) (P : Point) :
    addendWalkExceptional (Cs ++ Ds) P ↔
      addendWalkExceptional Cs P ∨ addendWalkExceptional Ds (addendWalkEnd Cs P) := by
  induction Cs generalizing P with
  | nil => simp [addendWalkExceptional, addendWalkEnd]
  | cons C Cs ih =>
    simp only [List.cons_append, addendWalkExceptional, addendWalkEnd]
    rw [ih, or_assoc]

/-- R20's walk over R0's labelled windows is the walk along their digit points. -/
theorem walkExceptional_iff_addendWalk (Q : Point) :
    ∀ (ws : List OddWindow) (inputs : List (List Bool)) (P : Point),
      walkExceptional Q (ws.map (fun w => (w, List.nil))) inputs P ↔
        addendWalkExceptional
          (List.zipWith (fun w x => windowDigitPoint Q w (boolWordToNat x)) ws inputs) P
  | [], _, _ => by simp [walkExceptional, addendWalkExceptional]
  | _ :: _, [], _ => by simp [walkExceptional, addendWalkExceptional]
  | w :: ws, x :: inputs, P => by
      simp only [List.map_cons, walkExceptional, List.zipWith_cons_cons, addendWalkExceptional]
      rw [walkExceptional_iff_addendWalk Q ws inputs]

theorem axisInputEnd_eq_addendWalkEnd (Q : Point) :
    ∀ (ws : List OddWindow) (inputs : List (List Bool)) (P : Point),
      axisInputEnd Q (ws.map (fun w => (w, List.nil))) inputs P =
        addendWalkEnd (List.zipWith (fun w x => windowDigitPoint Q w (boolWordToNat x)) ws inputs) P
  | [], _, _ => by simp [axisInputEnd, addendWalkEnd]
  | _ :: _, [], _ => by simp [axisInputEnd, addendWalkEnd]
  | w :: ws, x :: inputs, P => by
      simp only [List.map_cons, axisInputEnd, List.zipWith_cons_cons, addendWalkEnd]
      exact axisInputEnd_eq_addendWalkEnd Q ws inputs _

/-! ## 2. Multiplying a walk by a unit -/

theorem o3c_nsmul_eq_zero_of_coprime (u : ℕ) (hu : Nat.Coprime u order) (X : Point)
    (hX : order • X = 0) (h : u • X = 0) : X = 0 := by
  have h1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hX
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  have h3 : addOrderOf X ∣ Nat.gcd u order := Nat.dvd_gcd h2 h1
  rw [hu, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h3
  exact h3

theorem o3c_nsmul_inj (u : ℕ) (hu : Nat.Coprime u order) (X Y : Point)
    (hX : order • X = 0) (hY : order • Y = 0) : u • X = u • Y ↔ X = Y := by
  constructor
  · intro h
    have hXY : order • (X - Y) = 0 := by rw [nsmul_sub, hX, hY, sub_zero]
    have h0 : u • (X - Y) = 0 := by rw [nsmul_sub, h, sub_self]
    exact sub_eq_zero.mp (o3c_nsmul_eq_zero_of_coprime u hu _ hXY h0)
  · intro h
    rw [h]

/-- The four exceptional points are preserved by a unit multiple on points of order `order`. -/
theorem nsmul_mem_fig14ExceptionalPoints_iff (u : ℕ) (hu : Nat.Coprime u order) (P C : Point)
    (hP : order • P = 0) (hC : order • C = 0) :
    u • P ∈ fig14ExceptionalPoints (u • C) ↔ P ∈ fig14ExceptionalPoints C := by
  have hmem (A B : Point) : A ∈ fig14ExceptionalPoints B ↔
      A = 0 ∨ A = B ∨ A = -B ∨ A = -(B + B) := by
    unfold fig14ExceptionalPoints
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hn : order • (-C) = 0 := by rw [neg_nsmul, hC, neg_zero]
  have hnn : order • (-(C + C)) = 0 := by rw [neg_nsmul, nsmul_add, hC, add_zero, neg_zero]
  have e0 : u • P = (0 : Point) ↔ P = 0 :=
    ⟨o3c_nsmul_eq_zero_of_coprime u hu P hP, fun h => by rw [h, nsmul_zero]⟩
  have e2 : u • P = -(u • C) ↔ P = -C := by
    rw [← neg_nsmul]
    exact o3c_nsmul_inj u hu P _ hP hn
  have e3 : u • P = -(u • C + u • C) ↔ P = -(C + C) := by
    rw [← nsmul_add, ← neg_nsmul]
    exact o3c_nsmul_inj u hu P _ hP hnn
  rw [hmem, hmem, e0, o3c_nsmul_inj u hu P C hP hC, e2, e3]

theorem addendWalkExceptional_nsmul (u : ℕ) (hu : Nat.Coprime u order) (Cs : List Point) :
    ∀ (P : Point), order • P = 0 → (∀ C ∈ Cs, order • C = 0) →
      (addendWalkExceptional (Cs.map (u • ·)) (u • P) ↔ addendWalkExceptional Cs P) := by
  induction Cs with
  | nil => intro P _ _; simp only [List.map_nil, addendWalkExceptional]
  | cons C Cs ih =>
    intro P hP hCs
    have hC : order • C = 0 := hCs C List.mem_cons_self
    have hPC : order • (P + C) = 0 := by rw [nsmul_add, hP, hC, add_zero]
    simp only [List.map_cons, addendWalkExceptional]
    rw [nsmul_mem_fig14ExceptionalPoints_iff u hu P C hP hC, ← nsmul_add,
      ih (P + C) hPC (fun D hD => hCs D (List.mem_cons_of_mem _ hD))]

theorem addendWalkEnd_nsmul (u : ℕ) (Cs : List Point) (P : Point) :
    addendWalkEnd (Cs.map (u • ·)) (u • P) = u • addendWalkEnd Cs P := by
  induction Cs generalizing P with
  | nil => rfl
  | cons C Cs ih =>
    simp only [List.map_cons, addendWalkEnd]
    rw [← nsmul_add, ih]

/-! ## 3. O3s's exact walk on a 480-bit word -/

/-- O3s's left 16-bit addend at R0's label `w`: R0's left addend times the unit `2^9`.
On `.left j` (left addition `j`) it is `o(x)·2^(16j+9)·H` (`o3sLeftDigitPoint_left`). -/
def o3sLeftDigitPoint (w : OddWindow) (digit : ℕ) : Point := (2 ^ 9 : ℕ) • windowDigitPoint G w digit

theorem o3sLeftDigitPoint_left (j : Fin 15) (digit : ℕ) :
    o3sLeftDigitPoint (.left j) digit =
      signedTableOdd 32768 digit • ((2 ^ (16 * j.val + 9)) • b1H) := by
  unfold o3sLeftDigitPoint windowDigitPoint
  rw [smul_comm, ← mul_nsmul, ← pow_add]

theorem o3sLeftDigitPoint_rekey (j : Fin 15) (digit : ℕ) :
    o3sLeftDigitPoint (.left j) digit =
      windowDigitPoint ((2 ^ (16 * j.val + 9)) • G) (.right 0) digit := by
  rw [o3sLeftDigitPoint_left]
  simp only [windowDigitPoint, Fin.val_zero, mul_zero, pow_zero, one_nsmul]
  rw [signedWindowHalfPoint_nsmul]

/-- O3s's first point: B1's Q-free first row times the unit `2^9`, i.e. `o(x₁₅)·2^249·H`
(`o3sFirstPoint_eq`). -/
def o3sFirstPoint (firstIn : List Bool) : Point := (2 ^ 9 : ℕ) • b1FirstPoint firstIn

theorem o3sFirstPoint_eq (firstIn : List Bool) :
    o3sFirstPoint firstIn = signedTableOdd 32768 (boolWordToNat firstIn) • ((2 ^ 249) • b1H) := by
  rw [o3sFirstPoint, b1FirstPoint_eq, smul_comm, ← mul_nsmul]
  norm_num

/-- The 15 left 16-bit additions (left 14, …, left 0). -/
def o3sLeftAddends (inputsL : List (List Bool)) : List Point :=
  List.zipWith (fun w x => o3sLeftDigitPoint w (boolWordToNat x)) leftOddIndices inputsL

/-- The split digit's left part `v_L = v >> 7` (9 bits, wires 862–870, left bits 0–8). -/
def o3sMidLeft (mid : List Bool) : ℕ := boolWordToNat mid / 128

/-- The split digit's right part `v_R = v mod 2^7` (7 bits, wires 855–861, right bits 208–214). -/
def o3sMidRight (mid : List Bool) : ℕ := boolWordToNat mid % 128

/-- The 9-bit pure-G addend `odd₉(v_L)·H`. -/
def o3sG9Point (vL : ℕ) : Point := signedTableOdd 256 vL • b1H

/-- The 7-bit pure-Q addend `odd₇(v_R)·2^208·h·Q`. -/
def o3sQ7Point (Q : Point) (vR : ℕ) : Point :=
  signedTableOdd 64 vR • ((2 ^ 208) • signedWindowHalfPoint Q order)

/-- R0's 13 right additions (right 12, …, right 0). -/
def o3sRightAddends (Q : Point) (inputsR : List (List Bool)) : List Point :=
  List.zipWith (fun w x => windowDigitPoint Q w (boolWordToNat x)) rightOddIndices inputsR

/-- The 30 addends of O3s's exact walk, in program order. -/
def o3sAddends (Q : Point) (inputsL : List (List Bool)) (mid : List Bool)
    (inputsR : List (List Bool)) : List Point :=
  o3sLeftAddends inputsL ++
    (o3sG9Point (o3sMidLeft mid) :: o3sQ7Point Q (o3sMidRight mid) :: o3sRightAddends Q inputsR)

/-- **O3s's exceptional event**: some step of the exact walk (the first point, then the 30
addends) starts on an exceptional point of its addend. -/
def O3sWalkExceptional (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (mid : List Bool) (inputsR : List (List Bool)) : Prop :=
  addendWalkExceptional (o3sAddends Q inputsL mid inputsR) (o3sFirstPoint firstIn)

/-- The accumulator after the 15 left additions (before the 9-bit addition). -/
def o3sLeftEnd (firstIn : List Bool) (inputsL : List (List Bool)) : Point :=
  addendWalkEnd (o3sLeftAddends inputsL) (o3sFirstPoint firstIn)

/-- The accumulator after the split window (before the 13 right additions). -/
def o3sSplitEnd (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool) :
    Point :=
  o3sLeftEnd firstIn inputsL + o3sG9Point (o3sMidLeft mid) + o3sQ7Point Q (o3sMidRight mid)

/-- The exceptional event in four parts: the left walk, the 9-bit addition, the 7-bit addition at
the accumulator after the 9-bit one, and R0's right walk in R20's `walkExceptional` form. -/
theorem o3sWalkExceptional_iff (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (mid : List Bool) (inputsR : List (List Bool)) :
    O3sWalkExceptional Q firstIn inputsL mid inputsR ↔
      addendWalkExceptional (o3sLeftAddends inputsL) (o3sFirstPoint firstIn) ∨
      o3sLeftEnd firstIn inputsL ∈ fig14ExceptionalPoints (o3sG9Point (o3sMidLeft mid)) ∨
      o3sLeftEnd firstIn inputsL + o3sG9Point (o3sMidLeft mid) ∈
        fig14ExceptionalPoints (o3sQ7Point Q (o3sMidRight mid)) ∨
      walkExceptional Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR
        (o3sSplitEnd Q firstIn inputsL mid) := by
  unfold O3sWalkExceptional o3sAddends
  rw [addendWalkExceptional_append]
  simp only [addendWalkExceptional]
  rw [walkExceptional_iff_addendWalk]
  rfl

/-! ## 4. The left walk is B1's, scaled by `2^9` (design §4.1) -/

theorem o3c_coprime_two_pow (k : ℕ) : Nat.Coprime (2 ^ k) order :=
  Nat.Coprime.pow_left k ((Nat.coprime_primes Nat.prime_two order_prime).mpr (by norm_num [order]))

theorem o3c_forall_mem_zipWith {α β : Type} (f : α → β → Point) (p : Point → Prop)
    (h : ∀ a b, p (f a b)) : ∀ (l : List α) (l' : List β), ∀ C ∈ List.zipWith f l l', p C
  | [], _, C, hC => by simp at hC
  | _ :: _, [], C, hC => by simp at hC
  | a :: l, b :: l', C, hC => by
      rw [List.zipWith_cons_cons, List.mem_cons] at hC
      rcases hC with rfl | hC
      · exact h a b
      · exact o3c_forall_mem_zipWith f p h l l' C hC

theorem o3c_windowDigitPoint_G_order (w : OddWindow) (digit : ℕ) :
    order • windowDigitPoint G w digit = 0 := by
  cases w <;> simp only [windowDigitPoint] <;>
    rw [smul_comm, smul_comm order, b1H_order, nsmul_zero, smul_zero]

theorem o3c_b1FirstPoint_order (firstIn : List Bool) : order • b1FirstPoint firstIn = 0 := by
  rw [b1FirstPoint_eq, smul_comm, smul_comm order, b1H_order, nsmul_zero, smul_zero]

theorem o3sLeftAddends_eq_map (inputsL : List (List Bool)) :
    o3sLeftAddends inputsL =
      (List.zipWith (fun w x => windowDigitPoint G w (boolWordToNat x)) leftOddIndices inputsL).map
        ((2 ^ 9 : ℕ) • ·) := by
  rw [List.map_zipWith]
  rfl

/-- **O3s's left walk is B1's left walk times the unit `2^9`**, so it meets the same exceptional
events (design §4.1). -/
theorem o3sLeft_exceptional_iff (firstIn : List Bool) (inputsL : List (List Bool)) :
    addendWalkExceptional (o3sLeftAddends inputsL) (o3sFirstPoint firstIn) ↔
      walkExceptional G (leftOddIndices.map (fun w => (w, List.nil))) inputsL
        (b1FirstPoint firstIn) := by
  rw [o3sLeftAddends_eq_map, o3sFirstPoint,
    addendWalkExceptional_nsmul _ (o3c_coprime_two_pow 9) _ _ (o3c_b1FirstPoint_order firstIn)
      (o3c_forall_mem_zipWith _ _ (fun w x => o3c_windowDigitPoint_G_order w _) _ _),
    walkExceptional_iff_addendWalk]

theorem o3sLeftEnd_eq_nsmul (firstIn : List Bool) (inputsL : List (List Bool)) :
    o3sLeftEnd firstIn inputsL = (2 ^ 9 : ℕ) •
      axisInputEnd G (leftOddIndices.map (fun w => (w, List.nil))) inputsL (b1FirstPoint firstIn) := by
  rw [o3sLeftEnd, o3sLeftAddends_eq_map, o3sFirstPoint, addendWalkEnd_nsmul, axisInputEnd_eq_addendWalkEnd]

/-- **The left end point** of O3s's 16-bit left walk: `2^9·(2X + 1 − 2^256)·H`. -/
theorem o3sLeftEnd_eq (firstIn : List Bool) (inputsL : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15) :
    o3sLeftEnd firstIn inputsL =
      (2 ^ 9 * (2 * (b1LeftValue firstIn inputsL : ℤ) + 1 - 2 ^ 256)) • b1H := by
  rw [o3sLeftEnd_eq_nsmul, b1_left_end_eq G firstIn inputsL hf hl, ← natCast_zsmul, ← mul_smul,
    Nat.cast_pow, Nat.cast_ofNat]

/-- **The left additions before the last are never exceptional**: on a well-formed word, the walk
from O3s's first point along left additions 14..1 meets no exceptional point (R21's
`not_walkExceptional_early` after the `2^9` rescaling). -/
theorem o3sLeftHigh_not_exceptional (firstIn : List Bool) (i14 : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hi : i14.length = 14) (hbits : ∀ x ∈ i14, x.length = 16) :
    ¬ addendWalkExceptional (o3sLeftAddends i14) (o3sFirstPoint firstIn) := by
  rw [o3sLeft_exceptional_iff, leftOddIndices_split, List.map_append]
  have hlenH : i14.length = (b1LeftHigh.map (fun w => (w, (List.nil : List Bool)))).length := by
    simp [hi, b1LeftHigh_length]
  have hsplit := walkExceptional_append G (b1LeftHigh.map (fun w => (w, (List.nil : List Bool))))
    ([OddWindow.left ⟨0, by omega⟩].map (fun w => (w, (List.nil : List Bool)))) i14 List.nil
    (b1FirstPoint firstIn) hlenH
  rw [List.append_nil] at hsplit
  rw [hsplit]
  simp only [List.map_cons, List.map_nil, walkExceptional, or_false]
  intro h
  have hf' := (fourierOutcomes_mem 16 firstIn).mp hf
  have hB : signedWindowHalfPoint (65536 • G) order = 65536 ^ 1 • b1H := by
    rw [signedWindowHalfPoint_nsmul, pow_one]
  have hwH : DescendingAxisWeights G (65536 • G)
      (b1LeftHigh.map (fun w => (w, (List.nil : List Bool)))) :=
    descendingLabelWeights_map G (65536 • G) b1LeftHigh
      (descendingLabelWeights_shift G G _ b1LeftHigh
        (by rw [← leftOddIndices_split]; exact left_labels_weights G))
  have hstart : b1FirstPoint firstIn = signedTableOdd 32768 (boolWordToNat firstIn) •
      (65536 ^ (b1LeftHigh.map (fun w => (w, (List.nil : List Bool)))).length •
        signedWindowHalfPoint (65536 • G) order) := by
    rw [b1FirstPoint_eq, hB, List.length_map, b1LeftHigh_length, ← mul_smul, ← pow_add]
  have hov : signedTableOdd 32768 (boolWordToNat firstIn) =
      2 * (boolWordToNat firstIn : ℤ) - 65535 := by
    rw [signedTableOdd_value]; push_cast; ring
  have hfl := b1_word_lt firstIn hf'
  rw [hstart] at h
  refine not_walkExceptional_early G (65536 • G) (by rw [hB]; exact pow_nsmul_order _ b1H_order 1)
    (by rw [hB]; exact pow_nsmul_ne_zero_of_order _ b1H_order b1H_ne_zero 1) _ i14 _ hwH hlenH
    (fun y hy => b1_word_lt y (hbits y hy)) (by rw [hov]; omega) ?_ h
  rw [List.length_map, b1LeftHigh_length, hov, abs_lt]
  constructor <;> omega

/-- **The last 16-bit left addition** (left 0): on a well-formed word, O3s's left walk is
exceptional only if the 256-bit left value `X` satisfies R21's `b1LeftZeroBad X`, which holds for
at most `4·2^16` values (`b1LeftZeroBad_card`). The set is R21's: dividing by the unit `2^9`
maps O3s's condition onto B1's. -/
theorem o3sLeft_lastBad_of_exceptional (firstIn : List Bool) (inputsL : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15)
    (h : addendWalkExceptional (o3sLeftAddends inputsL) (o3sFirstPoint firstIn)) :
    b1LeftZeroBad (b1LeftValue firstIn inputsL) :=
  b1LeftZeroBad_of_walkExceptional G firstIn inputsL hf hl ((o3sLeft_exceptional_iff _ _).mp h)

/-! ## 5. The 9-bit pure-G addition (design §4.2) -/

/-- The 9-bit addition's condition on `(X, v_L)`: the left end point `2^9·(2X + 1 − 2^256)·H`
is one of the four exceptional points of the addend `odd₉(v_L)·H`. -/
def o3sG9Bad (X vL : ℕ) : Prop :=
  ∃ e ∈ ([0, 1, -1, -2] : List ℤ), (order : ℤ) ∣
    2 ^ 9 * (2 * (X : ℤ) + 1 - 2 ^ 256) - e * signedTableOdd 256 vL

theorem o3sG9_exceptional_iff (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool)
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15) :
    o3sLeftEnd firstIn inputsL ∈ fig14ExceptionalPoints (o3sG9Point (o3sMidLeft mid)) ↔
      o3sG9Bad (b1LeftValue firstIn inputsL) (o3sMidLeft mid) := by
  rw [o3sLeftEnd_eq firstIn inputsL hf hl, o3sG9Point,
    zsmul_mem_fig14ExceptionalPoints_iff b1H b1H_order b1H_ne_zero]
  rfl

theorem o3c_dvd_of_dvd_pow_ten_mul (z : ℤ) (h : (order : ℤ) ∣ 2 ^ 10 * z) : (order : ℤ) ∣ z := by
  rcases b1c_order_prime_int.dvd_or_dvd h with h2 | h2
  · have := Int.le_of_dvd (by norm_num) h2
    rw [b1c_order_int] at this
    norm_num at this
  · exact h2

/-- For fixed `v_L` and `e`, at most two `X < 2^256` meet the 9-bit condition: the slope `2^10`
is a unit, so `X mod order` is fixed, and `2^256 < 2·order`. -/
def o3sG9Fiber (p : ℕ × ℤ) : Finset ℕ := (Finset.range (2 ^ 256)).filter
  (fun X => (order : ℤ) ∣ 2 ^ 9 * (2 * (X : ℤ) + 1 - 2 ^ 256) - p.2 * signedTableOdd 256 p.1)

theorem o3sG9Fiber_card (p : ℕ × ℤ) : (o3sG9Fiber p).card ≤ 2 := by
  calc (o3sG9Fiber p).card ≤ (Finset.range 2).card := by
        apply Finset.card_le_card_of_injOn (fun X => X / order)
        · intro X hX
          simp only [o3sG9Fiber, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hX
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul (by norm_num [order])]
          calc X < 2 ^ 256 := hX.1
            _ ≤ 2 * order := by norm_num [order]
        · intro X hX X' hX' hq
          simp only [o3sG9Fiber, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hX hX'
          have hd := dvd_sub hX'.2 hX.2
          rw [show (2 ^ 9 * (2 * (X' : ℤ) + 1 - 2 ^ 256) - p.2 * signedTableOdd 256 p.1) -
              (2 ^ 9 * (2 * (X : ℤ) + 1 - 2 ^ 256) - p.2 * signedTableOdd 256 p.1) =
                2 ^ 10 * ((X' : ℤ) - X) by ring] at hd
          exact b1c_eq_of_dvd_of_div X X' (o3c_dvd_of_dvd_pow_ten_mul _ hd) hq
    _ = 2 := Finset.card_range 2

theorem o3sG9Bad_subset (vL : ℕ) :
    (Finset.range (2 ^ 256)).filter (fun X => o3sG9Bad X vL) ⊆
      ({0, 1, -1, -2} : Finset ℤ).biUnion (fun e => o3sG9Fiber (vL, e)) := by
  intro X hX
  rw [Finset.mem_filter, Finset.mem_range] at hX
  rw [Finset.mem_biUnion]
  have hb := hX.2
  unfold o3sG9Bad at hb
  obtain ⟨e, he, hd⟩ := hb
  refine ⟨e, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact he
  · rw [o3sG9Fiber, Finset.mem_filter, Finset.mem_range]
    exact ⟨hX.1, hd⟩

/-- For each `v_L`, at most `4·2 = 8` values `X < 2^256` meet the 9-bit condition. -/
theorem o3sG9Bad_card_le (vL : ℕ) :
    ((Finset.range (2 ^ 256)).filter (fun X => o3sG9Bad X vL)).card ≤ 8 := by
  calc ((Finset.range (2 ^ 256)).filter (fun X => o3sG9Bad X vL)).card
      ≤ (({0, 1, -1, -2} : Finset ℤ).biUnion (fun e => o3sG9Fiber (vL, e))).card :=
        Finset.card_le_card (o3sG9Bad_subset vL)
    _ ≤ ∑ e ∈ ({0, 1, -1, -2} : Finset ℤ), (o3sG9Fiber (vL, e)).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ ({0, 1, -1, -2} : Finset ℤ), 2 :=
        Finset.sum_le_sum (fun e _ => o3sG9Fiber_card (vL, e))
    _ = 8 := by rw [Finset.sum_const, b1c_card_E]; rfl

/-- **The 9-bit addition** (design §4.2): at most `2^12` pairs `(X, v_L)` of `2^265` meet its condition. -/
theorem o3sG9Bad_card :
    ((Finset.range (2 ^ 256) ×ˢ Finset.range (2 ^ 9)).filter (fun p => o3sG9Bad p.1 p.2)).card ≤
      2 ^ 12 := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc ∑ vL ∈ Finset.range (2 ^ 9), ∑ X ∈ Finset.range (2 ^ 256), (if o3sG9Bad X vL then 1 else 0)
      = ∑ vL ∈ Finset.range (2 ^ 9), ((Finset.range (2 ^ 256)).filter (fun X => o3sG9Bad X vL)).card := by
        apply Finset.sum_congr rfl
        intro vL _
        rw [Finset.card_filter]
    _ ≤ ∑ vL ∈ Finset.range (2 ^ 9), 8 := Finset.sum_le_sum (fun vL _ => o3sG9Bad_card_le vL)
    _ = 2 ^ 12 := by rw [Finset.sum_const, Finset.card_range]; rfl

/-! ## 6. The 7-bit pure-Q addition and the right walk (design §4.3) -/

set_option exponentiation.threshold 300 in
/-- The accumulator before the 7-bit addition is `(2·X_L + 1 − 2^265)·H`, with the full left value
`X_L = 2^9·X + v_L`. -/
theorem o3sLeftEnd_add_G9 (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool)
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15) :
    o3sLeftEnd firstIn inputsL + o3sG9Point (o3sMidLeft mid) =
      (2 * ((2 ^ 9 * b1LeftValue firstIn inputsL + o3sMidLeft mid : ℕ) : ℤ) + 1 - 2 ^ 265) • b1H := by
  rw [o3sLeftEnd_eq firstIn inputsL hf hl, o3sG9Point, ← add_zsmul, signedTableOdd_value]
  congr 1
  push_cast
  ring

/-- The starting points from which O3s's right walk (the 7-bit addition, then R0's 13 right
additions) meets an exceptional point: R21's `walkBadList` with the 7-bit step in front. -/
def o3sRightBadList (Q : Point) (vR : ℕ) (inputsR : List (List Bool)) : List Point :=
  ([0, o3sQ7Point Q vR, -o3sQ7Point Q vR, -(o3sQ7Point Q vR + o3sQ7Point Q vR)] : List Point) ++
    (walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR).map
      (· - o3sQ7Point Q vR)

theorem mem_o3sRightBadList (Q : Point) (vR : ℕ) (inputsR : List (List Bool)) (A : Point)
    (h : A ∈ fig14ExceptionalPoints (o3sQ7Point Q vR) ∨
      walkExceptional Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR
        (A + o3sQ7Point Q vR)) :
    A ∈ o3sRightBadList Q vR inputsR := by
  simp only [o3sRightBadList, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false]
  rcases h with h | h
  · left
    unfold fig14ExceptionalPoints at h
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h
  · right
    exact ⟨_, mem_walkBadList_of_walkExceptional Q _ _ _ h, by abel⟩

/-- **Each right word has at most 56 bad starting points** (`4·(1 + 13)`), whatever `Q` is. -/
theorem o3sRightBadList_length_le (Q : Point) (vR : ℕ) (inputsR : List (List Bool)) :
    (o3sRightBadList Q vR inputsR).length ≤ 56 := by
  have h := walkBadList_length_le Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR
  rw [List.length_map, rightOddIndices_length] at h
  simp only [o3sRightBadList, List.length_append, List.length_cons, List.length_nil,
    List.length_map]
  omega

set_option exponentiation.threshold 300 in
/-- **The left end point is at most 513-to-1 on `[0, 2^265)`**: `512·order < 2^265 < 513·order`. -/
theorem o3s_endPoint_fiber_card (T : Point) :
    ((Finset.range (2 ^ 265)).filter
      (fun XL : ℕ => (2 * (XL : ℤ) + 1 - 2 ^ 265) • b1H = T)).card ≤ 513 := by
  calc _ ≤ (Finset.range 513).card := by
        apply Finset.card_le_card_of_injOn (fun X => X / order)
        · intro X hX
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hX
          simp only [Finset.coe_range, Set.mem_Iio]
          rw [Nat.div_lt_iff_lt_mul (by norm_num [order])]
          calc X < 2 ^ 265 := hX.1
            _ ≤ 513 * order := by norm_num [order]
        · intro X hX X' hX' hq
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hX hX'
          have h0 : ((2 * (X' : ℤ) + 1 - 2 ^ 265) - (2 * (X : ℤ) + 1 - 2 ^ 265)) • b1H = 0 := by
            rw [sub_zsmul, hX.2, hX'.2]
            exact add_neg_cancel T
          rw [zsmul_eq_zero_iff_order_dvd b1H b1H_order b1H_ne_zero,
            show (2 * (X' : ℤ) + 1 - 2 ^ 265) - (2 * (X : ℤ) + 1 - 2 ^ 265) = 2 * ((X' : ℤ) - X) by
              ring] at h0
          exact b1c_eq_of_dvd_of_div X X' (b1c_dvd_of_dvd_two_mul _ h0) hq
    _ = 513 := Finset.card_range 513

/-! ## 7. Bad words (the four-point list, every `Q`) -/

/-- O3s's bad input words (shaped after R20's `B1BadWord`): malformed words, and words whose exact
walk (O3s's first point, then its 30 additions) starts some step on one of the four exceptional
points of its addend. -/
def O3sBadWord (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool)
    (inputsR : List (List Bool)) : Prop :=
  ¬ (firstIn ∈ fourierOutcomes 16 ∧ inputsL ∈ axisInputWords 15 ∧ mid ∈ fourierOutcomes 16 ∧
      inputsR ∈ axisInputWords 13) ∨
    O3sWalkExceptional Q firstIn inputsL mid inputsR

def o3sBad (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool)
    (inputsR : List (List Bool)) : Bool := by
  classical
  exact decide (O3sBadWord Q firstIn inputsL mid inputsR)

theorem o3sBad_eq_true_iff (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (mid : List Bool) (inputsR : List (List Bool)) :
    o3sBad Q firstIn inputsL mid inputsR = true ↔ O3sBadWord Q firstIn inputsL mid inputsR := by
  unfold o3sBad
  exact decide_eq_true_iff

theorem o3sBad_eq_false_iff (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (mid : List Bool) (inputsR : List (List Bool)) :
    o3sBad Q firstIn inputsL mid inputsR = false ↔ ¬ O3sBadWord Q firstIn inputsL mid inputsR := by
  unfold o3sBad
  exact decide_eq_false_iff_not

/-- The number of bad well-formed input words (the sums range over well-formed words only). -/
def o3sBadCount (Q : Point) : ℕ :=
  ((fourierOutcomes 16).map (fun firstIn =>
    ((axisInputWords 15).map (fun inputsL =>
      ((fourierOutcomes 16).map (fun mid =>
        ((axisInputWords 13).map (fun inputsR =>
          if o3sBad Q firstIn inputsL mid inputsR then 1 else 0)).sum)).sum)).sum)).sum

/-- The count for B1.9e, shaped after R20's `B1BadCountBound`: at most `2^243` of the `2^480` words. -/
def O3sBadCountBound (Q : Point) : Prop := o3sBadCount Q ≤ 2 ^ 243

set_option exponentiation.threshold 300 in
/-- One bad word costs at most a left-0 hit, a 9-bit hit, or a right-walk hit (design §4.4). -/
theorem o3sBad_le_split (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (mid : List Bool) (inputsR : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15)
    (hm : mid ∈ fourierOutcomes 16) (hr : inputsR ∈ axisInputWords 13) :
    (if o3sBad Q firstIn inputsL mid inputsR then 1 else 0) ≤
      (if b1LeftZeroBad (b1LeftValue firstIn inputsL) then 1 else 0) +
      (if o3sG9Bad (b1LeftValue firstIn inputsL) (o3sMidLeft mid) then 1 else 0) +
      (if (2 * ((2 ^ 9 * b1LeftValue firstIn inputsL + o3sMidLeft mid : ℕ) : ℤ) + 1 - 2 ^ 265) • b1H ∈
          o3sRightBadList Q (o3sMidRight mid) inputsR then 1 else 0) := by
  by_cases hb : o3sBad Q firstIn inputsL mid inputsR = true
  · rw [if_pos hb]
    have hw := (o3sBad_eq_true_iff Q firstIn inputsL mid inputsR).mp hb
    rcases hw with hw | hw
    · exact absurd ⟨hf, hl, hm, hr⟩ hw
    rw [o3sWalkExceptional_iff] at hw
    rcases hw with hw | hw | hw | hw
    · rw [if_pos (o3sLeft_lastBad_of_exceptional firstIn inputsL hf hl hw)]
      omega
    · rw [if_pos ((o3sG9_exceptional_iff firstIn inputsL mid hf hl).mp hw)]
      omega
    · rw [o3sLeftEnd_add_G9 firstIn inputsL mid hf hl] at hw
      rw [if_pos (mem_o3sRightBadList Q _ inputsR _ (Or.inl hw))]
      omega
    · rw [o3sSplitEnd, o3sLeftEnd_add_G9 firstIn inputsL mid hf hl] at hw
      rw [if_pos (mem_o3sRightBadList Q _ inputsR _ (Or.inr hw))]
      omega
  · rw [if_neg hb]
    omega

/-! ## 8. The count (design §4.4) -/

theorem o3c_sum_const {α : Type} (xs : List α) (c : ℕ) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    ring

theorem o3c_sum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℕ) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    rw [o3c_sum_const]
    simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, ← List.sum_map_add]

theorem o3c_list_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

/-- Sums over the well-formed 16-bit words of a function of their value are sums over `v < 2^16`. -/
theorem o3c_mid_sum (h : ℕ → ℕ) :
    ((fourierOutcomes 16).map (fun mid => h (boolWordToNat mid))).sum =
      ((List.range (2 ^ 16)).map h).sum := by
  have h3 := ((fourierOutcomes_map_boolWordToNat_perm 16).map h).sum_eq
  simp only [List.map_map, Function.comp_def] at h3
  exact h3

/-- Splitting a range into blocks: `Σ_{i < b·a} f i = Σ_{q < a} Σ_{r < b} f (b·q + r)`. -/
theorem o3c_sum_range_mul (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (b * a), f i = ∑ q ∈ Finset.range a, ∑ r ∈ Finset.range b, f (b * q + r) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

set_option exponentiation.threshold 300 in
/-- At most `513·k` full left values `X_L < 2^265` end on one of `k` given points. -/
theorem o3s_endPoint_count_le (S : List Point) :
    ∑ XL ∈ Finset.range (2 ^ 265),
      (if (2 * (XL : ℤ) + 1 - 2 ^ 265) • b1H ∈ S then 1 else 0) ≤ 513 * S.length := by
  induction S with
  | nil => simp
  | cons T S ih =>
    have hle : ∀ XL ∈ Finset.range (2 ^ 265),
        (if (2 * (XL : ℤ) + 1 - 2 ^ 265) • b1H ∈ T :: S then 1 else 0) ≤
          (if (2 * (XL : ℤ) + 1 - 2 ^ 265) • b1H = T then 1 else 0) +
          (if (2 * (XL : ℤ) + 1 - 2 ^ 265) • b1H ∈ S then 1 else 0) := by
      intro XL _
      by_cases h1 : (2 * (XL : ℤ) + 1 - 2 ^ 265) • b1H = T
      · rw [if_pos (List.mem_cons.mpr (Or.inl h1)), if_pos h1]
        omega
      · by_cases h2 : (2 * (XL : ℤ) + 1 - 2 ^ 265) • b1H ∈ S
        · rw [if_pos (List.mem_cons_of_mem _ h2), if_neg h1, if_pos h2]
        · rw [if_neg (fun h => (List.mem_cons.mp h).elim h1 h2), if_neg h1, if_neg h2]
    calc _ ≤ _ := Finset.sum_le_sum hle
      _ = _ := Finset.sum_add_distrib
      _ ≤ 513 + 513 * S.length := by
          apply add_le_add _ ih
          rw [← Finset.card_filter]
          exact o3s_endPoint_fiber_card T
      _ = 513 * (T :: S).length := by
          simp only [List.length_cons]
          ring

set_option exponentiation.threshold 300 in
/-- **The right walk, per right word** (design §4.3): summed over the split digit `v` and the
256-bit left value `X`, at most `2^7·513·56` pairs start O3s's right walk on a bad point. -/
theorem o3sRight_count_le (Q : Point) (inputsR : List (List Bool)) :
    ((fourierOutcomes 16).map (fun mid => ((List.range (2 ^ 256)).map (fun X =>
      if (2 * ((2 ^ 9 * X + o3sMidLeft mid : ℕ) : ℤ) + 1 - 2 ^ 265) • b1H ∈
        o3sRightBadList Q (o3sMidRight mid) inputsR then 1 else 0)).sum)).sum ≤ 2 ^ 7 * (513 * 56) := by
  set F : ℕ → ℕ → ℕ := fun XL vR =>
    if (2 * (XL : ℤ) + 1 - 2 ^ 265) • b1H ∈ o3sRightBadList Q vR inputsR then 1 else 0 with hF
  have h1 : ((fourierOutcomes 16).map (fun mid => ((List.range (2 ^ 256)).map (fun X =>
      if (2 * ((2 ^ 9 * X + o3sMidLeft mid : ℕ) : ℤ) + 1 - 2 ^ 265) • b1H ∈
        o3sRightBadList Q (o3sMidRight mid) inputsR then 1 else 0)).sum)).sum =
      ∑ v ∈ Finset.range (128 * 512), ∑ X ∈ Finset.range (2 ^ 256), F (2 ^ 9 * X + v / 128) (v % 128) := by
    change ((fourierOutcomes 16).map (fun mid => ((List.range (2 ^ 256)).map (fun X =>
      F (2 ^ 9 * X + boolWordToNat mid / 128) (boolWordToNat mid % 128))).sum)).sum = _
    rw [o3c_mid_sum (fun v => ((List.range (2 ^ 256)).map (fun X => F (2 ^ 9 * X + v / 128) (v % 128))).sum),
      o3c_list_sum_range, show (2 : ℕ) ^ 16 = 128 * 512 by norm_num]
    apply Finset.sum_congr rfl
    intro v _
    rw [o3c_list_sum_range]
  have h2 : ∑ v ∈ Finset.range (128 * 512), ∑ X ∈ Finset.range (2 ^ 256), F (2 ^ 9 * X + v / 128) (v % 128) =
      ∑ vR ∈ Finset.range 128, ∑ XL ∈ Finset.range (2 ^ 265), F XL vR := by
    rw [o3c_sum_range_mul 512 128, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro vR hvR
    rw [Finset.mem_range] at hvR
    rw [show (2 : ℕ) ^ 265 = 2 ^ 9 * 2 ^ 256 by rw [← pow_add], o3c_sum_range_mul (2 ^ 256) (2 ^ 9),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro vL _
    rw [show (128 * vL + vR) / 128 = vL by omega, show (128 * vL + vR) % 128 = vR by omega]
  rw [h1, h2]
  calc ∑ vR ∈ Finset.range 128, ∑ XL ∈ Finset.range (2 ^ 265), F XL vR
      ≤ ∑ vR ∈ Finset.range 128, 513 * 56 := by
        apply Finset.sum_le_sum
        intro vR _
        calc _ ≤ 513 * (o3sRightBadList Q vR inputsR).length := o3s_endPoint_count_le _
          _ ≤ 513 * 56 := Nat.mul_le_mul_left _ (o3sRightBadList_length_le Q vR inputsR)
    _ = 2 ^ 7 * (513 * 56) := by rw [Finset.sum_const, Finset.card_range]; rfl

/-- Moving the well-formed left words innermost: they become `X < 2^256` (R21's `b1_leftWords_sum`). -/
theorem o3c_leftWords_swap {β : Type} (ys : List β) (g : ℕ → β → ℕ) :
    ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
      (ys.map (fun y => g (b1LeftValue firstIn inputsL) y)).sum)).sum)).sum =
    (ys.map (fun y => ((List.range (2 ^ 256)).map (fun X => g X y)).sum)).sum := by
  rw [← List.map_congr_left (fun y _ => b1_leftWords_sum (fun X => g X y))]
  rw [← o3c_sum_comm (fourierOutcomes 16) ys (fun firstIn y => ((axisInputWords 15).map
    (fun inputsL => g (b1LeftValue firstIn inputsL) y)).sum)]
  congr 1
  apply List.map_congr_left
  intro firstIn _
  exact o3c_sum_comm (axisInputWords 15) ys (fun inputsL y => g (b1LeftValue firstIn inputsL) y)

set_option exponentiation.threshold 300 in
/-- **B1.9d, the count** (design §4.4, review-B1.9 "Independent derivation"): for every `Q`, at most
`2^215·(2^27 + 2^12 + 56·513)` of the `2^480` well-formed words are bad, i.e.
`2^265·ε ≤ 2^27 + 2^12 + 56·513`. -/
theorem o3sBadCount_le (Q : Point) :
    o3sBadCount Q ≤ 2 ^ 215 * (2 ^ 27 + 2 ^ 12 + 56 * 513) := by
  set LZ : ℕ → ℕ := fun X => if b1LeftZeroBad X then 1 else 0 with hLZ
  set G9 : ℕ → ℕ → ℕ := fun X vL => if o3sG9Bad X vL then 1 else 0 with hG9
  set RW : List Bool → List (List Bool) → ℕ → ℕ := fun mid inputsR X =>
    if (2 * ((2 ^ 9 * X + o3sMidLeft mid : ℕ) : ℤ) + 1 - 2 ^ 265) • b1H ∈
      o3sRightBadList Q (o3sMidRight mid) inputsR then 1 else 0 with hRW
  set T1 := ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
      ((fourierOutcomes 16).map (fun mid => ((axisInputWords 13).map (fun inputsR =>
        LZ (b1LeftValue firstIn inputsL))).sum)).sum)).sum)).sum with hT1def
  set T2 := ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
      ((fourierOutcomes 16).map (fun mid => ((axisInputWords 13).map (fun inputsR =>
        G9 (b1LeftValue firstIn inputsL) (o3sMidLeft mid))).sum)).sum)).sum)).sum with hT2def
  set T3 := ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
      ((fourierOutcomes 16).map (fun mid => ((axisInputWords 13).map (fun inputsR =>
        RW mid inputsR (b1LeftValue firstIn inputsL))).sum)).sum)).sum)).sum with hT3def
  have hstep1 : o3sBadCount Q ≤ T1 + T2 + T3 := by
    have h : o3sBadCount Q ≤
        ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 15).map (fun inputsL =>
          ((fourierOutcomes 16).map (fun mid => ((axisInputWords 13).map (fun inputsR =>
            LZ (b1LeftValue firstIn inputsL) + G9 (b1LeftValue firstIn inputsL) (o3sMidLeft mid) +
              RW mid inputsR (b1LeftValue firstIn inputsL))).sum)).sum)).sum)).sum := by
      unfold o3sBadCount
      apply List.sum_le_sum; intro firstIn hf
      apply List.sum_le_sum; intro inputsL hl
      apply List.sum_le_sum; intro mid hm
      apply List.sum_le_sum; intro inputsR hr
      exact o3sBad_le_split Q firstIn inputsL mid inputsR hf hl hm hr
    refine h.trans (le_of_eq ?_)
    simp only [List.sum_map_add, hT1def, hT2def, hT3def]
  have hT1 : T1 ≤ 2 ^ 16 * (2 ^ (16 * 13) * (4 * 65536)) := by
    have e : T1 = ((List.range (2 ^ 256)).map (fun X => 2 ^ 16 * (2 ^ (16 * 13) * LZ X))).sum := by
      rw [← b1_leftWords_sum]
      apply congrArg List.sum; apply List.map_congr_left; intro firstIn _
      apply congrArg List.sum; apply List.map_congr_left; intro inputsL _
      rw [o3c_sum_const, o3c_sum_const, axisInputWords_length, fourierOutcomes_length]
    rw [e, List.sum_map_mul_left, List.sum_map_mul_left, hLZ, b1c_list_range_count]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b1LeftZeroBad_card)
  have hT2 : T2 ≤ 2 ^ 16 * (2 ^ (16 * 13) * 8) := by
    calc T2 = ((fourierOutcomes 16).map (fun mid => ((List.range (2 ^ 256)).map (fun X =>
          ((axisInputWords 13).map (fun _ => G9 X (o3sMidLeft mid))).sum)).sum)).sum :=
          o3c_leftWords_swap (fourierOutcomes 16)
            (fun X mid => ((axisInputWords 13).map (fun _ => G9 X (o3sMidLeft mid))).sum)
      _ ≤ ((fourierOutcomes 16).map (fun _ => 2 ^ (16 * 13) * 8)).sum := by
          apply List.sum_le_sum
          intro mid _
          simp only [o3c_sum_const, axisInputWords_length]
          rw [List.sum_map_mul_left, hG9, b1c_list_range_count]
          exact Nat.mul_le_mul_left _ (o3sG9Bad_card_le _)
      _ = 2 ^ 16 * (2 ^ (16 * 13) * 8) := by rw [o3c_sum_const, fourierOutcomes_length]
  have hT3 : T3 ≤ 2 ^ (16 * 13) * (2 ^ 7 * (513 * 56)) := by
    calc T3 = ((fourierOutcomes 16).map (fun mid => ((List.range (2 ^ 256)).map (fun X =>
          ((axisInputWords 13).map (fun inputsR => RW mid inputsR X)).sum)).sum)).sum :=
          o3c_leftWords_swap (fourierOutcomes 16)
            (fun X mid => ((axisInputWords 13).map (fun inputsR => RW mid inputsR X)).sum)
      _ = ((axisInputWords 13).map (fun inputsR => ((fourierOutcomes 16).map (fun mid =>
            ((List.range (2 ^ 256)).map (fun X => RW mid inputsR X)).sum)).sum)).sum := by
          rw [← o3c_sum_comm (fourierOutcomes 16) (axisInputWords 13)]
          apply congrArg List.sum; apply List.map_congr_left; intro mid _
          exact o3c_sum_comm (List.range (2 ^ 256)) (axisInputWords 13) (fun X inputsR => RW mid inputsR X)
      _ ≤ ((axisInputWords 13).map (fun _ => 2 ^ 7 * (513 * 56))).sum := by
          apply List.sum_le_sum
          intro inputsR _
          exact o3sRight_count_le Q inputsR
      _ = 2 ^ (16 * 13) * (2 ^ 7 * (513 * 56)) := by rw [o3c_sum_const, axisInputWords_length]
  calc o3sBadCount Q ≤ T1 + T2 + T3 := hstep1
    _ ≤ 2 ^ 16 * (2 ^ (16 * 13) * (4 * 65536)) + 2 ^ 16 * (2 ^ (16 * 13) * 8) +
        2 ^ (16 * 13) * (2 ^ 7 * (513 * 56)) := add_le_add (add_le_add hT1 hT2) hT3
    _ = 2 ^ 215 * (2 ^ 27 + 2 ^ 12 + 56 * 513) := by norm_num

/-- **B1.9d, the every-Q form**: O3s's four-point count bound holds for every `Q`. -/
theorem o3sBadCountBound_holds (Q : Point) : O3sBadCountBound Q := by
  unfold O3sBadCountBound
  calc o3sBadCount Q ≤ 2 ^ 215 * (2 ^ 27 + 2 ^ 12 + 56 * 513) := o3sBadCount_le Q
    _ ≤ 2 ^ 243 := by norm_num

/-! ## 9. The operational count: eligible keys and the zero key (review-B1.9) -/

theorem o3c_mem_zipWith {α β : Type} (f : α → β → Point) :
    ∀ (l : List α) (l' : List β) (C : Point), C ∈ List.zipWith f l l' → ∃ a ∈ l, ∃ b ∈ l', C = f a b
  | [], _, C, hC => by simp at hC
  | _ :: _, [], C, hC => by simp at hC
  | a :: l, b :: l', C, hC => by
      rw [List.zipWith_cons_cons, List.mem_cons] at hC
      rcases hC with rfl | hC
      · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
      · obtain ⟨a', ha', b', hb', he⟩ := o3c_mem_zipWith f l l' C hC
        exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_cons_of_mem _ hb', he⟩

/-- An odd multiple `z·B` with `|z| < 2^16` of a point `B` of order `order` is not `0`. -/
theorem o3c_zsmul_ne_zero (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (z : ℤ)
    (hz : z % 2 = 1) (hzb : |z| < 2 ^ 16) : z • B ≠ 0 := by
  rw [Ne, zsmul_eq_zero_iff_order_dvd B hB hB0]
  apply b1c_not_dvd
  · omega
  · rw [b1c_order_int]
    exact lt_trans hzb (by norm_num)

theorem o3c_two_pow_nsmul_order (B : Point) (hB : order • B = 0) (k : ℕ) :
    order • ((2 ^ k : ℕ) • B) = 0 := by
  rw [smul_comm, hB, nsmul_zero]

theorem o3c_two_pow_nsmul_ne_zero (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (k : ℕ) :
    (2 ^ k : ℕ) • B ≠ 0 :=
  fun h => hB0 (o3c_nsmul_eq_zero_of_coprime _ (o3c_coprime_two_pow k) B hB h)

theorem o3c_halfPoint_order (Q : Point) (hQ : order • Q = 0) :
    order • signedWindowHalfPoint Q order = 0 := by
  unfold signedWindowHalfPoint
  rw [smul_comm, hQ, nsmul_zero]

theorem o3c_halfPoint_ne_zero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    signedWindowHalfPoint Q order ≠ 0 := by
  have h := oddWindowPoint_ne_zero Q hn hQ 0 0
  simpa [oddWindowPoint] using h

theorem o3c_signedTableOdd_odd (half v : ℕ) : signedTableOdd half v % 2 = 1 := by
  rw [signedTableOdd_value]
  omega

theorem o3c_signedTableOdd_abs (half v : ℕ) (hv : v < 2 * half) (hh : half ≤ 32768) :
    |signedTableOdd half v| < 2 ^ 16 := by
  rw [signedTableOdd_value, abs_lt]
  constructor <;> push_cast <;> omega

/-- For an eligible key, R0's window addends are never `0` (both the G and the Q windows). -/
theorem o3c_windowDigitPoint_ne_zero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : OddWindow) (digit : ℕ) (hd : digit < 65536) : windowDigitPoint Q w digit ≠ 0 := by
  have ho := o3c_signedTableOdd_odd 32768 digit
  have ha := o3c_signedTableOdd_abs 32768 digit (by omega) le_rfl
  cases w with
  | left j =>
    exact o3c_zsmul_ne_zero _ (o3c_two_pow_nsmul_order _ b1H_order _)
      (o3c_two_pow_nsmul_ne_zero _ b1H_order b1H_ne_zero _) _ ho ha
  | right j =>
    exact o3c_zsmul_ne_zero _ (o3c_two_pow_nsmul_order _ (o3c_halfPoint_order Q hQ) _)
      (o3c_two_pow_nsmul_ne_zero _ (o3c_halfPoint_order Q hQ)
        (o3c_halfPoint_ne_zero Q hQ hn) _) _ ho ha

/-- **For an eligible key no addend of O3s's walk is `0`** on a well-formed word. -/
theorem o3sAddends_ne_zero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (inputsL : List (List Bool)) (mid : List Bool) (inputsR : List (List Bool))
    (hl : inputsL ∈ axisInputWords 15) (hm : mid ∈ fourierOutcomes 16)
    (hr : inputsR ∈ axisInputWords 13) :
    ∀ C ∈ o3sAddends Q inputsL mid inputsR, C ≠ 0 := by
  have hl' := ((axisInputWords_mem 15 inputsL).mp hl).2
  have hr' := ((axisInputWords_mem 13 inputsR).mp hr).2
  have hm' : boolWordToNat mid < 65536 := b1_word_lt mid ((fourierOutcomes_mem 16 mid).mp hm)
  intro C hC
  simp only [o3sAddends, List.mem_append, List.mem_cons] at hC
  rcases hC with hC | hC | hC | hC
  · obtain ⟨w, _, x, hx, rfl⟩ := o3c_mem_zipWith _ _ _ C hC
    have hG := o3c_windowDigitPoint_ne_zero G generator_nsmul_eq_zero G_ne_zero w (boolWordToNat x)
      (b1_word_lt x (hl' x hx))
    exact fun h => hG (o3c_nsmul_eq_zero_of_coprime _ (o3c_coprime_two_pow 9) _
      (o3c_windowDigitPoint_G_order w _) h)
  · subst hC
    exact o3c_zsmul_ne_zero _ b1H_order b1H_ne_zero _ (o3c_signedTableOdd_odd 256 _)
      (o3c_signedTableOdd_abs 256 _ (by unfold o3sMidLeft; omega) (by norm_num))
  · subst hC
    exact o3c_zsmul_ne_zero _ (o3c_two_pow_nsmul_order _ (o3c_halfPoint_order Q hQ) _)
      (o3c_two_pow_nsmul_ne_zero _ (o3c_halfPoint_order Q hQ)
        (o3c_halfPoint_ne_zero Q hQ hn) _) _ (o3c_signedTableOdd_odd 64 _)
      (o3c_signedTableOdd_abs 64 _ (by unfold o3sMidRight; omega) (by norm_num))
  · obtain ⟨w, _, x, hx, rfl⟩ := o3c_mem_zipWith _ _ _ C hC
    exact o3c_windowDigitPoint_ne_zero Q hQ hn w _ (b1_word_lt x (hr' x hx))

/-- O3s's operational bad words: bad words (the four-point list) and words with a zero addend,
which B1's correction-free window cannot add exactly (review-B1.9, "Zero key"). -/
def O3sOpBadWord (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool)
    (inputsR : List (List Bool)) : Prop :=
  O3sBadWord Q firstIn inputsL mid inputsR ∨ (0 : Point) ∈ o3sAddends Q inputsL mid inputsR

def o3sOpBad (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool)
    (inputsR : List (List Bool)) : Bool := by
  classical
  exact decide (O3sOpBadWord Q firstIn inputsL mid inputsR)

theorem o3sOpBad_eq_true_iff (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (mid : List Bool) (inputsR : List (List Bool)) :
    o3sOpBad Q firstIn inputsL mid inputsR = true ↔ O3sOpBadWord Q firstIn inputsL mid inputsR := by
  unfold o3sOpBad
  exact decide_eq_true_iff

theorem o3sOpBad_eq_false_iff (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (mid : List Bool) (inputsR : List (List Bool)) :
    o3sOpBad Q firstIn inputsL mid inputsR = false ↔
      ¬ O3sOpBadWord Q firstIn inputsL mid inputsR := by
  unfold o3sOpBad
  exact decide_eq_false_iff_not

def o3sOpBadCount (Q : Point) : ℕ :=
  ((fourierOutcomes 16).map (fun firstIn =>
    ((axisInputWords 15).map (fun inputsL =>
      ((fourierOutcomes 16).map (fun mid =>
        ((axisInputWords 13).map (fun inputsR =>
          if o3sOpBad Q firstIn inputsL mid inputsR then 1 else 0)).sum)).sum)).sum)).sum

def O3sOpBadCountBound (Q : Point) : Prop := o3sOpBadCount Q ≤ 2 ^ 243

/-- For an eligible key the operational and the four-point bad words coincide. -/
theorem o3sOpBad_eq_of_eligible (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool) (inputsR : List (List Bool)) :
    o3sOpBad Q firstIn inputsL mid inputsR = o3sBad Q firstIn inputsL mid inputsR := by
  have h : O3sOpBadWord Q firstIn inputsL mid inputsR ↔ O3sBadWord Q firstIn inputsL mid inputsR := by
    constructor
    · rintro (h | h)
      · exact h
      · by_contra hb
        simp only [O3sBadWord, not_or, not_not] at hb
        obtain ⟨⟨_, hl, hm, hr⟩, _⟩ := hb
        exact o3sAddends_ne_zero Q hQ hn inputsL mid inputsR hl hm hr 0 h rfl
    · exact Or.inl
  cases hb : o3sBad Q firstIn inputsL mid inputsR
  · rw [o3sOpBad_eq_false_iff, h, ← o3sBad_eq_false_iff]
    exact hb
  · rw [o3sOpBad_eq_true_iff, h, ← o3sBad_eq_true_iff]
    exact hb

theorem o3sOpBadCount_eq_of_eligible (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    o3sOpBadCount Q = o3sBadCount Q := by
  unfold o3sOpBadCount o3sBadCount
  simp only [o3sOpBad_eq_of_eligible Q hQ hn]

/-- **B1.9d, the operational count** for eligible keys (`Q ≠ 0`, `order • Q = 0`). -/
theorem o3sOpBadCount_le (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    o3sOpBadCount Q ≤ 2 ^ 215 * (2 ^ 27 + 2 ^ 12 + 56 * 513) := by
  rw [o3sOpBadCount_eq_of_eligible Q hQ hn]
  exact o3sBadCount_le Q

theorem o3sOpBadCountBound_holds (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    O3sOpBadCountBound Q := by
  unfold O3sOpBadCountBound
  rw [o3sOpBadCount_eq_of_eligible Q hQ hn]
  exact o3sBadCountBound_holds Q

/-- **B1.9d, the operational count for the challenge's eligible keys** `Q ≠ 0`, `Q = d • G`
(`Contract.lean`'s success clause). -/
theorem o3sOpBadCountBound_of_eligible (Q : Point) (d : ℕ) (hn : Q ≠ 0) (hd : Q = d • G) :
    O3sOpBadCountBound Q := by
  apply o3sOpBadCountBound_holds Q _ hn
  rw [hd, smul_comm, generator_nsmul_eq_zero, nsmul_zero]

/-- **At `Q = O` every word is operationally bad**: the 7-bit addend `odd₇(v_R)·2^208·h·O` is `0`. -/
theorem o3sOpBadWord_zero (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool)
    (inputsR : List (List Bool)) : O3sOpBadWord 0 firstIn inputsL mid inputsR := by
  right
  have h0 : o3sQ7Point 0 (o3sMidRight mid) = 0 := by
    simp only [o3sQ7Point, signedWindowHalfPoint, nsmul_zero, zsmul_zero]
  rw [o3sAddends, h0]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

set_option exponentiation.threshold 500 in
theorem o3sOpBadCount_zero : o3sOpBadCount 0 = 2 ^ 480 := by
  have h1 : ∀ firstIn inputsL mid inputsR, o3sOpBad 0 firstIn inputsL mid inputsR = true :=
    fun firstIn inputsL mid inputsR => (o3sOpBad_eq_true_iff _ _ _ _ _).mpr
      (o3sOpBadWord_zero firstIn inputsL mid inputsR)
  unfold o3sOpBadCount
  simp only [h1, if_true, o3c_sum_const, fourierOutcomes_length, axisInputWords_length]
  norm_num

theorem not_o3sOpBadCountBound_zero : ¬ O3sOpBadCountBound 0 := by
  unfold O3sOpBadCountBound
  rw [o3sOpBadCount_zero, Nat.pow_le_pow_iff_right (by norm_num)]
  omega

/-! ## 10. Non-vacuity and the loss form for B1.9e -/

set_option exponentiation.threshold 500 in
/-- Non-vacuity: for every `Q`, some well-formed word is good (at most `2^243` of `2^480` are bad). -/
theorem o3s_exists_good_word (Q : Point) :
    ∃ firstIn ∈ fourierOutcomes 16, ∃ inputsL ∈ axisInputWords 15, ∃ mid ∈ fourierOutcomes 16,
      ∃ inputsR ∈ axisInputWords 13, o3sBad Q firstIn inputsL mid inputsR = false := by
  by_contra hall
  push_neg at hall
  have hsum : o3sBadCount Q = 2 ^ 480 := by
    unfold o3sBadCount
    have h1 : ∀ firstIn ∈ fourierOutcomes 16, ∀ inputsL ∈ axisInputWords 15,
        ∀ mid ∈ fourierOutcomes 16, ∀ inputsR ∈ axisInputWords 13,
          (if o3sBad Q firstIn inputsL mid inputsR then 1 else 0) = 1 := by
      intro firstIn hf inputsL hl mid hm inputsR hr
      rw [if_pos (Bool.not_eq_false _ ▸ hall firstIn hf inputsL hl mid hm inputsR hr)]
    rw [List.map_congr_left (fun firstIn hf => congrArg List.sum (List.map_congr_left
      (fun inputsL hl => congrArg List.sum (List.map_congr_left (fun mid hm =>
        congrArg List.sum (List.map_congr_left (fun inputsR hr =>
          h1 firstIn hf inputsL hl mid hm inputsR hr)))))))]
    simp only [o3c_sum_const, fourierOutcomes_length, axisInputWords_length]
    norm_num
  have hc := o3sBadCountBound_holds Q
  unfold O3sBadCountBound at hc
  rw [hsum, Nat.pow_le_pow_iff_right (by norm_num)] at hc
  omega

/-- Non-vacuity of the operational form: for an eligible key some well-formed word is
operationally good. -/
theorem o3s_exists_opGood_word (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ∃ firstIn ∈ fourierOutcomes 16, ∃ inputsL ∈ axisInputWords 15, ∃ mid ∈ fourierOutcomes 16,
      ∃ inputsR ∈ axisInputWords 13, o3sOpBad Q firstIn inputsL mid inputsR = false := by
  obtain ⟨firstIn, hf, inputsL, hl, mid, hm, inputsR, hr, hb⟩ := o3s_exists_good_word Q
  exact ⟨firstIn, hf, inputsL, hl, mid, hm, inputsR, hr, by rw [o3sOpBad_eq_of_eligible Q hQ hn]; exact hb⟩

/-- The 9-bit condition is not vacuous: at `X = (2^256 − order − 1)/2` the left end point is `0`. -/
theorem o3sG9Bad_witness : o3sG9Bad ((2 ^ 256 - order - 1) / 2) 0 := by
  refine ⟨0, by simp, ?_⟩
  norm_num [order]

/-- The eligible-key hypotheses are satisfiable: the generator (`d = 1`). -/
theorem o3sOpBadCountBound_generator : O3sOpBadCountBound G :=
  o3sOpBadCountBound_of_eligible G 1 G_ne_zero (one_nsmul G).symm

/-- The count in the form B1.9e uses (R20's `b1Round_delta_le_of_count` pattern): with Parseval's
`2^-480` per word and the squared distance `≤ 2` of two basis kets, `2·2^-480·#bad ≤ 2^-236`. -/
theorem o3sBadCount_loss_le (Q : Point) :
    2 * ((1:ℝ)/2) ^ 480 * (o3sBadCount Q : ℝ) ≤ ((1:ℝ)/2) ^ 236 := by
  have hc : (o3sBadCount Q : ℝ) ≤ 2 ^ 243 := by exact_mod_cast o3sBadCountBound_holds Q
  calc 2 * ((1:ℝ)/2) ^ 480 * (o3sBadCount Q : ℝ) ≤ 2 * ((1:ℝ)/2) ^ 480 * 2 ^ 243 := by gcongr
    _ = ((1:ℝ)/2) ^ 236 := by
        rw [show 480 = 236 + 244 by norm_num, pow_add]
        have h2 : ((1:ℝ)/2) ^ 244 * 2 ^ 244 = 1 := by rw [← mul_pow]; norm_num
        calc 2 * (((1:ℝ)/2) ^ 236 * ((1:ℝ)/2) ^ 244) * 2 ^ 243
            = ((1:ℝ)/2) ^ 236 * (((1:ℝ)/2) ^ 244 * 2 ^ 244) := by ring
          _ = ((1:ℝ)/2) ^ 236 := by rw [h2, mul_one]

theorem o3sOpBadCount_loss_le (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    2 * ((1:ℝ)/2) ^ 480 * (o3sOpBadCount Q : ℝ) ≤ ((1:ℝ)/2) ^ 236 := by
  rw [o3sOpBadCount_eq_of_eligible Q hQ hn]
  exact o3sBadCount_loss_le Q

/-! ## 11. Interface for B1.9b and B1.9e -/

/-- O3s's first point is the Q-free signed first row on the key `2^249·G`. -/
theorem o3sFirstPoint_eq_table (firstIn : List Bool) :
    o3sFirstPoint firstIn = firstWindowTable 0 ((2 ^ 249) • G) (boolWordToNat firstIn) := by
  have hP : order • ((2 ^ 249) • G) = 0 := by
    rw [smul_comm, generator_nsmul_eq_zero, nsmul_zero]
  have h := signedTable16_point ((2 ^ 249) • G) order (boolWordToNat firstIn)
    (by decide +kernel) hP
  have hh : signedWindowHalfPoint ((2 ^ 249) • G) order = (2 ^ 249) • b1H := signedWindowHalfPoint_nsmul _ _
  unfold firstWindowTable
  rw [zero_add, ← h, sub_add_cancel, hh, o3sFirstPoint_eq]
  norm_num

/-- The end point of O3s's exact walk. -/
def o3sWalkEnd (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool)) (mid : List Bool)
    (inputsR : List (List Bool)) : Point :=
  addendWalkEnd (o3sAddends Q inputsL mid inputsR) (o3sFirstPoint firstIn)

set_option exponentiation.threshold 300 in
/-- **The exact walk ends at A3's scalars** (design §3, "Scalars"): `(2·X_L + 1 − 2^265)·H +
(2·Y + 1 − 2^215)·h·Q`, with the 265-bit left value `X_L = 2^9·X + v_L` and the 215-bit right value
`Y = 2^208·v_R + W` (`W` the 208-bit value of the 13 right digits, most significant first). -/
theorem o3sWalkEnd_eq (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (mid : List Bool) (inputsR : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 15)
    (hr : inputsR ∈ axisInputWords 13) :
    o3sWalkEnd Q firstIn inputsL mid inputsR =
      (2 * ((2 ^ 9 * b1LeftValue firstIn inputsL + o3sMidLeft mid : ℕ) : ℤ) + 1 - 2 ^ 265) • b1H +
      (2 * ((2 ^ 208 * o3sMidRight mid + boolWordToNat (inputScalarWord inputsR) : ℕ) : ℤ) + 1 -
        2 ^ 215) • signedWindowHalfPoint Q order := by
  obtain ⟨hlen, hbits⟩ := (axisInputWords_mem 13 inputsR).mp hr
  unfold o3sWalkEnd o3sAddends
  rw [addendWalkEnd_append]
  simp only [addendWalkEnd]
  rw [o3sRightAddends, ← axisInputEnd_eq_addendWalkEnd,
    axisInputEnd_weighted Q Q _ (descendingLabelWeights_map Q Q rightOddIndices (right_labels_weights Q))
      inputsR (by simp [hlen, rightOddIndices_length]),
    ← o3sLeftEnd, o3sLeftEnd_add_G9 firstIn inputsL mid hf hl, add_assoc]
  congr 1
  rw [o3sQ7Point, inputScalarWord_value inputsR hbits, descendingOddValue_eq, List.length_map, hlen,
    show ((2 ^ 208 : ℕ) • signedWindowHalfPoint Q order) =
      ((2 ^ 208 : ℕ) : ℤ) • signedWindowHalfPoint Q order from (natCast_zsmul _ _).symm,
    ← mul_smul, ← add_zsmul, signedTableOdd_value]
  congr 1
  push_cast
  ring

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
