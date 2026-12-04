import ShorECDLP.Submission.«2607_13816».Challenge.O3sCount
import ShorECDLP.Submission.«2607_13816».Challenge.A3FirstWindow
import ShorECDLP.Submission.«2607_13816».Challenge.A3Axis

/-!
# B1.10d: O3b's O rows and bad-word counts

Layout O3b (`research/notes/B1.10-o3b.md` §1) is A3's one-round layout O3 (R7's table, R8's mixed
first window) with B1's correction-free windows. A B1 window is exact off the exceptional points of
its step, so B1.10's success proof needs the number of input words whose **exact walk** meets one.
This file counts them. It concerns points and scalars only; it uses no program (R27's pattern).

## The word and the walk

A word is `(firstIn, inputsL, inputsR)`, each digit a little-endian `List Bool` read by
`boolWordToNat`; the sums of `o3bcBadCount` run over these three lists in this order:
- `firstIn ∈ fourierOutcomes 16`: the first digit `v` (bank 855–870); `v / 128` is the left 9-bit
  digit and `v % 128` the right 7-bit digit of A3's mixed first window;
- `inputsL ∈ axisInputWords 16`: A3's 16 left additions in program order, left 15, then 14, …, 0;
  `X = o3bcLeftValue inputsL < 2^256` is their value, left 15's digit most significant;
- `inputsR ∈ axisInputWords 13`: R0's right additions 12, …, 0.

The walk starts at A3's first point `a3FirstTable Q v = odd₉(v/128)·2^256·H + odd₇(v%128)·2^208·h·Q`
(`o3bcFirstPoint`; `H = h·G`, `h = (order+1)/2`) and adds, in program order, the addend of each A3
addition window `W`: R0's template window under the window's key, `windowDigitPoint (W.key Q)
W.template` (`o3bcAddend`). Left 15 is R0's right window 0 under `a3Left15Key = 2^240·G`; the other
left windows are R0's, so the 16 left addends are `o₁₆(x_j)·65536^j·H` (`o3bcLeftAddends_eq`, level
form `o3bcLevelAddends`). The right addends are R0's `o₁₆(y_j)·2^(16j)·h·Q`. A step from `P` with
addend `C` is exceptional when `P ∈ {0, C, −C, −(C + C)}` (`fig14ExceptionalPoints`).

A first digit is an **O row** when the first window loads `O` (`O3bcORow`). Those words keep the
infinity bit (B1.10c) and are counted apart; `O3bcBadWord` counts the words **outside the O rows**
whose walk is exceptional (and the malformed words, as R20's `B1BadWord`).

## Results

- **(1) O rows** (note §5.1): `o3bcORow_card`, `o3bcORowCount_le`: at most 128 of the 2^16 first
  digits load `O`, for every key (no hypothesis on `Q`); the mass is `≤ 2^-9`
  (`o3bcORowCount_mass_le`). The bound is attained at `d₁ = −2^48` (`o3bcORowCount_zeroKey`).
- **(2a) Every key** (note §5.3's bound `2^-23`): `o3bcBadCount_le : o3bcBadCount Q ≤ 2^456 +
  30·2^448 + 104·2^224` and `o3bcBadCountBound_holds : o3bcBadCount Q ≤ 2^457`, for every `Q`; in
  particular for every key without an O row.
- **(2b) Keys `d • G` with an O row** (note §5.2's bound `2^-200`): `o3bcBadCount_le_of_oRow :
  o3bcBadCount Q ≤ 2^258 + 2^242 + 104·2^224` and `o3bcORowBadCountBound_holds : ≤ 2^280`.
- **Operational form** (zero addends bad, review-B1.9): `O3bcOpBadWord`, `o3bcOpBadCount`; equal to
  the four-point count for eligible keys (`o3bcOpBadCount_eq_of_eligible`), hence
  `o3bcOpBadCountBound_of_eligible` (`Q ≠ 0`, `Q = d • G`) and `o3bcOpORowBadCount_le`; at `Q = O`
  every word is operationally bad (`o3bcOpBadCount_zero`, `o3bc_not_opBadCountBound_zero`).
- **Non-vacuity**: the generator has no O row and is eligible (`o3bc_generator_no_oRow`,
  `o3bcOpBadCountBound_generator`); `d₁ • G` has an O row (`o3bc_oRow_witness`,
  `o3bcORowBadCountBound_witness`); a well-formed word off the O rows is good for every key
  (`o3bc_exists_good_word`).
- **For B1.10b, c, e, g**: the mass forms `o3bcBadCount_mass_le` (`2^-23`),
  `o3bcBadCount_mass_le_of_oRow` (`2^-200`) and their operational versions; `o3bcWalkExceptional_iff`
  (left walk, then R0's right walk in R20's `walkExceptional` form); `o3bcLeftEnd_eq`,
  `o3bcWalkEnd_eq`; `o3bc_good_word`; `o3bcAddends_ne_zero`; `o3bc_oRow_dichotomy` (B1.10g's case
  split). In the shape of B1.10b's input sums (R33's `o3bInSum`, same word lists and order):
  `o3bcBadCount_real`, `o3bcBadSum_loss_le` (`2·2^-480·Σ [¬ O row ∧ exceptional] ≤ 2·2^-23`),
  `o3bcBadSum_loss_le_of_oRow` (`≤ 2·2^-200`), `o3bcORowSum_mass_le` (`2^-16·Σ [O row] ≤ 2^-9`) and
  `o3bc_a3LeftInputEnd_eq` (A3's `a3InputEnd` is `addendWalkEnd` of `o3bcLeftAddends`) and `o3bcRightAddends_eq_a3`.

## The proofs

- **`e = 0` moves back one step** (`o3bc_walk_nz`): a step that starts at `0` follows a step that
  started at `−C`. So off the O rows a bad word meets a **nonzero** exceptional point
  (`O3bcNzWalk`) on the left walk, or a bad start of the right walk.
- **The pair lemma** (`o3bcPairSet_card`, note §5.3's two-solution argument): for any point `A`, at
  most two pairs `(y, x)` put `A + odd(y)·65536^(n+1)·B` on a nonzero exceptional point of
  `o₁₆(x)·65536^n·B`: one for `e = 1`, one for `e = −1`, two for `e = −2`, and `e = −2` excludes
  `e = ±1` by parity. With `half = 256` it bounds left 15 by `2·128` pairs (first digit, left-15
  digit) for every key (`o3bc_firstStep_le`: the key's part `odd₇·2^208·h·Q` is the fixed `A`); with
  `half = 2^15` it bounds each later left step by two pairs of consecutive digits
  (`o3bcNzTail_le`, `o3bcTailBound 15 = 30·2^224`).
- **The right walk** (`o3bc_right_count_le`): R21's `walkBadList` (at most 52 bad starts) and R21's
  2-to-1 end-point fibre `b1_endPoint_count_le`, for each first digit.
- **The valuation** (`o3bc_valuation_walk`, note §5.2): with an O row `(a*, b*)` at `Q = d • G`,
  `b*·P(v) = T·2^256·H` with `T = b*·odd₉ − a*·odd₇`, `0 < |T| < 2^17` off the O rows
  (`o3bc_oRow_scale`, `o3bc_oRow_T_ne_zero`). Along left 15..2 the scaled accumulator is
  `V·65536^(j+1)·H`, and `65536·V − e·b*·o ≠ 0` with no wrap: left additions 15..2 are never
  exceptional (`o3bc_oRow_high_not_exceptional`). Left 1 and left 0 cost at most `4·2^32` and
  `4·2^16` left values per first point (`o3bc_lowBits_card`: the low digits and the point fix `X`).

Compared with the note's paper proofs, the later left steps of §5.3 use the pair lemma for every
start point (`2^-31` per step, `≈ 2^-27.1` in all) instead of fixing the residue by `odd₇`, and left 1
and left 0 of §5.2 use the low-bits count (`2^-222` and `2^-238`) instead of the wrap index. Both
stay inside the brief's `2^-23` and `2^-200`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1

noncomputable section

attribute [local irreducible] fourierOutcomes axisInputWords
attribute [local instance 10] _root_.Classical.propDecidable

local instance o3bc_order_fact : Fact (Nat.Prime order) := ⟨order_prime⟩

/-! ## 1. O3b's exact walk on a 480-bit word -/

/-- O3b's addend for the addition window `W` (A3's grouping, B1's windows): R0's template window
`W.template` under the window's key `W.key Q` (`A3Table.lean`). -/
def o3bcAddend (Q : Point) (W : A3AddWindow) (digit : ℕ) : Point :=
  windowDigitPoint (W.key Q) W.template digit

/-- A3's 16 left addends in program order: left 15 (R0's right window 0 under `a3Left15Key`),
then R0's left 14, …, 0. -/
def o3bcLeftAddends (Q : Point) (inputsL : List (List Bool)) : List Point :=
  List.zipWith (fun W x => o3bcAddend Q W (boolWordToNat x)) a3LeftAdditionOrder inputsL

/-- R0's 13 right addends in program order (right 12, …, 0). -/
def o3bcRightAddends (Q : Point) (inputsR : List (List Bool)) : List Point :=
  List.zipWith (fun W x => o3bcAddend Q W (boolWordToNat x)) a3RightAdditionOrder inputsR

/-- The 29 addends of O3b's exact walk, in program order. -/
def o3bcAddends (Q : Point) (inputsL inputsR : List (List Bool)) : List Point :=
  o3bcLeftAddends Q inputsL ++ o3bcRightAddends Q inputsR

/-- The first point: A3's mixed first table at the first digit (R8). -/
def o3bcFirstPoint (Q : Point) (firstIn : List Bool) : Point := a3FirstTable Q (boolWordToNat firstIn)

/-- **O3b's exceptional event**: some step of the exact walk (A3's first point, then the 29
addends) starts on one of the four exceptional points of its addend. -/
def O3bcWalkExceptional (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) : Prop :=
  addendWalkExceptional (o3bcAddends Q inputsL inputsR) (o3bcFirstPoint Q firstIn)

/-- The first digit is an **O row** of the key: the first window loads the point at infinity. -/
def O3bcORow (Q : Point) (firstIn : List Bool) : Prop := o3bcFirstPoint Q firstIn = 0

/-! ## 2. The left walk in level form -/

/-- The level-`n` addend `o₁₆(x)·65536^n·B`. -/
def o3bcLevelAddend (B : Point) (n x : ℕ) : Point := signedTableOdd 32768 x • (65536 ^ n • B)

/-- Addends with descending levels: the head of a list of `k + 1` digits sits at level `k`. -/
def o3bcLevelAddends (B : Point) : List (List Bool) → List Point
  | [] => []
  | x :: xs => o3bcLevelAddend B xs.length (boolWordToNat x) :: o3bcLevelAddends B xs

theorem o3bc_zipWith_levelAddends (Q P : Point) :
    ∀ (windows : List OddWindow) (inputs : List (List Bool)), DescendingLabelWeights Q P windows →
      inputs.length = windows.length →
      List.zipWith (fun w x => windowDigitPoint Q w (boolWordToNat x)) windows inputs =
        o3bcLevelAddends (signedWindowHalfPoint P order) inputs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | w :: windows, x :: inputs, hw, h => by
      have h' : inputs.length = windows.length := by simpa using h
      rw [List.zipWith_cons_cons, o3bcLevelAddends,
        o3bc_zipWith_levelAddends Q P windows inputs hw.2 h', hw.1, o3bcLevelAddend, h']

theorem o3bc_leftOrder : a3LeftAdditionOrder = .left15 :: leftOddIndices.map .reused := by
  simp only [a3LeftAdditionOrder, leftOddIndices, List.map_ofFn]
  rfl

theorem o3bc_rightOrder : a3RightAdditionOrder = rightOddIndices.map .reused := by
  simp only [a3RightAdditionOrder, rightOddIndices, List.map_ofFn]
  rfl

/-- Left 15's addend is the level-15 addend: `o₁₆(x)·2^240·H`. -/
theorem o3bcAddend_left15 (Q : Point) (digit : ℕ) :
    o3bcAddend Q .left15 digit = o3bcLevelAddend b1H 15 digit := by
  simp only [o3bcAddend, A3AddWindow.key, A3AddWindow.template, a3Left15Key, windowDigitPoint,
    Fin.val_zero, mul_zero, pow_zero, one_nsmul, o3bcLevelAddend]
  rw [signedWindowHalfPoint_nsmul]
  norm_num

/-- **A3's 16 left addends in level form**: `o₁₆(x_j)·65536^j·H` for `j = 15, …, 0`. -/
theorem o3bcLeftAddends_eq (Q : Point) (inputsL : List (List Bool)) (hl : inputsL.length = 16) :
    o3bcLeftAddends Q inputsL = o3bcLevelAddends b1H inputsL := by
  match inputsL, hl with
  | x :: rest, hl =>
    have hr : rest.length = 15 := by simpa using hl
    rw [o3bcLeftAddends, o3bc_leftOrder, List.zipWith_cons_cons, List.zipWith_map_left,
      o3bcLevelAddends, hr, o3bcAddend_left15]
    congr 1
    exact o3bc_zipWith_levelAddends Q G leftOddIndices rest (left_labels_weights Q)
      (by rw [hr, leftOddIndices_length])

/-- The right addends are R0's (R27's `o3sRightAddends`). -/
theorem o3bcRightAddends_eq (Q : Point) (inputsR : List (List Bool)) :
    o3bcRightAddends Q inputsR =
      List.zipWith (fun w x => windowDigitPoint Q w (boolWordToNat x)) rightOddIndices inputsR := by
  rw [o3bcRightAddends, o3bc_rightOrder, List.zipWith_map_left]
  rfl

theorem o3bcLevelAddends_sum (B : Point) : ∀ inputs : List (List Bool),
    (o3bcLevelAddends B inputs).sum = descendingOddValue (inputs.map boolWordToNat) • B
  | [] => by simp [o3bcLevelAddends, descendingOddValue]
  | x :: xs => by
      rw [o3bcLevelAddends, List.sum_cons, o3bcLevelAddends_sum B xs, List.map_cons,
        descendingOddValue, List.length_map, add_zsmul, o3bcLevelAddend, mul_zsmul,
        show (65536 : ℤ) ^ xs.length = ((65536 ^ xs.length : ℕ) : ℤ) by norm_cast, natCast_zsmul]

/-- The 256-bit left value: left 15's digit is the most significant. -/
abbrev o3bcLeftValue (inputsL : List (List Bool)) : ℕ := boolWordToNat (inputScalarWord inputsL)

/-- **The end of the left walk**: `s₀ + (2X + 1 − 2^256)·H`. -/
theorem o3bcLeftEnd_eq (Q : Point) (firstIn : List Bool) (inputsL : List (List Bool))
    (hl : inputsL ∈ axisInputWords 16) :
    addendWalkEnd (o3bcLeftAddends Q inputsL) (o3bcFirstPoint Q firstIn) =
      o3bcFirstPoint Q firstIn + (2 * (o3bcLeftValue inputsL : ℤ) + 1 - 2 ^ 256) • b1H := by
  obtain ⟨hlen, hbits⟩ := (axisInputWords_mem 16 inputsL).mp hl
  rw [addendWalkEnd_eq_add_sum, o3bcLeftAddends_eq Q inputsL hlen, o3bcLevelAddends_sum,
    descendingOddValue_eq, List.length_map, hlen, o3bcLeftValue, inputScalarWord_value inputsL hbits]
  norm_num

/-- Sums over the well-formed left words of a function of their value are sums over `X < 2^256`. -/
theorem o3bc_leftWords_sum (g : ℕ → ℕ) :
    ((axisInputWords 16).map (fun inputsL => g (o3bcLeftValue inputsL))).sum =
      ((List.range (2 ^ 256)).map g).sum := by
  have h2 := inputScalarWord_sum 16 (fun bits => g (boolWordToNat bits))
  have h3 := ((fourierOutcomes_map_boolWordToNat_perm (16 * 16)).map g).sum_eq
  rw [show (16 * 16 : ℕ) = 256 from rfl] at h2 h3
  simp only [List.map_map, Function.comp_def] at h3
  rw [h2, h3]

/-! ## 3. The O rows (note §5.1) -/

theorem o3bc_firstTable_split (Q : Point) (vL vR : ℕ) (hvR : vR < 128) :
    a3FirstTable Q (128 * vL + vR) =
      signedTableOdd 64 vR • ((2 ^ 208) • signedWindowHalfPoint Q order) +
        signedTableOdd 256 vL • (65536 ^ 16 • b1H) := by
  unfold a3FirstTable
  rw [show (128 * vL + vR) / 128 = vL by omega, show (128 * vL + vR) % 128 = vR by omega, add_comm]
  norm_num

/-- **O rows** (note §5.1): for every key, at most 128 of the 2^16 first digits load O.
For each right digit `v % 128` at most one left digit `v / 128` does: two would differ by a
nonzero multiple of `2·2^256·H` smaller than `order`. -/
theorem o3bcORow_card (Q : Point) :
    ((Finset.range (2 ^ 16)).filter (fun v => a3FirstTable Q v = 0)).card ≤ 128 := by
  calc _ ≤ (Finset.range 128).card := by
        apply Finset.card_le_card_of_injOn (fun v => v % 128)
        · intro v _
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.mod_lt _ (by norm_num)
        · intro v hv v' hv' hm
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv hv'
          simp only at hm
          have e1 := o3bc_firstTable_split Q (v / 128) (v % 128) (Nat.mod_lt _ (by norm_num))
          have e2 := o3bc_firstTable_split Q (v' / 128) (v' % 128) (Nat.mod_lt _ (by norm_num))
          rw [Nat.div_add_mod] at e1 e2
          rw [hv.2] at e1
          rw [hv'.2, ← hm] at e2
          have h0 : (signedTableOdd 256 (v / 128) - signedTableOdd 256 (v' / 128)) •
              (65536 ^ 16 • b1H) = 0 := by
            have := e1.symm.trans e2
            rw [add_left_cancel_iff] at this
            rw [sub_zsmul, this]
            exact add_neg_cancel _
          rw [zsmul_eq_zero_iff_order_dvd _ (pow_nsmul_order _ b1H_order 16)
            (pow_nsmul_ne_zero_of_order _ b1H_order b1H_ne_zero 16),
            signedTableOdd_value, signedTableOdd_value] at h0
          have hz := Int.eq_zero_of_abs_lt_dvd h0 (by
            rw [b1c_order_int, abs_lt]; constructor <;> omega)
          omega
    _ = 128 := Finset.card_range 128

/-! ## 4. The nonzero exceptional points and the pair lemma -/

/-- The three nonzero exceptional points of a step, `{C, −C, −(C + C)}`. -/
def O3bcNzExc (P C : Point) : Prop := P = C ∨ P = -C ∨ P = -(C + C)

theorem o3bcNzExc_iff (P C : Point) :
    O3bcNzExc P C ↔ P = (1 : ℤ) • C ∨ P = (-1 : ℤ) • C ∨ P = (-2 : ℤ) • C := by
  rw [one_zsmul, neg_one_zsmul, neg_zsmul, two_zsmul]
  rfl

/-- The scalar form of two solutions `(y, x)` of `A + odd_half(y)·65536^(n+1)·B = e·o₁₆(x)·65536^n·B`
with the same `A`: `65536·2·(y₁ − y₂) = e₁·(2x₁ − 65535) − e₂·(2x₂ − 65535)` over `ℤ`. -/
theorem o3bc_pair_eq (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (n half : ℕ) (A : Point)
    (y₁ x₁ y₂ x₂ : ℕ) (e₁ e₂ : ℤ) (hh : half ≤ 32768)
    (hy₁ : y₁ < 2 * half) (hy₂ : y₂ < 2 * half) (hx₁ : x₁ < 65536) (hx₂ : x₂ < 65536)
    (he₁ : e₁ = 1 ∨ e₁ = -1 ∨ e₁ = -2) (he₂ : e₂ = 1 ∨ e₂ = -1 ∨ e₂ = -2)
    (h₁ : A + signedTableOdd half y₁ • (65536 ^ (n + 1) • B) =
      e₁ • (signedTableOdd 32768 x₁ • (65536 ^ n • B)))
    (h₂ : A + signedTableOdd half y₂ • (65536 ^ (n + 1) • B) =
      e₂ • (signedTableOdd 32768 x₂ • (65536 ^ n • B))) :
    65536 * 2 * ((y₁ : ℤ) - y₂) = e₁ * (2 * x₁ - 65535) - e₂ * (2 * x₂ - 65535) := by
  set W := 65536 ^ n • B with hWdef
  have hW : order • W = 0 := pow_nsmul_order B hB n
  have hW0 : W ≠ 0 := pow_nsmul_ne_zero_of_order B hB hB0 n
  have hW' : 65536 ^ (n + 1) • B = (65536 : ℤ) • W := by
    rw [hWdef, pow_succ', mul_smul, ← natCast_zsmul]
    norm_num
  rw [hW', smul_smul, smul_smul] at h₁ h₂
  have h3 : (signedTableOdd half y₁ * 65536) • W - (signedTableOdd half y₂ * 65536) • W =
      (e₁ * signedTableOdd 32768 x₁) • W - (e₂ * signedTableOdd 32768 x₂) • W := by
    rw [← h₁, ← h₂]
    abel
  have h4 : ((signedTableOdd half y₁ * 65536 - signedTableOdd half y₂ * 65536) -
      (e₁ * signedTableOdd 32768 x₁ - e₂ * signedTableOdd 32768 x₂)) • W = 0 := by
    have e : ((signedTableOdd half y₁ * 65536 - signedTableOdd half y₂ * 65536) -
        (e₁ * signedTableOdd 32768 x₁ - e₂ * signedTableOdd 32768 x₂)) • W =
        ((signedTableOdd half y₁ * 65536) • W - (signedTableOdd half y₂ * 65536) • W) -
          ((e₁ * signedTableOdd 32768 x₁) • W - (e₂ * signedTableOdd 32768 x₂) • W) := by
      simp only [sub_eq_add_neg, add_zsmul, neg_zsmul]
    rw [e, h3, sub_self]
  rw [zsmul_eq_zero_iff_order_dvd W hW hW0] at h4
  have h3 := h4
  rw [signedTableOdd_value, signedTableOdd_value, signedTableOdd_value, signedTableOdd_value] at h3
  have hz := Int.eq_zero_of_abs_lt_dvd h3 (by
    rw [b1c_order_int, abs_lt]
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> constructor <;> omega)
  rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;> push_cast at hz ⊢ <;> omega

/-- The pairs `(y, x)`, `y < 2·half`, `x < 2^16`, whose step from `A + odd_half(y)·65536^(n+1)·B`
with addend `o₁₆(x)·65536^n·B` starts on a nonzero exceptional point. -/
def o3bcPairSet (B A : Point) (n half : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * half) ×ˢ Finset.range 65536).filter (fun p =>
    O3bcNzExc (A + signedTableOdd half p.1 • (65536 ^ (n + 1) • B))
      (signedTableOdd 32768 p.2 • (65536 ^ n • B)))

/-- The pairs of `o3bcPairSet` on the exceptional point `e·C` (`e ∈ {1, −1, −2}`). -/
def o3bcPairSetE (B A : Point) (n half : ℕ) (e : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * half) ×ˢ Finset.range 65536).filter (fun p =>
    A + signedTableOdd half p.1 • (65536 ^ (n + 1) • B) =
      e • (signedTableOdd 32768 p.2 • (65536 ^ n • B)))

theorem o3bc_pairSetE_eq (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (n half : ℕ)
    (hh : half ≤ 32768) (A : Point) (e₁ e₂ : ℤ) (he₁ : e₁ = 1 ∨ e₁ = -1 ∨ e₁ = -2)
    (he₂ : e₂ = 1 ∨ e₂ = -1 ∨ e₂ = -2) (p q : ℕ × ℕ)
    (hp : p ∈ o3bcPairSetE B A n half e₁) (hq : q ∈ o3bcPairSetE B A n half e₂) :
    p.1 < 2 * half ∧ q.1 < 2 * half ∧ p.2 < 65536 ∧ q.2 < 65536 ∧
      65536 * 2 * ((p.1 : ℤ) - q.1) = e₁ * (2 * p.2 - 65535) - e₂ * (2 * q.2 - 65535) := by
  simp only [o3bcPairSetE, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
  exact ⟨hp.1.1, hq.1.1, hp.1.2, hq.1.2, o3bc_pair_eq B hB hB0 n half A _ _ _ _ e₁ e₂ hh
    hp.1.1 hq.1.1 hp.1.2 hq.1.2 he₁ he₂ hp.2 hq.2⟩

/-- **The pair lemma** (note §5.3, two-solution argument): for every point `A`, at most two pairs
`(y, x)` make the step from `A + odd_half(y)·65536^(n+1)·B` with addend `o₁₆(x)·65536^n·B` start on a
nonzero exceptional point. At most one pair for `e = 1`, one for `e = −1` and two for `e = −2`;
the solutions for `e = −2` exclude those for `e = ±1` by parity. -/
theorem o3bcPairSet_card (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (n half : ℕ)
    (hh : half ≤ 32768) (A : Point) : (o3bcPairSet B A n half).card ≤ 2 := by
  have hE := o3bc_pairSetE_eq B hB hB0 n half hh A
  have hsub : o3bcPairSet B A n half ⊆
      o3bcPairSetE B A n half 1 ∪ o3bcPairSetE B A n half (-1) ∪ o3bcPairSetE B A n half (-2) := by
    intro p hp
    simp only [o3bcPairSet, Finset.mem_filter] at hp
    rw [o3bcNzExc_iff] at hp
    simp only [Finset.mem_union, o3bcPairSetE, Finset.mem_filter]
    rcases hp.2 with h | h | h
    · exact Or.inl (Or.inl ⟨hp.1, h⟩)
    · exact Or.inl (Or.inr ⟨hp.1, h⟩)
    · exact Or.inr ⟨hp.1, h⟩
  have h1 : (o3bcPairSetE B A n half 1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    obtain ⟨_, _, _, _, h⟩ := hE 1 1 (Or.inl rfl) (Or.inl rfl) p q hp hq
    exact Prod.ext (by omega) (by omega)
  have h2 : (o3bcPairSetE B A n half (-1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    obtain ⟨_, _, _, _, h⟩ := hE (-1) (-1) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) p q hp hq
    exact Prod.ext (by omega) (by omega)
  have h3 : (o3bcPairSetE B A n half (-2)).card ≤ 2 := by
    calc _ ≤ (Finset.range 2).card := by
          apply Finset.card_le_card_of_injOn (fun p => p.1 % 2)
          · intro p _
            simp only [Finset.coe_range, Set.mem_Iio]
            omega
          · intro p hp q hq hpq
            obtain ⟨_, _, _, _, h⟩ :=
              hE (-2) (-2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) p q hp hq
            simp only at hpq
            exact Prod.ext (by omega) (by omega)
      _ = 2 := Finset.card_range 2
  by_cases hne : (o3bcPairSetE B A n half (-2)).Nonempty
  · obtain ⟨q, hq⟩ := hne
    have e1 : o3bcPairSetE B A n half 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨_, _, _, _, h⟩ := hE 1 (-2) (Or.inl rfl) (Or.inr (Or.inr rfl)) p q hp hq
      omega
    have e2 : o3bcPairSetE B A n half (-1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨_, _, _, _, h⟩ := hE (-1) (-2) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) p q hp hq
      omega
    calc (o3bcPairSet B A n half).card ≤ _ := Finset.card_le_card hsub
      _ = (o3bcPairSetE B A n half (-2)).card := by
          rw [e1, e2, Finset.empty_union, Finset.empty_union]
      _ ≤ 2 := h3
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    calc (o3bcPairSet B A n half).card ≤ _ := Finset.card_le_card hsub
      _ = (o3bcPairSetE B A n half 1 ∪ o3bcPairSetE B A n half (-1)).card := by
          rw [hne, Finset.union_empty]
      _ ≤ (o3bcPairSetE B A n half 1).card + (o3bcPairSetE B A n half (-1)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 := by omega

/-- The pair lemma as a double sum. -/
theorem o3bc_pairSum_le (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (n half : ℕ)
    (hh : half ≤ 32768) (A : Point) :
    ∑ y ∈ Finset.range (2 * half), ∑ x ∈ Finset.range 65536,
      (if O3bcNzExc (A + signedTableOdd half y • (65536 ^ (n + 1) • B))
          (signedTableOdd 32768 x • (65536 ^ n • B)) then 1 else 0) ≤ 2 := by
  rw [← Finset.sum_product' (f := fun y x => if O3bcNzExc (A + signedTableOdd half y •
    (65536 ^ (n + 1) • B)) (signedTableOdd 32768 x • (65536 ^ n • B)) then 1 else 0),
    ← Finset.card_filter]
  exact o3bcPairSet_card B hB hB0 n half hh A

/-- Sums over two well-formed 16-bit words of a function of their values. -/
theorem o3bc_fo_double_sum (g : ℕ → ℕ → ℕ) :
    ((fourierOutcomes 16).map (fun x => ((fourierOutcomes 16).map (fun x' =>
      g (boolWordToNat x) (boolWordToNat x'))).sum)).sum =
      ∑ y ∈ Finset.range (2 ^ 16), ∑ x ∈ Finset.range (2 ^ 16), g y x := by
  rw [o3c_mid_sum (fun y => ((fourierOutcomes 16).map (fun x' => g y (boolWordToNat x'))).sum),
    o3c_list_sum_range]
  apply Finset.sum_congr rfl
  intro y _
  rw [o3c_mid_sum (fun x => g y x), o3c_list_sum_range]

/-! ## 5. Walks on the nonzero exceptional points -/

/-- Some step of the walk from `P` along `Cs` starts on a nonzero exceptional point of its addend. -/
def O3bcNzWalk : List Point → Point → Prop
  | [], _ => False
  | C :: Cs, P => O3bcNzExc P C ∨ O3bcNzWalk Cs (P + C)

/-- **A walk that meets an exceptional point starts at `0` or meets a nonzero one**: a step that
starts at `0` follows a step that started at `−C` (note §5.3: the case `e = 0` of a step is the case
`e = −1` of the step before). -/
theorem o3bc_walk_nz : ∀ (Cs : List Point) (P : Point),
    addendWalkExceptional Cs P → P = 0 ∨ O3bcNzWalk Cs P
  | [], _, h => by simp [addendWalkExceptional] at h
  | C :: Cs, P, h => by
      simp only [addendWalkExceptional] at h
      rcases h with h | h
      · unfold fig14ExceptionalPoints at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
      · rcases o3bc_walk_nz Cs (P + C) h with h | h
        · exact Or.inr (Or.inl (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))))
        · exact Or.inr (Or.inr h)

theorem o3bc_nzWalk_exceptional : ∀ (Cs : List Point) (P : Point),
    O3bcNzWalk Cs P → addendWalkExceptional Cs P
  | [], _, h => h
  | C :: Cs, P, h => by
      simp only [O3bcNzWalk] at h
      simp only [addendWalkExceptional]
      rcases h with h | h
      · left
        unfold fig14ExceptionalPoints
        unfold O3bcNzExc at h
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · exact Or.inr (o3bc_nzWalk_exceptional Cs (P + C) h)

theorem o3bc_nzWalk_append (Cs Ds : List Point) (P : Point) :
    O3bcNzWalk (Cs ++ Ds) P ↔ O3bcNzWalk Cs P ∨ O3bcNzWalk Ds (addendWalkEnd Cs P) := by
  induction Cs generalizing P with
  | nil => simp [O3bcNzWalk, addendWalkEnd]
  | cons C Cs ih =>
    simp only [List.cons_append, O3bcNzWalk, addendWalkEnd]
    rw [ih, or_assoc]

/-- The number of well-formed `n`-digit words whose walk from `A` along the level addends meets a
nonzero exceptional point. -/
def o3bcNzCount (B A : Point) (n : ℕ) : ℕ :=
  ((axisInputWords n).map (fun xs => if O3bcNzWalk (o3bcLevelAddends B xs) A then 1 else 0)).sum

/-- The steps after the first of an `(n + 1)`-digit walk: the first digit is free. -/
def o3bcNzTail (B A : Point) (n : ℕ) : ℕ :=
  ((fourierOutcomes 16).map (fun x =>
    o3bcNzCount B (A + o3bcLevelAddend B n (boolWordToNat x)) n)).sum

theorem o3bcNzCount_succ_le (B A : Point) (n : ℕ) :
    o3bcNzCount B A (n + 1) ≤
      ((fourierOutcomes 16).map (fun x =>
        2 ^ (16 * n) * (if O3bcNzExc A (o3bcLevelAddend B n (boolWordToNat x)) then 1 else 0) +
          o3bcNzCount B (A + o3bcLevelAddend B n (boolWordToNat x)) n)).sum := by
  unfold o3bcNzCount
  rw [axisInputWords_sum_succ]
  apply List.sum_le_sum
  intro x _
  have hl : ∀ xs ∈ axisInputWords n,
      (if O3bcNzWalk (o3bcLevelAddends B (x :: xs)) A then 1 else 0) ≤
        (if O3bcNzExc A (o3bcLevelAddend B n (boolWordToNat x)) then 1 else 0) +
        (if O3bcNzWalk (o3bcLevelAddends B xs) (A + o3bcLevelAddend B n (boolWordToNat x))
          then 1 else 0) := by
    intro xs hxs
    have hlen := ((axisInputWords_mem n xs).mp hxs).1
    simp only [o3bcLevelAddends, O3bcNzWalk, hlen]
    by_cases h1 : O3bcNzExc A (o3bcLevelAddend B n (boolWordToNat x)) <;>
      by_cases h2 : O3bcNzWalk (o3bcLevelAddends B xs) (A + o3bcLevelAddend B n (boolWordToNat x)) <;>
        simp [h1, h2]
  calc _ ≤ ((axisInputWords n).map (fun xs =>
        (if O3bcNzExc A (o3bcLevelAddend B n (boolWordToNat x)) then 1 else 0) +
        (if O3bcNzWalk (o3bcLevelAddends B xs) (A + o3bcLevelAddend B n (boolWordToNat x))
          then 1 else 0))).sum := List.sum_le_sum hl
    _ = _ := by rw [List.sum_map_add, o3c_sum_const, axisInputWords_length]

/-- The bound on the steps after the first: `0`, then `2·65536^n + 65536·bound n`, i.e.
`2n·65536^(n−1)`. -/
def o3bcTailBound : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * 65536 ^ n + 65536 * o3bcTailBound n

/-- **Steps after the first** (note §5.3, all left windows below left 15, here for every start point):
by the pair lemma, each step's nonzero exceptional points cost at most two pairs of consecutive
digits, so at most `o3bcTailBound n` of the `2^(16(n+1))` words meet one. -/
theorem o3bcNzTail_le (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) :
    ∀ (n : ℕ) (A : Point), o3bcNzTail B A n ≤ o3bcTailBound n
  | 0, A => by
      have h0 : ∀ A' : Point, o3bcNzCount B A' 0 = 0 := by
        intro A'
        unfold o3bcNzCount
        rw [show axisInputWords 0 = [[]] by unfold axisInputWords; rfl]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, o3bcLevelAddends,
          O3bcNzWalk, if_false, add_zero]
      unfold o3bcNzTail
      simp only [h0]
      rw [o3c_sum_const, fourierOutcomes_length, mul_zero]
      exact Nat.zero_le _
  | n + 1, A => by
      unfold o3bcNzTail
      have hpair : ((fourierOutcomes 16).map (fun x => ((fourierOutcomes 16).map (fun x' =>
          if O3bcNzExc (A + o3bcLevelAddend B (n + 1) (boolWordToNat x))
            (o3bcLevelAddend B n (boolWordToNat x')) then 1 else 0)).sum)).sum ≤ 2 := by
        rw [o3bc_fo_double_sum (fun y x => if O3bcNzExc (A + o3bcLevelAddend B (n + 1) y)
          (o3bcLevelAddend B n x) then 1 else 0), show (2 : ℕ) ^ 16 = 2 * 32768 by norm_num]
        exact o3bc_pairSum_le B hB hB0 n 32768 le_rfl A
      calc ((fourierOutcomes 16).map (fun x =>
            o3bcNzCount B (A + o3bcLevelAddend B (n + 1) (boolWordToNat x)) (n + 1))).sum
          ≤ ((fourierOutcomes 16).map (fun x => ((fourierOutcomes 16).map (fun x' =>
              2 ^ (16 * n) * (if O3bcNzExc (A + o3bcLevelAddend B (n + 1) (boolWordToNat x))
                (o3bcLevelAddend B n (boolWordToNat x')) then 1 else 0) +
              o3bcNzCount B (A + o3bcLevelAddend B (n + 1) (boolWordToNat x) +
                o3bcLevelAddend B n (boolWordToNat x')) n)).sum)).sum :=
            List.sum_le_sum (fun x _ => o3bcNzCount_succ_le B _ n)
        _ = 2 ^ (16 * n) * ((fourierOutcomes 16).map (fun x => ((fourierOutcomes 16).map (fun x' =>
              if O3bcNzExc (A + o3bcLevelAddend B (n + 1) (boolWordToNat x))
                (o3bcLevelAddend B n (boolWordToNat x')) then 1 else 0)).sum)).sum +
            ((fourierOutcomes 16).map (fun x =>
              o3bcNzTail B (A + o3bcLevelAddend B (n + 1) (boolWordToNat x)) n)).sum := by
            simp only [List.sum_map_add, List.sum_map_mul_left, o3bcNzTail]
        _ ≤ 2 ^ (16 * n) * 2 + ((fourierOutcomes 16).map (fun _ => o3bcTailBound n)).sum := by
            apply add_le_add (Nat.mul_le_mul_left _ hpair)
            exact List.sum_le_sum (fun x _ => o3bcNzTail_le B hB hB0 n _)
        _ = o3bcTailBound (n + 1) := by
            rw [o3c_sum_const, fourierOutcomes_length, o3bcTailBound, pow_mul]
            norm_num
            ring

theorem o3bcTailBound_fifteen : o3bcTailBound 15 = 30 * 2 ^ 224 := by
  simp only [o3bcTailBound]
  norm_num

/-- **Left 15** (note §5.3, the first step): for every key, at most `2·128` pairs (first digit,
left-15 digit) make the first step start on a nonzero exceptional point. For each right part
`v % 128` of the first digit this is the pair lemma with `half = 256` (the left part `v / 128`);
the key's part `odd₇(v % 128)·2^208·h·Q` is the fixed point `A`. -/
theorem o3bc_firstStep_le (Q : Point) :
    ((fourierOutcomes 16).map (fun firstIn => ((fourierOutcomes 16).map (fun x =>
      if O3bcNzExc (o3bcFirstPoint Q firstIn) (o3bcLevelAddend b1H 15 (boolWordToNat x))
        then 1 else 0)).sum)).sum ≤ 256 := by
  simp only [o3bcFirstPoint]
  rw [o3bc_fo_double_sum (fun v x => if O3bcNzExc (a3FirstTable Q v) (o3bcLevelAddend b1H 15 x)
    then 1 else 0)]
  rw [show (2 : ℕ) ^ 16 = 128 * 512 by norm_num, o3c_sum_range_mul 512 128, Finset.sum_comm]
  calc _ ≤ ∑ r ∈ Finset.range 128, 2 := by
        apply Finset.sum_le_sum
        intro r hr
        rw [Finset.mem_range] at hr
        have hsplit : ∀ q ∈ Finset.range 512,
            ∑ x ∈ Finset.range (128 * 512), (if O3bcNzExc (a3FirstTable Q (128 * q + r))
              (o3bcLevelAddend b1H 15 x) then 1 else 0) =
            ∑ x ∈ Finset.range 65536, (if O3bcNzExc
              (signedTableOdd 64 r • ((2 ^ 208) • signedWindowHalfPoint Q order) +
                signedTableOdd 256 q • (65536 ^ (15 + 1) • b1H))
              (signedTableOdd 32768 x • (65536 ^ 15 • b1H)) then 1 else 0) := by
          intro q _
          rw [o3bc_firstTable_split Q q r hr]
          rfl
        rw [Finset.sum_congr rfl hsplit]
        exact o3bc_pairSum_le b1H b1H_order b1H_ne_zero 15 256 (by norm_num) _
    _ = 256 := by rw [Finset.sum_const, Finset.card_range]; rfl

/-- **The right walk** (R21's `walkBadList`): for every key, first point and right word, at most
`2·52` left values end on a starting point from which R0's 13 right additions meet an exceptional
point: the left end point `s₀ + (2X + 1 − 2^256)·H` is at most 2-to-1 (R21's
`b1_endPoint_count_le`). -/
theorem o3bc_right_count_le (Q s₀ : Point) (inputsR : List (List Bool)) :
    ((List.range (2 ^ 256)).map (fun X : ℕ => if s₀ + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈
      walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR then 1 else 0)).sum ≤
      104 := by
  have hmem : ∀ (L : List Point) (Y : Point), s₀ + Y ∈ L ↔ Y ∈ L.map (fun P => P - s₀) := by
    intro L Y
    rw [List.mem_map]
    constructor
    · intro h
      exact ⟨s₀ + Y, h, add_sub_cancel_left s₀ Y⟩
    · rintro ⟨a, ha, rfl⟩
      rwa [add_sub_cancel]
  have hlen : (walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR).length ≤ 52 := by
    have h := walkBadList_length_le Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR
    rw [List.length_map, rightOddIndices_length] at h
    omega
  have hpt : ∀ X ∈ List.range (2 ^ 256),
      (if s₀ + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈
        walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR then 1 else 0) ≤
      (if (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈
        (walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR).map
          (fun P => P - s₀) then 1 else 0) := by
    intro X _
    by_cases h : s₀ + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈
      walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR
    · rw [if_pos h, if_pos ((hmem _ _).mp h)]
    · rw [if_neg h]
      exact Nat.zero_le _
  calc _ ≤ _ := List.sum_le_sum hpt
    _ ≤ 2 * ((walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR).map
          (fun P => P - s₀)).length := b1_endPoint_count_le _
    _ ≤ 104 := by rw [List.length_map]; omega

/-- Sums over the words of a function of the first digit and the left value. -/
theorem o3bc_leftTerm_le (f : List Bool → ℕ → ℕ) (K : ℕ)
    (hK : ∀ firstIn, ((List.range (2 ^ 256)).map (fun X => f firstIn X)).sum ≤ K) :
    ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
      ((axisInputWords 13).map (fun _ => f firstIn (o3bcLeftValue inputsL))).sum)).sum)).sum ≤
        2 ^ 16 * (2 ^ (16 * 13) * K) := by
  calc _ = ((fourierOutcomes 16).map (fun firstIn =>
        2 ^ (16 * 13) * ((List.range (2 ^ 256)).map (fun X => f firstIn X)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro firstIn _
        simp only [o3c_sum_const, axisInputWords_length]
        rw [List.sum_map_mul_left, o3bc_leftWords_sum (fun X => f firstIn X)]
    _ ≤ ((fourierOutcomes 16).map (fun _ => 2 ^ (16 * 13) * K)).sum :=
        List.sum_le_sum (fun firstIn _ => Nat.mul_le_mul_left _ (hK firstIn))
    _ = 2 ^ 16 * (2 ^ (16 * 13) * K) := by rw [o3c_sum_const, fourierOutcomes_length]

/-- The right-walk term of both counts: at most `2^16·2^208·104` words. -/
theorem o3bc_rightTerm_le (Q : Point) :
    ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
      ((axisInputWords 13).map (fun inputsR =>
        if o3bcFirstPoint Q firstIn + (2 * (o3bcLeftValue inputsL : ℤ) + 1 - 2 ^ 256) • b1H ∈
          walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR
        then 1 else 0)).sum)).sum)).sum ≤ 2 ^ 16 * (2 ^ (16 * 13) * 104) := by
  set RW : List Bool → List (List Bool) → ℕ → ℕ := fun firstIn inputsR X =>
    if o3bcFirstPoint Q firstIn + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈
      walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR then 1 else 0 with hRW
  calc _ = ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 13).map (fun inputsR =>
        ((List.range (2 ^ 256)).map (fun X => RW firstIn inputsR X)).sum)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro firstIn _
        rw [o3c_sum_comm (axisInputWords 16) (axisInputWords 13)
          (fun inputsL inputsR => RW firstIn inputsR (o3bcLeftValue inputsL))]
        apply congrArg List.sum
        apply List.map_congr_left
        intro inputsR _
        exact o3bc_leftWords_sum (fun X => RW firstIn inputsR X)
    _ ≤ ((fourierOutcomes 16).map (fun _ => ((axisInputWords 13).map (fun _ => 104)).sum)).sum := by
        apply List.sum_le_sum
        intro firstIn _
        apply List.sum_le_sum
        intro inputsR _
        exact o3bc_right_count_le Q (o3bcFirstPoint Q firstIn) inputsR
    _ = 2 ^ 16 * (2 ^ (16 * 13) * 104) := by
        rw [o3c_sum_const, o3c_sum_const, axisInputWords_length, fourierOutcomes_length]

/-! ## 6. Bad words and the count for every key -/

/-- O3b's bad input words outside the O rows (shaped after R20's `B1BadWord`): malformed words,
and words whose first digit is not an O row and whose exact walk (A3's first point, then the 29
additions) starts some step on one of the four exceptional points of its addend. -/
def O3bcBadWord (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) : Prop :=
  ¬ (firstIn ∈ fourierOutcomes 16 ∧ inputsL ∈ axisInputWords 16 ∧ inputsR ∈ axisInputWords 13) ∨
    (¬ O3bcORow Q firstIn ∧ O3bcWalkExceptional Q firstIn inputsL inputsR)

def o3bcBad (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) : Bool := by
  classical
  exact decide (O3bcBadWord Q firstIn inputsL inputsR)

theorem o3bcBad_eq_true_iff (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) :
    o3bcBad Q firstIn inputsL inputsR = true ↔ O3bcBadWord Q firstIn inputsL inputsR := by
  unfold o3bcBad
  exact decide_eq_true_iff

theorem o3bcBad_eq_false_iff (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) :
    o3bcBad Q firstIn inputsL inputsR = false ↔ ¬ O3bcBadWord Q firstIn inputsL inputsR := by
  unfold o3bcBad
  exact decide_eq_false_iff_not

/-- The number of bad well-formed input words outside the O rows (the sums range over the
`2^480` well-formed words). -/
def o3bcBadCount (Q : Point) : ℕ :=
  ((fourierOutcomes 16).map (fun firstIn =>
    ((axisInputWords 16).map (fun inputsL =>
      ((axisInputWords 13).map (fun inputsR =>
        if o3bcBad Q firstIn inputsL inputsR then 1 else 0)).sum)).sum)).sum

/-- The count for keys without an O row (note §5.3): at most `2^457` of the `2^480` words, i.e.
`2^-23`. It holds for every key (`o3bcBadCountBound_holds`). -/
def O3bcBadCountBound (Q : Point) : Prop := o3bcBadCount Q ≤ 2 ^ 457

/-- One bad word costs a nonzero exceptional point on the left walk or a bad start of the right
walk. -/
theorem o3bcBad_le_split (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 16)
    (hr : inputsR ∈ axisInputWords 13) :
    (if o3bcBad Q firstIn inputsL inputsR then 1 else 0) ≤
      (if O3bcNzWalk (o3bcLevelAddends b1H inputsL) (o3bcFirstPoint Q firstIn) then 1 else 0) +
      (if o3bcFirstPoint Q firstIn + (2 * (o3bcLeftValue inputsL : ℤ) + 1 - 2 ^ 256) • b1H ∈
          walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR then 1 else 0) := by
  by_cases hb : o3bcBad Q firstIn inputsL inputsR = true
  · rw [if_pos hb]
    rcases (o3bcBad_eq_true_iff Q firstIn inputsL inputsR).mp hb with hw | ⟨hO, hw⟩
    · exact absurd ⟨hf, hl, hr⟩ hw
    rcases o3bc_walk_nz _ _ hw with h0 | hw
    · exact absurd h0 hO
    unfold o3bcAddends at hw
    rw [o3bc_nzWalk_append] at hw
    rcases hw with hw | hw
    · rw [o3bcLeftAddends_eq Q inputsL ((axisInputWords_mem 16 inputsL).mp hl).1] at hw
      rw [if_pos hw]
      omega
    · have he := o3bc_nzWalk_exceptional _ _ hw
      rw [o3bcLeftEnd_eq Q firstIn inputsL hl, o3bcRightAddends_eq,
        ← walkExceptional_iff_addendWalk] at he
      rw [if_pos (mem_walkBadList_of_walkExceptional Q _ _ _ he)]
      omega
  · rw [if_neg hb]
    omega

set_option exponentiation.threshold 500 in
/-- **B1.10d, the count for every key** (note §5.3, two-solution argument; here without any
hypothesis on `Q`): at most `2^456 + 30·2^448 + 104·2^224` of the `2^480` well-formed words are bad
outside the O rows. The terms: the first step (`o3bc_firstStep_le`), the later left steps
(`o3bcNzTail_le`) and the right walk (`o3bc_right_count_le`). -/
theorem o3bcBadCount_le (Q : Point) :
    o3bcBadCount Q ≤ 2 ^ 456 + 30 * 2 ^ 448 + 104 * 2 ^ 224 := by
  set NL : List Bool → List (List Bool) → ℕ := fun firstIn inputsL =>
    if O3bcNzWalk (o3bcLevelAddends b1H inputsL) (o3bcFirstPoint Q firstIn) then 1 else 0 with hNL
  set RW : List Bool → List (List Bool) → ℕ → ℕ := fun firstIn inputsR X =>
    if o3bcFirstPoint Q firstIn + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈
      walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR then 1 else 0 with hRW
  have hstep1 : o3bcBadCount Q ≤ ((fourierOutcomes 16).map (fun firstIn =>
      ((axisInputWords 16).map (fun inputsL => ((axisInputWords 13).map (fun inputsR =>
        NL firstIn inputsL + RW firstIn inputsR (o3bcLeftValue inputsL))).sum)).sum)).sum := by
    unfold o3bcBadCount
    apply List.sum_le_sum; intro firstIn hf
    apply List.sum_le_sum; intro inputsL hl
    apply List.sum_le_sum; intro inputsR hr
    exact o3bcBad_le_split Q firstIn inputsL inputsR hf hl hr
  have hT1 : ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
      ((axisInputWords 13).map (fun _ => NL firstIn inputsL)).sum)).sum)).sum ≤
        2 ^ (16 * 13) * (2 ^ (16 * 15) * 256 + 2 ^ 16 * o3bcTailBound 15) := by
    have e : ∀ firstIn, ((axisInputWords 16).map (fun inputsL =>
        ((axisInputWords 13).map (fun _ => NL firstIn inputsL)).sum)).sum =
        2 ^ (16 * 13) * o3bcNzCount b1H (o3bcFirstPoint Q firstIn) 16 := by
      intro firstIn
      simp only [o3c_sum_const, axisInputWords_length]
      rw [List.sum_map_mul_left]
      rfl
    rw [List.map_congr_left (fun firstIn _ => e firstIn), List.sum_map_mul_left]
    apply Nat.mul_le_mul_left
    calc ((fourierOutcomes 16).map (fun firstIn =>
          o3bcNzCount b1H (o3bcFirstPoint Q firstIn) (15 + 1))).sum
        ≤ ((fourierOutcomes 16).map (fun firstIn =>
            2 ^ (16 * 15) * ((fourierOutcomes 16).map (fun x =>
              if O3bcNzExc (o3bcFirstPoint Q firstIn) (o3bcLevelAddend b1H 15 (boolWordToNat x))
                then 1 else 0)).sum + o3bcNzTail b1H (o3bcFirstPoint Q firstIn) 15)).sum := by
          apply List.sum_le_sum
          intro firstIn _
          refine (o3bcNzCount_succ_le b1H _ 15).trans (le_of_eq ?_)
          rw [List.sum_map_add, List.sum_map_mul_left]
          rfl
      _ = 2 ^ (16 * 15) * ((fourierOutcomes 16).map (fun firstIn => ((fourierOutcomes 16).map
            (fun x => if O3bcNzExc (o3bcFirstPoint Q firstIn)
              (o3bcLevelAddend b1H 15 (boolWordToNat x)) then 1 else 0)).sum)).sum +
          ((fourierOutcomes 16).map (fun firstIn =>
            o3bcNzTail b1H (o3bcFirstPoint Q firstIn) 15)).sum := by
          rw [List.sum_map_add, List.sum_map_mul_left]
      _ ≤ 2 ^ (16 * 15) * 256 + ((fourierOutcomes 16).map (fun _ => o3bcTailBound 15)).sum :=
          add_le_add (Nat.mul_le_mul_left _ (o3bc_firstStep_le Q))
            (List.sum_le_sum (fun firstIn _ => o3bcNzTail_le b1H b1H_order b1H_ne_zero 15 _))
      _ = 2 ^ (16 * 15) * 256 + 2 ^ 16 * o3bcTailBound 15 := by
          rw [o3c_sum_const, fourierOutcomes_length]
  have hT2 : ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
      ((axisInputWords 13).map (fun inputsR =>
        RW firstIn inputsR (o3bcLeftValue inputsL))).sum)).sum)).sum ≤
        2 ^ 16 * (2 ^ (16 * 13) * 104) := o3bc_rightTerm_le Q
  calc o3bcBadCount Q ≤ _ := hstep1
    _ = ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
          ((axisInputWords 13).map (fun _ => NL firstIn inputsL)).sum)).sum)).sum +
        ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
          ((axisInputWords 13).map (fun inputsR =>
            RW firstIn inputsR (o3bcLeftValue inputsL))).sum)).sum)).sum := by
        simp only [List.sum_map_add]
    _ ≤ 2 ^ (16 * 13) * (2 ^ (16 * 15) * 256 + 2 ^ 16 * o3bcTailBound 15) +
        2 ^ 16 * (2 ^ (16 * 13) * 104) := add_le_add hT1 hT2
    _ = 2 ^ 456 + 30 * 2 ^ 448 + 104 * 2 ^ 224 := by
        rw [o3bcTailBound_fifteen]
        norm_num

set_option exponentiation.threshold 500 in
/-- **B1.10d, the bound for keys without an O row** (note §5.3: `≤ 2^457`, i.e. `2^-23` of the
words), here for every key. -/
theorem o3bcBadCountBound_holds (Q : Point) : O3bcBadCountBound Q := by
  unfold O3bcBadCountBound
  calc o3bcBadCount Q ≤ 2 ^ 456 + 30 * 2 ^ 448 + 104 * 2 ^ 224 := o3bcBadCount_le Q
    _ ≤ 2 ^ 457 := by norm_num

/-! ## 7. Keys with an O row: the valuation argument (note §5.2) -/

/-- The scalar of A3's first point at the key `d • G`: `odd₉(v/128)·2^256 + odd₇(v%128)·2^208·d`. -/
def o3bcFirstScalar (d v : ℕ) : ℤ :=
  signedTableOdd 256 (v / 128) * 2 ^ 256 + signedTableOdd 64 (v % 128) * 2 ^ 208 * d

theorem o3bc_firstTable_scalar (d v : ℕ) :
    a3FirstTable (d • G) v = o3bcFirstScalar d v • b1H := by
  unfold a3FirstTable o3bcFirstScalar
  rw [signedWindowHalfPoint_nsmul]
  simp only [← natCast_zsmul, smul_smul, ← add_zsmul]
  congr 1
  push_cast
  ring

/-- A multiple of an exceptional step is an exceptional step of the multiple. -/
theorem o3bc_zsmul_mem_exc (u : ℤ) (A C : Point) (h : A ∈ fig14ExceptionalPoints C) :
    u • A ∈ fig14ExceptionalPoints (u • C) := by
  unfold fig14ExceptionalPoints at h ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (zsmul_zero u)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl (zsmul_neg C u)))
  · exact Or.inr (Or.inr (Or.inr (by rw [zsmul_neg, zsmul_add])))

theorem o3bcLevelAddends_append (B : Point) :
    ∀ (xs ys : List (List Bool)),
      o3bcLevelAddends B (xs ++ ys) =
        o3bcLevelAddends (65536 ^ ys.length • B) xs ++ o3bcLevelAddends B ys
  | [], _ => rfl
  | x :: xs, ys => by
      simp only [List.cons_append, o3bcLevelAddends]
      rw [o3bcLevelAddends_append B xs ys]
      congr 1
      simp only [o3bcLevelAddend, List.length_append, pow_add, mul_smul]

/-- **The valuation argument** (note §5.2): along level addends `o₁₆(x)·65536^k·B` (`B` of order
`order`), if `u·A = V·65536^n·B` with `V ≠ 0`, `u` odd and small, `n ≤ 14` digits remain and
`|V| + 128 ≤ 2^18·65536^(14 − n)`, no step is exceptional. In scalar form a step asks
`order ∣ 65536·V − e·u·o` (`o` odd); there is no wrap, and `65536·V − e·u·o` is nonzero: for `e = 0`
because `V ≠ 0`, for `e = ±1` by parity, and for `e = −2` because `32768·V + u·o` is odd. The next
`V` is `65536·V + u·o`, odd. -/
theorem o3bc_valuation_walk (B : Point) (hB : order • B = 0) (hB0 : B ≠ 0) (u : ℤ)
    (hu : u % 2 = 1) (hu1 : |u| ≤ 127) :
    ∀ (ds : List (List Bool)) (A : Point) (V : ℤ), (∀ x ∈ ds, x.length = 16) → ds.length ≤ 14 →
      u • A = V • (65536 ^ ds.length • B) → V ≠ 0 →
      |V| + 128 ≤ 262144 * (65536 : ℤ) ^ (14 - ds.length) →
      ¬ addendWalkExceptional (o3bcLevelAddends B ds) A
  | [], _, _, _, _, _, _, _ => by simp [o3bcLevelAddends, addendWalkExceptional]
  | x :: ds, A, V, hx, hlen, hA, hV, hVb => by
      have hxl : boolWordToNat x < 65536 := b1_word_lt x (hx x List.mem_cons_self)
      set n := ds.length with hn
      set o := signedTableOdd 32768 (boolWordToNat x) with ho
      have hov : o = 2 * (boolWordToNat x : ℤ) - 65535 := by
        rw [ho, signedTableOdd_value]; push_cast; ring
      set W := 65536 ^ n • B with hWdef
      have hW : order • W = 0 := pow_nsmul_order B hB n
      have hW0 : W ≠ 0 := pow_nsmul_ne_zero_of_order B hB hB0 n
      have hlen' : (x :: ds).length = n + 1 := rfl
      rw [hlen'] at hlen hA hVb
      have hAW : u • A = (65536 * V) • W := by
        have e : 65536 ^ (n + 1) • B = ((65536 : ℕ) : ℤ) • W := by
          rw [natCast_zsmul, hWdef, pow_succ', mul_smul]
        rw [hA, e, smul_smul, mul_comm]
        norm_num
      have hC : o3bcLevelAddend B n (boolWordToNat x) = o • W := rfl
      have huo : (u * o) % 2 = 1 := by
        have h1 : Odd u := Int.odd_iff.mpr hu
        have h2 : Odd o := Int.odd_iff.mpr (by rw [hov]; omega)
        exact Int.odd_iff.mp (h1.mul h2)
      have huob : |u * o| ≤ 127 * 65535 := by
        rw [abs_mul]
        exact mul_le_mul hu1 (by rw [hov, abs_le]; constructor <;> omega) (abs_nonneg _)
          (by norm_num)
      set M : ℤ := (65536 : ℤ) ^ (14 - (n + 1)) with hMdef
      have hM : M ≤ 65536 ^ 13 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hM
      have hstep : (65536 : ℤ) ^ (14 - n) = 65536 * M := by
        rw [hMdef, ← pow_succ', show 14 - (n + 1) + 1 = 14 - n by omega]
      have hVa := abs_le.mp (show |V| ≤ 262144 * M - 128 by linarith)
      have hwa := abs_le.mp huob
      simp only [o3bcLevelAddends, addendWalkExceptional, not_or]
      constructor
      · intro h
        have h' := o3bc_zsmul_mem_exc u _ _ h
        rw [hAW, hC, smul_smul, zsmul_mem_fig14ExceptionalPoints_iff W hW hW0] at h'
        obtain ⟨e, he, hd⟩ := h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have hz := Int.eq_zero_of_abs_lt_dvd hd (by
          rw [b1c_order_int, abs_lt]
          rcases he with rfl | rfl | rfl | rfl <;> constructor <;> omega)
        rcases he with rfl | rfl | rfl | rfl <;> omega
      · apply o3bc_valuation_walk B hB hB0 u hu hu1 ds _ (65536 * V + u * o)
          (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by omega)
        · rw [zsmul_add, hAW, hC, smul_smul, ← add_zsmul]
        · omega
        · rw [← hn, hstep]
          have hg : |65536 * V + u * o| ≤ 262144 * (65536 * M) - 128 := by
            rw [abs_le]
            constructor <;> omega
          linarith

/-- **The O-row ratio** (note §5.2): if the first digit `vs` is an O row of `d • G`, then for every
first digit `v`, `b*·P(v) = T·2^256·H` with `b* = odd₇(vs % 128)` and
`T = b*·odd₉(v / 128) − odd₉(vs / 128)·odd₇(v % 128)`. -/
theorem o3bc_oRow_scale (d vs v : ℕ) (hO : a3FirstTable (d • G) vs = 0) :
    signedTableOdd 64 (vs % 128) • a3FirstTable (d • G) v =
      (signedTableOdd 64 (vs % 128) * signedTableOdd 256 (v / 128) -
        signedTableOdd 256 (vs / 128) * signedTableOdd 64 (v % 128)) • (65536 ^ 16 • b1H) := by
  rw [o3bc_firstTable_scalar] at hO ⊢
  have e : (65536 ^ 16 • b1H) = (2 ^ 256 : ℤ) • b1H := by
    rw [← natCast_zsmul]
    norm_num
  have key : signedTableOdd 64 (vs % 128) * o3bcFirstScalar d v =
      (signedTableOdd 64 (vs % 128) * signedTableOdd 256 (v / 128) -
        signedTableOdd 256 (vs / 128) * signedTableOdd 64 (v % 128)) * 2 ^ 256 +
      signedTableOdd 64 (v % 128) * o3bcFirstScalar d vs := by
    unfold o3bcFirstScalar
    ring
  have h2 : (signedTableOdd 64 (v % 128) * o3bcFirstScalar d vs) • b1H = 0 := by
    rw [mul_zsmul, hO, zsmul_zero]
  rw [e, smul_smul, smul_smul, key, add_zsmul, h2, add_zero]

theorem o3bc_signedOdd_abs (half v : ℕ) (hv : v < 2 * half) : |signedTableOdd half v| ≤ 2 * half - 1 := by
  rw [signedTableOdd_value, abs_le]
  constructor <;> omega

/-- The ratio `T` is nonzero off the O rows: `b*` is a unit. -/
theorem o3bc_oRow_T_ne_zero (d vs v : ℕ) (hO : a3FirstTable (d • G) vs = 0)
    (hv : a3FirstTable (d • G) v ≠ 0) :
    signedTableOdd 64 (vs % 128) * signedTableOdd 256 (v / 128) -
      signedTableOdd 256 (vs / 128) * signedTableOdd 64 (v % 128) ≠ 0 := by
  intro hT
  have h := o3bc_oRow_scale d vs v hO
  rw [hT, zero_zsmul, o3bc_firstTable_scalar, smul_smul,
    zsmul_eq_zero_iff_order_dvd b1H b1H_order b1H_ne_zero] at h
  rw [o3bc_firstTable_scalar, Ne, zsmul_eq_zero_iff_order_dvd b1H b1H_order b1H_ne_zero] at hv
  rcases b1c_order_prime_int.dvd_or_dvd h with h1 | h1
  · have ho := o3c_signedTableOdd_odd 64 (vs % 128)
    have hb := o3bc_signedOdd_abs 64 (vs % 128) (by omega)
    apply b1c_not_dvd _ (by omega) _ h1
    rw [b1c_order_int]
    exact lt_of_le_of_lt hb (by norm_num)
  · exact hv h1

theorem o3bc_oRow_T_bound (vs v : ℕ) (hvs : vs < 2 ^ 16) (hv : v < 2 ^ 16) :
    |signedTableOdd 64 (vs % 128) * signedTableOdd 256 (v / 128) -
      signedTableOdd 256 (vs / 128) * signedTableOdd 64 (v % 128)| + 128 ≤ 262144 := by
  have h1 := o3bc_signedOdd_abs 64 (vs % 128) (by omega)
  have h2 := o3bc_signedOdd_abs 256 (v / 128) (by omega)
  have h3 := o3bc_signedOdd_abs 256 (vs / 128) (by omega)
  have h4 := o3bc_signedOdd_abs 64 (v % 128) (by omega)
  have p1 : |signedTableOdd 64 (vs % 128) * signedTableOdd 256 (v / 128)| ≤ 127 * 511 := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using h1) (by simpa using h2) (abs_nonneg _) (by norm_num)
  have p2 : |signedTableOdd 256 (vs / 128) * signedTableOdd 64 (v % 128)| ≤ 511 * 127 := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using h3) (by simpa using h4) (abs_nonneg _) (by norm_num)
  have := abs_sub (signedTableOdd 64 (vs % 128) * signedTableOdd 256 (v / 128))
    (signedTableOdd 256 (vs / 128) * signedTableOdd 64 (v % 128))
  linarith

/-- **Left additions 15..2 are never exceptional off the O rows** of a key with an O row
(note §5.2, valuation). -/
theorem o3bc_oRow_high_not_exceptional (d vs v : ℕ) (hvs : vs < 2 ^ 16) (hv : v < 2 ^ 16)
    (hO : a3FirstTable (d • G) vs = 0) (hv0 : a3FirstTable (d • G) v ≠ 0)
    (ds : List (List Bool)) (hds : ds.length = 14) (hbits : ∀ x ∈ ds, x.length = 16) :
    ¬ addendWalkExceptional (o3bcLevelAddends (65536 ^ 2 • b1H) ds) (a3FirstTable (d • G) v) := by
  have hB : order • (65536 ^ 2 • b1H) = 0 := pow_nsmul_order b1H b1H_order 2
  have hB0 : 65536 ^ 2 • b1H ≠ 0 := pow_nsmul_ne_zero_of_order b1H b1H_order b1H_ne_zero 2
  apply o3bc_valuation_walk (65536 ^ 2 • b1H) hB hB0 (signedTableOdd 64 (vs % 128))
    (o3c_signedTableOdd_odd 64 _) (by simpa using o3bc_signedOdd_abs 64 (vs % 128) (by omega)) ds _ _
    hbits (by omega)
  · rw [o3bc_oRow_scale d vs v hO, hds, ← mul_smul, ← pow_add]
  · exact o3bc_oRow_T_ne_zero d vs v hO hv0
  · rw [hds]
    simpa using o3bc_oRow_T_bound vs v hvs hv

/-! ## 8. Left additions 1 and 0, and the count for keys with an O row -/

/-- **A condition fixed by the low `k` bits**: for every point `s₀` and maps `g`, `h`, at most `4·2^k`
values `X < 2^256` put `s₀ + 2X·H + g(X mod 2^k)` on an exceptional point of `h(X mod 2^k)`. The
point and the low bits fix `X` mod `order` and mod `2^k`, hence `X` (R21's `b1LeftZeroBad_card`
pattern). -/
theorem o3bc_lowBits_card (k : ℕ) (hk : 1 ≤ k) (s₀ : Point) (g h : ℕ → Point) :
    ((Finset.range (2 ^ 256)).filter (fun X : ℕ =>
      s₀ + (2 * (X : ℤ)) • b1H + g (X % 2 ^ k) ∈ fig14ExceptionalPoints (h (X % 2 ^ k)))).card ≤
        4 * 2 ^ k := by
  set F : ℕ → Point → Finset ℕ := fun r T => (Finset.range (2 ^ 256)).filter
    (fun X : ℕ => X % 2 ^ k = r ∧ s₀ + (2 * (X : ℤ)) • b1H + g r = T) with hFdef
  have hF : ∀ r T, (F r T).card ≤ 1 := by
    intro r T
    rw [Finset.card_le_one]
    intro X hX X' hX'
    simp only [hFdef, Finset.mem_filter, Finset.mem_range] at hX hX'
    have e : (2 * (X : ℤ)) • b1H = (2 * (X' : ℤ)) • b1H :=
      add_left_cancel (add_right_cancel (hX.2.2.trans hX'.2.2.symm))
    have hd : (order : ℤ) ∣ (X' : ℤ) - X := by
      have h0 : (2 * ((X' : ℤ) - X)) • b1H = 0 := by
        rw [mul_sub, sub_zsmul, ← e]
        exact add_neg_cancel _
      rw [zsmul_eq_zero_iff_order_dvd b1H b1H_order b1H_ne_zero] at h0
      exact b1c_dvd_of_dvd_two_mul _ h0
    have h1 : X ≡ X' [MOD order] := Nat.modEq_iff_dvd.mpr hd
    have h2 : X ≡ X' [MOD 2 ^ k * order] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (o3c_coprime_two_pow k)).mp
        ⟨hX.2.1.trans hX'.2.1.symm, h1⟩
    have hk2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hb : (2 : ℕ) ^ 256 ≤ 2 ^ k * order :=
      le_trans (by norm_num [order] : (2 : ℕ) ^ 256 ≤ 2 * order) (Nat.mul_le_mul_right _ hk2)
    exact h2.eq_of_lt_of_lt (lt_of_lt_of_le hX.1 hb) (lt_of_lt_of_le hX'.1 hb)
  have hsub : (Finset.range (2 ^ 256)).filter (fun X : ℕ =>
      s₀ + (2 * (X : ℤ)) • b1H + g (X % 2 ^ k) ∈ fig14ExceptionalPoints (h (X % 2 ^ k))) ⊆
      (Finset.range (2 ^ k)).biUnion (fun r => (fig14ExceptionalPoints (h r)).biUnion (F r)) := by
    intro X hX
    simp only [Finset.mem_filter, Finset.mem_range] at hX
    simp only [Finset.mem_biUnion, Finset.mem_range]
    exact ⟨X % 2 ^ k, Nat.mod_lt _ (by positivity), _, hX.2,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hX.1, rfl, rfl⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.range (2 ^ k), ((fig14ExceptionalPoints (h r)).biUnion (F r)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (2 ^ k), ∑ T ∈ fig14ExceptionalPoints (h r), (F r T).card :=
        Finset.sum_le_sum (fun r _ => Finset.card_biUnion_le)
    _ ≤ ∑ r ∈ Finset.range (2 ^ k), ∑ T ∈ fig14ExceptionalPoints (h r), 1 :=
        Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun T _ => hF r T))
    _ ≤ ∑ r ∈ Finset.range (2 ^ k), 4 := by
        apply Finset.sum_le_sum
        intro r _
        rw [← Finset.card_eq_sum_ones]
        exact fig14ExceptionalPoints_card_le _
    _ = 4 * 2 ^ k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- Left 1's step, from the left end point: `s₀ + (2X + 1 − 2^256)·H − c₁ − c₀ ∈ E(c₁)`, with
`c₁ = o₁₆(x₁)·65536·H`, `c₀ = o₁₆(x₀)·H` and the two low digits `x₀ = X mod 2^16`,
`x₁ = ⌊X / 2^16⌋ mod 2^16`. -/
def O3bcLeftOneBad (s₀ : Point) (X : ℕ) : Prop :=
  s₀ + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H - o3bcLevelAddend b1H 1 (X / 65536 % 65536) -
      o3bcLevelAddend b1H 0 (X % 65536) ∈
    fig14ExceptionalPoints (o3bcLevelAddend b1H 1 (X / 65536 % 65536))

/-- Left 0's step, from the left end point: `s₀ + (2X + 1 − 2^256)·H − c₀ ∈ E(c₀)`. -/
def O3bcLeftZeroBad (s₀ : Point) (X : ℕ) : Prop :=
  s₀ + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H - o3bcLevelAddend b1H 0 (X % 65536) ∈
    fig14ExceptionalPoints (o3bcLevelAddend b1H 0 (X % 65536))

/-- **Left 1**: at most `4·2^32` left values per first point (the low 32 bits fix the addends). -/
theorem o3bcLeftOneBad_card (s₀ : Point) :
    ((Finset.range (2 ^ 256)).filter (fun X : ℕ => O3bcLeftOneBad s₀ X)).card ≤ 4 * 2 ^ 32 := by
  have e : (Finset.range (2 ^ 256)).filter (fun X : ℕ => O3bcLeftOneBad s₀ X) =
      (Finset.range (2 ^ 256)).filter (fun X : ℕ =>
        s₀ + (2 * (X : ℤ)) • b1H + ((1 - 2 ^ 256 : ℤ) • b1H -
            o3bcLevelAddend b1H 1 (X % 2 ^ 32 / 65536) - o3bcLevelAddend b1H 0 (X % 2 ^ 32 % 65536)) ∈
          fig14ExceptionalPoints (o3bcLevelAddend b1H 1 (X % 2 ^ 32 / 65536))) := by
    apply Finset.filter_congr
    intro X _
    have h1 : X % 2 ^ 32 / 65536 = X / 65536 % 65536 := by omega
    have h0 : X % 2 ^ 32 % 65536 = X % 65536 := by omega
    have key : s₀ + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H - o3bcLevelAddend b1H 1 (X / 65536 % 65536) -
        o3bcLevelAddend b1H 0 (X % 65536) = s₀ + (2 * (X : ℤ)) • b1H + ((1 - 2 ^ 256 : ℤ) • b1H -
          o3bcLevelAddend b1H 1 (X / 65536 % 65536) - o3bcLevelAddend b1H 0 (X % 65536)) := by
      rw [show (2 * (X : ℤ) + 1 - 2 ^ 256) = 2 * (X : ℤ) + (1 - 2 ^ 256) by ring, add_zsmul]
      abel
    rw [h1, h0, O3bcLeftOneBad, key]
  rw [e]
  exact o3bc_lowBits_card 32 (by norm_num) s₀
    (fun r => (1 - 2 ^ 256 : ℤ) • b1H - o3bcLevelAddend b1H 1 (r / 65536) -
      o3bcLevelAddend b1H 0 (r % 65536))
    (fun r => o3bcLevelAddend b1H 1 (r / 65536))

/-- **Left 0**: at most `4·2^16` left values per first point. -/
theorem o3bcLeftZeroBad_card (s₀ : Point) :
    ((Finset.range (2 ^ 256)).filter (fun X : ℕ => O3bcLeftZeroBad s₀ X)).card ≤ 4 * 2 ^ 16 := by
  have e : (Finset.range (2 ^ 256)).filter (fun X : ℕ => O3bcLeftZeroBad s₀ X) =
      (Finset.range (2 ^ 256)).filter (fun X : ℕ =>
        s₀ + (2 * (X : ℤ)) • b1H + ((1 - 2 ^ 256 : ℤ) • b1H - o3bcLevelAddend b1H 0 (X % 2 ^ 16)) ∈
          fig14ExceptionalPoints (o3bcLevelAddend b1H 0 (X % 2 ^ 16))) := by
    apply Finset.filter_congr
    intro X _
    have key : s₀ + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H - o3bcLevelAddend b1H 0 (X % 65536) =
        s₀ + (2 * (X : ℤ)) • b1H + ((1 - 2 ^ 256 : ℤ) • b1H - o3bcLevelAddend b1H 0 (X % 65536)) := by
      rw [show (2 * (X : ℤ) + 1 - 2 ^ 256) = 2 * (X : ℤ) + (1 - 2 ^ 256) by ring, add_zsmul]
      abel
    rw [show X % 2 ^ 16 = X % 65536 by norm_num, O3bcLeftZeroBad, key]
  rw [e]
  exact o3bc_lowBits_card 16 (by norm_num) s₀
    (fun r => (1 - 2 ^ 256 : ℤ) • b1H - o3bcLevelAddend b1H 0 r) (fun r => o3bcLevelAddend b1H 0 r)

/-- The two low digits of the left value: `X mod 2^16 = x₀` and `⌊X / 2^16⌋ mod 2^16 = x₁`. -/
theorem o3bc_leftValue_low (ds : List (List Bool)) (y₁ y₀ : List Bool)
    (hbits : ∀ x ∈ ds ++ [y₁, y₀], x.length = 16) :
    o3bcLeftValue (ds ++ [y₁, y₀]) % 65536 = boolWordToNat y₀ ∧
      o3bcLeftValue (ds ++ [y₁, y₀]) / 65536 % 65536 = boolWordToNat y₁ := by
  have h0 := b1_word_lt y₀ (hbits y₀ (by simp))
  have h1 := b1_word_lt y₁ (hbits y₁ (by simp))
  rw [o3bcLeftValue, inputScalarWord_value _ hbits]
  simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, windowValue]
  constructor <;> omega

/-- One bad word of a key with an O row costs a hit at left 1, at left 0, or on the right walk:
left additions 15..2 are never exceptional off the O rows (`o3bc_oRow_high_not_exceptional`). -/
theorem o3bcBad_le_split_oRow (Q : Point) (d vs : ℕ) (hd : Q = d • G) (hvs : vs < 2 ^ 16)
    (hO : a3FirstTable Q vs = 0) (firstIn : List Bool) (inputsL inputsR : List (List Bool))
    (hf : firstIn ∈ fourierOutcomes 16) (hl : inputsL ∈ axisInputWords 16)
    (hr : inputsR ∈ axisInputWords 13) :
    (if o3bcBad Q firstIn inputsL inputsR then 1 else 0) ≤
      (if O3bcLeftOneBad (o3bcFirstPoint Q firstIn) (o3bcLeftValue inputsL) then 1 else 0) +
      (if O3bcLeftZeroBad (o3bcFirstPoint Q firstIn) (o3bcLeftValue inputsL) then 1 else 0) +
      (if o3bcFirstPoint Q firstIn + (2 * (o3bcLeftValue inputsL : ℤ) + 1 - 2 ^ 256) • b1H ∈
          walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR then 1 else 0) := by
  subst hd
  by_cases hb : o3bcBad (d • G) firstIn inputsL inputsR = true
  · rw [if_pos hb]
    rcases (o3bcBad_eq_true_iff _ firstIn inputsL inputsR).mp hb with hw | ⟨hO', hw⟩
    · exact absurd ⟨hf, hl, hr⟩ hw
    have hv : boolWordToNat firstIn < 2 ^ 16 := by
      have := boolWordToNat_lt_pow_two firstIn
      rwa [(fourierOutcomes_mem 16 firstIn).mp hf] at this
    unfold O3bcWalkExceptional o3bcAddends at hw
    rw [addendWalkExceptional_append] at hw
    rcases hw with hw | hw
    · obtain ⟨hlen, hbits⟩ := (axisInputWords_mem 16 inputsL).mp hl
      obtain ⟨ds, y₁, y₀, rfl⟩ : ∃ ds y₁ y₀, inputsL = ds ++ [y₁, y₀] := by
        rcases List.eq_nil_or_concat inputsL with h | ⟨l1, y₀, h⟩
        · rw [h] at hlen
          simp at hlen
        rcases List.eq_nil_or_concat l1 with h' | ⟨ds, y₁, h'⟩
        · rw [h, h'] at hlen
          simp at hlen
        exact ⟨ds, y₁, y₀, by rw [h, h']; simp⟩
      have hds : ds.length = 14 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      have hE := o3bcLeftEnd_eq (d • G) firstIn (ds ++ [y₁, y₀]) hl
      rw [o3bcLeftAddends_eq _ _ hlen, o3bcLevelAddends_append, addendWalkExceptional_append] at hw
      rw [o3bcLeftAddends_eq _ _ hlen, o3bcLevelAddends_append, addendWalkEnd_append] at hE
      rcases hw with hw | hw
      · exact absurd hw (o3bc_oRow_high_not_exceptional d vs (boolWordToNat firstIn) hvs hv hO hO'
          ds hds (fun x hx => hbits x (List.mem_append_left _ hx)))
      simp only [o3bcLevelAddends, List.length_cons, List.length_nil, addendWalkExceptional,
        addendWalkEnd, or_false] at hw hE
      obtain ⟨hx0, hx1⟩ := o3bc_leftValue_low ds y₁ y₀ hbits
      rcases hw with hw | hw
      · have h1 : O3bcLeftOneBad (o3bcFirstPoint (d • G) firstIn) (o3bcLeftValue (ds ++ [y₁, y₀])) := by
          unfold O3bcLeftOneBad
          rw [hx0, hx1, ← hE]
          convert hw using 1
          abel
        rw [if_pos h1]
        omega
      · have h0 : O3bcLeftZeroBad (o3bcFirstPoint (d • G) firstIn) (o3bcLeftValue (ds ++ [y₁, y₀])) := by
          unfold O3bcLeftZeroBad
          rw [hx0, ← hE]
          convert hw using 1
          abel
        rw [if_pos h0]
        omega
    · rw [o3bcLeftEnd_eq (d • G) firstIn inputsL hl, o3bcRightAddends_eq,
        ← walkExceptional_iff_addendWalk] at hw
      rw [if_pos (mem_walkBadList_of_walkExceptional (d • G) _ _ _ hw)]
      omega
  · rw [if_neg hb]
    omega

set_option exponentiation.threshold 500 in
/-- **B1.10d, keys with an O row** (note §5.2, valuation): for `Q = d • G` with an O row, at most
`2^258 + 2^242 + 104·2^224` of the `2^480` words are bad outside the O rows. Left additions 15..2
are never exceptional there (`o3bc_oRow_high_not_exceptional`); left 1 costs `2^16·2^34·2^208`,
left 0 `2^16·2^18·2^208` and the right walk `2^16·104·2^208`. -/
theorem o3bcBadCount_le_of_oRow (Q : Point) (d : ℕ) (hd : Q = d • G)
    (hO : ∃ v < 2 ^ 16, a3FirstTable Q v = 0) :
    o3bcBadCount Q ≤ 2 ^ 258 + 2 ^ 242 + 104 * 2 ^ 224 := by
  obtain ⟨vs, hvs, hOv⟩ := hO
  set W1 : List Bool → ℕ → ℕ := fun firstIn X =>
    if O3bcLeftOneBad (o3bcFirstPoint Q firstIn) X then 1 else 0 with hW1
  set W0 : List Bool → ℕ → ℕ := fun firstIn X =>
    if O3bcLeftZeroBad (o3bcFirstPoint Q firstIn) X then 1 else 0 with hW0
  set RW : List Bool → List (List Bool) → ℕ → ℕ := fun firstIn inputsR X =>
    if o3bcFirstPoint Q firstIn + (2 * (X : ℤ) + 1 - 2 ^ 256) • b1H ∈
      walkBadList Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR then 1 else 0 with hRW
  have hstep1 : o3bcBadCount Q ≤ ((fourierOutcomes 16).map (fun firstIn =>
      ((axisInputWords 16).map (fun inputsL => ((axisInputWords 13).map (fun inputsR =>
        W1 firstIn (o3bcLeftValue inputsL) + W0 firstIn (o3bcLeftValue inputsL) +
          RW firstIn inputsR (o3bcLeftValue inputsL))).sum)).sum)).sum := by
    unfold o3bcBadCount
    apply List.sum_le_sum; intro firstIn hf
    apply List.sum_le_sum; intro inputsL hl
    apply List.sum_le_sum; intro inputsR hr
    exact o3bcBad_le_split_oRow Q d vs hd hvs hOv firstIn inputsL inputsR hf hl hr
  have h1 := o3bc_leftTerm_le W1 (4 * 2 ^ 32) (fun firstIn => by
    rw [hW1, b1c_list_range_count]
    exact o3bcLeftOneBad_card _)
  have h0 := o3bc_leftTerm_le W0 (4 * 2 ^ 16) (fun firstIn => by
    rw [hW0, b1c_list_range_count]
    exact o3bcLeftZeroBad_card _)
  have hR := o3bc_rightTerm_le Q
  calc o3bcBadCount Q ≤ _ := hstep1
    _ = ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
          ((axisInputWords 13).map (fun _ => W1 firstIn (o3bcLeftValue inputsL))).sum)).sum)).sum +
        ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
          ((axisInputWords 13).map (fun _ => W0 firstIn (o3bcLeftValue inputsL))).sum)).sum)).sum +
        ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun inputsL =>
          ((axisInputWords 13).map (fun inputsR =>
            RW firstIn inputsR (o3bcLeftValue inputsL))).sum)).sum)).sum := by
        simp only [List.sum_map_add]
    _ ≤ 2 ^ 16 * (2 ^ (16 * 13) * (4 * 2 ^ 32)) + 2 ^ 16 * (2 ^ (16 * 13) * (4 * 2 ^ 16)) +
        2 ^ 16 * (2 ^ (16 * 13) * 104) := add_le_add (add_le_add h1 h0) hR
    _ = 2 ^ 258 + 2 ^ 242 + 104 * 2 ^ 224 := by norm_num

/-- The count for keys with an O row (note §5.2): at most `2^280` of the `2^480` words, i.e. `2^-200`. -/
def O3bcORowBadCountBound (Q : Point) : Prop := o3bcBadCount Q ≤ 2 ^ 280

set_option exponentiation.threshold 500 in
/-- **B1.10d, the bound for keys with an O row** (`2^-200` of the words). -/
theorem o3bcORowBadCountBound_holds (Q : Point) (d : ℕ) (hd : Q = d • G)
    (hO : ∃ v < 2 ^ 16, a3FirstTable Q v = 0) : O3bcORowBadCountBound Q := by
  unfold O3bcORowBadCountBound
  calc o3bcBadCount Q ≤ 2 ^ 258 + 2 ^ 242 + 104 * 2 ^ 224 := o3bcBadCount_le_of_oRow Q d hd hO
    _ ≤ 2 ^ 280 := by norm_num

/-! ## 9. The O rows as word counts, and the zero key -/

/-- The number of first digits (of the `2^16`) that are O rows of the key. -/
def o3bcORowCount (Q : Point) : ℕ :=
  ((fourierOutcomes 16).map (fun firstIn => if O3bcORow Q firstIn then 1 else 0)).sum

/-- **B1.10d (1), the O rows** (note §5.1): at most 128 of the `2^16` first digits, for every key. -/
theorem o3bcORowCount_le (Q : Point) : o3bcORowCount Q ≤ 128 := by
  unfold o3bcORowCount O3bcORow o3bcFirstPoint
  rw [o3c_mid_sum (fun v => if a3FirstTable Q v = 0 then 1 else 0), b1c_list_range_count]
  exact o3bcORow_card Q

/-- B1.10g's case split: a key has an O row (`o3bcORowBadCountBound_holds`) or none (`ε = 0`). -/
theorem o3bc_oRow_dichotomy (Q : Point) :
    (∃ v < 2 ^ 16, a3FirstTable Q v = 0) ∨ o3bcORowCount Q = 0 := by
  by_cases h : ∃ v < 2 ^ 16, a3FirstTable Q v = 0
  · exact Or.inl h
  · right
    push_neg at h
    unfold o3bcORowCount O3bcORow o3bcFirstPoint
    rw [o3c_mid_sum (fun v => if a3FirstTable Q v = 0 then 1 else 0), b1c_list_range_count,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact h v (Finset.mem_range.mp hv)

/-- The O-row words: each O-row first digit carries all `2^464` left and right words. -/
theorem o3bcORowWords_eq (Q : Point) :
    ((fourierOutcomes 16).map (fun firstIn => ((axisInputWords 16).map (fun _ =>
      ((axisInputWords 13).map (fun _ => if O3bcORow Q firstIn then 1 else 0)).sum)).sum)).sum =
        2 ^ (16 * 16) * (2 ^ (16 * 13) * o3bcORowCount Q) := by
  unfold o3bcORowCount
  simp only [o3c_sum_const, axisInputWords_length]
  rw [List.sum_map_mul_left, List.sum_map_mul_left]

/-- The O-row mass `ε = n_O·2^-16 ≤ 2^-9` (B1.10e's `ε`). -/
theorem o3bcORowCount_mass_le (Q : Point) :
    ((1 : ℝ) / 2) ^ 16 * (o3bcORowCount Q : ℝ) ≤ ((1 : ℝ) / 2) ^ 9 := by
  have hc : (o3bcORowCount Q : ℝ) ≤ 128 := by exact_mod_cast o3bcORowCount_le Q
  calc ((1 : ℝ) / 2) ^ 16 * (o3bcORowCount Q : ℝ) ≤ ((1 : ℝ) / 2) ^ 16 * 128 := by gcongr
    _ = ((1 : ℝ) / 2) ^ 9 := by norm_num

/-- At `Q = O` no first digit is an O row: the first point is `odd₉(v/128)·2^256·H ≠ 0`. -/
theorem o3bc_zero_no_oRow (v : ℕ) (hv : v < 2 ^ 16) : a3FirstTable 0 v ≠ 0 := by
  unfold a3FirstTable
  simp only [signedWindowHalfPoint, nsmul_zero, smul_zero, add_zero]
  exact o3c_zsmul_ne_zero _ (o3c_two_pow_nsmul_order _ b1H_order 256)
    (o3c_two_pow_nsmul_ne_zero _ b1H_order b1H_ne_zero 256) _ (o3c_signedTableOdd_odd 256 _)
    (o3c_signedTableOdd_abs 256 _ (by omega) (by norm_num))

/-- A key `d • G` with an O row is not `O`. -/
theorem o3bc_ne_zero_of_oRow (Q : Point) (hO : ∃ v < 2 ^ 16, a3FirstTable Q v = 0) : Q ≠ 0 := by
  rintro rfl
  obtain ⟨v, hv, h⟩ := hO
  exact o3bc_zero_no_oRow v hv h

/-! ## 10. The operational count: zero addends are bad (review-B1.9) -/

/-- For an eligible key no addend of O3b's walk is `0` on a well-formed word. -/
theorem o3bcAddends_ne_zero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (inputsL inputsR : List (List Bool)) (hl : inputsL ∈ axisInputWords 16)
    (hr : inputsR ∈ axisInputWords 13) :
    ∀ C ∈ o3bcAddends Q inputsL inputsR, C ≠ 0 := by
  have hl' := ((axisInputWords_mem 16 inputsL).mp hl).2
  have hr' := ((axisInputWords_mem 13 inputsR).mp hr).2
  intro C hC
  simp only [o3bcAddends, List.mem_append] at hC
  rcases hC with hC | hC
  · obtain ⟨W, _, x, hx, rfl⟩ := o3c_mem_zipWith _ _ _ C hC
    exact o3c_windowDigitPoint_ne_zero (W.key Q) (W.key_order Q hQ) (W.key_ne_zero Q hn)
      W.template _ (b1_word_lt x (hl' x hx))
  · obtain ⟨W, _, x, hx, rfl⟩ := o3c_mem_zipWith _ _ _ C hC
    exact o3c_windowDigitPoint_ne_zero (W.key Q) (W.key_order Q hQ) (W.key_ne_zero Q hn)
      W.template _ (b1_word_lt x (hr' x hx))

/-- O3b's operational bad words outside the O rows: bad words, and words with a zero addend, which
B1's correction-free window cannot add exactly. -/
def O3bcOpBadWord (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) : Prop :=
  O3bcBadWord Q firstIn inputsL inputsR ∨
    (¬ O3bcORow Q firstIn ∧ (0 : Point) ∈ o3bcAddends Q inputsL inputsR)

def o3bcOpBad (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) : Bool := by
  classical
  exact decide (O3bcOpBadWord Q firstIn inputsL inputsR)

theorem o3bcOpBad_eq_true_iff (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) :
    o3bcOpBad Q firstIn inputsL inputsR = true ↔ O3bcOpBadWord Q firstIn inputsL inputsR := by
  unfold o3bcOpBad
  exact decide_eq_true_iff

theorem o3bcOpBad_eq_false_iff (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) :
    o3bcOpBad Q firstIn inputsL inputsR = false ↔ ¬ O3bcOpBadWord Q firstIn inputsL inputsR := by
  unfold o3bcOpBad
  exact decide_eq_false_iff_not

def o3bcOpBadCount (Q : Point) : ℕ :=
  ((fourierOutcomes 16).map (fun firstIn =>
    ((axisInputWords 16).map (fun inputsL =>
      ((axisInputWords 13).map (fun inputsR =>
        if o3bcOpBad Q firstIn inputsL inputsR then 1 else 0)).sum)).sum)).sum

def O3bcOpBadCountBound (Q : Point) : Prop := o3bcOpBadCount Q ≤ 2 ^ 457

/-- For an eligible key the operational and the four-point bad words coincide. -/
theorem o3bcOpBad_eq_of_eligible (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (firstIn : List Bool) (inputsL inputsR : List (List Bool)) :
    o3bcOpBad Q firstIn inputsL inputsR = o3bcBad Q firstIn inputsL inputsR := by
  have h : O3bcOpBadWord Q firstIn inputsL inputsR ↔ O3bcBadWord Q firstIn inputsL inputsR := by
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · by_contra hb
        simp only [O3bcBadWord, not_or, not_not] at hb
        obtain ⟨⟨_, hl, hr⟩, _⟩ := hb
        exact o3bcAddends_ne_zero Q hQ hn inputsL inputsR hl hr 0 h rfl
    · exact Or.inl
  cases hb : o3bcBad Q firstIn inputsL inputsR
  · rw [o3bcOpBad_eq_false_iff, h, ← o3bcBad_eq_false_iff]
    exact hb
  · rw [o3bcOpBad_eq_true_iff, h, ← o3bcBad_eq_true_iff]
    exact hb

theorem o3bcOpBadCount_eq_of_eligible (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    o3bcOpBadCount Q = o3bcBadCount Q := by
  unfold o3bcOpBadCount o3bcBadCount
  simp only [o3bcOpBad_eq_of_eligible Q hQ hn]

theorem o3bc_order_nsmul_of_eligible (Q : Point) (d : ℕ) (hd : Q = d • G) : order • Q = 0 := by
  rw [hd, smul_comm, generator_nsmul_eq_zero, nsmul_zero]

/-- **B1.10d, the operational count for eligible keys** (`order • Q = 0`, `Q ≠ 0`). -/
theorem o3bcOpBadCount_le (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    o3bcOpBadCount Q ≤ 2 ^ 456 + 30 * 2 ^ 448 + 104 * 2 ^ 224 := by
  rw [o3bcOpBadCount_eq_of_eligible Q hQ hn]
  exact o3bcBadCount_le Q

theorem o3bcOpBadCountBound_holds (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    O3bcOpBadCountBound Q := by
  unfold O3bcOpBadCountBound
  rw [o3bcOpBadCount_eq_of_eligible Q hQ hn]
  exact o3bcBadCountBound_holds Q

/-- **B1.10d, the operational count for the challenge's eligible keys** `Q ≠ 0`, `Q = d • G`. -/
theorem o3bcOpBadCountBound_of_eligible (Q : Point) (d : ℕ) (hn : Q ≠ 0) (hd : Q = d • G) :
    O3bcOpBadCountBound Q :=
  o3bcOpBadCountBound_holds Q (o3bc_order_nsmul_of_eligible Q d hd) hn

/-- **B1.10d, the operational count for keys with an O row** (`Q = d • G`; such a key is not `O`). -/
theorem o3bcOpBadCount_le_of_oRow (Q : Point) (d : ℕ) (hd : Q = d • G)
    (hO : ∃ v < 2 ^ 16, a3FirstTable Q v = 0) :
    o3bcOpBadCount Q ≤ 2 ^ 258 + 2 ^ 242 + 104 * 2 ^ 224 := by
  rw [o3bcOpBadCount_eq_of_eligible Q (o3bc_order_nsmul_of_eligible Q d hd)
    (o3bc_ne_zero_of_oRow Q hO)]
  exact o3bcBadCount_le_of_oRow Q d hd hO

theorem o3bcOpORowBadCount_le (Q : Point) (d : ℕ) (hd : Q = d • G)
    (hO : ∃ v < 2 ^ 16, a3FirstTable Q v = 0) : o3bcOpBadCount Q ≤ 2 ^ 280 := by
  rw [o3bcOpBadCount_eq_of_eligible Q (o3bc_order_nsmul_of_eligible Q d hd)
    (o3bc_ne_zero_of_oRow Q hO)]
  exact o3bcORowBadCountBound_holds Q d hd hO

/-- **At `Q = O` every well-formed word is operationally bad**: no first digit is an O row, and the
right addends `o₁₆(y)·2^(16j)·h·O` are `0`. -/
theorem o3bcOpBadWord_zero (firstIn : List Bool) (inputsL inputsR : List (List Bool)) :
    O3bcOpBadWord 0 firstIn inputsL inputsR := by
  by_cases hw : firstIn ∈ fourierOutcomes 16 ∧ inputsL ∈ axisInputWords 16 ∧
      inputsR ∈ axisInputWords 13
  · obtain ⟨hf, _, hr⟩ := hw
    right
    refine ⟨fun h => o3bc_zero_no_oRow (boolWordToNat firstIn) ?_ h, ?_⟩
    · have := boolWordToNat_lt_pow_two firstIn
      rwa [(fourierOutcomes_mem 16 firstIn).mp hf] at this
    · obtain ⟨hlen, _⟩ := (axisInputWords_mem 13 inputsR).mp hr
      match inputsR, hlen with
      | y :: _, _ =>
        rw [o3bcAddends, o3bcRightAddends_eq]
        apply List.mem_append_right
        rw [rightOddIndices, List.ofFn_succ, List.zipWith_cons_cons]
        apply List.mem_cons.mpr
        left
        simp [windowDigitPoint, signedWindowHalfPoint]
  · exact Or.inl (Or.inl hw)

set_option exponentiation.threshold 500 in
theorem o3bcOpBadCount_zero : o3bcOpBadCount 0 = 2 ^ 480 := by
  have h1 : ∀ firstIn inputsL inputsR, o3bcOpBad 0 firstIn inputsL inputsR = true :=
    fun firstIn inputsL inputsR => (o3bcOpBad_eq_true_iff _ _ _ _).mpr
      (o3bcOpBadWord_zero firstIn inputsL inputsR)
  unfold o3bcOpBadCount
  simp only [h1, if_true, o3c_sum_const, fourierOutcomes_length, axisInputWords_length]
  norm_num

set_option exponentiation.threshold 500 in
/-- The eligibility hypotheses of the operational count are needed. -/
theorem o3bc_not_opBadCountBound_zero : ¬ O3bcOpBadCountBound 0 := by
  unfold O3bcOpBadCountBound
  rw [o3bcOpBadCount_zero, Nat.pow_le_pow_iff_right (by norm_num)]
  omega

/-! ## 11. Non-vacuity witnesses -/

/-- **The generator has no O row**: `P(v) = 2^208·(2^48·odd₉ + odd₇)·H` and `0 < |2^48·odd₉ + odd₇| < order`. -/
theorem o3bc_generator_no_oRow (v : ℕ) (hv : v < 2 ^ 16) : a3FirstTable G v ≠ 0 := by
  have h := o3bc_firstTable_scalar 1 v
  rw [one_nsmul] at h
  have hz : o3bcFirstScalar 1 v = 2 ^ 208 * (281474976710656 * signedTableOdd 256 (v / 128) +
      signedTableOdd 64 (v % 128)) := by
    unfold o3bcFirstScalar
    push_cast
    ring
  rw [h, Ne, zsmul_eq_zero_iff_order_dvd b1H b1H_order b1H_ne_zero, hz]
  intro hd
  rcases b1c_order_prime_int.dvd_or_dvd hd with h1 | h1
  · apply b1c_not_dvd _ (by positivity) _ h1
    rw [abs_of_pos (by positivity), b1c_order_int]
    norm_num
  · have ho := o3c_signedTableOdd_odd 64 (v % 128)
    have h9 := abs_le.mp (o3bc_signedOdd_abs 256 (v / 128) (by omega))
    have h7 := abs_le.mp (o3bc_signedOdd_abs 64 (v % 128) (by omega))
    apply b1c_not_dvd _ (by omega) _ h1
    rw [b1c_order_int, abs_lt]
    constructor <;> omega

/-- The generator satisfies the hypotheses of the operational count (`d = 1`). -/
theorem o3bcOpBadCountBound_generator : O3bcOpBadCountBound G :=
  o3bcOpBadCountBound_of_eligible G 1 G_ne_zero (one_nsmul G).symm

/-- **A key with an O row**: `d₁ = order − 2^48` (`p = 1` in note §5.1), whose digit 40959 loads `O`
(R8's `a3FirstTable_zero_witness`). -/
theorem o3bc_oRow_witness : ∃ v < 2 ^ 16, a3FirstTable (a3FirstZeroKey • G) v = 0 :=
  ⟨40959, by norm_num, a3FirstTable_zero_witness⟩

theorem o3bcORowBadCountBound_witness : O3bcORowBadCountBound (a3FirstZeroKey • G) :=
  o3bcORowBadCountBound_holds _ a3FirstZeroKey rfl o3bc_oRow_witness

/-- At `d₁ = −2^48` every right part `r < 128` has its O row `v = 128·(r + 192) + r`, where
`odd₉(r + 192) = odd₇(r)`: the O-row bound 128 is attained (`ε = 2^-9`, note §5.1). -/
theorem o3bcORowCount_zeroKey : o3bcORowCount (a3FirstZeroKey • G) = 128 := by
  apply le_antisymm (o3bcORowCount_le _)
  unfold o3bcORowCount O3bcORow o3bcFirstPoint
  rw [o3c_mid_sum (fun v => if a3FirstTable (a3FirstZeroKey • G) v = 0 then 1 else 0),
    b1c_list_range_count]
  have himg : (Finset.range 128).image (fun r => 128 * (r + 192) + r) ⊆
      (Finset.range (2 ^ 16)).filter (fun v => a3FirstTable (a3FirstZeroKey • G) v = 0) := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_range] at hv
    obtain ⟨r, hr, rfl⟩ := hv
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [o3bc_firstTable_scalar, zsmul_eq_zero_iff_order_dvd b1H b1H_order b1H_ne_zero]
    unfold o3bcFirstScalar
    rw [show (128 * (r + 192) + r) / 128 = r + 192 by omega,
      show (128 * (r + 192) + r) % 128 = r by omega, signedTableOdd_value, signedTableOdd_value]
    have hk : ((a3FirstZeroKey : ℕ) : ℤ) = (order : ℤ) - 2 ^ 48 := by
      unfold a3FirstZeroKey
      rw [Nat.cast_sub (by norm_num [order])]
      push_cast
      ring
    rw [hk]
    exact ⟨(2 * (r : ℤ) - 127) * 2 ^ 208, by push_cast; ring⟩
  calc 128 = ((Finset.range 128).image (fun r => 128 * (r + 192) + r)).card := by
        rw [Finset.card_image_of_injective _ (by intro a b h; simp only at h; omega),
          Finset.card_range]
    _ ≤ _ := Finset.card_le_card himg

set_option exponentiation.threshold 500 in
/-- Non-vacuity of the good-word hypothesis: for every key some well-formed word is neither an O
row nor bad (at most `2^471` O-row words and `2^457` bad words of `2^480`). -/
theorem o3bc_exists_good_word (Q : Point) :
    ∃ firstIn ∈ fourierOutcomes 16, ∃ inputsL ∈ axisInputWords 16, ∃ inputsR ∈ axisInputWords 13,
      ¬ O3bcORow Q firstIn ∧ o3bcBad Q firstIn inputsL inputsR = false := by
  by_contra hall
  push_neg at hall
  have hw : ∀ firstIn ∈ fourierOutcomes 16, ∀ inputsL ∈ axisInputWords 16,
      ∀ inputsR ∈ axisInputWords 13,
        1 ≤ (if O3bcORow Q firstIn then 1 else 0) +
          (if o3bcBad Q firstIn inputsL inputsR then 1 else 0) := by
    intro firstIn hf inputsL hl inputsR hr
    by_cases hO : O3bcORow Q firstIn
    · rw [if_pos hO]
      omega
    · have hb : o3bcBad Q firstIn inputsL inputsR = true := by
        have := hall firstIn hf inputsL hl inputsR hr hO
        simpa using this
      rw [if_neg hO, if_pos hb]
  have hle : ((fourierOutcomes 16).map (fun _ => ((axisInputWords 16).map (fun _ =>
      ((axisInputWords 13).map (fun _ => 1)).sum)).sum)).sum ≤
        2 ^ (16 * 16) * (2 ^ (16 * 13) * o3bcORowCount Q) + o3bcBadCount Q := by
    rw [← o3bcORowWords_eq]
    unfold o3bcBadCount
    simp only [← List.sum_map_add]
    apply List.sum_le_sum; intro firstIn hf
    apply List.sum_le_sum; intro inputsL hl
    apply List.sum_le_sum; intro inputsR hr
    exact hw firstIn hf inputsL hl inputsR hr
  simp only [o3c_sum_const, fourierOutcomes_length, axisInputWords_length, mul_one] at hle
  have h1 := o3bcORowCount_le Q
  have h2 := o3bcBadCountBound_holds Q
  unfold O3bcBadCountBound at h2
  have h3 : 2 ^ (16 * 16) * (2 ^ (16 * 13) * o3bcORowCount Q) ≤ 2 ^ (16 * 16) * (2 ^ (16 * 13) * 128) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
  norm_num at hle h3 h2
  omega

/-! ## 12. The mass forms for B1.10e and the interface for B1.10b, c and g -/

set_option exponentiation.threshold 500 in
/-- `ε' = 2^-480·#bad ≤ 2^-23` for every key (B1.10e's no-O-row instance). -/
theorem o3bcBadCount_mass_le (Q : Point) :
    ((1 : ℝ) / 2) ^ 480 * (o3bcBadCount Q : ℝ) ≤ ((1 : ℝ) / 2) ^ 23 := by
  have hc : (o3bcBadCount Q : ℝ) ≤ 2 ^ 457 := by exact_mod_cast o3bcBadCountBound_holds Q
  calc ((1 : ℝ) / 2) ^ 480 * (o3bcBadCount Q : ℝ) ≤ ((1 : ℝ) / 2) ^ 480 * 2 ^ 457 := by gcongr
    _ = ((1 : ℝ) / 2) ^ 23 := by
        rw [show 480 = 23 + 457 by norm_num, pow_add, mul_assoc, ← mul_pow]
        norm_num

set_option exponentiation.threshold 500 in
/-- `ε' = 2^-480·#bad ≤ 2^-200` for keys `d • G` with an O row (B1.10e's O-row instance). -/
theorem o3bcBadCount_mass_le_of_oRow (Q : Point) (d : ℕ) (hd : Q = d • G)
    (hO : ∃ v < 2 ^ 16, a3FirstTable Q v = 0) :
    ((1 : ℝ) / 2) ^ 480 * (o3bcBadCount Q : ℝ) ≤ ((1 : ℝ) / 2) ^ 200 := by
  have hc : (o3bcBadCount Q : ℝ) ≤ 2 ^ 280 := by exact_mod_cast o3bcORowBadCountBound_holds Q d hd hO
  calc ((1 : ℝ) / 2) ^ 480 * (o3bcBadCount Q : ℝ) ≤ ((1 : ℝ) / 2) ^ 480 * 2 ^ 280 := by gcongr
    _ = ((1 : ℝ) / 2) ^ 200 := by
        rw [show 480 = 200 + 280 by norm_num, pow_add, mul_assoc, ← mul_pow]
        norm_num

theorem o3bcOpBadCount_mass_le (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) :
    ((1 : ℝ) / 2) ^ 480 * (o3bcOpBadCount Q : ℝ) ≤ ((1 : ℝ) / 2) ^ 23 := by
  rw [o3bcOpBadCount_eq_of_eligible Q hQ hn]
  exact o3bcBadCount_mass_le Q

theorem o3bcOpBadCount_mass_le_of_oRow (Q : Point) (d : ℕ) (hd : Q = d • G)
    (hO : ∃ v < 2 ^ 16, a3FirstTable Q v = 0) :
    ((1 : ℝ) / 2) ^ 480 * (o3bcOpBadCount Q : ℝ) ≤ ((1 : ℝ) / 2) ^ 200 := by
  rw [o3bcOpBadCount_eq_of_eligible Q (o3bc_order_nsmul_of_eligible Q d hd)
    (o3bc_ne_zero_of_oRow Q hO)]
  exact o3bcBadCount_mass_le_of_oRow Q d hd hO

/-- The exceptional event in two parts: A3's left walk from the first point, and R0's right walk in
R20's `walkExceptional` form from the left end point (`o3bcLeftEnd_eq`). -/
theorem o3bcWalkExceptional_iff (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) :
    O3bcWalkExceptional Q firstIn inputsL inputsR ↔
      addendWalkExceptional (o3bcLeftAddends Q inputsL) (o3bcFirstPoint Q firstIn) ∨
      walkExceptional Q (rightOddIndices.map (fun w => (w, List.nil))) inputsR
        (addendWalkEnd (o3bcLeftAddends Q inputsL) (o3bcFirstPoint Q firstIn)) := by
  unfold O3bcWalkExceptional o3bcAddends
  rw [addendWalkExceptional_append, o3bcRightAddends_eq, walkExceptional_iff_addendWalk]

/-- A good word off the O rows: its exact walk meets no exceptional point and, for an eligible key,
adds no zero addend (the hypotheses of B1's window agreement, R13's `b1_windowStep_eq_actual`). -/
theorem o3bc_good_word (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (firstIn : List Bool)
    (inputsL inputsR : List (List Bool))
    (hl : inputsL ∈ axisInputWords 16) (hr : inputsR ∈ axisInputWords 13)
    (hO : ¬ O3bcORow Q firstIn) (hb : o3bcOpBad Q firstIn inputsL inputsR = false) :
    ¬ O3bcWalkExceptional Q firstIn inputsL inputsR ∧
      ∀ C ∈ o3bcAddends Q inputsL inputsR, C ≠ 0 := by
  rw [o3bcOpBad_eq_of_eligible Q hQ hn, o3bcBad_eq_false_iff] at hb
  exact ⟨fun h => hb (Or.inr ⟨hO, h⟩), o3bcAddends_ne_zero Q hQ hn inputsL inputsR hl hr⟩

/-- The end point of O3b's exact walk. -/
def o3bcWalkEnd (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool)) : Point :=
  addendWalkEnd (o3bcAddends Q inputsL inputsR) (o3bcFirstPoint Q firstIn)

/-- **The exact walk ends at** `P(v) + (2X + 1 − 2^256)·H + (2Y + 1 − 2^208)·h·Q`, with `X` the
256-bit left value and `Y` the 208-bit right value (most significant digit first). -/
theorem o3bcWalkEnd_eq (Q : Point) (firstIn : List Bool) (inputsL inputsR : List (List Bool))
    (hl : inputsL ∈ axisInputWords 16) (hr : inputsR ∈ axisInputWords 13) :
    o3bcWalkEnd Q firstIn inputsL inputsR =
      o3bcFirstPoint Q firstIn + (2 * (o3bcLeftValue inputsL : ℤ) + 1 - 2 ^ 256) • b1H +
        (2 * (boolWordToNat (inputScalarWord inputsR) : ℤ) + 1 - 2 ^ 208) •
          signedWindowHalfPoint Q order := by
  obtain ⟨hlen, hbits⟩ := (axisInputWords_mem 13 inputsR).mp hr
  unfold o3bcWalkEnd o3bcAddends
  rw [addendWalkEnd_append, o3bcLeftEnd_eq Q firstIn inputsL hl, o3bcRightAddends_eq,
    ← axisInputEnd_eq_addendWalkEnd,
    axisInputEnd_weighted Q Q _ (descendingLabelWeights_map Q Q rightOddIndices
      (right_labels_weights Q)) inputsR (by simp [hlen, rightOddIndices_length]),
    inputScalarWord_value inputsR hbits, descendingOddValue_eq, List.length_map, hlen]
  norm_num

/-! ## 13. The counts in the shape of B1.10b's input sums (R33) -/

/-- A3's `a3InputEnd` along labelled windows is the end of the walk along their digit points. -/
theorem o3bc_a3InputEnd_eq {ι : Type} (digit : ι → ℕ → Point) :
    ∀ (ws : List ι) (inputs : List (List Bool)) (P : Point),
      a3InputEnd digit (ws.map (fun w => (w, List.nil))) inputs P =
        addendWalkEnd (List.zipWith (fun w x => digit w (boolWordToNat x)) ws inputs) P
  | [], _, _ => by simp [a3InputEnd, addendWalkEnd]
  | _ :: _, [], _ => by simp [a3InputEnd, addendWalkEnd]
  | w :: ws, x :: inputs, P => by
      simp only [List.map_cons, a3InputEnd, List.zipWith_cons_cons, addendWalkEnd]
      exact o3bc_a3InputEnd_eq digit ws inputs _

/-- O3b's left addends are A3's left digit points (`a3LeftDigit`) along `a3LeftAdditionOrder`. -/
theorem o3bc_a3LeftInputEnd_eq (Q : Point) (inputsL : List (List Bool)) (P : Point) :
    a3InputEnd (a3LeftDigit Q) (a3LeftAdditionOrder.map (fun W => (W, List.nil))) inputsL P =
      addendWalkEnd (o3bcLeftAddends Q inputsL) P :=
  o3bc_a3InputEnd_eq (a3LeftDigit Q) a3LeftAdditionOrder inputsL P

/-- O3b's right addends are A3's right digit points (`a3RightDigit`) along `List.finRange 13`. -/
theorem o3bcRightAddends_eq_a3 (Q : Point) (inputsR : List (List Bool)) :
    List.zipWith (fun k x => a3RightDigit Q k (boolWordToNat x)) (List.finRange 13) inputsR =
      o3bcRightAddends Q inputsR := by
  rw [o3bcRightAddends_eq, rightOddIndices, List.ofFn_eq_map, List.zipWith_map_left]
  rfl

/-- On a well-formed word, `o3bcBad` is "not an O row and exceptional". -/
theorem o3bcBad_eq_true_iff_of_wellFormed (Q : Point) (firstIn : List Bool)
    (inputsL inputsR : List (List Bool)) (hf : firstIn ∈ fourierOutcomes 16)
    (hl : inputsL ∈ axisInputWords 16) (hr : inputsR ∈ axisInputWords 13) :
    o3bcBad Q firstIn inputsL inputsR = true ↔
      ¬ O3bcORow Q firstIn ∧ O3bcWalkExceptional Q firstIn inputsL inputsR := by
  rw [o3bcBad_eq_true_iff]
  unfold O3bcBadWord
  constructor
  · rintro (h | h)
    · exact absurd ⟨hf, hl, hr⟩ h
    · exact h
  · exact Or.inr

/-- **The count as a real input sum** of B1.10b's shape (`o3bInSum` with
`[¬ O row ∧ exceptional]`, R33), over the same three word lists in the same order. -/
theorem o3bcBadCount_real (Q : Point) :
    (o3bcBadCount Q : ℝ) = ((fourierOutcomes 16).map (fun firstIn =>
      ((axisInputWords 16).map (fun inputsL => ((axisInputWords 13).map (fun inputsR =>
        if ¬ O3bcORow Q firstIn ∧ O3bcWalkExceptional Q firstIn inputsL inputsR
        then (1 : ℝ) else 0)).sum)).sum)).sum := by
  unfold o3bcBadCount
  rw [Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro firstIn hf
  rw [Function.comp_apply, Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro inputsL hl
  rw [Function.comp_apply, Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro inputsR hr
  rw [Function.comp_apply]
  by_cases h : ¬ O3bcORow Q firstIn ∧ O3bcWalkExceptional Q firstIn inputsL inputsR
  · rw [if_pos h, if_pos ((o3bcBad_eq_true_iff_of_wellFormed Q firstIn inputsL inputsR hf hl hr).mpr h)]
    norm_num
  · rw [if_neg h, if_neg (fun h' =>
      h ((o3bcBad_eq_true_iff_of_wellFormed Q firstIn inputsL inputsR hf hl hr).mp h'))]
    norm_num

/-- The O-row count as a real sum over the first digits (R33's `a3Exact_ORow_mass` shape). -/
theorem o3bcORowCount_real (Q : Point) :
    (o3bcORowCount Q : ℝ) =
      ((fourierOutcomes 16).map (fun firstIn => if O3bcORow Q firstIn then (1 : ℝ) else 0)).sum := by
  unfold o3bcORowCount
  rw [Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro firstIn _
  rw [Function.comp_apply]
  split_ifs <;> norm_num

set_option exponentiation.threshold 500 in
/-- B1.10g's loss term in R33's shape, every key: `2·2^-480·Σ [¬ O row ∧ exceptional] ≤ 2·2^-23`. -/
theorem o3bcBadSum_loss_le (Q : Point) :
    2 * ((1 : ℝ) / 2) ^ 480 * ((fourierOutcomes 16).map (fun firstIn =>
      ((axisInputWords 16).map (fun inputsL => ((axisInputWords 13).map (fun inputsR =>
        if ¬ O3bcORow Q firstIn ∧ O3bcWalkExceptional Q firstIn inputsL inputsR
        then (1 : ℝ) else 0)).sum)).sum)).sum ≤ 2 * ((1 : ℝ) / 2) ^ 23 := by
  rw [← o3bcBadCount_real, mul_assoc]
  exact mul_le_mul_of_nonneg_left (o3bcBadCount_mass_le Q) (by norm_num)

set_option exponentiation.threshold 500 in
/-- B1.10g's loss term in R33's shape, keys `d • G` with an O row: `≤ 2·2^-200`. -/
theorem o3bcBadSum_loss_le_of_oRow (Q : Point) (d : ℕ) (hd : Q = d • G)
    (hO : ∃ v < 2 ^ 16, a3FirstTable Q v = 0) :
    2 * ((1 : ℝ) / 2) ^ 480 * ((fourierOutcomes 16).map (fun firstIn =>
      ((axisInputWords 16).map (fun inputsL => ((axisInputWords 13).map (fun inputsR =>
        if ¬ O3bcORow Q firstIn ∧ O3bcWalkExceptional Q firstIn inputsL inputsR
        then (1 : ℝ) else 0)).sum)).sum)).sum ≤ 2 * ((1 : ℝ) / 2) ^ 200 := by
  rw [← o3bcBadCount_real, mul_assoc]
  exact mul_le_mul_of_nonneg_left (o3bcBadCount_mass_le_of_oRow Q d hd hO) (by norm_num)

/-- B1.10g's O-row mass in R33's shape: `2^-16·Σ [O row] ≤ 2^-9`. -/
theorem o3bcORowSum_mass_le (Q : Point) :
    ((1 : ℝ) / 2) ^ 16 *
      ((fourierOutcomes 16).map (fun firstIn => if O3bcORow Q firstIn then (1 : ℝ) else 0)).sum ≤
        ((1 : ℝ) / 2) ^ 9 := by
  rw [← o3bcORowCount_real]
  exact o3bcORowCount_mass_le Q

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
