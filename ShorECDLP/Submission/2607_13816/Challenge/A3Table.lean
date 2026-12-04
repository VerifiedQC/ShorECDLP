import ShorECDLP.Submission.«2607_13816».Challenge.A3RowWindow

/-!
# A3.3a: the A3 coefficient table (layout O3) and its 29 addition windows

Layout O3 (`research/notes/A3-design.md` §2.5; DECISIONS D-013). The 983,040 rows are:

| rows | content |
|---|---|
| [0, 32768) | the mixed signed first table (a load; A3.3b): the point of digit 32768 + a |
| [32768, 65536) | left 15: `leftCoefficients 15 a`, the odd multiples (2a+1)·2^240·h·G |
| [65536, 983040) | R0's rows: left 14..0, then right 12..0 (`coefficientAt`) |

The 29 addition windows are left 15, left 14, …, left 0, then right 12, …, right 0.
- R0's 28 windows are reused unchanged at R0's rows (`a3AdditionWindow_reused`).
- R0 has no left 15. It is R0's right window 0 under the key `2^240 • G` (`a3_left15_points`), placed at rows
  [32768, 65536) by `rowWindow` (`Challenge/A3RowWindow.lean`).

Per window, for every key `Q` with `order • Q = 0`:
- `a3AdditionWindow_run_eq`: the run equals that of R0's template window under the window's key;
- `a3AdditionWindow_tCount`: 514,030,776 T;
- `a3AdditionWindow_count`: 30,733,484 records.

The table is plain data (`List.ofFn`), so it does not depend on the public key.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-- Row `a` of the mixed signed first table: the point of digit `v = 32768 + a`, which is
odd₉(v_L)·2^256·h·G + odd₇(v_R)·2^208·h·Q with v_L = 256 + a/128, v_R = a % 128, odd_w(u) = 2u + 1 − 2^w.
The right digit odd₇(v_R) = 2(a % 128) + 1 − 128 is written mod `order`. -/
def a3FirstCoefficients (a : Nat) : PointCoeff :=
  coefficients ((2 * (a / 128) + 1) * 2^256 * ((order+1)/2))
    ((2 * (a % 128) + 1 + (order - 128)) * 2^208 * ((order+1)/2))

theorem a3FirstCoefficients_point (a : Nat) (Q : Point) (hQ : order • Q = 0) :
    constantPoint Q (a3FirstCoefficients a) =
      ((2 * (a / 128) + 1) * 2^256 * ((order+1)/2)) • G +
        ((2 * (a % 128) + 1 + (order - 128)) * 2^208 * ((order+1)/2)) • Q :=
  coefficients_point _ _ Q hQ

/-- The A3 coefficient table, layout O3. -/
def a3CoefficientAt (i : Fin 983040) : PointCoeff :=
  if i.val < 32768 then a3FirstCoefficients i.val
  else if i.val < 65536 then leftCoefficients 15 (i.val - 32768)
  else coefficientAt i

def a3CoefficientTable : List PointCoeff := List.ofFn a3CoefficientAt

theorem a3CoefficientTable_length : a3CoefficientTable.length = 983040 :=
  List.length_ofFn

theorem a3CoefficientTable_get (i : Fin 983040) :
    a3CoefficientTable[i.val]'(by rw [a3CoefficientTable_length]; exact i.isLt) = a3CoefficientAt i := by
  simp only [a3CoefficientTable, List.getElem_ofFn]

def a3FirstIndex (a : Fin 32768) : Fin 983040 := ⟨a.val, by omega⟩
def a3Left15Index (a : Fin 32768) : Fin 983040 := ⟨32768 + a.val, by omega⟩

theorem a3CoefficientAt_first (a : Fin 32768) :
    a3CoefficientAt (a3FirstIndex a) = a3FirstCoefficients a.val := by
  have h1 : (a3FirstIndex a).val < 32768 := a.isLt
  rw [a3CoefficientAt, if_pos h1]
  rfl

theorem a3CoefficientAt_left15 (a : Fin 32768) :
    a3CoefficientAt (a3Left15Index a) = leftCoefficients 15 a.val := by
  have h1 : ¬ (a3Left15Index a).val < 32768 := by dsimp [a3Left15Index]; omega
  have h2 : (a3Left15Index a).val < 65536 := by dsimp [a3Left15Index]; omega
  have h3 : (a3Left15Index a).val - 32768 = a.val := by dsimp [a3Left15Index]; omega
  rw [a3CoefficientAt, if_neg h1, if_pos h2, h3]

theorem windowIndex_ge (w : OddWindow) (a : Fin 32768) : 65536 ≤ (windowIndex w a).val := by
  cases w <;> simp only [windowIndex, leftIndex, rightIndex] <;> omega

/-- R0's 28 addition windows keep R0's rows and coefficients. -/
theorem a3CoefficientAt_window (w : OddWindow) (a : Fin 32768) :
    a3CoefficientAt (windowIndex w a) = oddWindowCoefficients w a := by
  have h := windowIndex_ge w a
  have h1 : ¬ (windowIndex w a).val < 32768 := by omega
  have h2 : ¬ (windowIndex w a).val < 65536 := by omega
  rw [a3CoefficientAt, if_neg h1, if_neg h2]
  exact coefficientAt_window w a

/-- The key under which left 15 is R0's right window 0. -/
def a3Left15Key : Point := (2^240) • G

theorem a3Left15Key_order : order • a3Left15Key = 0 := by
  unfold a3Left15Key
  rw [smul_comm, generator_nsmul_eq_zero, nsmul_zero]

theorem a3Left15Key_ne_zero : a3Left15Key ≠ 0 := by
  letI : Fact (Nat.Prime order) := ⟨order_prime⟩
  intro h
  have ho : addOrderOf G = order := addOrderOf_eq_prime generator_nsmul_eq_zero G_ne_zero
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [ho] at hd
  have h2 : order ∣ 2 := order_prime.dvd_of_dvd_pow hd
  have hle := Nat.le_of_dvd (by decide) h2
  exact absurd hle (by decide)

/-- Left 15's table point is R0's right-window-0 point under the key `2^240 • G`. -/
theorem a3Left15_windowPoint (a : Nat) :
    windowPoint a3Left15Key (.right 0) a = oddWindowPoint G 15 a := by
  simp only [windowPoint, oddWindowPoint, a3Left15Key, signedWindowHalfPoint, Fin.val_zero, Nat.mul_zero,
    pow_zero, one_smul]
  rw [smul_comm ((order+1)/2) (2^240) G]

theorem a3_left15_points (a : Fin 32768) (Q : Point) (hQ : order • Q = 0) :
    constantPoint Q (a3CoefficientAt (a3Left15Index a)) =
      constantPoint a3Left15Key (oddWindowCoefficients (.right 0) a) := by
  rw [a3CoefficientAt_left15, oddWindowCoefficients_point (.right 0) a a3Left15Key a3Left15Key_order,
    a3Left15_windowPoint]
  unfold leftCoefficients
  rw [coefficients_point _ _ Q hQ, zero_nsmul, add_zero, oddCoefficient_point]

theorem a3_rowsLike_left15 (Q : Point) (hQ : order • Q = 0) :
    RowsLike a3CoefficientAt Q a3Left15Index (.right 0) a3Left15Key :=
  rowsLike_of_points _ _ _ _ _ (fun a => a3_left15_points a Q hQ)

theorem a3_rowsLike_window (w : OddWindow) (Q : Point) :
    RowsLike a3CoefficientAt Q (windowIndex w) w Q :=
  readConstant_reindex _ _ _ Q (a3CoefficientAt_window w)

/-- The 29 addition windows of O3: left 15, which R0 does not have, and R0's 28 windows. -/
inductive A3AddWindow where
  | left15
  | reused (w : OddWindow)

/-- The window's 32,768 rows in the A3 table. -/
def A3AddWindow.rows : A3AddWindow → Fin 32768 → Fin 983040
  | .left15 => a3Left15Index
  | .reused w => windowIndex w

/-- The R0 window whose program and lemmas the A3 window reuses. -/
def A3AddWindow.template : A3AddWindow → OddWindow
  | .left15 => .right 0
  | .reused w => w

/-- The key under which the template reads the A3 rows; the public key for R0's own windows. -/
def A3AddWindow.key (Q : Point) : A3AddWindow → Point
  | .left15 => a3Left15Key
  | .reused _ => Q

theorem A3AddWindow.key_order (W : A3AddWindow) (Q : Point) (hQ : order • Q = 0) :
    order • W.key Q = 0 := by
  cases W
  · exact a3Left15Key_order
  · exact hQ

theorem A3AddWindow.key_ne_zero (W : A3AddWindow) (Q : Point) (hn : Q ≠ 0) : W.key Q ≠ 0 := by
  cases W
  · exact a3Left15Key_ne_zero
  · exact hn

theorem A3AddWindow.rowsLike (W : A3AddWindow) (Q : Point) (hQ : order • Q = 0) :
    RowsLike a3CoefficientAt Q W.rows W.template (W.key Q) := by
  cases W
  · exact a3_rowsLike_left15 Q hQ
  · exact a3_rowsLike_window _ Q

/-- The table points the template reads under the window's key. For left 15 they are
`oddWindowPoint G 15 a`; for R0's windows they are R0's. -/
theorem A3AddWindow.points (W : A3AddWindow) (Q : Point) (hQ : order • Q = 0) (a : Fin 32768) :
    constantPoint Q (a3CoefficientAt (W.rows a)) = windowPoint (W.key Q) W.template a.val := by
  cases W
  · change constantPoint Q (a3CoefficientAt (a3Left15Index a)) = windowPoint a3Left15Key (.right 0) a.val
    rw [a3_left15_points a Q hQ, oddWindowCoefficients_point _ a _ a3Left15Key_order]
  · rename_i w
    change constantPoint Q (a3CoefficientAt (windowIndex w a)) = windowPoint Q w a.val
    rw [a3CoefficientAt_window, oddWindowCoefficients_point _ a Q hQ]

def a3AdditionWindow (W : A3AddWindow) : OuterWindow 983040 := rowWindow W.rows

theorem a3AdditionWindow_reused (w : OddWindow) : a3AdditionWindow (.reused w) = actualBatchedWindow w :=
  rowWindow_windowIndex w

/-- Each A3 addition window runs as its R0 template under the window's key. -/
theorem a3AdditionWindow_run_eq (W : A3AddWindow) (Q : Point) (hQ : order • Q = 0)
    (start : Nat) (history : Fin start → Bool) :
    (((a3AdditionWindow W).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (((actualBatchedWindow W.template).program start).instantiate
        (readConstant coefficientAt (W.key Q)) history).run :=
  rowWindow_run_eq _ _ _ _ _ (W.key_order Q hQ) (W.rowsLike Q hQ) start history

theorem a3AdditionWindow_run (W : A3AddWindow) (Q : Point) (hQ : order • Q = 0)
    (start : Nat) (history : Fin start → Bool) :
    (((a3AdditionWindow W).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      ((batchedWindowPreparedSource (W.key Q) W.template).relabel (windowAddressPerm 855 (by decide))).run :=
  rowWindow_run _ _ _ _ _ (W.key_order Q hQ) (W.rowsLike Q hQ) start history

theorem a3AdditionWindow_tCount (W : A3AddWindow) (Q : Point) (hQ : order • Q = 0)
    (start : Nat) (history : Fin start → Bool) :
    (((a3AdditionWindow W).program start).instantiate (readConstant a3CoefficientAt Q) history).tCount =
      514030776 :=
  rowWindow_tCount _ _ _ _ _ (W.key_order Q hQ) (W.rowsLike Q hQ) start history

theorem a3AdditionWindow_count (W : A3AddWindow) : (a3AdditionWindow W).count = 30733484 :=
  rowWindow_count _

/-- Left additions in program order: left 15, then R0's left 14, …, 0. -/
def a3LeftAdditionOrder : List A3AddWindow :=
  .left15 :: List.ofFn (fun k : Fin 15 => .reused (.left ⟨14 - k.val, by omega⟩))

/-- Right additions in program order: R0's right 12, …, 0. -/
def a3RightAdditionOrder : List A3AddWindow :=
  List.ofFn (fun k : Fin 13 => .reused (.right ⟨12 - k.val, by omega⟩))

def a3LeftAdditions : List (OuterWindow 983040) := a3LeftAdditionOrder.map a3AdditionWindow
def a3RightAdditions : List (OuterWindow 983040) := a3RightAdditionOrder.map a3AdditionWindow

theorem a3LeftAdditions_length : a3LeftAdditions.length = 16 := by
  simp [a3LeftAdditions, a3LeftAdditionOrder]

theorem a3RightAdditions_length : a3RightAdditions.length = 13 := by
  simp [a3RightAdditions, a3RightAdditionOrder]

/-- After left 15, the left additions are R0's. -/
theorem a3LeftAdditions_eq : a3LeftAdditions = a3AdditionWindow .left15 :: actualLeftWindows.tail := by
  simp only [a3LeftAdditions, a3LeftAdditionOrder, actualLeftWindows, List.map_cons, List.tail_cons,
    List.map_ofFn, Function.comp_def, a3AdditionWindow_reused]

/-- The right additions are exactly R0's. -/
theorem a3RightAdditions_eq : a3RightAdditions = actualRightWindows := by
  simp only [a3RightAdditions, a3RightAdditionOrder, actualRightWindows, List.map_ofFn, Function.comp_def,
    a3AdditionWindow_reused]

theorem a3Additions_mem (win : OuterWindow 983040) (h : win ∈ a3LeftAdditions ++ a3RightAdditions) :
    ∃ W, win = a3AdditionWindow W := by
  simp only [a3LeftAdditions, a3RightAdditions, ← List.map_append, List.mem_map] at h
  obtain ⟨W, _, rfl⟩ := h
  exact ⟨W, rfl⟩

/-- Every one of the 29 addition windows has 514,030,776 T under the A3 table, for every key. -/
theorem a3Additions_tCount (win : OuterWindow 983040) (h : win ∈ a3LeftAdditions ++ a3RightAdditions)
    (Q : Point) (hQ : order • Q = 0) (start : Nat) (history : Fin start → Bool) :
    ((win.program start).instantiate (readConstant a3CoefficientAt Q) history).tCount = 514030776 := by
  obtain ⟨W, rfl⟩ := a3Additions_mem win h
  exact a3AdditionWindow_tCount W Q hQ start history

/-- Every one of the 29 addition windows writes 30,733,484 records. -/
theorem a3Additions_count (win : OuterWindow 983040) (h : win ∈ a3LeftAdditions ++ a3RightAdditions) :
    win.count = 30733484 := by
  obtain ⟨W, rfl⟩ := a3Additions_mem win h
  exact a3AdditionWindow_count W

theorem a3Additions_length : (a3LeftAdditions ++ a3RightAdditions).length = 29 := by
  rw [List.length_append, a3LeftAdditions_length, a3RightAdditions_length]

/-- Records of the 16 left additions with their 16 Fourier records each. -/
theorem a3LeftAdditions_axisCount : axisCount a3LeftAdditions = 491736000 := by
  rw [axisCount_constant _ 30733484, a3LeftAdditions_length]
  intro win hw
  exact a3Additions_count win (List.mem_append_left _ hw)

/-- Records of the 13 right additions with their 16 Fourier records each (R0's right axis). -/
theorem a3RightAdditions_axisCount : axisCount a3RightAdditions = 399535500 := by
  rw [a3RightAdditions_eq]
  exact actualRightWindows_count

end ShorECDLP.Paper2607_13816.ChallengeMigration
