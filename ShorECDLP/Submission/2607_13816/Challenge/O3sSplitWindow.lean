import ShorECDLP.Submission.«2607_13816».Challenge.O3sCoordinate

/-!
# B1.9a: the narrow tables and the split window's program (layout O3s)

Layout O3s (`research/notes/B1.9-design.md` §3) splits O3′'s mixed 9 + 7-bit addition into two
pure additions inside one 16-wire bank. The digit `v` sits on the bank wires 855–870 (little endian),
`v_L = v >> 7` on 862–870 and `v_R = v mod 2^7` on 855–861.

- **Tables** (`odd_w(u) = 2u + 1 − 2^w`, `h = (order+1)/2`). The 9-bit table stores the 2^8 magnitudes
  `(2a+1)·h·G` at rows [524288, 524544) of the 983,040-row table (`o3sLeftRow`,
  `o3sLeftCoefficients`); the 7-bit table stores the 2^6 magnitudes `(2a+1)·2^208·h·Q` at rows
  [524544, 524608) (`o3sRightRow`, `o3sRightCoefficients`). Assembling the full table is B1.9b's job, so
  every statement takes a table `coeffs` with the hypothesis `O3sNarrowRows coeffs`
  (witness: `o3sNarrowRows_witness`). Both tables are ±-symmetric: the sign bit selects `±` a stored
  row, which is the signed odd digit (`o3sLeftPoint_signed`, `o3sRightPoint_signed`).
- **Wiring.** Each narrow addition is `coordinateProgramAt` inside the signed-address surround, on the
  internal address wires (9-bit: 846–853; 7-bit: 839–844), path 519…, sign 854, then relabeled onto the
  bank: `o3sLeftPerm` = R0's `windowAddressPerm 855` (846–853 ↦ 862–869, 854 ↦ 870) and
  `o3sRightPerm` = `swap 845 854` then `windowAddressPerm 855` (839–844 ↦ 855–860, 854 ↦ 861).
- **The split window** `o3sSplitWindow` (= `pairWindow` of the two relabeled additions): the 9-bit
  addition, then the 7-bit one, as one closed `OuterWindow` body. The bank's H layer and the Fourier
  block belong to B1.9b and B1.9c.
- **Run.** `o3sSplitWindow_run`: on a table with the narrow rows and a key with `order • Q = 0`, the
  window runs as `o3sSplitSource Q`.
- **Resources** (every constant read, no hypothesis on the key): T 507,927,686 + 507,914,246 =
  1,015,841,932 (`o3sSplitWindow_tCount_uniform`), 29,947,582 + 29,945,662 = 59,893,244 records
  (`o3sSplitWindow_count`), at most 2,736,785,128 gate slots (`o3sSplitWindow_slots`), support inside
  B1's 855 labels `837 :: resetWires` (`o3sSplitWindow_support_static`), well formed
  (`o3sSplitWindow_wellFormed`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## The two narrow tables -/

/-- The 9-bit table's stored row `a`: the magnitude `(2a+1)·h·G` (`a < 256`). -/
def o3sLeftCoefficients (a : Nat) : PointCoeff := coefficients (oddCoefficient 0 (a % 256)) 0

/-- The 7-bit table's stored row `a`: the magnitude `(2a+1)·2^208·h·Q` (`a < 64`). -/
def o3sRightCoefficients (a : Nat) : PointCoeff := coefficients 0 (oddCoefficient 13 (a % 64))

/-- The 9-bit table's rows: [524288, 524544). -/
def o3sLeftRow (l : Nat) : Fin 983040 := ⟨524288 + l % 256, by omega⟩

/-- The 7-bit table's rows: [524544, 524608). -/
def o3sRightRow (l : Nat) : Fin 983040 := ⟨524544 + l % 64, by omega⟩

/-- A 983,040-row table carries O3s's two narrow tables at their rows. -/
def O3sNarrowRows (coeffs : Fin 983040 → PointCoeff) : Prop :=
  (∀ a < 256, coeffs (o3sLeftRow a) = o3sLeftCoefficients a) ∧
  (∀ a < 64, coeffs (o3sRightRow a) = o3sRightCoefficients a)

theorem o3sLeftRow_mod (l : Nat) : o3sLeftRow (l % 256) = o3sLeftRow l := by
  simp only [o3sLeftRow, Nat.mod_mod]

theorem o3sRightRow_mod (l : Nat) : o3sRightRow (l % 64) = o3sRightRow l := by
  simp only [o3sRightRow, Nat.mod_mod]

theorem O3sNarrowRows.left {coeffs : Fin 983040 → PointCoeff} (h : O3sNarrowRows coeffs) (l : Nat) :
    coeffs (o3sLeftRow l) = o3sLeftCoefficients l := by
  rw [← o3sLeftRow_mod, h.1 _ (Nat.mod_lt _ (by decide))]
  simp only [o3sLeftCoefficients, Nat.mod_mod]

theorem O3sNarrowRows.right {coeffs : Fin 983040 → PointCoeff} (h : O3sNarrowRows coeffs) (l : Nat) :
    coeffs (o3sRightRow l) = o3sRightCoefficients l := by
  rw [← o3sRightRow_mod, h.2 _ (Nat.mod_lt _ (by decide))]
  simp only [o3sRightCoefficients, Nat.mod_mod]

/-- A table with both narrow tables and zero coefficients elsewhere: `O3sNarrowRows` is
satisfiable. -/
def o3sNarrowWitnessTable (i : Fin 983040) : PointCoeff :=
  if 524288 ≤ i.val ∧ i.val < 524544 then o3sLeftCoefficients (i.val - 524288)
  else if 524544 ≤ i.val ∧ i.val < 524608 then o3sRightCoefficients (i.val - 524544)
  else coefficients 0 0

theorem o3sNarrowRows_witness : O3sNarrowRows o3sNarrowWitnessTable := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : 524288 ≤ (o3sLeftRow a).val ∧ (o3sLeftRow a).val < 524544 := by
      simp only [o3sLeftRow]; omega
    have h2 : (o3sLeftRow a).val - 524288 = a := by simp only [o3sLeftRow]; omega
    simp only [o3sNarrowWitnessTable, if_pos h1, h2]
  · have h0 : ¬ (524288 ≤ (o3sRightRow a).val ∧ (o3sRightRow a).val < 524544) := by
      simp only [o3sRightRow]; omega
    have h1 : 524544 ≤ (o3sRightRow a).val ∧ (o3sRightRow a).val < 524608 := by
      simp only [o3sRightRow]; omega
    have h2 : (o3sRightRow a).val - 524544 = a := by simp only [o3sRightRow]; omega
    simp only [o3sNarrowWitnessTable, if_neg h0, if_pos h1, h2]

/-- R0's own table carries the 9-bit rows: they are R0's left window 0's first 256 rows. -/
theorem coefficientAt_o3sLeftRow (a : Nat) (ha : a < 256) :
    coefficientAt (o3sLeftRow a) = o3sLeftCoefficients a := by
  have he : o3sLeftRow a = leftIndex 0 ⟨a, by omega⟩ := by
    simp only [o3sLeftRow, leftIndex, Nat.mod_eq_of_lt ha]
    rfl
  rw [he, coefficientAt_left]
  simp only [leftCoefficients, o3sLeftCoefficients, Nat.mod_eq_of_lt ha]
  rfl

/-! ## The table points -/

noncomputable section

/-- The 9-bit table's magnitude points `(2a+1)·h·G`. -/
def o3sLeftPoint (a : Nat) : Point := oddWindowPoint G 0 (a % 256)

/-- The 7-bit table's magnitude points `(2a+1)·2^208·h·Q`. -/
def o3sRightPoint (Q : Point) (a : Nat) : Point := oddWindowPoint Q 13 (a % 64)

/-- The 9-bit addend: `odd₉(u)·h·G` with `odd₉ = signedTableOdd 256`. -/
def o3sLeftAddend (u : Nat) : Point := signedTableOdd 256 u • signedWindowHalfPoint G order

/-- The 7-bit addend: `odd₇(u)·2^208·h·Q` with `odd₇ = signedTableOdd 64`. -/
def o3sRightAddend (Q : Point) (u : Nat) : Point :=
  signedTableOdd 64 u • ((2^208) • signedWindowHalfPoint Q order)

end

theorem o3sLeftCoefficients_point (a : Nat) (Q : Point) (hQ : order • Q = 0) :
    constantPoint Q (o3sLeftCoefficients a) = o3sLeftPoint a := by
  rw [o3sLeftCoefficients, coefficients_point _ _ Q hQ, zero_nsmul, add_zero, oddCoefficient_point]
  rfl

theorem o3sRightCoefficients_point (a : Nat) (Q : Point) (hQ : order • Q = 0) :
    constantPoint Q (o3sRightCoefficients a) = o3sRightPoint Q a := by
  rw [o3sRightCoefficients, coefficients_point _ _ Q hQ, zero_nsmul, zero_add, oddCoefficient_point]
  rfl

theorem o3sLeft_pointTable (coeffs : Fin 983040 → PointCoeff) (h : O3sNarrowRows coeffs)
    (Q : Point) (hQ : order • Q = 0) : pointTableAt coeffs Q o3sLeftRow = o3sLeftPoint := by
  funext l
  simp only [pointTableAt, h.left l, o3sLeftCoefficients_point l Q hQ]

theorem o3sRight_pointTable (coeffs : Fin 983040 → PointCoeff) (h : O3sNarrowRows coeffs)
    (Q : Point) (hQ : order • Q = 0) : pointTableAt coeffs Q o3sRightRow = o3sRightPoint Q := by
  funext l
  simp only [pointTableAt, h.right l, o3sRightCoefficients_point l Q hQ]

/-- ±-symmetry of an odd-magnitude table: the high bit selects `±` the stored row
`signedTableAddress half u`, and the result is the signed odd digit `signedTableOdd half u`. -/
theorem o3s_signed_select {A : Type} [AddCommGroup A] (H : A) (half u : Nat) :
    (if half ≤ u then (2 * signedTableAddress half u + 1) • H
      else -((2 * signedTableAddress half u + 1) • H)) = signedTableOdd half u • H := by
  unfold signedTableOdd
  by_cases h : u < half
  · rw [if_neg (by omega), if_pos h, neg_zsmul, natCast_zsmul]
  · rw [if_pos (by omega), if_neg h, natCast_zsmul]

theorem o3sLeftPoint_signed (u : Nat) (hu : u < 512) :
    (if 256 ≤ u then o3sLeftPoint (signedTableAddress 256 u)
      else -o3sLeftPoint (signedTableAddress 256 u)) = o3sLeftAddend u := by
  have ha := signedTableAddress_bound 256 u (by omega)
  have hp : o3sLeftPoint (signedTableAddress 256 u) =
      (2 * signedTableAddress 256 u + 1) • signedWindowHalfPoint G order := by
    simp only [o3sLeftPoint, oddWindowPoint, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (show signedTableAddress 256 u < 32768 by omega), Nat.mul_zero, pow_zero,
      one_nsmul]
  rw [hp]
  exact o3s_signed_select _ 256 u

theorem o3sRightPoint_signed (Q : Point) (u : Nat) (hu : u < 128) :
    (if 64 ≤ u then o3sRightPoint Q (signedTableAddress 64 u)
      else -o3sRightPoint Q (signedTableAddress 64 u)) = o3sRightAddend Q u := by
  have ha := signedTableAddress_bound 64 u (by omega)
  have hp : o3sRightPoint Q (signedTableAddress 64 u) =
      (2 * signedTableAddress 64 u + 1) • ((2^208) • signedWindowHalfPoint Q order) := by
    simp only [o3sRightPoint, oddWindowPoint, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt (show signedTableAddress 64 u < 32768 by omega)]
  rw [hp]
  exact o3s_signed_select _ 64 u

/-! ## Wiring -/

/-- The 9-bit addition's internal address wires (relabeled onto 862–869). -/
def o3sLeftAddress : List Wire := List.range' 846 8
def o3sLeftPath : List Wire := List.range' 519 8
/-- The 7-bit addition's internal address wires (relabeled onto 855–860). -/
def o3sRightAddress : List Wire := List.range' 839 6
def o3sRightPath : List Wire := List.range' 519 6

/-- The 9-bit addition's bank relabeling: R0's `windowAddressPerm 855`. -/
def o3sLeftPerm : Wire ≃ Wire := windowAddressPerm 855 (by decide)

/-- The 7-bit addition's bank relabeling: the internal sign 854 is first swapped to 845, so that
`windowAddressPerm 855` puts it on 861. -/
def o3sRightPerm : Wire ≃ Wire := (Equiv.swap 845 854).trans (windowAddressPerm 855 (by decide))

theorem o3sLeft_layout : o3sLeftAddress.length ≤ o3sLeftPath.length ∧
    (836 :: o3sLeftAddress ++ o3sLeftPath).Nodup := by decide

theorem o3sRight_layout : o3sRightAddress.length ≤ o3sRightPath.length ∧
    (836 :: o3sRightAddress ++ o3sRightPath).Nodup := by decide

theorem o3sLeftAddress_length : o3sLeftAddress.length = 8 := rfl
theorem o3sRightAddress_length : o3sRightAddress.length = 6 := rfl

/-! ## The programs -/

/-- The 9-bit addition on internal wires: the coordinate program over the 9-bit table inside the
signed-address surround. -/
def o3sLeftPrepared (start : Nat) : (count : Nat) × Straight 983040 start (start+count) :=
  surroundCompiled (signedAddressCircuit 836 854 o3sLeftAddress)
    (signedAddressCircuit 836 854 o3sLeftAddress)
    (coordinateProgramAt 983040 o3sLeftRow o3sLeftAddress o3sLeftPath 854 start)

/-- The 7-bit addition on internal wires. -/
def o3sRightPrepared (start : Nat) : (count : Nat) × Straight 983040 start (start+count) :=
  surroundCompiled (signedAddressCircuit 836 854 o3sRightAddress)
    (signedAddressCircuit 836 854 o3sRightAddress)
    (coordinateProgramAt 983040 o3sRightRow o3sRightAddress o3sRightPath 854 start)

/-! ## Two relabeled segments as one closed window (generic)

Concrete closed windows over these programs make the kernel and the unifier evaluate record counts
(`research/notes/B1.9a.md` §5), so every window fact is first proved for arbitrary segments. -/

/-- Two fixed segments, each relabeled, in sequence. -/
def relabelPair {n : Nat} (e₁ e₂ : Wire ≃ Wire) (p q : FixedSegment n) (start : Nat) :
    (count : Nat) × Straight n start (start+count) :=
  appendCompiled (relabelCompiled e₁ (p start)) (relabelCompiled e₂ (q (start + (p start).1)))

/-- `relabelPair` at cursor 0, as a closed outer-window body. -/
def pairWindow {n : Nat} (e₁ e₂ : Wire ≃ Wire) (p q : FixedSegment n) : OuterWindow n :=
  closedWindow (relabelPair e₁ e₂ p q 0).2

theorem pairWindow_count {n : Nat} (e₁ e₂ : Wire ≃ Wire) (p q : FixedSegment n) :
    (pairWindow e₁ e₂ p q).count = (p 0).1 + (q (0 + (p 0).1)).1 := by
  show 0 + ((p 0).1 + (q (0 + (p 0).1)).1) = _
  rw [Nat.zero_add]

theorem pairWindow_run {n : Nat} (e₁ e₂ : Wire ≃ Wire) (p q : FixedSegment n)
    (read : ConstantBit n → Bool) (a b : AdaptiveCircuit)
    (hp : ∀ start (h : Fin start → Bool), compiledRun (p start) read h = a.run)
    (hq : ∀ start (h : Fin start → Bool), compiledRun (q start) read h = b.run)
    (start : Nat) (history : Fin start → Bool) :
    (((pairWindow e₁ e₂ p q).program start).instantiate read history).run =
      ((a.relabel e₁).seq (b.relabel e₂)).run := by
  simp only [pairWindow, closedWindow_run]
  show compiledRun (relabelPair e₁ e₂ p q 0) read Fin.elim0 = _
  unfold relabelPair
  apply appendCompiled_run_eq
  · exact relabelCompiled_run _ _ _ _ _ (hp 0 Fin.elim0)
  · intro h
    exact relabelCompiled_run _ _ _ _ _ (hq _ h)

theorem pairWindow_tCount {n : Nat} (e₁ e₂ : Wire ≃ Wire) (p q : FixedSegment n)
    (read : ConstantBit n → Bool) (c₁ c₂ : Nat)
    (hp : ∀ start (h : Fin start → Bool), compiledTCount (p start) read h = c₁)
    (hq : ∀ start (h : Fin start → Bool), compiledTCount (q start) read h = c₂)
    (start : Nat) (history : Fin start → Bool) :
    (((pairWindow e₁ e₂ p q).program start).instantiate read history).tCount = c₁ + c₂ := by
  simp only [pairWindow, closedWindow_run]
  show compiledTCount (relabelPair e₁ e₂ p q 0) read Fin.elim0 = _
  unfold relabelPair
  rw [appendCompiled_tCount _ _ _ _ c₂ (fun h => by
    simpa only [relabelCompiled, compiledTCount, relabelStraight_instantiate,
      AdaptiveCircuit.relabel_tCount] using hq _ h)]
  have h0 := hp 0 Fin.elim0
  simp only [relabelCompiled, compiledTCount, relabelStraight_instantiate,
    AdaptiveCircuit.relabel_tCount] at h0 ⊢
  rw [h0]

theorem pairWindow_slots {n : Nat} (e₁ e₂ : Wire ≃ Wire) (p q : FixedSegment n) (b₁ b₂ : Nat)
    (hp : ∀ start, (p start).2.gateSlots ≤ b₁) (hq : ∀ start, (q start).2.gateSlots ≤ b₂)
    (start : Nat) : ((pairWindow e₁ e₂ p q).program start).gateSlots ≤ b₁ + b₂ := by
  simp only [pairWindow, closedWindow, shiftStraight_gateSlots, relabelPair, appendCompiled_slots,
    relabelCompiled_slots]
  exact Nat.add_le_add (hp 0) (hq _)

theorem pairWindow_support {n : Nat} (e₁ e₂ : Wire ≃ Wire) (p q : FixedSegment n) (S : List Wire)
    (hp : ∀ start, (straightWires (p start).2).map e₁ ⊆ S)
    (hq : ∀ start, (straightWires (q start).2).map e₂ ⊆ S) (start : Nat) :
    straightWires ((pairWindow e₁ e₂ p q).program start) ⊆ S := by
  simp only [pairWindow, closedWindow, straightWires_shift, relabelPair, appendCompiled_support,
    relabelCompiled_support, List.append_subset]
  exact ⟨hp 0, hq _⟩

theorem pairWindow_wellFormed {n : Nat} (e₁ e₂ : Wire ≃ Wire) (p q : FixedSegment n)
    (hp : ∀ start, (p start).2.WellFormed) (hq : ∀ start, (q start).2.WellFormed) (start : Nat) :
    ((pairWindow e₁ e₂ p q).program start).WellFormed := by
  apply shiftStraight_wellFormed
  exact appendCompiled_wellFormed _ _ ((relabelStraight_wellFormed _ _).mpr (hp 0))
    ((relabelStraight_wellFormed _ _).mpr (hq _))

/-- O3s's split window body: the 9-bit addition on the bank's high wires, then the 7-bit addition on
its low wires. -/
def o3sSplitWindow : OuterWindow 983040 :=
  pairWindow o3sLeftPerm o3sRightPerm o3sLeftPrepared o3sRightPrepared

/-! ## The sources -/

noncomputable section

def o3sLeftPreparedSource : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 o3sLeftAddress) .done).seq
    ((coordinateSourceAt o3sLeftAddress o3sLeftPath 854 (fun l => fieldValue (o3sLeftPoint l) .x)
        (fun l => fieldValue (o3sLeftPoint l) .y)).seq
      (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 o3sLeftAddress) .done))

def o3sRightPreparedSource (Q : Point) : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 o3sRightAddress) .done).seq
    ((coordinateSourceAt o3sRightAddress o3sRightPath 854
        (fun l => fieldValue (o3sRightPoint Q l) .x) (fun l => fieldValue (o3sRightPoint Q l) .y)).seq
      (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 o3sRightAddress) .done))

/-- The 9-bit addition on the bank. -/
def o3sLeftSource : AdaptiveCircuit := o3sLeftPreparedSource.relabel o3sLeftPerm

/-- The 7-bit addition on the bank. -/
def o3sRightSource (Q : Point) : AdaptiveCircuit := (o3sRightPreparedSource Q).relabel o3sRightPerm

/-- The split window's source: the 9-bit addition, then the 7-bit addition. -/
def o3sSplitSource (Q : Point) : AdaptiveCircuit := o3sLeftSource.seq (o3sRightSource Q)

end

/-! ## Run lemmas -/

theorem o3sLeftPrepared_run (coeffs : Fin 983040 → PointCoeff) (h : O3sNarrowRows coeffs)
    (Q : Point) (hQ : order • Q = 0) (start : Nat) (history : Fin start → Bool) :
    compiledRun (o3sLeftPrepared start) (readConstant coeffs Q) history =
      o3sLeftPreparedSource.run := by
  have hc := coordinateProgramAt_run 983040 o3sLeftRow o3sLeftAddress o3sLeftPath 854 start coeffs Q
    history
  rw [o3sLeft_pointTable coeffs h Q hQ] at hc
  exact surroundCompiled_run _ _ _ _ _ _ hc

theorem o3sRightPrepared_run (coeffs : Fin 983040 → PointCoeff) (h : O3sNarrowRows coeffs)
    (Q : Point) (hQ : order • Q = 0) (start : Nat) (history : Fin start → Bool) :
    compiledRun (o3sRightPrepared start) (readConstant coeffs Q) history =
      (o3sRightPreparedSource Q).run := by
  have hc := coordinateProgramAt_run 983040 o3sRightRow o3sRightAddress o3sRightPath 854 start coeffs
    Q history
  rw [o3sRight_pointTable coeffs h Q hQ] at hc
  exact surroundCompiled_run _ _ _ _ _ _ hc

attribute [local irreducible] o3sLeftPrepared o3sRightPrepared coordinateProgramAt

/-- On any table with the narrow rows and any key with `order • Q = 0`, the split window runs as
its source. -/
theorem o3sSplitWindow_run (coeffs : Fin 983040 → PointCoeff) (h : O3sNarrowRows coeffs)
    (Q : Point) (hQ : order • Q = 0) (start : Nat) (history : Fin start → Bool) :
    ((o3sSplitWindow.program start).instantiate (readConstant coeffs Q) history).run =
      (o3sSplitSource Q).run :=
  pairWindow_run _ _ _ _ _ _ _ (fun s h' => o3sLeftPrepared_run coeffs h Q hQ s h')
    (fun s h' => o3sRightPrepared_run coeffs h Q hQ s h') start history

/-! ## T count, records, slots -/

/-- The signed-address surround adds no T gate, around any core and for any address list. -/
theorem o3sSurround_tCount {n start : Nat} (bits : List Wire)
    (p : (count : Nat) × Straight n start (start+count)) (read : ConstantBit n → Bool)
    (history : Fin start → Bool) (c : Nat) (hp : compiledTCount p read history = c) :
    compiledTCount (surroundCompiled (signedAddressCircuit 836 854 bits)
      (signedAddressCircuit 836 854 bits) p) read history = c := by
  rw [surroundCompiled_tCount (signedAddressCircuit 836 854 bits) (signedAddressCircuit 836 854 bits)
    p (p.2.instantiate read history) read history rfl]
  simp only [AdaptiveCircuit.tCount, adaptive_tCount_seq, signedAddressCircuit_tCount,
    Nat.zero_add, Nat.add_zero]
  exact hp

theorem o3sLeftPrepared_tCount (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) : compiledTCount (o3sLeftPrepared start) read history = 507927686 := by
  unfold o3sLeftPrepared
  apply o3sSurround_tCount
  rw [coordinateProgramAt_tCount_uniform _ _ _ _ _ _ o3sLeft_layout.1 o3sLeft_layout.2 read history,
    o3sLeftAddress_length]
  norm_num

theorem o3sRightPrepared_tCount (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) : compiledTCount (o3sRightPrepared start) read history = 507914246 := by
  unfold o3sRightPrepared
  apply o3sSurround_tCount
  rw [coordinateProgramAt_tCount_uniform _ _ _ _ _ _ o3sRight_layout.1 o3sRight_layout.2 read history,
    o3sRightAddress_length]
  norm_num

theorem o3sLeftPrepared_count (start : Nat) : (o3sLeftPrepared start).1 = 29947582 := by
  unfold o3sLeftPrepared
  rw [surroundCompiled_count, coordinateProgramAt_count _ _ _ _ _ _ o3sLeft_layout.1 o3sLeft_layout.2,
    o3sLeftAddress_length]
  norm_num

theorem o3sRightPrepared_count (start : Nat) : (o3sRightPrepared start).1 = 29945662 := by
  unfold o3sRightPrepared
  rw [surroundCompiled_count,
    coordinateProgramAt_count _ _ _ _ _ _ o3sRight_layout.1 o3sRight_layout.2, o3sRightAddress_length]
  norm_num

/-- The split window records 29,947,582 + 29,945,662 = 59,893,244 bits. -/
theorem o3sSplitWindow_count : o3sSplitWindow.count = 59893244 := by
  rw [o3sSplitWindow, pairWindow_count, o3sLeftPrepared_count, o3sRightPrepared_count]

/-- The split window costs 507,927,686 + 507,914,246 = 1,015,841,932 T under every constant read. -/
theorem o3sSplitWindow_tCount_uniform (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    ((o3sSplitWindow.program start).instantiate read history).tCount = 1015841932 :=
  (pairWindow_tCount _ _ _ _ read _ _ (fun s h => o3sLeftPrepared_tCount s read h)
    (fun s h => o3sRightPrepared_tCount s read h) start history).trans (by norm_num)

theorem o3sLeftPrepared_slots (start : Nat) : (o3sLeftPrepared start).2.gateSlots ≤ 1368647928 := by
  have h := coordinateProgramAt_slots 983040 o3sLeftRow o3sLeftAddress o3sLeftPath 854 start
  rw [o3sLeftAddress_length] at h
  unfold o3sLeftPrepared
  rw [surroundCompiled_slots, signedAddressCircuit_length, o3sLeftAddress_length]
  omega

theorem o3sRightPrepared_slots (start : Nat) : (o3sRightPrepared start).2.gateSlots ≤ 1368137200 := by
  have h := coordinateProgramAt_slots 983040 o3sRightRow o3sRightAddress o3sRightPath 854 start
  rw [o3sRightAddress_length] at h
  unfold o3sRightPrepared
  rw [surroundCompiled_slots, signedAddressCircuit_length, o3sRightAddress_length]
  omega

/-- At most 1,368,647,928 + 1,368,137,200 = 2,736,785,128 gate slots. -/
theorem o3sSplitWindow_slots (start : Nat) :
    (o3sSplitWindow.program start).gateSlots ≤ 2736785128 :=
  (pairWindow_slots _ _ _ _ _ _ o3sLeftPrepared_slots o3sRightPrepared_slots start).trans
    (by norm_num)

/-! ## Support and well-formedness -/

theorem o3sSignedAddress_support (bits : List Wire) (hb : bits ⊆ windowBaseSupport) :
    circuitWires (signedAddressCircuit 836 854 bits) ⊆ windowBaseSupport := by
  have hx (q : Wire) (hq : q ∈ windowBaseSupport) :
      circuitWires (tableXorGates q bits) ⊆ windowBaseSupport := by
    intro z hz
    obtain ⟨g, hg, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    rcases (show z = q ∨ z = w by simpa [gateWires] using hz) with rfl | rfl
    · exact hq
    · exact hb hw
  simpa only [signedAddressCircuit, circuitWires, List.flatMap_append, List.append_subset] using
    And.intro (hx 836 (by simp [windowBaseSupport])) (hx 854 (by simp [windowBaseSupport]))

theorem o3sLeftAddress_support : o3sLeftAddress ⊆ windowBaseSupport := by
  intro w hw
  simp only [o3sLeftAddress, List.mem_range'_1] at hw
  simp only [windowBaseSupport, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1]
  omega

theorem o3sRightAddress_support : o3sRightAddress ⊆ windowBaseSupport := by
  intro w hw
  simp only [o3sRightAddress, List.mem_range'_1] at hw
  simp only [windowBaseSupport, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1]
  omega

theorem o3sPath_support (k : Nat) (hk : k ≤ 15) : List.range' 519 k ⊆ windowBaseSupport := by
  intro w hw
  simp only [List.mem_range'_1] at hw
  simp only [windowBaseSupport, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1]
  omega

theorem o3sRightPerm_apply (w : Wire) :
    o3sRightPerm w = windowAddressPerm 855 (by decide) (Equiv.swap 845 854 w) := rfl

theorem o3s_swap_windowBase (z : Wire) (hz : z ∈ windowBaseSupport) :
    Equiv.swap 845 854 z ∈ windowBaseSupport := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · simp [windowBaseSupport]
  · simp [windowBaseSupport]
  · exact hz

/-- Both bank relabelings send the coordinate allocation into B1's 855 labels. -/
theorem o3sLeftPerm_coordinate (z : Wire) (hz : z ∈ coordinateBaseSupport) :
    o3sLeftPerm z ∈ b1Support := by
  rcases List.mem_cons.mp hz with rfl | h
  · rw [show o3sLeftPerm 837 = 837 from windowAddressPerm_core 855 (by decide) 837 (by decide)]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (windowBaseSupport_relocated z h)

theorem o3sRightPerm_coordinate (z : Wire) (hz : z ∈ coordinateBaseSupport) :
    o3sRightPerm z ∈ b1Support := by
  rcases List.mem_cons.mp hz with rfl | h
  · rw [o3sRightPerm_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
      windowAddressPerm_core 855 (by decide) 837 (by decide)]
    exact List.mem_cons_self
  · rw [o3sRightPerm_apply]
    exact List.mem_cons_of_mem _ (windowBaseSupport_relocated _ (o3s_swap_windowBase z h))

theorem o3sLeftPrepared_support (start : Nat) :
    straightWires (o3sLeftPrepared start).2 ⊆ coordinateBaseSupport := by
  have hs := o3sSignedAddress_support o3sLeftAddress o3sLeftAddress_support
  have hw : windowBaseSupport ⊆ coordinateBaseSupport := List.subset_cons_of_subset 837 (List.Subset.refl _)
  unfold o3sLeftPrepared
  rw [surroundCompiled_support]
  simp only [List.append_subset]
  exact ⟨⟨hs.trans hw, coordinateProgramAt_support_static _ _ _ _ _ _ o3sLeftAddress_support
    (o3sPath_support 8 (by decide)) (by simp [windowBaseSupport])⟩, hs.trans hw⟩

theorem o3sRightPrepared_support (start : Nat) :
    straightWires (o3sRightPrepared start).2 ⊆ coordinateBaseSupport := by
  have hs := o3sSignedAddress_support o3sRightAddress o3sRightAddress_support
  have hw : windowBaseSupport ⊆ coordinateBaseSupport := List.subset_cons_of_subset 837 (List.Subset.refl _)
  unfold o3sRightPrepared
  rw [surroundCompiled_support]
  simp only [List.append_subset]
  exact ⟨⟨hs.trans hw, coordinateProgramAt_support_static _ _ _ _ _ _ o3sRightAddress_support
    (o3sPath_support 6 (by decide)) (by simp [windowBaseSupport])⟩, hs.trans hw⟩

/-- Every wire of the split window lies in B1's 855-label allocation `837 :: resetWires`. -/
theorem o3sSplitWindow_support_static (start : Nat) :
    straightWires (o3sSplitWindow.program start) ⊆ b1Support :=
  pairWindow_support _ _ _ _ _
    (fun s z hz => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      exact o3sLeftPerm_coordinate v (o3sLeftPrepared_support s hv))
    (fun s z hz => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      exact o3sRightPerm_coordinate v (o3sRightPrepared_support s hv)) start

theorem o3sLeftPrepared_wellFormed (start : Nat) : (o3sLeftPrepared start).2.WellFormed := by
  unfold o3sLeftPrepared
  exact surroundCompiled_wellFormed _ _ _
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (coordinateProgramAt_wellFormed _ _ _ _ _ _ o3sLeft_layout.1 o3sLeft_layout.2 (by decide)
      (by decide +kernel))

theorem o3sRightPrepared_wellFormed (start : Nat) : (o3sRightPrepared start).2.WellFormed := by
  unfold o3sRightPrepared
  exact surroundCompiled_wellFormed _ _ _
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (coordinateProgramAt_wellFormed _ _ _ _ _ _ o3sRight_layout.1 o3sRight_layout.2 (by decide)
      (by decide +kernel))

theorem o3sSplitWindow_wellFormed (start : Nat) : (o3sSplitWindow.program start).WellFormed :=
  pairWindow_wellFormed _ _ _ _ o3sLeftPrepared_wellFormed o3sRightPrepared_wellFormed start

end ShorECDLP.Paper2607_13816.ChallengeMigration
