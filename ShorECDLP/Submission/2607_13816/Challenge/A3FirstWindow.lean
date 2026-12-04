import ShorECDLP.Submission.«2607_13816».Challenge.A3Table
import ShorECDLP.Submission.«2607_13816».Challenge.FirstValidity
import ShorECDLP.Submission.«2607_13816».Challenge.ActualPhysical
import ShorECDLP.Submission.«2607_13816».Challenge.StructuralSupport
import ShorECDLP.Submission.«2607_13816».Challenge.LookupSlots

/-!
# A3.3b: the mixed signed first window of layout O3

Layout O3 (`research/notes/A3-design.md` §2.5; DECISIONS D-013). The first window is the only window that
loads into the empty accumulator. Its 16-bit digit `v` sits on the address wires 855..870:
- `v / 128` (9 bits, wires 862..870) is the left digit, at the multipliers 2^256..2^264 of `G`;
- `v % 128` (7 bits, wires 855..861) is the right digit, at the multipliers 2^208..2^214 of `Q`.

The window loads

    P(v) = odd₉(v / 128)·2^256·h·G + odd₇(v % 128)·2^208·h·Q,   odd₉ = `signedTableOdd 256`, odd₇ = `signedTableOdd 64`,

with `h = (order+1)/2` (`a3FirstTable`). There is no constant term. Complementing all 16 bits negates both odd
digits, so P(65535 − v) = −P(v) (`a3FirstTable_complement`). The table therefore holds only the 32,768 rows
P(32768 + a), which are the A3 rows `a3FirstIndex a` (`Challenge/A3Table.lean`, `a3FirstTable_row`).

The lookup is R0's 16-bit unary-iteration lookup (`firstLookupOps`, `Challenge/PointTable.lean`) with a new leaf.
The leaf for address `v` reads row `signedTableAddress 32768 v` with the field `y` when `v ≥ 32768` and the
field `negY` when `v < 32768` (`a3FirstLeaf`). Every leaf gate is a CX enabled by one constant bit.

Main results, for every key `Q` with `order • Q = 0`:
- `a3FirstLookupOps_circuit`: the template instantiates to `physicalPointLookup (a3FirstTable Q)`;
- `a3FirstWindow_run`, `a3FirstWindow_coherent`: the window loads P(v) for every digit v. Rows whose point is
  the point at infinity are included: `physicalPointLookup_coherent` has no hypothesis on the table;
- `a3_first_window_digit`: the loaded point in terms of the two address banks;
- `a3FirstWindow_tCount` (458,745 T, from `physicalPointLookup_resources`; review note N6) and
  `a3FirstWindow_count` (65,535 records);
- the `FirstWindowInput` lemmas `a3FirstWindow_coherent_input`, `a3FirstWindowState_supported` and
  `a3FirstWindow_branch_supported`.
R0's table-independent `FirstWindowInput` lemmas (`firstWindowInput_start`, `firstWindowInput_prepare`) apply
unchanged. The structural lemmas `a3FirstWindow_tCount_uniform`, `a3FirstWindow_slots`,
`a3FirstWindow_support_static` and `a3FirstWindow_wellFormed` hold for every constant read.
The infinity case is reached: at the valid key (order − 2^48)·G the digit 40959 loads the point at infinity
(`a3FirstTable_zero_witness`).
See `research/notes/A3.3b.md`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## The loaded point -/

/-- The point the A3 first window loads for the 16-bit digit `v`:
odd₉(v / 128)·2^256·h·G + odd₇(v % 128)·2^208·h·Q. -/
noncomputable def a3FirstTable (Q : Point) (v : Nat) : Point :=
  signedTableOdd 256 (v / 128) • ((2^256) • signedWindowHalfPoint G order) +
    signedTableOdd 64 (v % 128) • ((2^208) • signedWindowHalfPoint Q order)

/-- Complementing a signed odd digit negates it. -/
theorem signedTableOdd_complement (half u : Nat) (hu : u < 2 * half) :
    signedTableOdd half (2 * half - 1 - u) = -signedTableOdd half u := by
  rw [signedTableOdd_value, signedTableOdd_value]
  have h : ((2 * half - 1 - u : Nat) : Int) = 2 * (half : Int) - 1 - (u : Int) := by omega
  rw [h]; ring

/-- Complementing all 16 address bits negates the loaded point: P(65535 − v) = −P(v). -/
theorem a3FirstTable_complement (Q : Point) (v : Nat) (hv : v < 65536) :
    a3FirstTable Q (65535 - v) = -a3FirstTable Q v := by
  have hL : (65535 - v) / 128 = 2 * 256 - 1 - v / 128 := by omega
  have hR : (65535 - v) % 128 = 2 * 64 - 1 - v % 128 := by omega
  unfold a3FirstTable
  rw [hL, hR, signedTableOdd_complement 256 _ (by omega), signedTableOdd_complement 64 _ (by omega),
    neg_zsmul, neg_zsmul, neg_add]

/-- A natural multiple `m + (order − n)` acts as the integer `m − n` on a point of order dividing `order`. -/
theorem nsmul_add_order_sub (Y : Point) (hY : order • Y = 0) (m n : Nat) (hn : n ≤ order) :
    (m + (order - n)) • Y = ((m : Int) - (n : Int)) • Y := by
  have hz : (order - n) • Y + n • Y = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel hn, hY]
  have he := eq_neg_of_add_eq_zero_left hz
  rw [sub_zsmul, natCast_zsmul, natCast_zsmul, add_nsmul, he]

theorem order_nsmul_nsmul (P : Point) (hP : order • P = 0) (k : Nat) : order • (k • P) = 0 := by
  rw [smul_comm, hP, nsmul_zero]

/-- Row `a` of the A3 table holds the point of the digit 32768 + a. -/
theorem a3FirstTable_row (Q : Point) (hQ : order • Q = 0) (a : Nat) :
    a3FirstTable Q (32768 + a) = constantPoint Q (a3FirstCoefficients a) := by
  rw [a3FirstCoefficients_point a Q hQ]
  have hL : (32768 + a) / 128 = 256 + a / 128 := by omega
  have hR : (32768 + a) % 128 = a % 128 := by omega
  have hoL : signedTableOdd 256 (256 + a / 128) = ((2 * (a / 128) + 1 : Nat) : Int) := by
    rw [signedTableOdd_value]; omega
  have hoR : signedTableOdd 64 (a % 128) = ((2 * (a % 128) + 1 : Nat) : Int) - ((128 : Nat) : Int) := by
    rw [signedTableOdd_value]; omega
  have hY : order • ((2^208) • signedWindowHalfPoint Q order) = 0 :=
    order_nsmul_nsmul _ (order_nsmul_nsmul _ hQ _) _
  have hleft : signedTableOdd 256 (256 + a / 128) • ((2^256) • signedWindowHalfPoint G order) =
      ((2 * (a / 128) + 1) * 2^256 * ((order+1)/2)) • G := by
    rw [hoL, natCast_zsmul, signedWindowHalfPoint, mul_smul, mul_smul]
  have hright : signedTableOdd 64 (a % 128) • ((2^208) • signedWindowHalfPoint Q order) =
      ((2 * (a % 128) + 1 + (order - 128)) * 2^208 * ((order+1)/2)) • Q := by
    rw [hoR, ← nsmul_add_order_sub _ hY (2 * (a % 128) + 1) 128 (by decide), signedWindowHalfPoint,
      mul_smul, mul_smul]
  unfold a3FirstTable
  rw [hL, hR, hleft, hright]

/-- The signed read: the low half negates the row `signedTableAddress 32768 v`, the high half reads it as is.
Both give P(v), including the digits whose point is infinity. -/
theorem a3FirstTable_signed (Q : Point) (hQ : order • Q = 0) (v : Nat) (hv : v < 65536) :
    (if v < 32768 then -constantPoint Q (a3FirstCoefficients (signedTableAddress 32768 v))
      else constantPoint Q (a3FirstCoefficients (signedTableAddress 32768 v))) = a3FirstTable Q v := by
  unfold signedTableAddress
  split_ifs with h
  · rw [← a3FirstTable_row Q hQ, show 32768 + (32768 - 1 - v) = 65535 - v by omega,
      a3FirstTable_complement Q v hv, neg_neg]
  · rw [← a3FirstTable_row Q hQ, show 32768 + (v - 32768) = v by omega]

/-! ## The signed lookup leaf -/

/-- The constant bits of one leaf: x, then y or −y, then the infinity flag. -/
def a3SignedRefs {n : Nat} (row : Fin n) (neg : Bool) : List (ConstantBit n) :=
  List.ofFn (fun i : Fin 256 => ⟨row, .x, i⟩) ++
  List.ofFn (fun i : Fin 256 => ⟨row, if neg then .negY else .y, i⟩) ++
  [⟨row, .infinity, ⟨0, by decide⟩⟩]

/-- The signed references read the encoding of the row's point, or of its negation. -/
theorem a3SignedRefs_read {n : Nat} (coeffs : Fin n → PointCoeff) (Q : Point) (row : Fin n)
    (neg : Bool) :
    (a3SignedRefs row neg).map (readConstant coeffs Q) =
      pointCoordinateWord (fig14PointEncoding
        (if neg then -constantPoint Q (coeffs row) else constantPoint Q (coeffs row))) := by
  cases neg
  · have h : a3SignedRefs row false = pointRefs row := rfl
    simpa only [h, Bool.false_eq_true, if_false] using pointRefs_read coeffs Q row
  · have hb (b : Bool) : (if b then 1 else 0 : Nat).testBit 0 = b := by cases b <;> rfl
    simp only [a3SignedRefs, if_true, List.map_append, List.map_ofFn, List.map_cons, List.map_nil,
      pointCoordinateWord, constantBits_ofFn, ← pointCoordinates_encoding, pointCoordinates_neg]
    simp only [Function.comp_def, readConstant, fieldValue, hb]

/-- The local 32,768-row table of the first window; `a3FirstIndex` places it in the A3 table. -/
def a3FirstRowCoefficients (a : Fin 32768) : PointCoeff := a3FirstCoefficients a.val

/-- The row read by the leaf for address `l`. -/
def a3FirstRow (l : Nat) : Fin 32768 :=
  ⟨signedTableAddress 32768 (l % 65536), signedTableAddress_bound _ _ (Nat.mod_lt _ (by decide))⟩

/-- The leaf for address `l` reads `negY` when `l` lies in the low half, which holds the negative digits. -/
def a3FirstNeg (l : Nat) : Bool := decide (l % 65536 < 32768)

/-- The leaf of address `l`: one CX per encoded bit, each enabled by one constant bit of the signed row. -/
def a3FirstLeaf (l : Nat) (q : Wire) : List (TemplateGate 32768) :=
  lookupLeafGates q ((a3SignedRefs (a3FirstRow l) (a3FirstNeg l)).zip pointLogicalWires)

theorem a3FirstLeaf_instantiate (coeffs : Fin 32768 → PointCoeff) (Q : Point) (l : Nat) (q : Wire) :
    (a3FirstLeaf l q).flatMap (TemplateGate.instantiate (readConstant coeffs Q)) =
      tableXorGates q (pointTableMask (fun _ =>
        if a3FirstNeg l then -constantPoint Q (coeffs (a3FirstRow l))
        else constantPoint Q (coeffs (a3FirstRow l))) 0) := by
  rw [a3FirstLeaf, lookupLeafGates_instantiate]
  rw [show (fun p : ConstantBit 32768 × Wire => Gate.CX q p.2) =
    (Gate.CX q) ∘ Prod.snd from rfl, ← List.map_map, filtered_zip_mask, a3SignedRefs_read]
  rfl

/-- The leaf of every 16-bit address writes P(l). -/
theorem a3FirstLeaf_point (Q : Point) (hQ : order • Q = 0) (l : Nat) (hl : l < 65536) :
    (if a3FirstNeg l then -constantPoint Q (a3FirstRowCoefficients (a3FirstRow l))
      else constantPoint Q (a3FirstRowCoefficients (a3FirstRow l))) = a3FirstTable Q l := by
  simp only [a3FirstNeg, a3FirstRow, a3FirstRowCoefficients, Nat.mod_eq_of_lt hl, decide_eq_true_eq]
  exact a3FirstTable_signed Q hQ l hl

/-! ## The lookup program -/

/-- R0's 16-bit unary-iteration lookup (`firstLookupOps`) with the signed leaf. -/
def a3FirstLookupOps : List (LookupOp 32768) :=
  unaryLookupOps a3FirstLeaf (tableAddressTree (List.range' 855 16) 0 1) 836 (List.range' 519 16)

/-- The template instantiates to the physical point lookup of P, for every key. -/
theorem a3FirstLookupOps_circuit (Q : Point) (hQ : order • Q = 0) :
    lookupCircuit (readConstant a3FirstRowCoefficients Q) a3FirstLookupOps =
      physicalPointLookup (a3FirstTable Q) := by
  rw [a3FirstLookupOps, unaryLookupOps_circuit]
  unfold physicalPointLookup directPointLookup tableLookupProgram tableLookup
  apply unaryAction_leaf_congr
  intro l hl q
  obtain ⟨i, hi, he⟩ := tableAddressTree_label _ 0 1 l hl
  have hlt : l < 65536 := by simpa [he] using hi
  rw [a3FirstLeaf_instantiate, a3FirstLeaf_point Q hQ l hlt]
  rfl

theorem a3FirstLookupOps_measurements : lookupMeasurements a3FirstLookupOps = 65535 := by
  rw [a3FirstLookupOps, unaryLookupOps_measurements _ _ _ _
    (tableAddressTree_layout _ _ _ _ _ (by decide) (by decide))]
  have h := tableAddressTree_nodes (List.range' 855 16) 0 1
  simp only [List.length_range'] at h
  omega

def a3FirstLookupProgram (start : Nat) : Straight 32768 start (start + 65535) :=
  castFinish (by rw [a3FirstLookupOps_measurements]) (lookupProgram 32768 a3FirstLookupOps start)

theorem a3FirstLookupProgram_run (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    ((a3FirstLookupProgram start).instantiate (readConstant a3FirstRowCoefficients Q) history).run =
      (physicalPointLookup (a3FirstTable Q)).run := by
  rw [a3FirstLookupProgram, castFinish_instantiate, lookupProgram_run, a3FirstLookupOps_circuit Q hQ]

theorem a3FirstLookupProgram_tCount (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    ((a3FirstLookupProgram start).instantiate (readConstant a3FirstRowCoefficients Q) history).tCount =
      458745 := by
  rw [a3FirstLookupProgram, castFinish_instantiate, lookupProgram_tCount, a3FirstLookupOps_circuit Q hQ]
  exact (physicalPointLookup_resources _).1

/-- The circuit of the first window has R0's counts for every key (`physicalPointLookup_resources`). -/
theorem a3FirstLookup_resources (Q : Point) :
    (physicalPointLookup (a3FirstTable Q)).tCount = 458745 ∧
    (physicalPointLookup (a3FirstTable Q)).measurementCount = 65535 ∧
    (physicalPointLookup (a3FirstTable Q)).qubitCount ≤ 546 :=
  physicalPointLookup_resources _

private theorem a3_leaf_t_zero {n : Nat} (q : Wire) (ports : List (ConstantBit n × Wire))
    (read : ConstantBit n → Bool) :
    ShorECDLP.tCount ((lookupLeafGates q ports).flatMap (TemplateGate.instantiate read)) = 0 := by
  rw [lookupLeafGates_instantiate]
  induction ports.filter (fun p => read p.1) with
  | nil => rfl
  | cons p ps ih => simpa [ShorECDLP.tCount, tCost] using ih

private theorem a3_unary_t_congr (tree : UnaryActionTree) (f g : Nat → Wire → Circuit)
    (h : ∀ l w, ShorECDLP.tCount (f l w) = ShorECDLP.tCount (g l w))
    (q : Wire) (anc : List Wire) :
    (unaryAction .inc f tree q anc).tCount = (unaryAction .inc g tree q anc).tCount := by
  induction tree generalizing q anc with
  | leaf l => simp [unaryAction, AdaptiveCircuit.tCount, h]
  | node b z o ihz iho => cases anc <;>
      simp only [unaryAction, AdaptiveCircuit.tCount, adaptive_tCount_seq, ihz, iho]

/-- The T-count does not depend on the constants read: the leaves are CX gates only. -/
theorem a3FirstLookupProgram_tCount_uniform (start : Nat) (read : ConstantBit 32768 → Bool)
    (history : Fin start → Bool) :
    ((a3FirstLookupProgram start).instantiate read history).tCount = 458745 := by
  have he : ((a3FirstLookupProgram start).instantiate read history).tCount =
      ((a3FirstLookupProgram start).instantiate (readConstant a3FirstRowCoefficients 0) history).tCount := by
    simp only [a3FirstLookupProgram, castFinish_instantiate, lookupProgram_tCount, a3FirstLookupOps,
      unaryLookupOps_circuit]
    apply a3_unary_t_congr
    intro l w
    simp only [a3FirstLeaf, a3_leaf_t_zero]
  exact he.trans (a3FirstLookupProgram_tCount start 0 (by simp) history)

theorem a3FirstLookupProgram_records (start : Nat) (read : ConstantBit 32768 → Bool)
    (history : Fin start → Bool) (b : InstrumentBranch)
    (hb : b ∈ ((a3FirstLookupProgram start).instantiate read history).run) :
    b.history.length = 65535 := by
  have h := straight_history_length (a3FirstLookupProgram start) read history b hb
  simpa using h

/-! ## The window in the A3 table -/

/-- The first window of the A3 round: the signed lookup at the A3 rows [0, 32768). -/
def a3FirstWindow : OuterWindow 983040 :=
  ⟨65535, fun start => reindexStraight a3FirstIndex (a3FirstLookupProgram start)⟩

theorem a3FirstWindow_count : a3FirstWindow.count = 65535 := rfl

/-- At the rows `a3FirstIndex`, the A3 table holds the local first table. -/
theorem a3FirstWindow_read (Q : Point) :
    readConstant a3CoefficientAt Q ∘ reindexBit a3FirstIndex = readConstant a3FirstRowCoefficients Q :=
  readConstant_reindex a3FirstIndex _ _ Q a3CoefficientAt_first

/-- The first window under the A3 table runs as the physical point lookup of P, for every key. -/
theorem a3FirstWindow_run (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    ((a3FirstWindow.program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (physicalPointLookup (a3FirstTable Q)).run := by
  simp only [a3FirstWindow, reindexStraight_instantiate, a3FirstWindow_read Q]
  exact a3FirstLookupProgram_run start Q hQ history

/-- 458,745 T under the A3 table, for every key. -/
theorem a3FirstWindow_tCount (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    ((a3FirstWindow.program start).instantiate (readConstant a3CoefficientAt Q) history).tCount = 458745 := by
  simp only [a3FirstWindow, reindexStraight_instantiate, a3FirstWindow_read Q]
  exact a3FirstLookupProgram_tCount start Q hQ history

/-- 458,745 T for every constant read. -/
theorem a3FirstWindow_tCount_uniform (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    ((a3FirstWindow.program start).instantiate read history).tCount = 458745 := by
  simp only [a3FirstWindow, reindexStraight_instantiate]
  exact a3FirstLookupProgram_tCount_uniform start _ history

/-- Every branch of the first window writes 65,535 records. -/
theorem a3FirstWindow_records (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) (b : InstrumentBranch)
    (hb : b ∈ ((a3FirstWindow.program start).instantiate read history).run) :
    b.history.length = 65535 := by
  simp only [a3FirstWindow, reindexStraight_instantiate] at hb
  exact a3FirstLookupProgram_records start _ history b hb

/-! ## Semantics: the window loads P(v) -/

/-- The basis-state action of the first window: write P(v) for the address v on wires 855..870. -/
noncomputable def a3FirstWindowState (Q : Point) (s : BasisState) : BasisState :=
  pointWrite (a3FirstTable Q (tableAddressValue (List.range' 855 16) s)) s

/-- The first window coherently loads P(v); no table point is excluded, infinity included. -/
theorem a3FirstWindow_coherent (Q : Point) (hQ : order • Q = 0) (start : Nat)
    (history : Fin start → Bool) :
    CoherentlyImplementsOn
      ((a3FirstWindow.program start).instantiate (readConstant a3CoefficientAt Q) history)
      (Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q))
      (DirectPointLookupValid (List.range' 519 16) 836) := by
  unfold CoherentlyImplementsOn
  rw [a3FirstWindow_run start Q hQ history]
  exact physicalPointLookup_coherent _

theorem a3FirstWindow_coherent_input (Q : Point) (hQ : order • Q = 0) (start : Nat)
    (history : Fin start → Bool) :
    CoherentlyImplementsOn
      ((a3FirstWindow.program start).instantiate (readConstant a3CoefficientAt Q) history)
      (Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q)) FirstWindowInput := by
  obtain ⟨cs, ha, hm⟩ := a3FirstWindow_coherent Q hQ start history
  exact ⟨cs, ha.imp (fun _ _ hb s hs => hb s (firstWindowInput_lookup s hs)), hm⟩

private theorem a3_support_add {V : BasisState → Prop} {ψ φ : State}
    (hψ : SupportedOn V ψ) (hφ : SupportedOn V φ) : SupportedOn V (ψ + φ) := by
  intro s hs
  by_cases h : ψ s = 0
  · exact hφ s (by simpa [h] using hs)
  · exact hψ s h

private theorem a3_support_smul {V : BasisState → Prop} {ψ : State} (c : ℂ)
    (hψ : SupportedOn V ψ) : SupportedOn V (c • ψ) := by
  intro s hs
  apply hψ s
  intro h
  exact hs (by simp [h])

private theorem a3_support_linear (V W : BasisState → Prop) (L : State →ₗ[ℂ] State)
    (hL : ∀ s, V s → SupportedOn W (L (ket s))) (ψ : State)
    (hψ : SupportedOn V ψ) : SupportedOn W (L ψ) := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hvs : V s := hψ s (by simp [hz, hc])
    have hvψ : SupportedOn V ψ := by
      intro u hu
      apply hψ u
      by_cases he : u = s
      · subst u; exact (hu hz).elim
      · simpa [he] using hu
    have he : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [map_add, he, map_smul]
    exact a3_support_add (a3_support_smul c (hL s hvs)) (ih hvψ)

/-- From a valid first-window input, the loaded state is a valid batched-window state, whatever P(v) is. -/
theorem a3FirstWindowState_supported (Q : Point) (ψ : State)
    (hψ : SupportedOn FirstWindowInput ψ) :
    SupportedOn BatchedWindowValid (Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q) ψ) := by
  apply a3_support_linear FirstWindowInput BatchedWindowValid _ ?_ ψ hψ
  intro s hs
  rw [show Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q) (ket s) = ket (a3FirstWindowState Q s) from by
    simp only [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]]
  exact supportedOn_ket _ _ (firstWindowInput_pointWrite s hs _)

theorem a3FirstWindow_branch_supported (Q : Point) (hQ : order • Q = 0) (start : Nat)
    (history : Fin start → Bool) (b : InstrumentBranch)
    (hb : b ∈ ((a3FirstWindow.program start).instantiate (readConstant a3CoefficientAt Q) history).run)
    (ψ : State) (hψ : SupportedOn FirstWindowInput ψ) :
    SupportedOn BatchedWindowValid (b.kraus ψ) := by
  obtain ⟨c, hc⟩ := (a3FirstWindow_coherent_input Q hQ start history).branch_coefficient b hb
  rw [hc.on_supported hψ]
  exact a3_support_smul c (a3FirstWindowState_supported Q ψ hψ)

/-! ## The digit split -/

theorem tableAddressValue_append (xs ys : List Wire) (s : BasisState) :
    tableAddressValue (xs ++ ys) s = tableAddressValue xs s + 2^xs.length * tableAddressValue ys s := by
  induction xs with
  | nil => simp [tableAddressValue]
  | cons x xs ih =>
    rw [List.cons_append, tableAddressValue, tableAddressValue, ih, List.length_cons, pow_succ]
    ring

theorem a3FirstAddress_split (s : BasisState) :
    tableAddressValue (List.range' 855 16) s =
      tableAddressValue (List.range' 855 7) s + 128 * tableAddressValue (List.range' 862 9) s := by
  rw [show List.range' 855 16 = List.range' 855 7 ++ List.range' 862 9 from rfl, tableAddressValue_append]
  simp only [List.length_range']
  rfl

/-- The right digit: wires 855..861. -/
theorem a3FirstAddress_mod (s : BasisState) :
    tableAddressValue (List.range' 855 16) s % 128 = tableAddressValue (List.range' 855 7) s := by
  have hb := tableAddressValue_lt (List.range' 855 7) s
  simp only [List.length_range'] at hb
  rw [a3FirstAddress_split]
  omega

/-- The left digit: wires 862..870. -/
theorem a3FirstAddress_div (s : BasisState) :
    tableAddressValue (List.range' 855 16) s / 128 = tableAddressValue (List.range' 862 9) s := by
  have hb := tableAddressValue_lt (List.range' 855 7) s
  simp only [List.length_range'] at hb
  rw [a3FirstAddress_split]
  omega

/-- The address bank holds R0's raw digit of window 0. -/
theorem a3FirstAddress_raw (s : BasisState) :
    tableAddressValue (List.range' 855 16) s = windowRawDigit 0 s := by
  simp [tableAddressValue, windowRawDigit, windowAddressBits, windowBankStart, List.range', wireValues,
    boolWordToNat]
  omega

/-- The digit action of the first window, by address bank: the 9-bit left digit on wires 862..870 and the
7-bit right digit on wires 855..861. Rows whose point is infinity are included. -/
theorem a3_first_window_digit (Q : Point) (s : BasisState) :
    a3FirstWindowState Q s =
      pointWrite (signedTableOdd 256 (tableAddressValue (List.range' 862 9) s) •
          ((2^256) • signedWindowHalfPoint G order) +
        signedTableOdd 64 (tableAddressValue (List.range' 855 7) s) •
          ((2^208) • signedWindowHalfPoint Q order)) s := by
  rw [a3FirstWindowState, a3FirstTable, a3FirstAddress_div, a3FirstAddress_mod]

theorem a3_first_window_raw_digit (Q : Point) (s : BasisState) :
    a3FirstWindowState Q s = pointWrite (a3FirstTable Q (windowRawDigit 0 s)) s := by
  rw [a3FirstWindowState, a3FirstAddress_raw]

/-! ## Structure: slots, support, well-formedness -/

theorem a3FirstLeaf_slots (l : Nat) (q : Wire) : (a3FirstLeaf l q).length ≤ 513 := by
  simp only [a3FirstLeaf, lookupLeafGates, List.length_map, List.length_zip]
  apply Nat.min_le_left _ _ |>.trans
  simp only [a3SignedRefs, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  decide

/-- R0's slot bound for its first window holds for the A3 first window. -/
theorem a3FirstWindow_slots (start : Nat) :
    (a3FirstWindow.program start).gateSlots ≤ 34275318 := by
  have h := unaryLookupOps_slots_le a3FirstLeaf 513 a3FirstLeaf_slots
    (tableAddressTree (List.range' 855 16) 0 1) 836 (List.range' 519 16)
  have hn := tableAddressTree_nodes (List.range' 855 16) 0 1
  change (tableAddressTree (List.range' 855 16) 0 1).internalNodes+1 = 65536 at hn
  simpa only [a3FirstWindow, reindexStraight_gateSlots, a3FirstLookupProgram,
    castFinish_gateSlots, lookupProgram_slots, a3FirstLookupOps] using
    (show lookupSlots (unaryLookupOps a3FirstLeaf
      (tableAddressTree (List.range' 855 16) 0 1) 836 (List.range' 519 16)) ≤ 34275318 by omega)

theorem a3FirstLeaf_support (l : Nat) (q : Wire) (support : List Wire)
    (hq : q ∈ support) (hp : pointLogicalWires ⊆ support) :
    (a3FirstLeaf l q).flatMap templateGateWires ⊆ support := by
  apply lookupLeafGates_support q _ support hq
  intro p hp'
  exact hp (List.of_mem_zip hp').2

theorem a3FirstLookupOps_support : ∀ op ∈ a3FirstLookupOps, lookupOpWires op ⊆ resetWires := by
  apply unaryLookupOps_support
  · simp [resetWires]
  · intro w hw
    apply List.mem_append_left
    apply List.mem_append_left
    simp only [List.mem_range'_1] at hw
    simp only [List.mem_range]
    omega
  · intro w hw
    have h := (tableAddressTree_mem_index (List.range' 855 16) 0 1 w).mp hw
    exact List.mem_append_right _ h
  · intro l q hq
    apply a3FirstLeaf_support _ q resetWires hq
    intro w hw
    simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
      List.mem_range'_1, List.mem_cons, List.mem_nil_iff, or_false] at hw
    simp only [resetWires, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1]
    rcases hw with hw | hw | hw
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr hw)

/-- The first window touches only R0's reset wires. -/
theorem a3FirstWindow_support_static (start : Nat) :
    straightWires (a3FirstWindow.program start) ⊆ resetWires := by
  simp only [a3FirstWindow, straightWires_reindex, a3FirstLookupProgram,
    straightWires_castFinish, lookupProgram_support]
  intro w hw
  obtain ⟨op, hop, hw⟩ := List.mem_flatMap.mp hw
  exact a3FirstLookupOps_support op hop hw

theorem a3FirstLookupOps_physical : ∀ op ∈ a3FirstLookupOps, op.Physical := by
  apply unaryLookupOps_physical
  · exact tableAddressTree_layout _ _ _ _ _ (by decide) (by decide)
  · intro label control hc g hg
    simp only [a3FirstLeaf, lookupLeafGates, List.mem_map] at hg
    obtain ⟨⟨ref, target⟩, hm, rfl⟩ := hg
    have ht := (List.of_mem_zip hm).2
    change control ≠ target
    have hn : ∀ c ∈ 836 :: List.range' 519 16, c ∉ pointLogicalWires := by
      intro c hc ht
      simp only [List.mem_cons, List.mem_range'] at hc
      simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
        List.mem_range', List.mem_singleton] at ht
      rcases hc with rfl | hc
      all_goals omega
    exact fun he => hn control hc (he ▸ ht)

theorem a3FirstLookupProgram_wellFormed (start : Nat) : (a3FirstLookupProgram start).WellFormed := by
  unfold a3FirstLookupProgram
  rw [castFinish_wellFormed]
  exact lookupProgram_wellFormed _ a3FirstLookupOps_physical _

attribute [local irreducible] a3FirstLookupProgram

theorem a3FirstWindow_wellFormed (start : Nat) : (a3FirstWindow.program start).WellFormed :=
  (reindexStraight_wellFormed _ _).mpr (a3FirstLookupProgram_wellFormed start)

/-! ## Vacuity: the infinity case is reached

For Q = d • G the point P(v) is h·(odd₉(v / 128)·2^256 + odd₇(v % 128)·2^208·d)•G. At the digit v = 40959
(row 8191: odd₉ = odd₇ = 127) it is the point at infinity for d ≡ −2^48 (mod `order`). That key is a valid
public key, so the load lemmas above are used on infinity rows. -/

/-- d₁ = −2^48 mod `order`. -/
def a3FirstZeroKey : Nat := order - 2^48

theorem a3FirstZeroKey_order : order • (a3FirstZeroKey • G) = 0 := by
  rw [smul_comm, generator_nsmul_eq_zero, nsmul_zero]

theorem a3FirstZeroKey_point_ne_zero : a3FirstZeroKey • G ≠ 0 := by
  letI : Fact (Nat.Prime order) := ⟨order_prime⟩
  intro h
  have ho : addOrderOf G = order := addOrderOf_eq_prime generator_nsmul_eq_zero G_ne_zero
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [ho] at hd
  have hlt : a3FirstZeroKey < order := by decide
  have hpos : 0 < a3FirstZeroKey := by decide
  exact (Nat.le_of_dvd hpos hd).not_gt hlt

/-- At the key d₁ • G, the digit 40959 of the first window is the point at infinity. -/
theorem a3FirstTable_zero_witness : a3FirstTable (a3FirstZeroKey • G) 40959 = 0 := by
  rw [show (40959 : Nat) = 32768 + 8191 from rfl, a3FirstTable_row _ a3FirstZeroKey_order,
    a3FirstCoefficients_point _ _ a3FirstZeroKey_order, smul_smul, ← add_nsmul,
    nsmul_eq_mod_nsmul _ generator_nsmul_eq_zero]
  have h : ((2 * (8191 / 128) + 1) * 2^256 * ((order+1)/2) +
      (2 * (8191 % 128) + 1 + (order - 128)) * 2^208 * ((order+1)/2) * a3FirstZeroKey) % order = 0 := by
    decide
  rw [h, zero_nsmul]

/-- So at that key the first window writes the point at infinity on every input whose address is 40959. -/
theorem a3FirstWindowState_zero_witness (s : BasisState)
    (hs : tableAddressValue (List.range' 855 16) s = 40959) :
    a3FirstWindowState (a3FirstZeroKey • G) s = pointWrite 0 s := by
  rw [a3FirstWindowState, hs, a3FirstTable_zero_witness]

end ShorECDLP.Paper2607_13816.ChallengeMigration
