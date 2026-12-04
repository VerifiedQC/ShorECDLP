import ShorECDLP.Submission.«2607_13816».Challenge.A3Round
import ShorECDLP.Submission.«2607_13816».Challenge.B1Resources

/-!
# B1.10a: the O3b program and its resources (layout O3b)

Layout O3b (`research/notes/B1.10-o3b.md` §1, DECISIONS D-022) is A3's one-round layout O3
(`Challenge/A3Round.lean`) with B1's correction-free windows (`Challenge/B1Table.lean`):

1. `X 836`.
2. A3's first block `a3FirstBlock`, unchanged: H on the bank 855..870, the mixed signed first window
   (65,535 records), the 9 left bits, then the 7 right bits behind their offset gates.
3. The left axis: `outerAxis` over O3b's 16 left additions, with the 9 left records as prior.
4. The right axis: `outerAxis` over O3b's 13 right additions, each followed by A3's offset gates.
5. `X 836` and B1's reset `resetWires` (854 wires), in place of R0's `batchedResetWires` (3,931).

An O3b addition is B1's one-segment window (`b1Window`: R0's coordinate program inside R0's
signed-address surround and bank relabeling) read at A3's rows: `b1RowWindow W.rows`. At R0's rows it
is B1's window itself (`b1RowWindow_windowIndex`, by `rfl`); left 15 reads A3's rows
`a3Left15Index`, i.e. R0's right window 0 under the key `2^240 • G` (`A3AddWindow.rowsLike`).

Delivered (every bound for every constant read, so for every public key):
- T ≤ 14,796,419,403 (`o3bRound_tCount_le`): 29 × 510,203,526 + A3's first block 458,809 + the
  feed-forward 34,944 + 22,984 + the right offset gates 412;
- records = 877,975,227 (`o3bStride_eq`, `o3bEntry_measurements`): 65,551 + 16 × 30,272,718 +
  13 × 30,272,718 + 854;
- support in B1's 855 labels `b1Support` (`o3bRound_support`), so ≤ 855 qubits (`o3bEntry_qubitCount`);
- gate slots ≤ 43,534,336,460, well-formedness, the table and candidate budgets, the decoder layout
  `o3bLayout` (⟨265, 203⟩, one trial) with O3b's own record positions (`o3bLeftFine`, `o3bRightFine`);
- `o3bEntry_certificate_of_success`: the protected `Certificate officialLimits o3bLayout o3bEntry o3bBounds`,
  `o3bBounds = ⟨855, 14796419403, 877975227⟩`, from the success bound alone (B1.10b–g);
- the run of each addition: under A3's table it runs as `b1OddSource (W.key Q) W.template`
  (`o3bAddWindow_run`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/- The window programs are large; unfolding them during unification exhausts the recursion depth
(BRIEF §10, `notes/A3.3b.md` §4). -/
attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram

/-! ## B1's one-segment window at any rows -/

section B1RowWindow

/-- B1's prepared window (`b1WindowPrepared`) with R0's coordinate program read at the rows `ρ`. -/
def b1RowWindowPrepared (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (count : Nat) × Straight 983040 start (start+count) :=
  surroundCompiled (signedAddressCircuit 836 854 pointLookupAddress)
    (signedAddressCircuit 836 854 pointLookupAddress) (reindexCompiled ρ (coordinateProgram start))

/-- B1's addition window at the rows `ρ`: the address bank is relabeled to 855–870, as in R0. -/
def b1RowWindow (ρ : Fin 32768 → Fin 983040) : OuterWindow 983040 :=
  closedWindow (relabelStraight (windowAddressPerm 855 (by decide)) (b1RowWindowPrepared ρ 0).2)

/-- At R0's rows the row window is B1's window. -/
theorem b1RowWindow_windowIndex (w : OddWindow) : b1RowWindow (windowIndex w) = b1Window w := rfl

theorem b1RowCoordinate_run (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    compiledRun (reindexCompiled ρ (coordinateProgram start)) (readConstant C Q) history =
      (signedLookupCoordinateProgram (fun l => fieldValue (windowPoint Q' w l) .x)
        (fun l => fieldValue (windowPoint Q' w l) .y)).run := by
  simp only [reindexCompiled, compiledRun, reindexStraight_instantiate]
  rw [show readConstant C Q ∘ reindexBit ρ = readConstant (oddWindowCoefficients w) Q' from h]
  exact coordinateProgram_run w start Q' hQ' history

/-- A row window whose rows look like R0's window `w` under `Q'` runs as B1's source for `w` under `Q'`. -/
theorem b1RowWindow_run (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    (((b1RowWindow ρ).program start).instantiate (readConstant C Q) history).run =
      (b1OddSource Q' w).run := by
  simp only [b1RowWindow, b1OddSource, closedWindow_run, relabelStraight_instantiate,
    AdaptiveCircuit.run_relabel]
  exact congrArg (List.map (InstrumentBranch.relabel (windowAddressPerm 855 (by decide))))
    (surroundCompiled_run _ _ _ _ _ _ (b1RowCoordinate_run C Q ρ w Q' hQ' h 0 Fin.elim0))

/-- The row window has the coordinate program's 30,272,702 records. -/
theorem b1RowWindow_count (ρ : Fin 32768 → Fin 983040) : (b1RowWindow ρ).count = 30272702 := by
  unfold b1RowWindow closedWindow
  change 0 + (b1RowWindowPrepared ρ 0).1 = 30272702
  rw [Nat.zero_add]
  have hp : (b1RowWindowPrepared ρ 0).1 = (reindexCompiled ρ (coordinateProgram 0)).1 := by
    unfold b1RowWindowPrepared
    exact surroundCompiled_count _ _ _
  rw [hp, rowCoordinate_count]

theorem b1RowCoordinate_tCount_uniform (ρ : Fin 32768 → Fin 983040) (start : Nat)
    (read : ConstantBit 983040 → Bool) (history : Fin start → Bool) :
    compiledTCount (reindexCompiled ρ (coordinateProgram start)) read history = 510203526 := by
  simp only [reindexCompiled, compiledTCount, reindexStraight_instantiate]
  exact (coordinateProgram_tCount_uniform start _ history).trans (coordinate_numeric_counts _ _).1

theorem b1RowWindowPrepared_tCount_uniform (ρ : Fin 32768 → Fin 983040) (read : ConstantBit 983040 → Bool) :
    compiledTCount (b1RowWindowPrepared ρ 0) read Fin.elim0 = 510203526 := by
  unfold b1RowWindowPrepared
  exact signedAddressSurround_tCount _ read Fin.elim0 _
    (b1RowCoordinate_tCount_uniform ρ 0 read Fin.elim0)

/-- A row window costs B1's 510,203,526 T under every constant read. -/
theorem b1RowWindow_tCount_uniform (ρ : Fin 32768 → Fin 983040) (start : Nat)
    (read : ConstantBit 983040 → Bool) (history : Fin start → Bool) :
    (((b1RowWindow ρ).program start).instantiate read history).tCount = 510203526 := by
  simp only [b1RowWindow, closedWindow_run, relabelStraight_instantiate,
    AdaptiveCircuit.relabel_tCount]
  exact b1RowWindowPrepared_tCount_uniform ρ read

theorem b1RowWindowPrepared_slots (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (b1RowWindowPrepared ρ start).2.gateSlots ≤ 1500000060 := by
  have h : (reindexCompiled ρ (coordinateProgram start)).2.gateSlots ≤ 1500000000 := by
    simp only [reindexCompiled_slots]
    exact coordinateProgram_slots start
  simp only [b1RowWindowPrepared, surroundCompiled_slots, signedAddressCircuit_length,
    pointLookupAddress, List.length_range']
  omega

theorem b1RowWindow_slots (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    ((b1RowWindow ρ).program start).gateSlots ≤ 1500000060 := by
  simp only [b1RowWindow, closedWindow, shiftStraight_gateSlots, relabelStraight_slots]
  exact b1RowWindowPrepared_slots ρ 0

/-- The coordinate program at any rows, after the bank relabeling, stays inside `837 :: resetWires`. -/
theorem b1RowCoordinate_support_static (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (straightWires (reindexCompiled ρ (coordinateProgram start)).2).map
      (windowAddressPerm 855 (by decide)) ⊆ b1Support := by
  simp only [reindexCompiled_support]
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  rcases List.mem_cons.mp (coordinateProgram_support_static start hv) with rfl | h
  · rw [windowAddressPerm_core 855 (by decide) 837 (by decide)]
    exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (windowBaseSupport_relocated v h)

/-- A row window, with its surround and relabeling, uses only B1's 855 labels. -/
theorem b1RowWindow_support_static (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    straightWires ((b1RowWindow ρ).program start) ⊆ b1Support := by
  simp only [b1RowWindow, closedWindow, straightWires_shift, straightWires_relabel,
    b1RowWindowPrepared, surroundCompiled_support, List.map_append, List.append_subset]
  exact ⟨⟨b1SignedAddress_support_static.trans resetWires_subset_b1Support,
    b1RowCoordinate_support_static ρ 0⟩,
    b1SignedAddress_support_static.trans resetWires_subset_b1Support⟩

theorem b1RowWindowPrepared_wellFormed (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (b1RowWindowPrepared ρ start).2.WellFormed := by
  unfold b1RowWindowPrepared
  exact surroundCompiled_wellFormed _ _ _
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    ((reindexCompiled_wellFormed _ _).mpr (coordinateProgram_wellFormed start))

theorem b1RowWindow_wellFormed (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    ((b1RowWindow ρ).program start).WellFormed := by
  apply shiftStraight_wellFormed
  exact (relabelStraight_wellFormed _ _).mpr (b1RowWindowPrepared_wellFormed ρ 0)

end B1RowWindow

/-! ## The 29 additions of O3b -/

/-- O3b's addition `W`: B1's window at A3's rows for `W`. -/
def o3bAddWindow (W : A3AddWindow) : OuterWindow 983040 := b1RowWindow W.rows

/-- R0's 28 windows of O3b are B1's windows. -/
theorem o3bAddWindow_reused (w : OddWindow) : o3bAddWindow (.reused w) = b1Window w := rfl

/-- Each O3b addition runs as B1's source for its R0 template under the window's key. -/
theorem o3bAddWindow_run (W : A3AddWindow) (Q : Point) (hQ : order • Q = 0)
    (start : Nat) (history : Fin start → Bool) :
    (((o3bAddWindow W).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (b1OddSource (W.key Q) W.template).run :=
  b1RowWindow_run a3CoefficientAt Q W.rows W.template (W.key Q) (W.key_order Q hQ) (W.rowsLike Q hQ)
    start history

theorem o3bAddWindow_count (W : A3AddWindow) : (o3bAddWindow W).count = 30272702 :=
  b1RowWindow_count W.rows

theorem o3bAddWindow_tCount_uniform (W : A3AddWindow) (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    (((o3bAddWindow W).program start).instantiate read history).tCount = 510203526 :=
  b1RowWindow_tCount_uniform W.rows start read history

theorem o3bAddWindow_slots (W : A3AddWindow) (start : Nat) :
    ((o3bAddWindow W).program start).gateSlots ≤ 1500000060 :=
  b1RowWindow_slots W.rows start

theorem o3bAddWindow_support_static (W : A3AddWindow) (start : Nat) :
    straightWires ((o3bAddWindow W).program start) ⊆ b1Support :=
  b1RowWindow_support_static W.rows start

theorem o3bAddWindow_wellFormed (W : A3AddWindow) (start : Nat) :
    ((o3bAddWindow W).program start).WellFormed :=
  b1RowWindow_wellFormed W.rows start

/-- O3b's 16 left additions in program order: left 15, then R0's left 14, …, 0 (A3's order). -/
def o3bLeftAdditions : List (OuterWindow 983040) := a3LeftAdditionOrder.map o3bAddWindow

/-- O3b's 13 right additions in program order (R0's right 12, …, 0), the `k`-th followed by A3's
offset gates of its bank at axis indices 7 + 16k, …, 22 + 16k. -/
def o3bRightAxisWindows : List (OuterWindow 983040) :=
  List.ofFn (fun k : Fin 13 => offsetWindow 12 (7 + 16 * k.val) a3BankWires.toList
    (o3bAddWindow (.reused (.right ⟨12 - k.val, by omega⟩))))

theorem o3bLeftAdditions_length : o3bLeftAdditions.length = 16 := by
  simp [o3bLeftAdditions, a3LeftAdditionOrder]

theorem o3bRightAxisWindows_length : o3bRightAxisWindows.length = 13 := by
  simp [o3bRightAxisWindows]

theorem o3bLeftAdditions_mem (win : OuterWindow 983040) (h : win ∈ o3bLeftAdditions) :
    ∃ W, win = o3bAddWindow W := by
  simp only [o3bLeftAdditions, List.mem_map] at h
  obtain ⟨W, _, rfl⟩ := h
  exact ⟨W, rfl⟩

theorem o3bRightAxisWindows_mem (win : OuterWindow 983040) (h : win ∈ o3bRightAxisWindows) :
    ∃ (k : Nat) (W : A3AddWindow),
      win = offsetWindow 12 (7 + 16 * k) a3BankWires.toList (o3bAddWindow W) := by
  simp only [o3bRightAxisWindows, List.mem_ofFn] at h
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.val, _, rfl⟩

/-- Records of the 16 left additions with their 16 Fourier records each. -/
theorem o3bLeftAdditions_axisCount : axisCount o3bLeftAdditions = 484363488 := by
  rw [axisCount_constant _ 30272702, o3bLeftAdditions_length]
  intro win hw
  obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem win hw
  exact o3bAddWindow_count W

/-- Records of the 13 right additions with their 16 Fourier records each (B1's right axis). -/
theorem o3bRightAxisWindows_axisCount : axisCount o3bRightAxisWindows = 393545334 := by
  rw [axisCount_constant _ 30272702, o3bRightAxisWindows_length]
  intro win hw
  obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem win hw
  rw [offsetWindow_count]
  exact o3bAddWindow_count W

/-! ## The round -/

/-- The records of one O3b round, as a literal: 65,551 + 484,363,488 + 393,545,334 + 854
(`o3bStride_split`). A literal keeps the kernel from evaluating window counts. -/
def o3bStride : Nat := 877975227

theorem o3bStride_split :
    65551 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows + resetWires.length = o3bStride := by
  rw [o3bLeftAdditions_axisCount, o3bRightAxisWindows_axisCount, resetWires_length]
  rfl

theorem o3bStride_eq : o3bStride = 877975227 := rfl

/-- One round of layout O3b: A3's round shape with O3b's additions and B1's reset. -/
def o3bRound (start : Nat) : Straight 983040 start (start + o3bStride) :=
  castFinish (by rw [← o3bStride_split]; simp only [Nat.add_assoc])
    (.gate (.literal (.X 836)) ((a3FirstBlock start).append
      ((outerAxis a3BankWires o3bLeftAdditions (start + 65551) (a3LeftPrior start)).append
        ((outerAxis a3BankWires o3bRightAxisWindows (start + 65551 + axisCount o3bLeftAdditions)
            (a3RightPrior start (axisCount o3bLeftAdditions))).append
          (.gate (.literal (.X 836)) (resetProgram 983040
            (start + 65551 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows) resetWires))))))

/-! ## T-count of the round, for every constant read -/

/-- Each left addition costs 510,203,526 T under every read. -/
theorem o3bLeftAdditions_tCount (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ o3bLeftAdditions, ∀ s h, ((w.program s).instantiate read h).tCount ≤ 510203526 := by
  intro w hw s h
  obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
  exact (o3bAddWindow_tCount_uniform W s read h).le

/-- Per-window costs of the right axis: the window and the offset gates of its bank. -/
def o3bRightCosts : List Nat :=
  List.ofFn (fun k : Fin 13 => 510203526 + offsetGateCount 12 (7 + 16 * k.val) 16)

theorem o3bRightCosts_sum : o3bRightCosts.sum = 6632646250 := by
  decide

/-- A right addition with the offset gates of its bank, at axis indices 7 + 16k, …, 22 + 16k. -/
theorem o3bRightAxisWindow_tCount_le (read : ConstantBit 983040 → Bool) (k : Nat) (W : A3AddWindow)
    (s : Nat) (h : Fin s → Bool) :
    (((offsetWindow 12 (7 + 16 * k) a3BankWires.toList (o3bAddWindow W)).program s).instantiate
      read h).tCount ≤ 510203526 + offsetGateCount 12 (7 + 16 * k) 16 := by
  have ht := offsetWindow_tCount_le 12 (7 + 16 * k) a3BankWires.toList (o3bAddWindow W) read 510203526
    (fun s h => (o3bAddWindow_tCount_uniform W s read h).le) s h
  have hl : a3BankWires.toList.length = 16 := by simp
  rw [hl] at ht
  exact ht

theorem o3bRightAxisWindows_costs (read : ConstantBit 983040 → Bool) :
    List.Forall₂ (fun w c => ∀ s h, ((w.program s).instantiate read h).tCount ≤ c)
      o3bRightAxisWindows o3bRightCosts :=
  forall₂_ofFn _ _ (fun k s h => o3bRightAxisWindow_tCount_le read k.val
    (.reused (.right ⟨12 - k.val, by omega⟩)) s h)

/-- The round has at most 14,796,419,403 T under every constant read:
29 × 510,203,526 + 458,809 (A3's first block) + 34,944 + 22,984 (feed-forward) + 412 (right offset gates). -/
theorem o3bRound_tCount_le (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((o3bRound start).instantiate read history).tCount ≤ 14796419403 := by
  simp only [o3bRound, castFinish_instantiate, Straight.instantiate, TemplateGate.instantiate,
    AdaptiveCircuit.tCount, ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    tCost, Nat.zero_add]
  have hfl : axisFeedback 16 9 = 34944 := by decide
  have hfr : axisFeedback 13 7 = 22984 := by decide
  apply (outer_append_t_le _ _ read history (8163256416 + 34944 + (6632646250 + 22984)) ?_).trans
  · have h := a3FirstBlock_tCount_le read start history
    omega
  · intro h
    apply (outer_append_t_le _ _ read h (6632646250 + 22984) ?_).trans
    · have hl := outerAxis_t_le a3BankWires o3bLeftAdditions 510203526 read (o3bLeftAdditions_tCount read)
        (start + 65551) (a3LeftPrior start) h
      rw [o3bLeftAdditions_length, a3LeftPrior_length, hfl] at hl
      omega
    · intro h₂
      apply (outer_append_t_le _ _ read h₂ 0 ?_).trans
      · have hr := outerAxis_listed_t_le a3BankWires o3bRightAxisWindows o3bRightCosts read
          (o3bRightAxisWindows_costs read) _ (a3RightPrior start (axisCount o3bLeftAdditions)) h₂
        rw [o3bRightCosts_sum, o3bRightAxisWindows_length, a3RightPrior_length, hfr] at hr
        omega
      · intro h₃
        simp [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
          ShorECDLP.tCount, tCost, resetProgram_t]

/-! ## Gate slots -/

theorem o3b_offsetGateCount_le (i k : Nat) : offsetGateCount 12 i k ≤ 2 * k := by
  induction k generalizing i with
  | zero => simp [offsetGateCount]
  | succ k ih =>
    simp only [offsetGateCount]
    have := ih (i+1)
    split <;> omega

theorem o3bWindows_slots :
    ∀ w ∈ o3bLeftAdditions ++ o3bRightAxisWindows, ∀ s, (w.program s).gateSlots ≤ 1500000092 := by
  intro w hw s
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
    exact (o3bAddWindow_slots W s).trans (by decide)
  · obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
    rw [offsetWindow_slots]
    have h := o3bAddWindow_slots W s
    have hc : offsetGateCount 12 (7 + 16 * k) a3BankWires.toList.length ≤ 32 := by
      rw [show a3BankWires.toList.length = 16 by simp]
      exact o3b_offsetGateCount_le _ 16
    omega

/-- Gate slots of one round: 29 windows of at most 1,500,000,092 slots, 464 H, A3's first block,
57,928 feed-forward slots and the two `X 836`. -/
theorem o3bRound_slots_le (start : Nat) : (o3bRound start).gateSlots ≤ 43534336460 := by
  have hl := outerAxis_slots_le a3BankWires o3bLeftAdditions 1500000092
    (fun w h => o3bWindows_slots w (List.mem_append_left _ h)) (start + 65551) (a3LeftPrior start)
  have hr := outerAxis_slots_le a3BankWires o3bRightAxisWindows 1500000092
    (fun w h => o3bWindows_slots w (List.mem_append_right _ h)) _
    (a3RightPrior start (axisCount o3bLeftAdditions))
  rw [o3bLeftAdditions_length, a3LeftPrior_length] at hl
  rw [o3bRightAxisWindows_length, a3RightPrior_length] at hr
  have hfl : axisFeedback 16 9 = 34944 := by decide
  have hfr : axisFeedback 13 7 = 22984 := by decide
  have hb := a3FirstBlock_slots start
  unfold o3bRound
  rw [castFinish_gateSlots, straight_gateSlots_gate, Straight.gateSlots_append, Straight.gateSlots_append,
    Straight.gateSlots_append, straight_gateSlots_gate, resetProgram_gateSlots]
  omega

/-! ## Support and well-formedness -/

theorem o3bBank_support : a3BankWires.toList ⊆ b1Support := by
  intro w hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b1Support]
  dsimp only [Wire] at *
  omega

theorem o3bFirstLeft_support : a3FirstLeftWires ⊆ b1Support := by
  intro w hw
  simp only [a3FirstLeftWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b1Support]
  dsimp only [Wire] at *
  omega

theorem o3bFirstRight_support : a3FirstRightWires ⊆ b1Support := by
  intro w hw
  simp only [a3FirstRightWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b1Support]
  dsimp only [Wire] at *
  omega

/-- A3's first block uses only B1's 855 labels. -/
theorem o3bFirstBlock_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((a3FirstBlock start).instantiate read history).wires ⊆ b1Support := by
  simp only [a3FirstBlock, castFinish_instantiate]
  apply outer_append_support _ _ read history b1Support
  · apply prepareOuterBank_support _ _ _ read history (fun _ h => o3bBank_support (List.mem_reverse.mp h))
    exact (straight_instantiate_support _ read history).trans
      ((a3FirstWindow_support_static start).trans resetWires_subset_b1Support)
  · intro h
    apply outer_append_support _ _ read h b1Support
    · rw [castFinish_instantiate]
      exact fourierProgram_support 983040 .inverse a3FirstLeftWires _ _ read h b1Support
        o3bFirstLeft_support
    · intro h₂
      rw [castFinish_instantiate]
      exact offsetPhases_support 12 a3FirstRightWires 0 _ read h₂ b1Support o3bFirstRight_support
        (fourierProgram_support 983040 .inverse a3FirstRightWires _ _ read h₂ b1Support
          o3bFirstRight_support)

theorem o3bWindows_support (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ o3bLeftAdditions ++ o3bRightAxisWindows, ∀ s h,
      ((w.program s).instantiate read h).wires ⊆ b1Support := by
  intro w hw s h
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
    exact (straight_instantiate_support _ read h).trans (o3bAddWindow_support_static W s)
  · obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
    exact offsetWindow_support _ _ _ _ read b1Support o3bBank_support s h
      (fun h' => (straight_instantiate_support _ read h').trans (o3bAddWindow_support_static W s))

/-- The round touches only B1's 855 labels. -/
theorem o3bRound_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((o3bRound start).instantiate read history).wires ⊆ b1Support := by
  simp only [o3bRound, castFinish_instantiate]
  apply outer_control_support _ _ _ _ b1Support_control
  apply outer_append_support _ _ read history b1Support (o3bFirstBlock_support read start history)
  intro h
  apply outer_append_support _ _ read h b1Support
  · exact outerAxis_support _ _ b1Support read o3bBank_support
      (fun w hw => o3bWindows_support read w (List.mem_append_left _ hw)) _ _ _
  · intro h₂
    apply outer_append_support _ _ read h₂ b1Support
    · exact outerAxis_support _ _ b1Support read o3bBank_support
        (fun w hw => o3bWindows_support read w (List.mem_append_right _ hw)) _ _ _
    · intro h₃
      exact outer_control_support _ _ _ _ b1Support_control
        (resetProgram_support _ _ _ b1Support read h₃ resetWires_subset_b1Support)

theorem o3bWindows_wellFormed :
    ∀ w ∈ o3bLeftAdditions ++ o3bRightAxisWindows, ∀ s, (w.program s).WellFormed := by
  intro w hw s
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
    exact o3bAddWindow_wellFormed W s
  · obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
    exact offsetWindow_wellFormed _ _ _ _ s (o3bAddWindow_wellFormed W s)

theorem o3bRound_wellFormed (start : Nat) : (o3bRound start).WellFormed := by
  unfold o3bRound
  rw [castFinish_wellFormed]
  exact roundShape_wellFormed _ _ _ resetWires (a3FirstBlock_wellFormed start)
    (outerAxis_wellFormed a3BankWires o3bLeftAdditions
      (fun w hw => o3bWindows_wellFormed w (List.mem_append_left _ hw)) (start + 65551) (a3LeftPrior start))
    (outerAxis_wellFormed a3BankWires o3bRightAxisWindows
      (fun w hw => o3bWindows_wellFormed w (List.mem_append_right _ hw))
      (start + 65551 + axisCount o3bLeftAdditions) (a3RightPrior start (axisCount o3bLeftAdditions)))

/- From here on the round is used only through the lemmas above. -/
attribute [local irreducible] o3bRound

/-! ## Decoder positions and layout -/

/-- The 265 left records of an O3b round, least significant first: the first window's 9 left bits, then
the 16 left additions. -/
def o3bLeftFine (start : Nat) : List Nat :=
  List.range' (start + 65535) 9 ++ axisPositions o3bLeftAdditions (start + 65551)

/-- The 215 right records of an O3b round, least significant first: the first window's 7 right bits,
then the 13 right additions. The decoder declares the top 203 (`drop 12`). -/
def o3bRightFine (start : Nat) : List Nat :=
  List.range' (start + 65544) 7 ++
    axisPositions o3bRightAxisWindows (start + 65551 + axisCount o3bLeftAdditions)

theorem o3bLeftFine_length (start : Nat) : (o3bLeftFine start).length = 265 := by
  simp [o3bLeftFine, axisPositions_length, o3bLeftAdditions_length]

theorem o3bRightFine_length (start : Nat) : (o3bRightFine start).length = 215 := by
  simp [o3bRightFine, axisPositions_length, o3bRightAxisWindows_length]

/-- O3b's positions for A3's decoder parameters ⟨265, 203⟩. -/
def o3bPositions (start : Nat) : TrialPositions a3DecoderParams where
  left := ⟨(o3bLeftFine start).toArray, by simp [o3bLeftFine_length, a3DecoderParams]⟩
  right := ⟨((o3bRightFine start).drop 12).toArray, by simp [o3bRightFine_length, a3DecoderParams]⟩

/-- One trial, wrapped-shift decoding at ⟨265, 203⟩, at O3b's record positions. -/
def o3bLayout : DecodeLayout := ⟨.wrappedShift, a3DecoderParams, [o3bPositions 0], by simp⟩

theorem o3bLeftFine_lt (i : Nat) (hi : i ∈ o3bLeftFine 0) : i < o3bStride := by
  simp only [o3bLeftFine, Nat.zero_add, List.mem_append, List.mem_range'_1] at hi
  rw [o3bStride_eq]
  rcases hi with hi | hi
  · omega
  · have h := axisPositions_bounds o3bLeftAdditions 65551 i hi
    rw [o3bLeftAdditions_axisCount] at h
    omega

theorem o3bRightFine_lt (i : Nat) (hi : i ∈ o3bRightFine 0) : i < o3bStride := by
  simp only [o3bRightFine, Nat.zero_add, List.mem_append, List.mem_range'_1] at hi
  rw [o3bStride_eq]
  rw [o3bLeftAdditions_axisCount] at hi
  rcases hi with hi | hi
  · omega
  · have h := axisPositions_bounds o3bRightAxisWindows (65551 + 484363488) i hi
    rw [o3bRightAxisWindows_axisCount] at h
    omega

/-! ## The one-round entry -/

/-- The O3b producer: one round of layout O3b over A3's table. -/
def o3bEntry : StraightEntry := fixedTableEntry a3CoefficientAt (o3bRound 0)

/-- Declared bounds: B1's 855 labels, and one round's T bound and records. -/
def o3bBounds : Bounds := ⟨855, 14796419403, 877975227⟩

theorem o3bBounds_declaredScore : declaredScore o3bBounds = 14796419403 := rfl

/-- O3b's declared T bound is 110,990,250 = 29 × 3,827,250 below R19's (A3's one-round entry). -/
theorem o3bBounds_tModel_saving : o3bBounds.tModel + 110990250 = a3Bounds.tModel := rfl

theorem o3bBounds_tModel_lt_a3 : o3bBounds.tModel < a3Bounds.tModel := by
  show (14796419403 : Nat) < 14907409653
  norm_num

theorem o3bEntry_instantiate (Q : Point) :
    o3bEntry.instantiate Q = (o3bRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0 :=
  fixedTableEntry_instantiate _ _ Q

private theorem o3b_resources_tModel (c : AdaptiveCircuit) : (resources c).tModel = c.tCount := rfl
private theorem o3b_resources_qubits (c : AdaptiveCircuit) : (resources c).qubits = c.qubitCount := rfl

theorem o3bEntry_tModel (Q : Point) : (resources (o3bEntry.instantiate Q)).tModel ≤ 14796419403 := by
  rw [o3b_resources_tModel, o3bEntry_instantiate]
  exact o3bRound_tCount_le _ 0 Fin.elim0

theorem o3bEntry_finalCursor : o3bEntry.finalCursor = 877975227 := by
  rw [o3bEntry, fixedTableEntry_cursor, Nat.zero_add, o3bStride_eq]

theorem o3bEntry_measurements (Q : Point) :
    (resources (o3bEntry.instantiate Q)).measurements = 877975227 := by
  rw [o3bEntry, fixedTableEntry_measurements, Nat.zero_add, o3bStride_eq]

theorem o3bEntry_qubitCount (Q : Point) : (o3bEntry.instantiate Q).qubitCount ≤ 855 := by
  rw [o3bEntry_instantiate]
  have hs := o3bRound_support (readConstant a3CoefficientAt Q) 0 Fin.elim0
  have hfin : ((o3bRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).wires.toFinset ⊆
      b1Support.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hw))
  have hc := (Finset.card_le_card hfin).trans ((List.toFinset_card_le _).trans_eq b1Support_length)
  simpa only [AdaptiveCircuit.qubitCount, List.card_toFinset] using hc

theorem o3bEntry_gateSlots : o3bEntry.program.gateSlots ≤ 43534336460 := by
  rw [o3bEntry, fixedTableEntry_slots]
  exact o3bRound_slots_le 0

theorem o3bEntry_tableBudget : o3bEntry.coefficients.length ≤ officialLimits.coefficientRows := by
  rw [o3bEntry, fixedTableEntry_rows]
  exact Nat.le_refl _

theorem o3bEntry_wellFormed : o3bEntry.program.WellFormed :=
  (fixedTableEntry_wellFormed a3CoefficientAt (o3bRound 0)).mpr (o3bRound_wellFormed 0)

/-- 2^54 + 2 candidates for the one trial, within `budget55` = 56·(2^49 + 2). -/
theorem o3bLayout_candidateLimit : decoderCandidateLimit o3bLayout.kind o3bLayout.params = 2^54 + 2 := by
  decide +kernel

theorem o3bLayout_trials_length : o3bLayout.trials.length = 1 := rfl

theorem o3bLayout_candidateBudget :
    o3bLayout.trials.length * decoderCandidateLimit o3bLayout.kind o3bLayout.params ≤
      officialLimits.candidateChecks := by
  rw [o3bLayout_candidateLimit, o3bLayout_trials_length]
  show 1 * (2^54 + 2) ≤ 56 * (2^49 + 2)
  norm_num

/-- The record count also fits the frozen-`main` cap 47,471,340,504 (BRIEF §3). -/
theorem o3bEntry_finalCursor_le_main : o3bEntry.finalCursor ≤ 47471340504 := by
  rw [o3bEntry_finalCursor]; norm_num

/-- Every actual branch has the round's 877,975,227 records. -/
theorem o3bEntry_history_length (Q : Point) (b : InstrumentBranch) (hb : b ∈ (o3bEntry.instantiate Q).run) :
    b.history.length = o3bStride := by
  rw [o3bEntry_instantiate] at hb
  have h := straight_history_length (o3bRound 0) (readConstant a3CoefficientAt Q) Fin.elim0 b hb
  simpa only [Nat.zero_add, Nat.sub_zero] using h

/-- Both protected decoder reads succeed on every actual branch: all positions precede the reset. -/
theorem o3bEntry_reads (Q : Point) (b : InstrumentBranch) (hb : b ∈ (o3bEntry.instantiate Q).run) :
    (∃ left, readWord b.history (o3bPositions 0).left.toList = some left) ∧
    (∃ right, readWord b.history (o3bPositions 0).right.toList = some right) := by
  have hl := o3bEntry_history_length Q b hb
  have hp (i : Nat) (hi : i < o3bStride) : ∃ bit, b.history[i]? = some bit := by
    have hlt : i < b.history.length := by omega
    exact ⟨b.history[i], List.getElem?_eq_getElem hlt⟩
  refine ⟨readWord_present _ _ (fun i hi => hp i (o3bLeftFine_lt i ?_)),
    readWord_present _ _ (fun i hi => hp i (o3bRightFine_lt i ?_))⟩
  · simpa only [o3bPositions, Vector.toList, List.toList_toArray] using hi
  · have hi' : i ∈ (o3bRightFine 0).drop 12 := by
      simpa only [o3bPositions, Vector.toList, List.toList_toArray] using hi
    exact List.mem_of_mem_drop hi'

attribute [local irreducible] o3bEntry

/-- The protected certificate of the one-round O3b entry follows from its success bound. Every other
field is proved here; the success bound is B1.10b–B1.10g. -/
theorem o3bEntry_certificate_of_success
    (hs : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      (99 : ℝ) / 100 ≤ Instrument.bornMass
        ((o3bEntry.instantiate Q).run.filter (fun b => (verifiedCandidate o3bLayout Q b.history).isSome))
        (ket zeroBasisState)) :
    Certificate officialLimits o3bLayout o3bEntry o3bBounds where
  gateBudget := by
    have h := o3bEntry_gateSlots
    show o3bEntry.program.gateSlots ≤ 4000000000000000
    omega
  recordBudget := by
    rw [o3bEntry_finalCursor]
    show 877975227 ≤ 50000000000
    norm_num
  tableBudget := o3bEntry_tableBudget
  candidateBudget := o3bLayout_candidateBudget
  wellFormed := o3bEntry_wellFormed
  resources := fun Q => ⟨by rw [o3b_resources_qubits]; exact o3bEntry_qubitCount Q, o3bEntry_tModel Q,
    (o3bEntry_measurements Q).le⟩
  success := hs

end ShorECDLP.Paper2607_13816.ChallengeMigration
