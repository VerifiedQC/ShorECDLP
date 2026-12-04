import ShorECDLP.Submission.«2607_13816».Challenge.B3aWindow
import ShorECDLP.Submission.«2607_13816».Challenge.O3bCertificate

/-!
# B3a, part 4: the B3a round, its resources, and its exact agreement with R34's round

`b3aRound` is R34's `o3bRound` (`Challenge/O3bProgram.lean`) with each of the 29 additions replaced by
`b3aAddWindow` (`Challenge/B3aWindow.lean`): the 58 zero-allowed wrappers host the zero flag on `ctrl` 836.

Resources (every constant read, so every public key):
- records: R34's stride 877,975,227 (`b3aStride_split`, `b3aEntry_measurements`);
- T: at most 14,796,419,403 (`b3aRound_tCount_le`), R34's bound, from the same per-window 510,203,526;
- gate slots: exactly R34's plus 116 (`b3aRound_slots`, `b3aEntry_gateSlots_eq`);
- support: `resetWires`, 854 labels without 837 (`b3aRound_support`, `b3aEntry_qubitCount`).

Exactness (`b3aRound_agree`, `b3aEntry_agree`): for every `Q` with `order • Q = 0`, the B3a round and R34's
round agree branch by branch on `ket zeroBasisState`: the same histories in the same order and the same output
state on every branch, zero-weight branches included. The proof follows R34's own source form
(`o3bRound_run`): `X 836`, A3's first block, both stream axes. The first block leaves every branch on a
`BatchedPointReady` state (`a3FirstState_pointReady`); each R34 window keeps it (`o3bLeft_coherent`,
`o3bRight_coherent`), and the bank's H and Fourier branches keep it (`batchedPointReady_bankValid`); on such
states each B3a window agrees with R34's (`b3aOddSource_agree`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram b3aCoordinateProgram measureResetWithCorrection

/-! ## The 29 additions -/

/-- B3a's 16 left additions in R34's order. -/
def b3aLeftAdditions : List (OuterWindow 983040) := a3LeftAdditionOrder.map b3aAddWindow

/-- B3a's 13 right additions in R34's order, each followed by A3's offset gates of its bank. -/
def b3aRightAxisWindows : List (OuterWindow 983040) :=
  List.ofFn (fun k : Fin 13 => offsetWindow 12 (7 + 16 * k.val) a3BankWires.toList
    (b3aAddWindow (.reused (.right ⟨12 - k.val, by omega⟩))))

theorem b3aLeftAdditions_length : b3aLeftAdditions.length = 16 := by
  simp [b3aLeftAdditions, a3LeftAdditionOrder]

theorem b3aRightAxisWindows_length : b3aRightAxisWindows.length = 13 := by
  simp [b3aRightAxisWindows]

theorem b3aLeftAdditions_mem (win : OuterWindow 983040) (h : win ∈ b3aLeftAdditions) :
    ∃ W, win = b3aAddWindow W := by
  simp only [b3aLeftAdditions, List.mem_map] at h
  obtain ⟨W, _, rfl⟩ := h
  exact ⟨W, rfl⟩

theorem b3aRightAxisWindows_mem (win : OuterWindow 983040) (h : win ∈ b3aRightAxisWindows) :
    ∃ (k : Nat) (W : A3AddWindow),
      win = offsetWindow 12 (7 + 16 * k) a3BankWires.toList (b3aAddWindow W) := by
  simp only [b3aRightAxisWindows, List.mem_ofFn] at h
  obtain ⟨k, rfl⟩ := h
  exact ⟨k.val, _, rfl⟩

theorem b3aLeftAdditions_axisCount : axisCount b3aLeftAdditions = 484363488 := by
  rw [axisCount_constant _ 30272702, b3aLeftAdditions_length]
  intro win hw
  obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem win hw
  exact b3aAddWindow_count W

theorem b3aRightAxisWindows_axisCount : axisCount b3aRightAxisWindows = 393545334 := by
  rw [axisCount_constant _ 30272702, b3aRightAxisWindows_length]
  intro win hw
  obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem win hw
  rw [offsetWindow_count]
  exact b3aAddWindow_count W

/-- B3a keeps R34's stride: 65,551 + 484,363,488 + 393,545,334 + 854 = 877,975,227. -/
theorem b3aStride_split :
    65551 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows + resetWires.length = o3bStride := by
  rw [b3aLeftAdditions_axisCount, b3aRightAxisWindows_axisCount, resetWires_length]
  rfl

/-! ## The round and the entry -/

/-- One B3a round: R34's `o3bRound` with B3a's additions. -/
def b3aRound (start : Nat) : Straight 983040 start (start + o3bStride) :=
  castFinish (by rw [← b3aStride_split]; simp only [Nat.add_assoc])
    (.gate (.literal (.X 836)) ((a3FirstBlock start).append
      ((outerAxis a3BankWires b3aLeftAdditions (start + 65551) (a3LeftPrior start)).append
        ((outerAxis a3BankWires b3aRightAxisWindows (start + 65551 + axisCount b3aLeftAdditions)
            (a3RightPrior start (axisCount b3aLeftAdditions))).append
          (.gate (.literal (.X 836)) (resetProgram 983040
            (start + 65551 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows) resetWires))))))

/-- The B3a producer: one B3a round over A3's table (R34's table). -/
def b3aEntry : StraightEntry := fixedTableEntry a3CoefficientAt (b3aRound 0)

/-- Declared bounds: 854 qubits, and R34's T bound and record count. -/
def b3aBounds : Bounds := ⟨854, 14796419403, 877975227⟩

/-! ## T -/

theorem b3aLeftAdditions_tCount (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ b3aLeftAdditions, ∀ s h, ((w.program s).instantiate read h).tCount ≤ 510203526 := by
  intro w hw s h
  obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
  exact (b3aAddWindow_tCount_uniform W s read h).le

theorem b3aRightAxisWindow_tCount_le (read : ConstantBit 983040 → Bool) (k : Nat) (W : A3AddWindow)
    (s : Nat) (h : Fin s → Bool) :
    (((offsetWindow 12 (7 + 16 * k) a3BankWires.toList (b3aAddWindow W)).program s).instantiate
      read h).tCount ≤ 510203526 + offsetGateCount 12 (7 + 16 * k) 16 := by
  have ht := offsetWindow_tCount_le 12 (7 + 16 * k) a3BankWires.toList (b3aAddWindow W) read 510203526
    (fun s h => (b3aAddWindow_tCount_uniform W s read h).le) s h
  have hl : a3BankWires.toList.length = 16 := by simp
  rw [hl] at ht
  exact ht

theorem b3aRightAxisWindows_costs (read : ConstantBit 983040 → Bool) :
    List.Forall₂ (fun w c => ∀ s h, ((w.program s).instantiate read h).tCount ≤ c)
      b3aRightAxisWindows o3bRightCosts :=
  forall₂_ofFn _ _ (fun k s h => b3aRightAxisWindow_tCount_le read k.val
    (.reused (.right ⟨12 - k.val, by omega⟩)) s h)

/-- The B3a round has at most R34's 14,796,419,403 T under every constant read. -/
theorem b3aRound_tCount_le (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((b3aRound start).instantiate read history).tCount ≤ 14796419403 := by
  simp only [b3aRound, castFinish_instantiate, Straight.instantiate, TemplateGate.instantiate,
    AdaptiveCircuit.tCount, ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    tCost, Nat.zero_add]
  have hfl : axisFeedback 16 9 = 34944 := by decide
  have hfr : axisFeedback 13 7 = 22984 := by decide
  apply (outer_append_t_le _ _ read history (8163256416 + 34944 + (6632646250 + 22984)) ?_).trans
  · have h := a3FirstBlock_tCount_le read start history
    omega
  · intro h
    apply (outer_append_t_le _ _ read h (6632646250 + 22984) ?_).trans
    · have hl := outerAxis_t_le a3BankWires b3aLeftAdditions 510203526 read (b3aLeftAdditions_tCount read)
        (start + 65551) (a3LeftPrior start) h
      rw [b3aLeftAdditions_length, a3LeftPrior_length, hfl] at hl
      omega
    · intro h₂
      apply (outer_append_t_le _ _ read h₂ 0 ?_).trans
      · have hr := outerAxis_listed_t_le a3BankWires b3aRightAxisWindows o3bRightCosts read
          (b3aRightAxisWindows_costs read) _ (a3RightPrior start (axisCount b3aLeftAdditions)) h₂
        rw [o3bRightCosts_sum, b3aRightAxisWindows_length, a3RightPrior_length, hfr] at hr
        omega
      · intro h₃
        simp [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
          ShorECDLP.tCount, tCost, resetProgram_t]

/-! ## Gate slots: exactly R34's plus 116 -/

/-- Two axes whose windows differ by `d` slots each, at any two cursors, differ by `d` per window. -/
theorem outerAxis_slots_congr {n : Nat} (wires : Vector Wire 16) (ws' ws : List (OuterWindow n)) (d : Nat)
    (h : List.Forall₂ (fun w' w => ∀ s s', (w'.program s).gateSlots = (w.program s').gateSlots + d) ws' ws)
    (start start' : Nat) (prior : List (Fin start)) (prior' : List (Fin start'))
    (hl : prior.length = prior'.length) :
    (outerAxis wires ws' start prior).gateSlots = (outerAxis wires ws start' prior').gateSlots + ws.length * d := by
  induction h generalizing start start' prior prior' with
  | nil => simp [outerAxis, Straight.gateSlots]
  | @cons w' w ws' ws hw _ ih =>
    simp only [outerAxis, castFinish_gateSlots, Straight.gateSlots_append, prepareOuterBank_slots,
      List.length_reverse, Vector.length_toList, fourierProgram_slots, bankPrior_length]
    have h1 := ih (start + w'.count + 16) (start' + w.count + 16) (nextBankPrior w'.count prior)
      (nextBankPrior w.count prior') (by simp only [nextBankPrior_length]; omega)
    rw [h1, hw start start', hl]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem b3aLeft_slots_forall₂ :
    List.Forall₂ (fun w' w => ∀ s s', (w'.program s).gateSlots = (w.program s').gateSlots + 4)
      b3aLeftAdditions o3bLeftAdditions := by
  unfold b3aLeftAdditions o3bLeftAdditions
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr (fun W _ s s' => b3aAddWindow_slots W s s')

theorem b3aRight_slots_forall₂ :
    List.Forall₂ (fun w' w => ∀ s s', (w'.program s).gateSlots = (w.program s').gateSlots + 4)
      b3aRightAxisWindows o3bRightAxisWindows := by
  unfold b3aRightAxisWindows o3bRightAxisWindows
  apply forall₂_ofFn
  intro k s s'
  rw [offsetWindow_slots, offsetWindow_slots, b3aAddWindow_slots _ s s']
  omega

private theorem b3aRound_slots_split (start : Nat) :
    (b3aRound start).gateSlots = 1 + ((a3FirstBlock start).gateSlots +
      ((outerAxis a3BankWires b3aLeftAdditions (start + 65551) (a3LeftPrior start)).gateSlots +
      ((outerAxis a3BankWires b3aRightAxisWindows (start + 65551 + axisCount b3aLeftAdditions)
          (a3RightPrior start (axisCount b3aLeftAdditions))).gateSlots + (1 + 0)))) := by
  unfold b3aRound
  rw [castFinish_gateSlots, straight_gateSlots_gate, Straight.gateSlots_append, Straight.gateSlots_append,
    Straight.gateSlots_append, straight_gateSlots_gate, resetProgram_gateSlots]

private theorem o3bRound_slots_split (start : Nat) :
    (o3bRound start).gateSlots = 1 + ((a3FirstBlock start).gateSlots +
      ((outerAxis a3BankWires o3bLeftAdditions (start + 65551) (a3LeftPrior start)).gateSlots +
      ((outerAxis a3BankWires o3bRightAxisWindows (start + 65551 + axisCount o3bLeftAdditions)
          (a3RightPrior start (axisCount o3bLeftAdditions))).gateSlots + (1 + 0)))) := by
  unfold o3bRound
  rw [castFinish_gateSlots, straight_gateSlots_gate, Straight.gateSlots_append, Straight.gateSlots_append,
    Straight.gateSlots_append, straight_gateSlots_gate, resetProgram_gateSlots]

/-- **Gate slots.** A B3a round has exactly R34's gate slots plus 116: two `X 836` per hosted wrapper. -/
theorem b3aRound_slots (start : Nat) : (b3aRound start).gateSlots = (o3bRound start).gateSlots + 116 := by
  have hL := outerAxis_slots_congr a3BankWires _ _ 4 b3aLeft_slots_forall₂ (start + 65551) (start + 65551)
    (a3LeftPrior start) (a3LeftPrior start) rfl
  have hR := outerAxis_slots_congr a3BankWires _ _ 4 b3aRight_slots_forall₂
    (start + 65551 + axisCount b3aLeftAdditions) (start + 65551 + axisCount o3bLeftAdditions)
    (a3RightPrior start (axisCount b3aLeftAdditions)) (a3RightPrior start (axisCount o3bLeftAdditions))
    (by simp only [a3RightPrior_length])
  rw [o3bLeftAdditions_length] at hL
  rw [o3bRightAxisWindows_length] at hR
  rw [b3aRound_slots_split, o3bRound_slots_split, hL, hR]
  omega

/-! ## Support: 854 labels -/

theorem resetWires_mem_iff (w : Wire) : w ∈ resetWires ↔ w < 837 ∨ w = 838 ∨ (855 ≤ w ∧ w < 871) := by
  simp only [resetWires, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1]
  dsimp only [Wire] at *
  constructor <;> intro h <;> omega

theorem b3aBank_support : a3BankWires.toList ⊆ resetWires := by
  intro w hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1] at hw
  rw [resetWires_mem_iff]
  dsimp only [Wire] at *
  omega

theorem b3aFirstLeft_support : a3FirstLeftWires ⊆ resetWires := by
  intro w hw
  simp only [a3FirstLeftWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [resetWires_mem_iff]
  dsimp only [Wire] at *
  omega

theorem b3aFirstRight_support : a3FirstRightWires ⊆ resetWires := by
  intro w hw
  simp only [a3FirstRightWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [resetWires_mem_iff]
  dsimp only [Wire] at *
  omega

theorem resetWires_control : 836 ∈ resetWires := by
  rw [resetWires_mem_iff]; left; decide

/-- A3's first block uses only `resetWires`. -/
theorem b3aFirstBlock_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((a3FirstBlock start).instantiate read history).wires ⊆ resetWires := by
  simp only [a3FirstBlock, castFinish_instantiate]
  apply outer_append_support _ _ read history resetWires
  · apply prepareOuterBank_support _ _ _ read history (fun _ h => b3aBank_support (List.mem_reverse.mp h))
    exact (straight_instantiate_support _ read history).trans (a3FirstWindow_support_static start)
  · intro h
    apply outer_append_support _ _ read h resetWires
    · rw [castFinish_instantiate]
      exact fourierProgram_support 983040 .inverse a3FirstLeftWires _ _ read h resetWires
        b3aFirstLeft_support
    · intro h₂
      rw [castFinish_instantiate]
      exact offsetPhases_support 12 a3FirstRightWires 0 _ read h₂ resetWires b3aFirstRight_support
        (fourierProgram_support 983040 .inverse a3FirstRightWires _ _ read h₂ resetWires
          b3aFirstRight_support)

theorem b3aWindows_support (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ b3aLeftAdditions ++ b3aRightAxisWindows, ∀ s h,
      ((w.program s).instantiate read h).wires ⊆ resetWires := by
  intro w hw s h
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
    exact (straight_instantiate_support _ read h).trans (b3aAddWindow_support_static W s)
  · obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem w hw
    exact offsetWindow_support _ _ _ _ read resetWires b3aBank_support s h
      (fun h' => (straight_instantiate_support _ read h').trans (b3aAddWindow_support_static W s))

/-- **Support.** The B3a round touches only `resetWires`: 854 labels, without the zero flag 837. -/
theorem b3aRound_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((b3aRound start).instantiate read history).wires ⊆ resetWires := by
  simp only [b3aRound, castFinish_instantiate]
  apply outer_control_support _ _ _ _ resetWires_control
  apply outer_append_support _ _ read history resetWires (b3aFirstBlock_support read start history)
  intro h
  apply outer_append_support _ _ read h resetWires
  · exact outerAxis_support _ _ resetWires read b3aBank_support
      (fun w hw => b3aWindows_support read w (List.mem_append_left _ hw)) _ _ _
  · intro h₂
    apply outer_append_support _ _ read h₂ resetWires
    · exact outerAxis_support _ _ resetWires read b3aBank_support
        (fun w hw => b3aWindows_support read w (List.mem_append_right _ hw)) _ _ _
    · intro h₃
      exact outer_control_support _ _ _ _ resetWires_control
        (resetProgram_support _ _ _ resetWires read h₃ (List.Subset.refl _))

/-! ## Well-formedness -/

theorem b3aWindows_wellFormed :
    ∀ w ∈ b3aLeftAdditions ++ b3aRightAxisWindows, ∀ s, (w.program s).WellFormed := by
  intro w hw s
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
    exact b3aAddWindow_wellFormed W s
  · obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem w hw
    exact offsetWindow_wellFormed _ _ _ _ s (b3aAddWindow_wellFormed W s)

theorem b3aRound_wellFormed (start : Nat) : (b3aRound start).WellFormed := by
  unfold b3aRound
  rw [castFinish_wellFormed]
  exact roundShape_wellFormed _ _ _ resetWires (a3FirstBlock_wellFormed start)
    (outerAxis_wellFormed a3BankWires b3aLeftAdditions
      (fun w hw => b3aWindows_wellFormed w (List.mem_append_left _ hw)) (start + 65551) (a3LeftPrior start))
    (outerAxis_wellFormed a3BankWires b3aRightAxisWindows
      (fun w hw => b3aWindows_wellFormed w (List.mem_append_right _ hw))
      (start + 65551 + axisCount b3aLeftAdditions) (a3RightPrior start (axisCount b3aLeftAdditions)))

/-! ## The round in source form -/

/-- Left addition `W` as a source: R34's `o3bLeftCall` with the hosted wrappers. -/
noncomputable def b3aLeftCall (Q : Point) (W : A3AddWindow) : AdaptiveCircuit :=
  b3aOddSource (W.key Q) W.template

/-- Right addition `k` as a source: R34's `o3bRightCall` with the hosted wrappers. -/
noncomputable def b3aRightCall (Q : Point) (k : Fin 13) : AdaptiveCircuit :=
  (b3aOddSource Q (a3RightTemplate k)).seq
    (.unitary (offsetGateList 12 a3BankWires.toList (7 + 16 * k.val)) .done)

def b3aRightWin (k : Fin 13) : OuterWindow 983040 :=
  offsetWindow 12 (7 + 16 * k.val) a3BankWires.toList (b3aAddWindow (.reused (a3RightTemplate k)))

theorem b3aRightAxisWindows_eq : b3aRightAxisWindows = (List.finRange 13).map b3aRightWin := by
  rw [b3aRightAxisWindows, List.ofFn_eq_map]
  rfl

theorem b3aLeftCall_run (Q : Point) (hQ : order • Q = 0) (W : A3AddWindow) (start : Nat)
    (history : Fin start → Bool) :
    (((b3aAddWindow W).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (b3aLeftCall Q W).run :=
  b3aAddWindow_run W Q hQ start history

theorem b3aRightCall_run (Q : Point) (hQ : order • Q = 0) (k : Fin 13) (start : Nat)
    (history : Fin start → Bool) :
    (((b3aRightWin k).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (b3aRightCall Q k).run := by
  change ((((b3aAddWindow (.reused (a3RightTemplate k))).program start).append
    (offsetPhases 12 a3BankWires.toList (7 + 16 * k.val) .done)).instantiate _ history).run = _
  rw [append_run_fixed _ _ _ _ (.unitary (offsetGateList 12 a3BankWires.toList (7 + 16 * k.val)) .done)
      (fun h => by rw [offsetPhases_run]; rfl),
    AdaptiveCircuit.run_seq, b3aRightCall, AdaptiveCircuit.run_seq, b3aAddWindow_run _ Q hQ]
  rfl

theorem b3aLeft_forall₂ (Q : Point) (hQ : order • Q = 0) :
    List.Forall₂ (fun w c => ∀ start history,
      ((w.program start).instantiate (readConstant a3CoefficientAt Q) history).run = c.run)
      b3aLeftAdditions (a3LeftAdditionOrder.map (b3aLeftCall Q)) := by
  unfold b3aLeftAdditions
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro W _ start history
  exact b3aLeftCall_run Q hQ W start history

theorem b3aRight_forall₂ (Q : Point) (hQ : order • Q = 0) :
    List.Forall₂ (fun w c => ∀ start history,
      ((w.program start).instantiate (readConstant a3CoefficientAt Q) history).run = c.run)
      b3aRightAxisWindows ((List.finRange 13).map (b3aRightCall Q)) := by
  rw [b3aRightAxisWindows_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.mpr
  intro k _ start history
  exact b3aRightCall_run Q hQ k start history

theorem b3aRest_run (Q : Point) (hQ : order • Q = 0) (start : Nat) (h : Fin (start + 65551) → Bool) :
    (((outerAxis a3BankWires b3aLeftAdditions (start + 65551) (a3LeftPrior start)).append
      ((outerAxis a3BankWires b3aRightAxisWindows (start + 65551 + axisCount b3aLeftAdditions)
          (a3RightPrior start (axisCount b3aLeftAdditions))).append
        (.gate (.literal (.X 836)) (resetProgram 983040
          (start + 65551 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows) resetWires)))).instantiate
        (readConstant a3CoefficientAt Q) h).run =
      (streamAxis (a3LeftAdditionOrder.map (b3aLeftCall Q)) ((a3LeftPrior start).map h)
        (streamAxis ((List.finRange 13).map (b3aRightCall Q)) (a3RightBits start h) o3bTail)).run := by
  have hRP (h' : Fin (start + 65551 + axisCount b3aLeftAdditions) → Bool) :
      (((outerAxis a3BankWires b3aRightAxisWindows (start + 65551 + axisCount b3aLeftAdditions)
          (a3RightPrior start (axisCount b3aLeftAdditions))).append
        (.gate (.literal (.X 836)) (resetProgram 983040
          (start + 65551 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows) resetWires))).instantiate
        (readConstant a3CoefficientAt Q) h').run =
      (streamAxis ((List.finRange 13).map (b3aRightCall Q))
        ((a3RightPrior start (axisCount b3aLeftAdditions)).map h') o3bTail).run := by
    rw [append_run_fixed _ _ _ _ o3bTail (fun _ => o3bTail_run _ _ _), AdaptiveCircuit.run_seq,
      outerAxis_run _ _ _ _ (b3aRight_forall₂ Q hQ), ← AdaptiveCircuit.run_seq, a3BankWires_stream,
      sourceOuterAxis_seq_streamAxis]
  rw [straight_append_run_history, outerAxis_run _ _ _ _ (b3aLeft_forall₂ Q hQ)]
  simp only [hRP, a3RightPrior_map]
  rw [a3BankWires_stream, ← sourceOuterAxis_seq_streamAxis (a3LeftAdditionOrder.map (b3aLeftCall Q))
    ((a3LeftPrior start).map h), AdaptiveCircuit.run_seq]
  rfl

/-- The B3a round in source form: R34's `o3bRound_run` with B3a's window sources. -/
theorem b3aRound_run (Q : Point) (hQ : order • Q = 0) :
    ((b3aRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).run =
      (AdaptiveCircuit.unitary [.X 836] .done).run.seq
        (a3FirstSel Q (fun hl hr =>
          (streamAxis (a3LeftAdditionOrder.map (b3aLeftCall Q)) hl
            (streamAxis ((List.finRange 13).map (b3aRightCall Q)) hr o3bTail)).run)) := by
  rw [b3aRound, castFinish_instantiate]
  change (AdaptiveCircuit.unitary [.X 836] (Straight.instantiate (readConstant a3CoefficientAt Q) Fin.elim0
    ((a3FirstBlock 0).append _))).run = _
  rw [unitary_run_seq]
  refine congrArg (Instrument.seq (AdaptiveCircuit.unitary [.X 836] .done).run) ?_
  exact a3FirstBlock_append_run Q hQ 0 Fin.elim0 _ _ (fun h => b3aRest_run Q hQ 0 h)

/-! ## Agreement with R34's round -/

theorem BranchAgree.flatMap {α : Type} {P : State → Prop} (L : List α) (g' g : α → Instrument)
    (h : ∀ x ∈ L, BranchAgree P (g' x) (g x)) : BranchAgree P (L.flatMap g') (L.flatMap g) := by
  induction L with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem BranchAgree.map_seq {P P' : State → Prop} (f : InstrumentBranch) {I J : Instrument}
    (hf : ∀ ψ, P ψ → P' (f.kraus ψ)) (h : BranchAgree P' I J) :
    BranchAgree P (I.map (fun b => f.seq b)) (J.map (fun b => f.seq b)) := by
  rw [BranchAgree, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h.imp (fun a b hab => ⟨?_, fun ψ hψ => ?_⟩)
  · simp only [InstrumentBranch.seq, hab.1]
  · change a.kraus (f.kraus ψ) = b.kraus (f.kraus ψ)
    exact hab.2 _ (hf ψ hψ)

private theorem unitary_done_pres {P P' : State → Prop} (c : Circuit) (h : ∀ ψ, P ψ → P' (Quantum.run c ψ)) :
    BranchesPreserve P P' (AdaptiveCircuit.unitary c .done).run := by
  intro b hb ψ hψ
  rw [AdaptiveCircuit.run_unitary_done, List.mem_singleton] at hb
  subst b
  exact h ψ hψ

/-- Agreement along a selected stream axis (`selSource`, `Challenge/A3Axis.lean`). -/
theorem selSource_agree {ι : Type} (call' call : ι → AdaptiveCircuit) (V : BasisState → Prop)
    (hV : BankValid V) (ws : List ι)
    (hagree : ∀ w ∈ ws, BranchAgree (SupportedOn V) (call' w).run (call w).run)
    (hpres : ∀ w ∈ ws, BranchesPreserve (SupportedOn V) (SupportedOn V) (call w).run)
    (prior : List Bool) (terminal' terminal : List Bool → Instrument)
    (ht : ∀ prior, BranchAgree (SupportedOn V) (terminal' prior) (terminal prior)) :
    BranchAgree (SupportedOn V) (selSource call' ws prior terminal') (selSource call ws prior terminal) := by
  induction ws generalizing prior with
  | nil => exact ht prior
  | cons w ws ih =>
    simp only [selSource, streamBlockContinuation_eq]
    refine (branchAgree_refl _ _).seq (unitary_done_pres _ hV.1) ?_
    refine (hagree w (by simp)).seq (hpres w (by simp)) ?_
    unfold fourierContinuationInstrument
    apply BranchAgree.flatMap
    intro bits _
    apply BranchAgree.map_seq _ (fun ψ hψ => hV.2 prior bits ψ hψ)
    exact ih (fun v hv => hagree v (List.mem_cons_of_mem _ hv))
      (fun v hv => hpres v (List.mem_cons_of_mem _ hv)) _

/-- The first block takes the base ket to `BatchedPointReady` states on every branch, so continuations
that agree there give agreeing first blocks. -/
theorem a3FirstSel_agree (Q : Point) (hQ : order • Q = 0) (next' next : List Bool → List Bool → Instrument)
    (h : ∀ hl hr, BranchAgree (SupportedOn BatchedPointReady) (next' hl hr) (next hl hr)) :
    BranchAgree (fun ψ => ψ = ket a3BaseState) (a3FirstSel Q next') (a3FirstSel Q next) := by
  let ψH := Quantum.run (streamAddress.map Gate.H) (ket a3BaseState)
  let φ := Finsupp.lmapDomain ℂ ℂ (a3FirstWindowState Q) ψH
  unfold a3FirstSel
  refine (branchAgree_refl _ _).seq (P' := fun ψ => ψ = ψH)
    (unitary_done_pres _ (fun ψ hψ => by rw [hψ])) ?_
  have hψH : SupportedOn FirstWindowInput ψH :=
    firstWindowInput_prepare _ (fun _ h => h) _ (supportedOn_ket _ _ a3BaseState_input)
  refine (branchAgree_refl _ _).seq (P' := fun ψ => ∃ c : ℂ, ψ = c • φ) ?_ ?_
  · intro b hb ψ hψ
    obtain ⟨c, hc⟩ := (a3FirstLookup_coherent Q hQ).branch_coefficient b hb
    rw [hψ]
    exact ⟨c, hc.on_supported hψH⟩
  · unfold a3FirstFourierInst
    apply BranchAgree.flatMap
    intro bl _
    apply BranchAgree.flatMap
    intro br _
    refine BranchAgree.map_seq _ ?_ (h _ _)
    intro ψ hψ
    obtain ⟨c, rfl⟩ := hψ
    change SupportedOn BatchedPointReady (a3FirstFourierBranch bl br (c • φ))
    rw [map_smul]
    exact b3a_support_smul c (a3FirstState_pointReady Q bl br)

private theorem b3a_left_pres (Q : Point) (W : A3AddWindow) :
    BranchesPreserve (SupportedOn BatchedPointReady) (SupportedOn BatchedPointReady) (o3bLeftCall Q W).run := by
  obtain ⟨hc, hi⟩ := o3bLeft_coherent Q ([W] : List A3AddWindow) W (by simp)
  exact branchesPreserve_of_coherent hc hi

private theorem b3a_right_pres (Q : Point) (k : Fin 13) :
    BranchesPreserve (SupportedOn BatchedPointReady) (SupportedOn BatchedPointReady) (o3bRightCall Q k).run := by
  obtain ⟨hc, hi⟩ := o3bRight_coherent Q ([k] : List (Fin 13)) k (by simp)
  exact branchesPreserve_of_coherent hc hi

theorem b3aLeftCall_agree (Q : Point) (W : A3AddWindow) :
    BranchAgree (SupportedOn BatchedPointReady) (b3aLeftCall Q W).run (o3bLeftCall Q W).run :=
  b3aOddSource_agree (W.key Q) W.template

theorem b3aRightCall_agree (Q : Point) (k : Fin 13) :
    BranchAgree (SupportedOn BatchedPointReady) (b3aRightCall Q k).run (o3bRightCall Q k).run := by
  rw [b3aRightCall, o3bRightCall, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq]
  exact (b3aOddSource_agree Q (a3RightTemplate k)).seq (P' := fun _ => True) (fun _ _ _ _ => trivial)
    (branchAgree_refl _ _)

/-- **Exactness of B3a.** For every `Q` with `order • Q = 0`, the B3a round and R34's round agree branch by
branch on the initial ket: the same histories in the same order and the same output state on every branch,
zero-weight branches included. -/
theorem b3aRound_agree (Q : Point) (hQ : order • Q = 0) :
    BranchAgree (fun ψ => ψ = ket zeroBasisState)
      ((b3aRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).run
      ((o3bRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).run := by
  rw [b3aRound_run Q hQ, o3bRound_run Q hQ]
  refine (branchAgree_refl _ _).seq (P' := fun ψ => ψ = ket a3BaseState) ?_ ?_
  · apply unitary_done_pres
    intro ψ hψ
    rw [hψ, Quantum.run_singleton, applyGate_X_ket]
    rfl
  · apply a3FirstSel_agree Q hQ
    intro hl hr
    rw [← selSource_constant, ← selSource_constant, ← selSource_constant, ← selSource_constant]
    apply selSource_agree _ _ BatchedPointReady batchedPointReady_bankValid
    · intro W _
      exact b3aLeftCall_agree Q W
    · intro W _
      exact b3a_left_pres Q W
    · intro _
      apply selSource_agree _ _ BatchedPointReady batchedPointReady_bankValid
      · intro k _
        exact b3aRightCall_agree Q k
      · intro k _
        exact b3a_right_pres Q k
      · intro _
        exact branchAgree_refl _ _

/-! ## The entry -/

theorem b3aEntry_instantiate (Q : Point) :
    b3aEntry.instantiate Q = (b3aRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0 :=
  fixedTableEntry_instantiate _ _ Q

/-- The B3a entry agrees with R34's entry branch by branch on `ket zeroBasisState`, for every `Q` with
`order • Q = 0`. -/
theorem b3aEntry_agree (Q : Point) (hQ : order • Q = 0) :
    BranchAgree (fun ψ => ψ = ket zeroBasisState) (b3aEntry.instantiate Q).run (o3bEntry.instantiate Q).run := by
  rw [b3aEntry_instantiate, o3bEntry_instantiate]
  exact b3aRound_agree Q hQ

/-- **The exact transfer.** Every event on the history has the same Born mass in the B3a entry as in R34's. -/
theorem b3aEntry_bornMass_eq (Q : Point) (hQ : order • Q = 0) (E : List Bool → Bool) :
    Instrument.bornMass ((b3aEntry.instantiate Q).run.filter (fun b => E b.history)) (ket zeroBasisState) =
      Instrument.bornMass ((o3bEntry.instantiate Q).run.filter (fun b => E b.history)) (ket zeroBasisState) :=
  (b3aEntry_agree Q hQ).bornMass_filter E _ rfl

/-- **B3a's success**: R34's success bound, transferred exactly. For every public key `Q = d • G`, `Q ≠ 0`,
the protected decoder accepts one B3a round with probability at least 99/100. -/
theorem b3aEntry_success (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3aEntry.instantiate Q).run.filter
      (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  have hQ : order • Q = 0 := by rw [hd, smul_comm, generator_nsmul_eq_zero, nsmul_zero]
  exact (o3bEntry_success Q d hn hd).trans_eq
    (b3aEntry_bornMass_eq Q hQ (fun h => (verifiedCandidate o3bLayout Q h).isSome)).symm

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
