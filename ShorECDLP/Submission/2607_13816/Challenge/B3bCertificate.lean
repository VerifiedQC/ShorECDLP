import ShorECDLP.Submission.«2607_13816».Challenge.B3bSupport
import ShorECDLP.Submission.«2607_13816».Challenge.B3bTransfer
import ShorECDLP.Submission.«2607_13816».Challenge.O3bCertificate

/-!
# B3b, part 3: R34 without the infinity flag 838 (R41)

Design: `research/notes/B3-design.md` §3 (revision 2), reviewed in `research/notes/review-B3-rev2.md`; task D-028.

**The round** `b3bRound` (design §3.1). With `σ = Equiv.swap 838 7` (`b3bSwap`):
`X 836 ; relabelStraight σ (a3FirstBlock start) ; H 7 ; measure 7 ;` the left axis at `start + 65551 + 1` with the
first block's 9 left bits as prior (`b3bLeftPrior`), the right axis at `start + 65551 + 1 + axisCount
o3bLeftAdditions` with its 7 right bits (`b3bRightPrior`), `X 836`, and R34's reset without 838 (`b3bResetWires`,
853 wires). Records: 65,551 + 1 + 484,363,488 + 393,545,334 + 853 = 877,975,227 (`b3bStride_split`), R34's stride.

**Resources** (every bound holds for every constant read and every history, so for every branch that the protected
counters see, zero-weight branches included):
- qubits ≤ 854: every instantiated circuit uses only `b3bSupport`, B1's 855 labels without 838
  (`b3bRound_support`, `b3bEntry_qubitCount`; `b3bEntry_838` states that 838 is absent);
- T-model ≤ 14,796,419,403, R34's bound (`b3bRound_tCount_le`: the swap keeps T, `H` costs 0);
- measurements = 877,975,227 (`b3bEntry_measurements`);
- gate slots = R34's + 1 (`b3bRound_gateSlots`), well-formedness (`b3bEntry_wellFormed`).

**The layout** `b3bLayout`: R34's one trial, kind and parameters, each position `i` moved to `b3bIndex i`
(`i` below the inserted read at 65,551, `i + 1` above it). The 9 first-block left bits stay; the other 459 selected
reads move by one.

**The transfer** (`b3bEntry_transfer`): for every public key `Q`, the accepted mass of `b3bEntry` through
`b3bLayout` equals R34's through `o3bLayout`. It instantiates the generic `b3b_transfer` with the supports of part 1
(838 avoided by both axes, 7 avoided by the first block) and the cursor shift of the installed axes
(`b3b_leftAxis_shift`, `b3b_rightAxis_shift`). R34's success (`o3bEntry_success`) then carries over
(`b3bEntry_success`), and `b3bEntry_certificate_unconditional` is the protected certificate with
`b3bBounds = ⟨854, 14796419403, 877975227⟩`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram

/-! ## The pieces -/

/-- The swap that loads the first window's infinity bit into the borrowed wire 7 instead of 838. -/
abbrev b3bSwap : Wire ≃ Wire := Equiv.swap 838 7

/-- R34's terminal reset without the infinity flag 838. -/
def b3bResetWires : List Wire := resetWires.erase 838

theorem b3bResetWires_eq : b3bResetWires = List.range 837 ++ List.range' 855 16 := by
  rw [b3bResetWires, resetWires, List.append_assoc, List.erase_append_right _ (by simp),
    List.singleton_append, List.erase_cons_head]

theorem b3bResetWires_length : b3bResetWires.length = 853 := by
  rw [b3bResetWires_eq]; simp

theorem b3bResetWires_subset : b3bResetWires ⊆ b3bSupport := by
  rw [b3bResetWires_eq]
  intro w hw
  simp only [List.mem_append, List.mem_range, List.mem_range'_1] at hw
  rw [mem_b3bSupport]
  omega

/-- The left axis's prior one cursor later: the first block's 9 left bits, at their unchanged positions. -/
def b3bLeftPrior (start : Nat) : List (Fin (start + 65551 + 1)) := (a3LeftPrior start).map Fin.castSucc

/-- The right axis's prior one cursor later: the first block's 7 right bits, at their unchanged positions. -/
def b3bRightPrior (start : Nat) : List (Fin (start + 65551 + 1 + axisCount o3bLeftAdditions)) :=
  (a3RightPrior start (axisCount o3bLeftAdditions)).map (fun i => ⟨i.val, by have := i.isLt; omega⟩)

@[simp] theorem b3bLeftPrior_length (start : Nat) : (b3bLeftPrior start).length = 9 := by
  simp [b3bLeftPrior]

@[simp] theorem b3bRightPrior_length (start : Nat) : (b3bRightPrior start).length = 7 := by
  simp [b3bRightPrior]

/-- The records of a B3b round are R34's: the read after the first block replaces the reset's read of 838. -/
theorem b3bStride_split :
    65551 + 1 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows + b3bResetWires.length = o3bStride := by
  rw [b3bResetWires_length, ← o3bStride_split, resetWires_length]
  omega

/-! ## The round and the entry -/

/-- **One B3b round** (design §3.1): R34's round with the infinity bit loaded into wire 7, read in the Z basis right
after the first block, both axes one cursor later, and 838 dropped from the reset. -/
def b3bRound (start : Nat) : Straight 983040 start (start + o3bStride) :=
  castFinish (by rw [← b3bStride_split]; simp only [Nat.add_assoc])
    (.gate (.literal (.X 836)) ((relabelStraight b3bSwap (a3FirstBlock start)).append
      (.gate (.literal (.H 7)) (.measure 7
        ((outerAxis a3BankWires o3bLeftAdditions (start + 65551 + 1) (b3bLeftPrior start)).append
          ((outerAxis a3BankWires o3bRightAxisWindows (start + 65551 + 1 + axisCount o3bLeftAdditions)
              (b3bRightPrior start)).append
            (.gate (.literal (.X 836)) (resetProgram 983040
              (start + 65551 + 1 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows)
              b3bResetWires))))))))

/-- The B3b producer: one B3b round over A3's table (R34's table). -/
def b3bEntry : StraightEntry := fixedTableEntry a3CoefficientAt (b3bRound 0)

/-- Declared bounds: 854 labels, and R34's T bound and record count. -/
def b3bBounds : Bounds := ⟨854, 14796419403, 877975227⟩

theorem b3bBounds_declaredScore : declaredScore b3bBounds = 14796419403 := rfl

/-- B3b's bounds against R34's: one qubit fewer, the same T-model bound and measurement count. -/
theorem b3bBounds_vs_o3bBounds :
    b3bBounds.qubits + 1 = o3bBounds.qubits ∧ b3bBounds.tModel = o3bBounds.tModel ∧
      b3bBounds.measurements = o3bBounds.measurements := ⟨rfl, rfl, rfl⟩

theorem b3bEntry_instantiate (Q : Point) :
    b3bEntry.instantiate Q = (b3bRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0 :=
  fixedTableEntry_instantiate _ _ Q

/-! ## T-count -/

/-- The inserted read costs no T: an `H` and a measurement before any bounded suffix. -/
theorem b3b_read_tCount_le {n c e : Nat} (w : Wire) (U : Straight n (c+1) e) (read : ConstantBit n → Bool)
    (bound : Nat) (hU : ∀ h, (U.instantiate read h).tCount ≤ bound) (h : Fin c → Bool) :
    ((Straight.gate (.literal (.H w)) (.measure w U)).instantiate read h).tCount ≤ bound := by
  simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount, ShorECDLP.tCount,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tCost, Nat.zero_add]
  exact max_le (hU _) (hU _)

/-- The round has at most R34's 14,796,419,403 T under every constant read and history. -/
theorem b3bRound_tCount_le (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((b3bRound start).instantiate read history).tCount ≤ 14796419403 := by
  simp only [b3bRound, castFinish_instantiate, Straight.instantiate, TemplateGate.instantiate,
    AdaptiveCircuit.tCount, ShorECDLP.tCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    tCost, Nat.zero_add]
  have hfl : axisFeedback 16 9 = 34944 := by decide
  have hfr : axisFeedback 13 7 = 22984 := by decide
  apply (outer_append_t_le _ _ read history (8163256416 + 34944 + (6632646250 + 22984)) ?_).trans
  · have h := a3FirstBlock_tCount_le read start history
    rw [relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
    omega
  · intro h
    apply b3b_read_tCount_le
    intro h₁
    apply (outer_append_t_le _ _ read h₁ (6632646250 + 22984) ?_).trans
    · have hl := outerAxis_t_le a3BankWires o3bLeftAdditions 510203526 read (o3bLeftAdditions_tCount read)
        (start + 65551 + 1) (b3bLeftPrior start) h₁
      rw [o3bLeftAdditions_length, b3bLeftPrior_length, hfl] at hl
      omega
    · intro h₂
      apply (outer_append_t_le _ _ read h₂ 0 ?_).trans
      · have hr := outerAxis_listed_t_le a3BankWires o3bRightAxisWindows o3bRightCosts read
          (o3bRightAxisWindows_costs read) _ (b3bRightPrior start) h₂
        rw [o3bRightCosts_sum, o3bRightAxisWindows_length, b3bRightPrior_length, hfr] at hr
        omega
      · intro h₃
        simp [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
          ShorECDLP.tCount, tCost, resetProgram_t]

/-! ## Gate slots -/

theorem b3b_gateSlots_measure {n s e : Nat} (w : Wire) (p : Straight n (s+1) e) :
    (Straight.measure w p).gateSlots = p.gateSlots := rfl

/-- An axis's gate slots depend neither on its cursor nor on its prior's positions. -/
theorem b3b_outerAxis_slots {n : Nat} (wires : Vector Wire 16) (ws : List (OuterWindow n))
    (hws : ∀ w ∈ ws, ∀ s s', (w.program s').gateSlots = (w.program s).gateSlots)
    (c c' : Nat) (prior : List (Fin c)) (prior' : List (Fin c')) (hp : prior'.length = prior.length) :
    (outerAxis wires ws c' prior').gateSlots = (outerAxis wires ws c prior).gateSlots := by
  induction ws generalizing c c' prior prior' with
  | nil => rfl
  | cons w ws ih =>
    simp only [outerAxis, castFinish_gateSlots, Straight.gateSlots_append, prepareOuterBank_slots,
      fourierProgram_slots, bankPrior_length, hp, hws w List.mem_cons_self c c']
    rw [ih (fun v hv => hws v (List.mem_cons_of_mem w hv)) _ _ (nextBankPrior w.count prior)
      (nextBankPrior w.count prior') (by simp only [nextBankPrior_length, hp])]

theorem b3b_windows_slots :
    ∀ w ∈ o3bLeftAdditions ++ o3bRightAxisWindows, ∀ s s', (w.program s').gateSlots = (w.program s).gateSlots := by
  intro w hw s s'
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
    simp only [o3bAddWindow, b1RowWindow, closedWindow, shiftStraight_gateSlots]
  · obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
    rw [offsetWindow_slots, offsetWindow_slots]
    simp only [o3bAddWindow, b1RowWindow, closedWindow, shiftStraight_gateSlots]

/-- **Gate slots: R34's + 1**, the inserted `H`. -/
theorem b3bRound_gateSlots (start : Nat) : (b3bRound start).gateSlots = (o3bRound start).gateSlots + 1 := by
  have hl := b3b_outerAxis_slots a3BankWires o3bLeftAdditions
    (fun w h => b3b_windows_slots w (List.mem_append_left _ h)) (start + 65551) (start + 65551 + 1)
    (a3LeftPrior start) (b3bLeftPrior start) (by simp)
  have hr := b3b_outerAxis_slots a3BankWires o3bRightAxisWindows
    (fun w h => b3b_windows_slots w (List.mem_append_right _ h)) (start + 65551 + axisCount o3bLeftAdditions)
    (start + 65551 + 1 + axisCount o3bLeftAdditions) (a3RightPrior start (axisCount o3bLeftAdditions))
    (b3bRightPrior start) (by simp)
  rw [b3bRound, o3bRound, castFinish_gateSlots, castFinish_gateSlots, straight_gateSlots_gate,
    straight_gateSlots_gate, Straight.gateSlots_append, Straight.gateSlots_append, relabelStraight_slots,
    straight_gateSlots_gate, b3b_gateSlots_measure, Straight.gateSlots_append, Straight.gateSlots_append,
    Straight.gateSlots_append, Straight.gateSlots_append, straight_gateSlots_gate, straight_gateSlots_gate,
    resetProgram_gateSlots, resetProgram_gateSlots, hl, hr]
  omega

theorem b3bRound_slots_le (start : Nat) : (b3bRound start).gateSlots ≤ 43534336461 := by
  rw [b3bRound_gateSlots]
  have h := o3bRound_slots_le start
  omega

/-! ## Support: 838 leaves the round -/

/-- The swap moves the first block's support into `b3bSupport`: 838 becomes 7, and 7 is not used. -/
theorem b3bSwap_mem (v : Nat) (hv : v ∈ b3bFirstSupport) : b3bSwap v ∈ b3bSupport := by
  rw [mem_b3bFirstSupport] at hv
  by_cases h838 : v = 838
  · subst v
    rw [Equiv.swap_apply_left, mem_b3bSupport]
    omega
  · have h7 : v ≠ 7 := by omega
    rw [Equiv.swap_apply_of_ne_of_ne h838 h7, mem_b3bSupport]
    omega

/-- The inserted read touches only its wire. -/
theorem b3b_read_support {n c e : Nat} (w : Wire) (U : Straight n (c+1) e) (read : ConstantBit n → Bool)
    (S : List Wire) (hw : w ∈ S) (hU : ∀ h, (U.instantiate read h).wires ⊆ S) (h : Fin c → Bool) :
    ((Straight.gate (.literal (.H w)) (.measure w U)).instantiate read h).wires ⊆ S := by
  intro v hv
  change v ∈ circuitWires [.H w] ++ (w :: ((U.instantiate read (Fin.lastCases false h)).wires ++
    (U.instantiate read (Fin.lastCases true h)).wires)) at hv
  simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, gateWires, List.append_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | hv | hv
  · exact hw
  · exact hw
  · exact hU _ hv
  · exact hU _ hv

/-- **The round touches only `b3bSupport`**, for every constant read and history. -/
theorem b3bRound_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((b3bRound start).instantiate read history).wires ⊆ b3bSupport := by
  simp only [b3bRound, castFinish_instantiate]
  apply outer_control_support _ _ _ _ (by rw [mem_b3bSupport]; omega)
  apply outer_append_support _ _ read history b3bSupport
  · rw [relabelStraight_instantiate, AdaptiveCircuit.relabel_wires]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact b3bSwap_mem v (b3bFirstBlock_support read start history hv)
  · intro h
    apply b3b_read_support _ _ read b3bSupport (by rw [mem_b3bSupport]; omega)
    intro h₁
    apply outer_append_support _ _ read h₁ b3bSupport (b3bLeftAxis_support read _ _ h₁)
    intro h₂
    apply outer_append_support _ _ read h₂ b3bSupport (b3bRightAxis_support read _ _ h₂)
    intro h₃
    exact outer_control_support _ _ _ _ (by rw [mem_b3bSupport]; omega)
      (resetProgram_support _ _ _ b3bSupport read h₃ b3bResetWires_subset)

/-! ## Well-formedness -/

/-- The B3b round's shape with abstract parts, stated generically so that no concrete program is reduced. -/
theorem b3bShape_wellFormed {n s a b c : Nat} (e : Wire ≃ Wire) (β : Wire) (first : Straight n s a)
    (L : Straight n (a+1) b) (R : Straight n b c) (ws : List Wire) (h1 : first.WellFormed)
    (hL : L.WellFormed) (hR : R.WellFormed) :
    (Straight.gate (.literal (.X 836)) ((relabelStraight e first).append
      (Straight.gate (.literal (.H β)) (Straight.measure β (L.append (R.append
        (Straight.gate (.literal (.X 836)) (resetProgram n c ws)))))))).WellFormed :=
  straight_gate_wellFormed _ _ trivial (straight_append_wellFormed _ _ ((relabelStraight_wellFormed e first).mpr h1)
    (straight_gate_wellFormed _ _ trivial (straight_append_wellFormed _ _ hL
      (straight_append_wellFormed _ _ hR (straight_gate_wellFormed _ _ trivial (resetProgram_wellFormed n c ws))))))

theorem b3bRound_wellFormed (start : Nat) : (b3bRound start).WellFormed := by
  unfold b3bRound
  rw [castFinish_wellFormed]
  exact b3bShape_wellFormed b3bSwap 7 (a3FirstBlock start)
    (outerAxis a3BankWires o3bLeftAdditions (start + 65551 + 1) (b3bLeftPrior start))
    (outerAxis a3BankWires o3bRightAxisWindows (start + 65551 + 1 + axisCount o3bLeftAdditions)
      (b3bRightPrior start)) b3bResetWires (a3FirstBlock_wellFormed start)
    (outerAxis_wellFormed a3BankWires o3bLeftAdditions
      (fun w hw => o3bWindows_wellFormed w (List.mem_append_left _ hw)) _ _)
    (outerAxis_wellFormed a3BankWires o3bRightAxisWindows
      (fun w hw => o3bWindows_wellFormed w (List.mem_append_right _ hw)) _ _)

/-- The round's tail, `X 836` and a reset, is well formed for any reset list. -/
theorem b3b_tail_wellFormed (n c : Nat) (ws : List Wire) :
    (Straight.gate (.literal (.X 836)) (resetProgram n c ws)).WellFormed :=
  straight_gate_wellFormed _ _ trivial (resetProgram_wellFormed n c ws)

/- From here on the rounds are used only through the lemmas above and their equations. -/
attribute [local irreducible] b3bRound o3bRound resetWires o3bLeftAdditions o3bRightAxisWindows

/-! ## The cursor shift of the installed axes -/

/-- The 16 left additions are closed windows: their instrument depends neither on the cursor nor on the history. -/
theorem b3b_leftWindows_run (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ o3bLeftAdditions, ∀ (s s' : Nat) (h : Fin s → Bool) (h' : Fin s' → Bool),
      ((w.program s').instantiate read h').run = ((w.program s).instantiate read h).run := by
  intro w hw s s' h h'
  obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
  exact b3b_closedWindow_run _ read s s' h h'

/-- The 13 right additions are closed windows followed by literal offset gates. -/
theorem b3b_rightWindows_run (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ o3bRightAxisWindows, ∀ (s s' : Nat) (h : Fin s → Bool) (h' : Fin s' → Bool),
      ((w.program s').instantiate read h').run = ((w.program s).instantiate read h).run := by
  intro w hw s s' h h'
  obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
  exact b3b_offsetWindow_run _ _ _ _ read (fun s s' h h' => b3b_closedWindow_run _ read s s' h h') s s' h h'

/-- Generic over the cursor `k`: a prior moved by `Fin.castSucc` reads the extended history like the old one.
(Instantiated only at `k = start + 65551`; unfolding `Fin.lastCases` there would peel the literal.) -/
theorem b3b_map_castSucc {k : Nat} (l : List (Fin k)) (h' : Fin (k+1) → Bool) (h : Fin k → Bool)
    (hh : ∀ i, h' (Fin.castSucc i) = h i) : (l.map Fin.castSucc).map h' = l.map h := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.map_cons, List.map_cons, hh i, ih]

/-- Generic over the cursors: a prior moved by any `f` reads like the old one when the histories agree on it. -/
theorem b3b_map_moved {k k' : Nat} (l : List (Fin k)) (f : Fin k → Fin k') (h' : Fin k' → Bool) (h : Fin k → Bool)
    (hh : ∀ i ∈ l, h' (f i) = h i) : (l.map f).map h' = l.map h := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, hh i List.mem_cons_self,
      ih (fun j hj => hh j (List.mem_cons_of_mem i hj))]

/-- Generic over `k`: the extended history at an old position reads the old history. -/
theorem b3b_lastCases_lt {k : Nat} (h : Fin k → Bool) (m : Bool) (j : Nat) (hj : j < k + 1) (hjk : j < k) :
    (Fin.lastCases m h : Fin (k+1) → Bool) ⟨j, hj⟩ = h ⟨j, hjk⟩ := by
  have he : (⟨j, hj⟩ : Fin (k+1)) = Fin.castSucc ⟨j, hjk⟩ := Fin.ext rfl
  rw [he]
  exact Fin.lastCases_castSucc ⟨j, hjk⟩

/-- **The left axis one cursor later** reads the same first-block bits, so its instrument is R34's. -/
theorem b3b_leftAxis_shift (read : ConstantBit 983040 → Bool) (start : Nat) (h : Fin (start + 65551) → Bool)
    (m : Bool) :
    ((outerAxis a3BankWires o3bLeftAdditions (start + 65551 + 1) (b3bLeftPrior start)).instantiate read
        (Fin.lastCases m h)).run =
      ((outerAxis a3BankWires o3bLeftAdditions (start + 65551) (a3LeftPrior start)).instantiate read h).run := by
  apply b3b_outerAxis_run _ read _ (b3b_leftWindows_run read)
  exact b3b_map_castSucc (a3LeftPrior start) _ h (fun i => Fin.lastCases_castSucc i)

theorem b3b_rightPrior_lt (start shift : Nat) (i : Fin (start + 65551 + shift))
    (hi : i ∈ a3RightPrior start shift) : i.val < start + 65551 := by
  simp only [a3RightPrior, List.mem_reverse, List.mem_ofFn] at hi
  obtain ⟨k, rfl⟩ := hi
  have := k.isLt
  simp only
  omega

/-- **The right axis one cursor later**, after any left-axis records, reads the same first-block bits, so its
instrument is R34's. -/
theorem b3b_rightAxis_shift (read : ConstantBit 983040 → Bool) (start : Nat) (h : Fin (start + 65551) → Bool)
    (m : Bool) (bits : List Bool) :
    ((outerAxis a3BankWires o3bRightAxisWindows (start + 65551 + 1 + axisCount o3bLeftAdditions)
        (b3bRightPrior start)).instantiate read
        (historyAfter (start + 65551 + 1 + axisCount o3bLeftAdditions) (Fin.lastCases m h) bits)).run =
      ((outerAxis a3BankWires o3bRightAxisWindows (start + 65551 + axisCount o3bLeftAdditions)
        (a3RightPrior start (axisCount o3bLeftAdditions))).instantiate read
        (historyAfter (start + 65551 + axisCount o3bLeftAdditions) h bits)).run := by
  apply b3b_outerAxis_run _ read _ (b3b_rightWindows_run read)
  apply b3b_map_moved
  intro i hi
  have hlt := b3b_rightPrior_lt start _ i hi
  have h1 := historyAfter_old (fun j => Fin.lastCases m h j) bits
    (⟨i.val, by omega⟩ : Fin (start + 65551 + 1 + axisCount o3bLeftAdditions))
    (show i.val < start + 65551 + 1 by omega)
  have h2 := historyAfter_old h bits i hlt
  rw [h1, h2]
  exact b3b_lastCases_lt h m i.val _ hlt

/-! ## The decoder layout -/

/-- Old record index ↦ new: records before the inserted read at 65,551 keep their index; later ones move by one. -/
def b3bIndex (i : Nat) : Nat := if i < 65551 then i else i + 1

/-- A layout with every position moved by `σ`, the kind, parameters and trial order unchanged. -/
def b3bMapLayout (σ : Nat → Nat) (layout : DecodeLayout) : DecodeLayout where
  kind := layout.kind
  params := layout.params
  trials := layout.trials.map (c2MapTrial σ)
  trials_le := by rw [List.length_map]; exact layout.trials_le

/-- **B3b's decoder layout**: R34's one trial, wrapped-shift at ⟨265, 203⟩, read through `b3bIndex`. -/
def b3bLayout : DecodeLayout := b3bMapLayout b3bIndex o3bLayout

/-- B3b's layout has R34's one trial, read through `b3bIndex`. -/
theorem b3bLayout_trials : b3bLayout.trials = [c2MapTrial b3bIndex (o3bPositions 0)] := rfl

theorem b3bLayout_kind : b3bLayout.kind = .wrappedShift ∧ b3bLayout.params = a3DecoderParams := ⟨rfl, rfl⟩

theorem b3bLayout_candidateBudget :
    b3bLayout.trials.length * decoderCandidateLimit b3bLayout.kind b3bLayout.params ≤
      officialLimits.candidateChecks := by
  have h := o3bLayout_candidateBudget
  simp only [b3bLayout, b3bMapLayout, List.length_map]
  exact h

theorem b3bIndex_of_lt (i : Nat) (h : i < 65551) : b3bIndex i = i := if_pos h

theorem b3bIndex_of_ge (i : Nat) (h : 65551 ≤ i) : b3bIndex i = 1 + i := by
  unfold b3bIndex
  rw [if_neg (by omega)]
  omega

/-- **B3b's left decoder positions** (design §3.2): the first block's 9 left bits at their R34 positions, then the
left axis's 256 bits, one record later than in R34. -/
theorem b3bLayout_left : (c2MapTrial b3bIndex (o3bPositions 0)).left.toList =
    List.range' 65535 9 ++ axisPositions o3bLeftAdditions 65552 := by
  have h1 : (List.range' 65535 9).map b3bIndex = List.range' 65535 9 := by
    rw [List.map_congr_left (g := id) (fun i hi => b3bIndex_of_lt i (by rw [List.mem_range'_1] at hi; omega)),
      List.map_id]
  have h2 : (axisPositions o3bLeftAdditions 65551).map b3bIndex = axisPositions o3bLeftAdditions 65552 := by
    rw [List.map_congr_left (g := (1 + ·)) (fun i hi => b3bIndex_of_ge i (axisPositions_bounds _ _ i hi).1),
      ← axisPositions_shift]
  rw [show (c2MapTrial b3bIndex (o3bPositions 0)).left.toList = (o3bPositions 0).left.toList.map b3bIndex
    from Vector.toList_map]
  simp only [o3bPositions, Vector.toList, List.toList_toArray, o3bLeftFine, Nat.zero_add, List.map_append]
  rw [h1, h2]

/-- **B3b's right decoder positions** (design §3.2): R34's `drop 12` of the first block's 7 right bits and the right
axis's 208 bits, with the right axis one record later. -/
theorem b3bLayout_right : (c2MapTrial b3bIndex (o3bPositions 0)).right.toList =
    (List.range' 65544 7 ++ axisPositions o3bRightAxisWindows (65552 + axisCount o3bLeftAdditions)).drop 12 := by
  have h1 : (List.range' 65544 7).map b3bIndex = List.range' 65544 7 := by
    rw [List.map_congr_left (g := id) (fun i hi => b3bIndex_of_lt i (by rw [List.mem_range'_1] at hi; omega)),
      List.map_id]
  have h2 : (axisPositions o3bRightAxisWindows (65551 + axisCount o3bLeftAdditions)).map b3bIndex =
      axisPositions o3bRightAxisWindows (65552 + axisCount o3bLeftAdditions) := by
    rw [List.map_congr_left (g := (1 + ·)) (fun i hi => b3bIndex_of_ge i
      (le_trans (Nat.le_add_right 65551 _) (axisPositions_bounds _ _ i hi).1)), ← axisPositions_shift,
      show 1 + (65551 + axisCount o3bLeftAdditions) = 65552 + axisCount o3bLeftAdditions by omega]
  rw [show (c2MapTrial b3bIndex (o3bPositions 0)).right.toList = (o3bPositions 0).right.toList.map b3bIndex
    from Vector.toList_map]
  simp only [o3bPositions, Vector.toList, List.toList_toArray, o3bRightFine, Nat.zero_add]
  rw [List.map_drop, List.map_append, h1, h2]

theorem b3b_readWord_map (σ : Nat → Nat) (l l' : List Bool) :
    ∀ ps : List Nat, (∀ i ∈ ps, l'[σ i]? = l[i]?) → readWord l' (ps.map σ) = readWord l ps
  | [], _ => rfl
  | i :: ps, h => by
    simp only [List.map_cons, readWord, h i List.mem_cons_self,
      b3b_readWord_map σ l l' ps (fun j hj => h j (List.mem_cons_of_mem i hj))]

theorem b3b_decodeTrial_map (kind : DecoderKind) (params : DecoderParams) (σ : Nat → Nat) (l l' : List Bool)
    (t : TrialPositions params) (hl : ∀ i ∈ t.left.toList ++ t.right.toList, l'[σ i]? = l[i]?) :
    decodeTrial kind params l' (c2MapTrial σ t) = decodeTrial kind params l t := by
  have hL : (c2MapTrial σ t).left.toList = t.left.toList.map σ := Vector.toList_map
  have hR : (c2MapTrial σ t).right.toList = t.right.toList.map σ := Vector.toList_map
  have hwl := b3b_readWord_map σ l l' t.left.toList (fun i hi => hl i (List.mem_append_left _ hi))
  have hwr := b3b_readWord_map σ l l' t.right.toList (fun i hi => hl i (List.mem_append_right _ hi))
  cases kind with
  | wrappedShift => simp only [decodeTrial, trialCandidates, hL, hR, hwl, hwr]
  | nearestPair => simp only [decodeTrial, hL, hR, hwl, hwr]

/-- The protected decoder through a moved layout: a history that agrees at every moved position verifies the same
candidate. -/
theorem b3bMapLayout_verifiedCandidate (σ : Nat → Nat) (layout : DecodeLayout) (Q : Point) (l l' : List Bool)
    (hl : ∀ t ∈ layout.trials, ∀ i ∈ t.left.toList ++ t.right.toList, l'[σ i]? = l[i]?) :
    verifiedCandidate (b3bMapLayout σ layout) Q l' = verifiedCandidate layout Q l := by
  have hc : candidates (b3bMapLayout σ layout) l' = candidates layout l := by
    unfold candidates
    show (layout.trials.map (c2MapTrial σ)).flatMap (decodeTrial layout.kind layout.params l') = _
    rw [List.flatMap_map]
    exact List.flatMap_congr (fun t ht => b3b_decodeTrial_map _ _ _ l l' t (hl t ht))
  unfold verifiedCandidate
  rw [hc]

/-- Every R34 decoder position precedes the reset. -/
theorem b3bPositions_bound (i : Nat) (hi : i ∈ (o3bPositions 0).left.toList ++ (o3bPositions 0).right.toList) :
    i < 65551 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows := by
  simp only [o3bPositions, Vector.toList, List.toList_toArray] at hi
  rcases List.mem_append.mp hi with hi | hi
  · simp only [o3bLeftFine, Nat.zero_add, List.mem_append, List.mem_range'_1] at hi
    rcases hi with hi | hi
    · omega
    · have h := axisPositions_bounds o3bLeftAdditions 65551 i hi
      omega
  · have hi' := List.mem_of_mem_drop hi
    simp only [o3bRightFine, Nat.zero_add, List.mem_append, List.mem_range'_1] at hi'
    rcases hi' with hi' | hi'
    · omega
    · have h := axisPositions_bounds o3bRightAxisWindows (65551 + axisCount o3bLeftAdditions) i hi'
      omega

/-- Reading a history with one inserted bit at 65,551 through `b3bIndex`. -/
theorem b3bIndex_getElem? (l₁ l₂ t t' : List Bool) (m : Bool) (hl₁ : l₁.length = 65551) (i : Nat)
    (hi : i < 65551 + l₂.length) :
    (l₁ ++ m :: (l₂ ++ t'))[b3bIndex i]? = (l₁ ++ (l₂ ++ t))[i]? := by
  unfold b3bIndex
  split_ifs with h
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl₁,
      show i + 1 - 65551 = (i - 65551) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

/-- **The decoder events agree** on an old history and the new history with one inserted bit after the first
block, whatever the two programs' later reset records are. -/
theorem b3b_events (Q : Point) (l₁ l₂ l₃ t t' : List Bool) (m : Bool) (h₁ : l₁.length = 0 + 65551 - 0)
    (h₂ : l₂.length = 0 + 65551 + axisCount o3bLeftAdditions - (0 + 65551))
    (h₃ : l₃.length = 0 + 65551 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows -
      (0 + 65551 + axisCount o3bLeftAdditions)) :
    (verifiedCandidate b3bLayout Q (l₁ ++ m :: (l₂ ++ (l₃ ++ t')))).isSome =
      (verifiedCandidate o3bLayout Q (l₁ ++ (l₂ ++ (l₃ ++ t)))).isSome := by
  have hv : verifiedCandidate b3bLayout Q (l₁ ++ m :: (l₂ ++ (l₃ ++ t'))) =
      verifiedCandidate o3bLayout Q (l₁ ++ (l₂ ++ (l₃ ++ t))) := by
    apply b3bMapLayout_verifiedCandidate b3bIndex o3bLayout Q
    intro tr htr i hi
    simp only [o3bLayout, List.mem_singleton] at htr
    subst htr
    have hb := b3bPositions_bound i hi
    rw [← List.append_assoc l₂ l₃ t', ← List.append_assoc l₂ l₃ t]
    exact b3bIndex_getElem? l₁ (l₂ ++ l₃) t t' m (by omega) i (by rw [List.length_append]; omega)
  rw [hv]

/-! ## The transfer and the success bound -/

theorem b3b_input_clean :
    SupportedOn (fun σ => σ 838 = false ∧ σ 7 = false) (Quantum.run [.X 836] (ket zeroBasisState)) := by
  have h838 := c2_run_clean [.X 836] 838 (by simp [circuitWires, gateWires])
    (supportedOn_ket (fun τ => τ 838 = false) zeroBasisState rfl)
  have h7 := c2_run_clean [.X 836] 7 (by simp [circuitWires, gateWires])
    (supportedOn_ket (fun τ => τ 7 = false) zeroBasisState rfl)
  intro σ hσ
  exact ⟨h838 σ hσ, h7 σ hσ⟩

/-- **The B3b transfer** (design §3.3 at R34): for every public key `Q`, the protected decoder accepts the B3b
entry through `b3bLayout` with exactly R34's accepted mass through `o3bLayout`. -/
theorem b3bEntry_transfer (Q : Point) :
    Instrument.bornMass ((b3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3bLayout Q b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [b3bEntry_instantiate, o3bEntry_instantiate, b3bRound, o3bRound, castFinish_instantiate,
    castFinish_instantiate]
  refine (c2_bornMass_unitary [.X 836] _ (fun l => (verifiedCandidate b3bLayout Q l).isSome) _).trans ?_
  refine Eq.trans ?_ (c2_bornMass_unitary [.X 836] _ (fun l => (verifiedCandidate o3bLayout Q l).isSome) _).symm
  exact b3b_transfer (readConstant a3CoefficientAt Q) 838 7 (by decide) (a3FirstBlock 0)
    (outerAxis a3BankWires o3bLeftAdditions (0 + 65551) (a3LeftPrior 0))
    (outerAxis a3BankWires o3bRightAxisWindows (0 + 65551 + axisCount o3bLeftAdditions)
      (a3RightPrior 0 (axisCount o3bLeftAdditions)))
    (.gate (.literal (.X 836)) (resetProgram 983040
      (0 + 65551 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows) resetWires))
    (outerAxis a3BankWires o3bLeftAdditions (0 + 65551 + 1) (b3bLeftPrior 0))
    (outerAxis a3BankWires o3bRightAxisWindows (0 + 65551 + 1 + axisCount o3bLeftAdditions) (b3bRightPrior 0))
    (.gate (.literal (.X 836)) (resetProgram 983040
      (0 + 65551 + 1 + axisCount o3bLeftAdditions + axisCount o3bRightAxisWindows) b3bResetWires))
    (b3b_tail_wellFormed 983040 _ resetWires) (b3b_tail_wellFormed 983040 _ b3bResetWires)
    Fin.elim0
    (fun h7 => b3bFirstSupport_7 (b3bFirstBlock_support _ 0 Fin.elim0 h7))
    (fun h h838 => b3bSupport_838 (b3bLeftAxis_support _ _ _ h h838))
    (fun h h838 => b3bSupport_838 (b3bRightAxis_support _ _ _ h h838))
    (fun h m => b3b_leftAxis_shift _ 0 h m)
    (fun h m bits _ => b3b_rightAxis_shift _ 0 h m bits)
    (fun l => (verifiedCandidate o3bLayout Q l).isSome) (fun l => (verifiedCandidate b3bLayout Q l).isSome)
    (fun l₁ l₂ l₃ t t' m h₁ h₂ h₃ => b3b_events Q l₁ l₂ l₃ t t' m h₁ h₂ h₃)
    _ b3b_input_clean

/-- **B3b's success** (R41): for every public key `Q = d • G`, `Q ≠ 0`, the protected decoder accepts one B3b round
with probability at least 99/100. It is R34's bound (`o3bEntry_success`) through the exact transfer. -/
theorem b3bEntry_success (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3bEntry.instantiate Q).run.filter
      (fun b => (verifiedCandidate b3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [b3bEntry_transfer Q]
  exact o3bEntry_success Q d hn hd

/-! ## Resources of the entry -/

private theorem b3b_resources_tModel (c : AdaptiveCircuit) : (resources c).tModel = c.tCount := rfl
private theorem b3b_resources_qubits (c : AdaptiveCircuit) : (resources c).qubits = c.qubitCount := rfl

theorem b3bEntry_tModel (Q : Point) : (resources (b3bEntry.instantiate Q)).tModel ≤ 14796419403 := by
  rw [b3b_resources_tModel, b3bEntry_instantiate]
  exact b3bRound_tCount_le _ 0 Fin.elim0

theorem b3bEntry_finalCursor : b3bEntry.finalCursor = 877975227 := by
  rw [b3bEntry, fixedTableEntry_cursor, Nat.zero_add, o3bStride_eq]

theorem b3bEntry_measurements (Q : Point) :
    (resources (b3bEntry.instantiate Q)).measurements = 877975227 := by
  rw [b3bEntry, fixedTableEntry_measurements, Nat.zero_add, o3bStride_eq]

/-- **838 leaves the round**: no instantiated B3b circuit names the infinity flag. -/
theorem b3bEntry_838 (Q : Point) : (838 : Wire) ∉ (b3bEntry.instantiate Q).wires := by
  rw [b3bEntry_instantiate]
  exact fun h => b3bSupport_838 (b3bRound_support _ 0 Fin.elim0 h)

theorem b3bEntry_qubitCount (Q : Point) : (b3bEntry.instantiate Q).qubitCount ≤ 854 := by
  rw [b3bEntry_instantiate]
  have hs := b3bRound_support (readConstant a3CoefficientAt Q) 0 Fin.elim0
  have hfin : ((b3bRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).wires.toFinset ⊆
      b3bSupport.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hw))
  have hc := (Finset.card_le_card hfin).trans ((List.toFinset_card_le _).trans_eq b3bSupport_length)
  simpa only [AdaptiveCircuit.qubitCount, List.card_toFinset] using hc

/-- **Gate slots: R34's + 1** for the entries. -/
theorem b3bEntry_gateSlots : b3bEntry.program.gateSlots = o3bEntry.program.gateSlots + 1 := by
  rw [b3bEntry, o3bEntry, fixedTableEntry_slots, fixedTableEntry_slots]
  exact b3bRound_gateSlots 0

theorem b3bEntry_wellFormed : b3bEntry.program.WellFormed :=
  (fixedTableEntry_wellFormed a3CoefficientAt (b3bRound 0)).mpr (b3bRound_wellFormed 0)

theorem b3bEntry_tableBudget : b3bEntry.coefficients.length ≤ officialLimits.coefficientRows := by
  rw [b3bEntry, fixedTableEntry_rows]
  exact Nat.le_refl _

attribute [local irreducible] b3bEntry o3bEntry

/-! ## The certificate -/

/-- The protected certificate of the B3b entry from its success bound. -/
theorem b3bEntry_certificate_of_success
    (hs : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      (99 : ℝ) / 100 ≤ Instrument.bornMass
        ((b3bEntry.instantiate Q).run.filter (fun b => (verifiedCandidate b3bLayout Q b.history).isSome))
        (ket zeroBasisState)) :
    Certificate officialLimits b3bLayout b3bEntry b3bBounds where
  gateBudget := by
    have h := b3bEntry_gateSlots
    have h0 := o3bEntry_gateSlots
    show b3bEntry.program.gateSlots ≤ 4000000000000000
    omega
  recordBudget := by
    rw [b3bEntry_finalCursor]
    show 877975227 ≤ 50000000000
    norm_num
  tableBudget := b3bEntry_tableBudget
  candidateBudget := b3bLayout_candidateBudget
  wellFormed := b3bEntry_wellFormed
  resources := fun Q => ⟨by rw [b3b_resources_qubits]; exact b3bEntry_qubitCount Q, b3bEntry_tModel Q,
    (b3bEntry_measurements Q).le⟩
  success := hs

/-- **R41: B3b's one-round certificate**, `⟨854, 14796419403, 877975227⟩`: one qubit below R34 with R34's
T-model bound, measurement count and success law. -/
theorem b3bEntry_certificate_unconditional : Certificate officialLimits b3bLayout b3bEntry b3bBounds :=
  b3bEntry_certificate_of_success b3bEntry_success

/-! ## Non-vacuity -/

/-- The generator `Q = G` (`d = 1`) meets the hypotheses of the success bound. -/
theorem b3bEntry_success_generator :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3bEntry.instantiate G).run.filter
      (fun b => (verifiedCandidate b3bLayout G b.history).isSome)) (ket zeroBasisState) :=
  b3bEntry_success G 1 G_ne_zero (one_nsmul G).symm

/-- An eligible key whose first window has O rows, so the moved infinity bit is reached: `a3FirstZeroKey • G` is
nonzero, has 128 O rows (`o3bcORowCount_zeroKey`), and meets the hypotheses of the success bound. -/
theorem b3bEntry_success_zeroKey :
    o3bcORowCount (a3FirstZeroKey • G) = 128 ∧
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3bEntry.instantiate (a3FirstZeroKey • G)).run.filter
      (fun b => (verifiedCandidate b3bLayout (a3FirstZeroKey • G) b.history).isSome)) (ket zeroBasisState) :=
  ⟨o3bcORowCount_zeroKey, b3bEntry_success _ a3FirstZeroKey a3FirstZeroKey_point_ne_zero rfl⟩

end ShorECDLP.Paper2607_13816.ChallengeMigration
