import ShorECDLP.Submission.«2607_13816».Challenge.B3abWindow
import ShorECDLP.Submission.«2607_13816».Challenge.B3aCertificate
import ShorECDLP.Submission.«2607_13816».Challenge.B3bCertificate

/-!
# B3ab, part 2: the 853-qubit entry, B3a and B3b together (R42)

Design: `research/notes/B3-design.md` §6 (revision 2, the 853 row), reviewed in `research/notes/review-B3-rev2.md`;
task D-029. It combines B3a (R40, `Challenge/B3aCertificate.lean`) and B3b (R41, `Challenge/B3bCertificate.lean`).

**The round** `b3abRound` is B3b's round `b3bRound` with B3a's addition windows: `X 836 ; relabelStraight
(swap 838 7) (a3FirstBlock start) ; H 7 ; measure 7 ;` B3a's left axis at `start + 65551 + 1` (prior
`b3bLeftPrior`), B3a's right axis one cursor later (prior `b3abRightPrior`), `X 836`, and the 853-wire reset
`b3bResetWires`. In each of the 29 additions, both zero-allowed wrappers host the zero flag on `ctrl` 836 (B3a), and the
first window's infinity bit goes to the borrowed wire 7, which is Z-read right after the first block (B3b). Records:
65,551 + 1 + 484,363,488 + 393,545,334 + 853 = 877,975,227 (`b3abStride_split`), R34's stride.

**Resources** (each bound holds for every constant read and every history, so for every branch the protected counters
see, zero-weight branches included):
- qubits: every instantiated circuit uses only `b3abSupport = range 837 ++ range' 855 16` (`b3abRound_support`), and
  the terminal reset names each of these 853 labels (`b3abRound_contains`), so the count is exactly 853
  (`b3abEntry_qubits_eq`); 837 and 838 are absent (`b3abEntry_837`, `b3abEntry_838`);
- T-model ≤ 14,796,419,403, R34's bound (`b3abRound_tCount_le`: B3a's windows cost R34's per-window T, the swap
  keeps T, and `H` and `X` cost 0);
- measurements = 877,975,227 (`b3abEntry_measurements`);
- gate slots = R34's + 117 (`b3abEntry_gateSlots`): B3a's 116 `X 836` and B3b's inserted `H`.

**The layout** is B3b's `b3bLayout`: R34's one trial, kind and parameters, each decoder position `i` read at
`b3bIndex i`. The decoder's 9 first-block left bits keep their positions; its other 459 selected reads move by one.
B3a moves no record, so the decoder positions of B3a's windows are R34's.

**The transfer.** For every `Q`, the accepted mass of `b3abEntry` through `b3bLayout` equals B3a's through `o3bLayout`
(`b3abEntry_transfer_b3a`). This is B3b's generic `b3b_transfer` instantiated at B3a's windows: they avoid 838
(`b3abLeftAxis_support`, `b3abRightAxis_support`) and their instruments ignore cursor and history
(`b3ab_leftWindows_run`, `b3ab_rightWindows_run`). For every `Q` with `order • Q = 0`, B3a's accepted mass is R34's
(`b3aEntry_bornMass_eq`), so `b3abEntry_transfer` gives R34's accepted mass and `b3abEntry_success` R34's 99/100 bound.
That second step is R40's: its proof carries the full coordinate invariant `PointLookupValid` (clean work registers,
`837 = 0`, both field words below `p`, and `836 = 1`) through every window, and it is not re-derived here.
`b3abEntry_certificate_unconditional` is the protected certificate with `b3abBounds = ⟨853, 14796419403, 877975227⟩`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] a3FirstLookupProgram coordinateProgram yNegateProgram
  signedLookupCoordinateProgram batchedEndpointProgram b3aCoordinateProgram

/-! ## The pieces -/

/-- B3a's right-axis prior one cursor later: the first block's 7 right bits, at their unchanged positions. -/
def b3abRightPrior (start : Nat) : List (Fin (start + 65551 + 1 + axisCount b3aLeftAdditions)) :=
  (a3RightPrior start (axisCount b3aLeftAdditions)).map (fun i => ⟨i.val, by have := i.isLt; omega⟩)

@[simp] theorem b3abRightPrior_length (start : Nat) : (b3abRightPrior start).length = 7 := by
  simp [b3abRightPrior]

/-- The 853-wire reset `b3bResetWires` is the label set `b3abSupport`. -/
theorem b3bResetWires_eq_b3abSupport : b3bResetWires = b3abSupport := by
  rw [b3bResetWires_eq, b3abSupport]

theorem b3bResetWires_subset_b3abSupport : b3bResetWires ⊆ b3abSupport := by
  intro x hx
  rw [← b3bResetWires_eq_b3abSupport]
  exact hx

theorem b3abSupport_subset_b3bResetWires : b3abSupport ⊆ b3bResetWires := by
  intro x hx
  rw [b3bResetWires_eq_b3abSupport]
  exact hx

/-- The records of a B3ab round are R34's. -/
theorem b3abStride_split :
    65551 + 1 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows + b3bResetWires.length = o3bStride := by
  rw [b3bResetWires_length, b3aLeftAdditions_axisCount, b3aRightAxisWindows_axisCount]
  rfl

/-! ## The round and the entry -/

/-- **One B3ab round**: B3b's round (the infinity bit loaded into wire 7 and Z-read after the first block, both axes
one cursor later, 838 dropped from the reset) with B3a's addition windows (the zero flag hosted on `ctrl` 836). -/
def b3abRound (start : Nat) : Straight 983040 start (start + o3bStride) :=
  castFinish (by rw [← b3abStride_split]; simp only [Nat.add_assoc])
    (.gate (.literal (.X 836)) ((relabelStraight b3bSwap (a3FirstBlock start)).append
      (.gate (.literal (.H 7)) (.measure 7
        ((outerAxis a3BankWires b3aLeftAdditions (start + 65551 + 1) (b3bLeftPrior start)).append
          ((outerAxis a3BankWires b3aRightAxisWindows (start + 65551 + 1 + axisCount b3aLeftAdditions)
              (b3abRightPrior start)).append
            (.gate (.literal (.X 836)) (resetProgram 983040
              (start + 65551 + 1 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows)
              b3bResetWires))))))))

/-- The B3ab producer: one B3ab round over A3's table (R34's table). -/
def b3abEntry : StraightEntry := fixedTableEntry a3CoefficientAt (b3abRound 0)

/-- Declared bounds: 853 labels, and R34's T bound and record count. -/
def b3abBounds : Bounds := ⟨853, 14796419403, 877975227⟩

theorem b3abBounds_declaredScore : declaredScore b3abBounds = 14796419403 := rfl

/-- B3ab's bounds against R34's: two qubits fewer, the same T-model bound and measurement count. -/
theorem b3abBounds_vs_o3bBounds :
    b3abBounds.qubits + 2 = o3bBounds.qubits ∧ b3abBounds.tModel = o3bBounds.tModel ∧
      b3abBounds.measurements = o3bBounds.measurements := ⟨rfl, rfl, rfl⟩

/-- B3ab's bounds against R40's and R41's: one qubit fewer than each, the same T-model bound and measurement count. -/
theorem b3abBounds_vs_b3aBounds_b3bBounds :
    b3abBounds.qubits + 1 = b3aBounds.qubits ∧ b3abBounds.qubits + 1 = b3bBounds.qubits ∧
      b3abBounds.tModel = b3aBounds.tModel ∧ b3abBounds.tModel = b3bBounds.tModel ∧
      b3abBounds.measurements = b3aBounds.measurements ∧ b3abBounds.measurements = b3bBounds.measurements :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b3abEntry_instantiate (Q : Point) :
    b3abEntry.instantiate Q = (b3abRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0 :=
  fixedTableEntry_instantiate _ _ Q

/-! ## T-count -/

/-- The round has at most R34's 14,796,419,403 T under every constant read and history. -/
theorem b3abRound_tCount_le (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((b3abRound start).instantiate read history).tCount ≤ 14796419403 := by
  simp only [b3abRound, castFinish_instantiate, Straight.instantiate, TemplateGate.instantiate,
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
    · have hl := outerAxis_t_le a3BankWires b3aLeftAdditions 510203526 read (b3aLeftAdditions_tCount read)
        (start + 65551 + 1) (b3bLeftPrior start) h₁
      rw [b3aLeftAdditions_length, b3bLeftPrior_length, hfl] at hl
      omega
    · intro h₂
      apply (outer_append_t_le _ _ read h₂ 0 ?_).trans
      · have hr := outerAxis_listed_t_le a3BankWires b3aRightAxisWindows o3bRightCosts read
          (b3aRightAxisWindows_costs read) _ (b3abRightPrior start) h₂
        rw [o3bRightCosts_sum, b3aRightAxisWindows_length, b3abRightPrior_length, hfr] at hr
        omega
      · intro h₃
        simp [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount,
          ShorECDLP.tCount, tCost, resetProgram_t]

/-! ## Gate slots -/

/-- **Gate slots: B3a's + 1**, the inserted `H`. Both B3a axes keep their slots one cursor later
(`b3b_outerAxis_slots` with the window-slot invariance `b3ab_windows_slots`). -/
theorem b3abRound_gateSlots_b3a (start : Nat) : (b3abRound start).gateSlots = (b3aRound start).gateSlots + 1 := by
  have hl := b3b_outerAxis_slots a3BankWires b3aLeftAdditions
    (fun w h => b3ab_windows_slots w (List.mem_append_left _ h)) (start + 65551) (start + 65551 + 1)
    (a3LeftPrior start) (b3bLeftPrior start) (by simp)
  have hr := b3b_outerAxis_slots a3BankWires b3aRightAxisWindows
    (fun w h => b3ab_windows_slots w (List.mem_append_right _ h)) (start + 65551 + axisCount b3aLeftAdditions)
    (start + 65551 + 1 + axisCount b3aLeftAdditions) (a3RightPrior start (axisCount b3aLeftAdditions))
    (b3abRightPrior start) (by simp)
  rw [b3abRound, b3aRound, castFinish_gateSlots, castFinish_gateSlots, straight_gateSlots_gate,
    straight_gateSlots_gate, Straight.gateSlots_append, Straight.gateSlots_append, relabelStraight_slots,
    straight_gateSlots_gate, b3b_gateSlots_measure, Straight.gateSlots_append, Straight.gateSlots_append,
    Straight.gateSlots_append, Straight.gateSlots_append, straight_gateSlots_gate, straight_gateSlots_gate,
    resetProgram_gateSlots, resetProgram_gateSlots, hl, hr]
  omega

/-- **Gate slots: R34's + 117**: B3a's two `X 836` around each of the 58 hosted wrappers and B3b's inserted `H`. -/
theorem b3abRound_gateSlots (start : Nat) : (b3abRound start).gateSlots = (o3bRound start).gateSlots + 117 := by
  have h1 := b3abRound_gateSlots_b3a start
  have h2 := b3aRound_slots start
  omega

/-- Gate slots against B3b's round: B3a's 116 `X 836`. -/
theorem b3abRound_gateSlots_b3b (start : Nat) :
    (b3abRound start).gateSlots = (b3bRound start).gateSlots + 116 := by
  have h1 := b3abRound_gateSlots start
  have h2 := b3bRound_gateSlots start
  omega

/-! ## Support: 853 labels -/

/-- The swap moves the first block's labels into `b3abSupport`: the first block avoids 837 (B3a) and 7 (B3b), and
838 becomes 7. -/
theorem b3abSwap_mem (v : Nat) (h1 : v ∈ resetWires) (h2 : v ∈ b3bFirstSupport) : b3bSwap v ∈ b3abSupport := by
  simp only [resetWires, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1] at h1
  rw [mem_b3bFirstSupport] at h2
  by_cases h838 : v = 838
  · subst v
    rw [Equiv.swap_apply_left, mem_b3abSupport]
    omega
  · have h7 : v ≠ 7 := by omega
    rw [Equiv.swap_apply_of_ne_of_ne h838 h7, mem_b3abSupport]
    omega

/-- **The round touches only `b3abSupport`**, for every constant read and history. -/
theorem b3abRound_support (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((b3abRound start).instantiate read history).wires ⊆ b3abSupport := by
  simp only [b3abRound, castFinish_instantiate]
  apply outer_control_support _ _ _ _ (by rw [mem_b3abSupport]; omega)
  apply outer_append_support _ _ read history b3abSupport
  · rw [relabelStraight_instantiate, AdaptiveCircuit.relabel_wires]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact b3abSwap_mem v (b3aFirstBlock_support read start history hv)
      (b3bFirstBlock_support read start history hv)
  · intro h
    apply b3b_read_support _ _ read b3abSupport (by rw [mem_b3abSupport]; omega)
    intro h₁
    apply outer_append_support _ _ read h₁ b3abSupport (b3abLeftAxis_support read _ _ h₁)
    intro h₂
    apply outer_append_support _ _ read h₂ b3abSupport (b3abRightAxis_support read _ _ h₂)
    intro h₃
    exact outer_control_support _ _ _ _ (by rw [mem_b3abSupport]; omega)
      (resetProgram_support _ _ _ b3abSupport read h₃ b3bResetWires_subset_b3abSupport)

/-! ## Every label is used: the terminal reset names all 853 -/

/-- A label that every outcome of the suffix names is a label of the whole program. -/
theorem b3ab_mem_append {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (w : Wire)
    (hq : ∀ h', w ∈ (q.instantiate read h').wires) :
    w ∈ ((p.append q).instantiate read h).wires := by
  induction p with
  | done => exact hq h
  | gate g p ih => exact List.mem_append_right _ (ih q h hq)
  | recordGate i v g p ih => exact List.mem_append_right _ (ih q h hq)
  | measure v p ih =>
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih q (Fin.lastCases false h) hq))

/-- A reset names every wire it resets, at every cursor and history. -/
theorem b3ab_mem_reset {n : Nat} (ws : List Wire) (start : Nat) (read : ConstantBit n → Bool)
    (h : Fin start → Bool) {w : Wire} (hw : w ∈ ws) :
    w ∈ ((resetProgram n start ws).instantiate read h).wires := by
  induction ws generalizing start with
  | nil => exact False.elim (List.not_mem_nil hw)
  | cons x xs ih =>
    simp only [resetProgram, castFinish_instantiate, Straight.instantiate, AdaptiveCircuit.wires]
    rcases List.mem_cons.mp hw with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih _ (Fin.lastCases false h) ht))

theorem b3ab_mem_gate {n s e : Nat} (g : TemplateGate n) (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) {w : Wire} (hw : w ∈ (p.instantiate read h).wires) :
    w ∈ ((Straight.gate g p).instantiate read h).wires :=
  List.mem_append_right _ hw

theorem b3ab_mem_measure {n s e : Nat} (v : Wire) (p : Straight n (s+1) e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) {w : Wire}
    (hw : ∀ h', w ∈ (p.instantiate read h').wires) :
    w ∈ ((Straight.measure v p).instantiate read h).wires :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (hw _))

/-- **Every one of the 853 labels occurs** in every instantiated round: the terminal reset names it. -/
theorem b3abRound_contains (read : ConstantBit 983040 → Bool) (start : Nat) (history : Fin start → Bool)
    {w : Wire} (hw : w ∈ b3abSupport) : w ∈ ((b3abRound start).instantiate read history).wires := by
  simp only [b3abRound, castFinish_instantiate]
  apply b3ab_mem_gate
  apply b3ab_mem_append
  intro h₁
  apply b3ab_mem_gate
  apply b3ab_mem_measure
  intro h₂
  apply b3ab_mem_append
  intro h₃
  apply b3ab_mem_append
  intro h₄
  apply b3ab_mem_gate
  exact b3ab_mem_reset b3bResetWires _ read h₄ (b3abSupport_subset_b3bResetWires hw)

/-! ## Well-formedness -/

theorem b3abRound_wellFormed (start : Nat) : (b3abRound start).WellFormed := by
  unfold b3abRound
  rw [castFinish_wellFormed]
  exact b3bShape_wellFormed b3bSwap 7 (a3FirstBlock start)
    (outerAxis a3BankWires b3aLeftAdditions (start + 65551 + 1) (b3bLeftPrior start))
    (outerAxis a3BankWires b3aRightAxisWindows (start + 65551 + 1 + axisCount b3aLeftAdditions)
      (b3abRightPrior start)) b3bResetWires (a3FirstBlock_wellFormed start)
    (outerAxis_wellFormed a3BankWires b3aLeftAdditions
      (fun w hw => b3aWindows_wellFormed w (List.mem_append_left _ hw)) _ _)
    (outerAxis_wellFormed a3BankWires b3aRightAxisWindows
      (fun w hw => b3aWindows_wellFormed w (List.mem_append_right _ hw)) _ _)

/- From here on the rounds are used only through the lemmas above and their equations. -/
attribute [local irreducible] b3abRound b3aRound b3bRound o3bRound resetWires b3aLeftAdditions b3aRightAxisWindows
  o3bLeftAdditions o3bRightAxisWindows

/-! ## The cursor shift of B3a's axes -/

/-- **B3a's left axis one cursor later** reads the same first-block bits, so its instrument is unchanged. -/
theorem b3ab_leftAxis_shift (read : ConstantBit 983040 → Bool) (start : Nat) (h : Fin (start + 65551) → Bool)
    (m : Bool) :
    ((outerAxis a3BankWires b3aLeftAdditions (start + 65551 + 1) (b3bLeftPrior start)).instantiate read
        (Fin.lastCases m h)).run =
      ((outerAxis a3BankWires b3aLeftAdditions (start + 65551) (a3LeftPrior start)).instantiate read h).run := by
  apply b3b_outerAxis_run _ read _ (b3ab_leftWindows_run read)
  exact b3b_map_castSucc (a3LeftPrior start) _ h (fun i => Fin.lastCases_castSucc i)

/-- **B3a's right axis one cursor later**, after any left-axis records, reads the same first-block bits, so its
instrument is unchanged. -/
theorem b3ab_rightAxis_shift (read : ConstantBit 983040 → Bool) (start : Nat) (h : Fin (start + 65551) → Bool)
    (m : Bool) (bits : List Bool) :
    ((outerAxis a3BankWires b3aRightAxisWindows (start + 65551 + 1 + axisCount b3aLeftAdditions)
        (b3abRightPrior start)).instantiate read
        (historyAfter (start + 65551 + 1 + axisCount b3aLeftAdditions) (Fin.lastCases m h) bits)).run =
      ((outerAxis a3BankWires b3aRightAxisWindows (start + 65551 + axisCount b3aLeftAdditions)
        (a3RightPrior start (axisCount b3aLeftAdditions))).instantiate read
        (historyAfter (start + 65551 + axisCount b3aLeftAdditions) h bits)).run := by
  apply b3b_outerAxis_run _ read _ (b3ab_rightWindows_run read)
  apply b3b_map_moved
  intro i hi
  have hlt := b3b_rightPrior_lt start _ i hi
  have h1 := historyAfter_old (fun j => Fin.lastCases m h j) bits
    (⟨i.val, by omega⟩ : Fin (start + 65551 + 1 + axisCount b3aLeftAdditions))
    (show i.val < start + 65551 + 1 by omega)
  have h2 := historyAfter_old h bits i hlt
  rw [h1, h2]
  exact b3b_lastCases_lt h m i.val _ hlt

/-! ## The decoder events -/

theorem b3ab_leftCount : axisCount b3aLeftAdditions = axisCount o3bLeftAdditions := by
  rw [b3aLeftAdditions_axisCount, o3bLeftAdditions_axisCount]

theorem b3ab_rightCount : axisCount b3aRightAxisWindows = axisCount o3bRightAxisWindows := by
  rw [b3aRightAxisWindows_axisCount, o3bRightAxisWindows_axisCount]

/-- **The decoder events agree** on a B3a history and the B3ab history with one inserted bit after the first block,
whatever the two programs' reset records are. B3a's axes have R34's record counts, so B3b's `b3b_events` applies:
`b3bLayout` reads each R34 decoder position `i` at `b3bIndex i`. -/
theorem b3ab_events (Q : Point) (l₁ l₂ l₃ t t' : List Bool) (m : Bool) (h₁ : l₁.length = 0 + 65551 - 0)
    (h₂ : l₂.length = 0 + 65551 + axisCount b3aLeftAdditions - (0 + 65551))
    (h₃ : l₃.length = 0 + 65551 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows -
      (0 + 65551 + axisCount b3aLeftAdditions)) :
    (verifiedCandidate b3bLayout Q (l₁ ++ m :: (l₂ ++ (l₃ ++ t')))).isSome =
      (verifiedCandidate o3bLayout Q (l₁ ++ (l₂ ++ (l₃ ++ t)))).isSome := by
  rw [b3ab_leftCount, b3ab_rightCount] at h₃
  rw [b3ab_leftCount] at h₂
  exact b3b_events Q l₁ l₂ l₃ t t' m h₁ h₂ h₃

/-! ## The transfer and the success bound -/

/-- **The B3b step at B3a's windows**: for every public key `Q`, the protected decoder accepts the B3ab entry through
`b3bLayout` with exactly B3a's accepted mass through `o3bLayout`. -/
theorem b3abEntry_transfer_b3a (Q : Point) :
    Instrument.bornMass ((b3abEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3bLayout Q b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((b3aEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [b3abEntry_instantiate, b3aEntry_instantiate, b3abRound, b3aRound, castFinish_instantiate,
    castFinish_instantiate]
  refine (c2_bornMass_unitary [.X 836] _ (fun l => (verifiedCandidate b3bLayout Q l).isSome) _).trans ?_
  refine Eq.trans ?_ (c2_bornMass_unitary [.X 836] _ (fun l => (verifiedCandidate o3bLayout Q l).isSome) _).symm
  exact b3b_transfer (readConstant a3CoefficientAt Q) 838 7 (by decide) (a3FirstBlock 0)
    (outerAxis a3BankWires b3aLeftAdditions (0 + 65551) (a3LeftPrior 0))
    (outerAxis a3BankWires b3aRightAxisWindows (0 + 65551 + axisCount b3aLeftAdditions)
      (a3RightPrior 0 (axisCount b3aLeftAdditions)))
    (.gate (.literal (.X 836)) (resetProgram 983040
      (0 + 65551 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows) resetWires))
    (outerAxis a3BankWires b3aLeftAdditions (0 + 65551 + 1) (b3bLeftPrior 0))
    (outerAxis a3BankWires b3aRightAxisWindows (0 + 65551 + 1 + axisCount b3aLeftAdditions) (b3abRightPrior 0))
    (.gate (.literal (.X 836)) (resetProgram 983040
      (0 + 65551 + 1 + axisCount b3aLeftAdditions + axisCount b3aRightAxisWindows) b3bResetWires))
    (b3b_tail_wellFormed 983040 _ resetWires) (b3b_tail_wellFormed 983040 _ b3bResetWires)
    Fin.elim0
    (fun h7 => b3bFirstSupport_7 (b3bFirstBlock_support _ 0 Fin.elim0 h7))
    (fun h h838 => b3abSupport_838 (b3abLeftAxis_support _ _ _ h h838))
    (fun h h838 => b3abSupport_838 (b3abRightAxis_support _ _ _ h h838))
    (fun h m => b3ab_leftAxis_shift _ 0 h m)
    (fun h m bits _ => b3ab_rightAxis_shift _ 0 h m bits)
    (fun l => (verifiedCandidate o3bLayout Q l).isSome) (fun l => (verifiedCandidate b3bLayout Q l).isSome)
    (fun l₁ l₂ l₃ t t' m h₁ h₂ h₃ => b3ab_events Q l₁ l₂ l₃ t t' m h₁ h₂ h₃)
    _ b3b_input_clean

/-- **The B3ab transfer**: for every `Q` with `order • Q = 0`, the protected decoder accepts the B3ab entry through
`b3bLayout` with exactly R34's accepted mass through `o3bLayout` (the B3b step, then B3a's `b3aEntry_bornMass_eq`). -/
theorem b3abEntry_transfer (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((b3abEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3bLayout Q b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) :=
  (b3abEntry_transfer_b3a Q).trans
    (b3aEntry_bornMass_eq Q hQ (fun l => (verifiedCandidate o3bLayout Q l).isSome))

/-- Against B3b (R41) on the same layout: for every `Q` with `order • Q = 0`, the same accepted mass. -/
theorem b3abEntry_transfer_b3b (Q : Point) (hQ : order • Q = 0) :
    Instrument.bornMass ((b3abEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3bLayout Q b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((b3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate b3bLayout Q b.history).isSome)) (ket zeroBasisState) :=
  (b3abEntry_transfer Q hQ).trans (b3bEntry_transfer Q).symm

/-- **B3ab's success** (R42): for every public key `Q = d • G`, `Q ≠ 0`, the protected decoder accepts one B3ab
round with probability at least 99/100. It is R34's bound (`o3bEntry_success`) through the exact transfer. -/
theorem b3abEntry_success (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3abEntry.instantiate Q).run.filter
      (fun b => (verifiedCandidate b3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  have hQ : order • Q = 0 := by rw [hd, smul_comm, generator_nsmul_eq_zero, nsmul_zero]
  rw [b3abEntry_transfer Q hQ]
  exact o3bEntry_success Q d hn hd

/-! ## Resources of the entry -/

private theorem b3ab_resources_tModel (c : AdaptiveCircuit) : (resources c).tModel = c.tCount := rfl
private theorem b3ab_resources_qubits (c : AdaptiveCircuit) : (resources c).qubits = c.qubitCount := rfl

theorem b3abEntry_tModel (Q : Point) : (resources (b3abEntry.instantiate Q)).tModel ≤ 14796419403 := by
  rw [b3ab_resources_tModel, b3abEntry_instantiate]
  exact b3abRound_tCount_le _ 0 Fin.elim0

theorem b3abEntry_finalCursor : b3abEntry.finalCursor = 877975227 := by
  rw [b3abEntry, fixedTableEntry_cursor, Nat.zero_add, o3bStride_eq]

/-- Exactly R34's 877,975,227 records, for every public key. -/
theorem b3abEntry_measurements (Q : Point) :
    (resources (b3abEntry.instantiate Q)).measurements = 877975227 := by
  rw [b3abEntry, fixedTableEntry_measurements, Nat.zero_add, o3bStride_eq]

/-- **The zero flag 837 is not a wire** of any instantiated B3ab circuit. -/
theorem b3abEntry_837 (Q : Point) : (837 : Wire) ∉ (b3abEntry.instantiate Q).wires := by
  rw [b3abEntry_instantiate]
  exact fun h => b3abSupport_837 (b3abRound_support _ 0 Fin.elim0 h)

/-- **The infinity flag 838 is not a wire** of any instantiated B3ab circuit. -/
theorem b3abEntry_838 (Q : Point) : (838 : Wire) ∉ (b3abEntry.instantiate Q).wires := by
  rw [b3abEntry_instantiate]
  exact fun h => b3abSupport_838 (b3abRound_support _ 0 Fin.elim0 h)

/-- The instantiated wire set is exactly `b3abSupport`, for every public key. -/
theorem b3abEntry_wireSet (Q : Point) : (b3abEntry.instantiate Q).wires.toFinset = b3abSupport.toFinset := by
  rw [b3abEntry_instantiate]
  apply Finset.ext
  intro w
  simp only [List.mem_toFinset]
  exact ⟨fun hw => b3abRound_support _ 0 Fin.elim0 hw, b3abRound_contains _ 0 Fin.elim0⟩

/-- **Exactly 853 qubits** for every public key. -/
theorem b3abEntry_qubits_eq (Q : Point) : (resources (b3abEntry.instantiate Q)).qubits = 853 := by
  rw [b3ab_resources_qubits]
  simp only [AdaptiveCircuit.qubitCount]
  rw [← List.card_toFinset, b3abEntry_wireSet Q, List.toFinset_card_of_nodup b3abSupport_nodup,
    b3abSupport_length]

theorem b3abEntry_qubitCount (Q : Point) : (b3abEntry.instantiate Q).qubitCount ≤ 853 := by
  have h := b3abEntry_qubits_eq Q
  rw [b3ab_resources_qubits] at h
  exact h.le

/-- **Gate slots: R34's + 117** for the entries. -/
theorem b3abEntry_gateSlots : b3abEntry.program.gateSlots = o3bEntry.program.gateSlots + 117 := by
  rw [b3abEntry, o3bEntry, fixedTableEntry_slots, fixedTableEntry_slots]
  exact b3abRound_gateSlots 0

theorem b3abEntry_wellFormed : b3abEntry.program.WellFormed :=
  (fixedTableEntry_wellFormed a3CoefficientAt (b3abRound 0)).mpr (b3abRound_wellFormed 0)

theorem b3abEntry_tableBudget : b3abEntry.coefficients.length ≤ officialLimits.coefficientRows := by
  rw [b3abEntry, fixedTableEntry_rows]
  exact Nat.le_refl _

attribute [local irreducible] b3abEntry b3aEntry b3bEntry o3bEntry

/-! ## The certificate -/

/-- The protected certificate of the B3ab entry from its success bound. -/
theorem b3abEntry_certificate_of_success
    (hs : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
      (99 : ℝ) / 100 ≤ Instrument.bornMass
        ((b3abEntry.instantiate Q).run.filter (fun b => (verifiedCandidate b3bLayout Q b.history).isSome))
        (ket zeroBasisState)) :
    Certificate officialLimits b3bLayout b3abEntry b3abBounds where
  gateBudget := by
    have h := b3abEntry_gateSlots
    have h0 := o3bEntry_gateSlots
    show b3abEntry.program.gateSlots ≤ 4000000000000000
    omega
  recordBudget := by
    rw [b3abEntry_finalCursor]
    show 877975227 ≤ 50000000000
    norm_num
  tableBudget := b3abEntry_tableBudget
  candidateBudget := b3bLayout_candidateBudget
  wellFormed := b3abEntry_wellFormed
  resources := fun Q => ⟨by rw [b3ab_resources_qubits]; exact b3abEntry_qubitCount Q, b3abEntry_tModel Q,
    (b3abEntry_measurements Q).le⟩
  success := hs

/-- **R42: the 853-qubit one-round certificate**, `⟨853, 14796419403, 877975227⟩`: two qubits below R34 (the zero
flag 837 hosted on `ctrl` 836, the infinity flag 838 read early on wire 7) with R34's T-model bound, measurement count
and success law. -/
theorem b3abEntry_certificate_unconditional : Certificate officialLimits b3bLayout b3abEntry b3abBounds :=
  b3abEntry_certificate_of_success b3abEntry_success

/-! ## Non-vacuity -/

/-- The generator `Q = G` (`d = 1`) meets the hypotheses of the success bound. -/
theorem b3abEntry_success_generator :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3abEntry.instantiate G).run.filter
      (fun b => (verifiedCandidate b3bLayout G b.history).isSome)) (ket zeroBasisState) :=
  b3abEntry_success G 1 G_ne_zero (one_nsmul G).symm

/-- An eligible key whose first window has O rows, so the moved infinity bit is reached: `a3FirstZeroKey • G` is
nonzero, has 128 O rows (`o3bcORowCount_zeroKey`), and meets the hypotheses of the success bound. -/
theorem b3abEntry_success_zeroKey :
    o3bcORowCount (a3FirstZeroKey • G) = 128 ∧
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3abEntry.instantiate (a3FirstZeroKey • G)).run.filter
      (fun b => (verifiedCandidate b3bLayout (a3FirstZeroKey • G) b.history).isSome)) (ket zeroBasisState) :=
  ⟨o3bcORowCount_zeroKey, b3abEntry_success _ a3FirstZeroKey a3FirstZeroKey_point_ne_zero rfl⟩

/-- The transfer's order premise holds at the generator. -/
theorem b3abEntry_transfer_generator :
    Instrument.bornMass ((b3abEntry.instantiate G).run.filter
        (fun b => (verifiedCandidate b3bLayout G b.history).isSome)) (ket zeroBasisState) =
      Instrument.bornMass ((o3bEntry.instantiate G).run.filter
        (fun b => (verifiedCandidate o3bLayout G b.history).isSome)) (ket zeroBasisState) :=
  b3abEntry_transfer G generator_nsmul_eq_zero

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
