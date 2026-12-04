import ShorECDLP.Submission.«2607_13816».Challenge.B3abCertificate
import ShorECDLP.Submission.«2607_13816».Challenge.C2Certificate

/-!
# B3d, part 1: the source facts C2 needs about the 853-qubit entry

Task B3d (D-030) applies C2 (R35–R39, `Challenge/C2*.lean`) to B3ab's 853-qubit entry `b3abEntry` (R42,
`Challenge/B3abCertificate.lean`). C2's generic statements take three facts about the source program. This file
proves them for `b3abEntry.program`.

* **Static support** (`b3abEntry_straightWires`): `straightWires b3abEntry.program ⊆ b3abSupport`, the 853 labels
  `0..836` and `855..870`. So the scratch wire 839 is fresh (`b3abEntry_fresh839`). R42's `b3abRound_support` bounds
  the instantiated circuits. C2's `c2Entry_wellFormed`, `c2Entry_success_transfer` and `c2Entry_wires` need the
  syntactic `straightWires` instead, which also names disabled table-guarded gates and both outcomes of every record
  guard. The round is assembled the way C2a's `c2_straightWires_o3bRound` is, with a shape lemma for B3b's round
  (`b3d_straightWires_roundShape`: the inserted `H 7` and the read of 7). The swapped first block stays inside the
  853 labels because it avoids 837 (`resetWires`) and 7 (`b3bFirstSupport`), and the swap sends 838 to 7.
* **Literal Toffolis.** With `L = literalCCX b3abEntry.program`: `2113700322 ≤ L ≤ 2113774200`
  (`literalCCX_b3abEntry_bounds`).
  - Lower bound: each of B3a's 29 addition windows has exactly 72,886,218 literal `CCX` (`literalCCX_b3aAddWindow`).
    B3a's coordinate program is R34's with the zero-allowed division and multiplication segments replaced by
    `b3aHost` (`b3aCoordinateSegments`). A host adds two `X 836` and relabels (`literalCCX_b3aHost`,
    `b3aHost_zeroOtherT`). So B3a's window charges no T beyond its literal Toffolis (`b3aAddWindow_zeroOtherT`) and
    costs R34's 510,203,526 T per window (`b3aAddWindow_tCount_uniform`). The right-axis windows append literal offset
    phases (R36 N1), so their count goes through `literalCCX_offsetWindow`, not through `ZeroOtherT`.
  - Upper bound: `7 * L` is at most the T count of every path (`literalCCX_le_tCount`), and `b3abEntry_tModel` bounds
    that by 14,796,419,403.
  - In fact `L` is R34's count (`literalCCX_b3abEntry_eq`): both rounds have the same first block, up to the swap, and
    29 windows of 72,886,218 each (`literalCCX_b3abRound`, `literalCCX_o3bRound_eq`).
* **No guarded Toffoli** (`b3abEntry_noGuardedCCX`): no constant- or record-controlled gate of the program is a
  `CCX`. This is what makes the transformed Toffoli count 0 (R37 N1). The swapped first block needs the closure
  `c2NoGuardedCCX_relabelStraight`. B3a's windows satisfy `ZeroOtherT`. The right axis's offset phases are literal
  (`c2NoGuardedCCX_offsetWindow`), as are the Fourier banks' guarded `P` and the reset.

It also states B3ab's own protected diagnostics (`b3abEntry_toffoli_eq`, `b3abEntry_toffoli`,
`b3abEntry_nonClifford`), which are R34's intervals.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## B3a's addition windows charge no T beyond their literal Toffolis -/

theorem b3d_noOtherT_X836 : C2NoOtherT ([Gate.X 836] : Circuit) := by
  simp [C2NoOtherT, c2OtherT]

/-- **A host keeps the literal Toffolis**: `X 836`, the relabelled wrapper, `X 836`. -/
theorem literalCCX_b3aHost {n start : Nat} (p : (count : Nat) × Straight n start (start+count)) :
    literalCCX (b3aHost p).2 = literalCCX p.2 := by
  unfold b3aHost
  rw [literalCCX_surroundCompiled, literalCCX_relabelCompiled]
  simp [c2ToffoliWeight]

/-- **A host keeps the shape**: the two `X 836` and the relabelling charge no T. -/
theorem b3aHost_zeroOtherT {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (hp : ZeroOtherT p.2) : ZeroOtherT (b3aHost p).2 := by
  unfold b3aHost
  exact c2_surroundCompiled _ _ _ b3d_noOtherT_X836 b3d_noOtherT_X836 ((zeroOtherT_relabelCompiled _ _).2 hp)

section Coordinate

attribute [local irreducible] fieldLookupAddProgram signedFieldProgram zeroDivisionProgram
  pointSquareProgram zeroMultiplicationProgram xNegateProgram

/-- The nine segments of B3a's coordinate program charge no T beyond their literal Toffolis. The third and sixth
segments are the hosted wrappers `b3aZeroDivisionProgram` and `b3aZeroMultiplicationProgram`. -/
theorem b3aCoordinateProgram_zeroOtherT (start : Nat) : ZeroOtherT (b3aCoordinateProgram start).2 := by
  unfold b3aCoordinateProgram
  apply zeroOtherT_sequenceProgram
  intro p hp cursor
  simp only [b3aCoordinateSegments, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c2_fieldLookupAddProgram _ _ _
  · exact c2_signedFieldProgram _ _
  · exact b3aHost_zeroOtherT (zeroDivisionProgram 32768 cursor) (c2_zeroDivisionProgram _ _)
  · exact c2_pointSquareProgram _ _
  · exact c2_fieldLookupAddProgram _ _ _
  · exact b3aHost_zeroOtherT (zeroMultiplicationProgram 32768 cursor) (c2_zeroMultiplicationProgram _ _)
  · exact c2_xNegateProgram _ _
  · exact c2_fieldLookupAddProgram _ _ _
  · exact c2_signedFieldProgram _ _

end Coordinate

attribute [local irreducible] b3aCoordinateProgram

theorem b3aRowWindowPrepared_zeroOtherT (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    ZeroOtherT (b3aRowWindowPrepared ρ start).2 := by
  unfold b3aRowWindowPrepared
  exact c2_surroundCompiled _ _ _ (c2NoOtherT_signedAddressCircuit _ _ _) (c2NoOtherT_signedAddressCircuit _ _ _)
    ((zeroOtherT_reindexCompiled _ _).2 (b3aCoordinateProgram_zeroOtherT start))

/-- **The shape of B3a's addition window**: every gate other than a literal `CCX` costs no T. -/
theorem b3aAddWindow_zeroOtherT (W : A3AddWindow) (start : Nat) :
    ZeroOtherT ((b3aAddWindow W).program start) := by
  unfold b3aAddWindow b3aRowWindow
  rw [zeroOtherT_closedWindow, zeroOtherT_relabelStraight]
  exact b3aRowWindowPrepared_zeroOtherT _ _

/-- **Each B3a addition window has exactly 72,886,218 literal Toffolis**, R34's count per window: 510,203,526 T
(`b3aAddWindow_tCount_uniform`) at 7 per literal Toffoli and no other T (`b3aAddWindow_zeroOtherT`). -/
theorem literalCCX_b3aAddWindow (W : A3AddWindow) (start : Nat) :
    literalCCX ((b3aAddWindow W).program start) = 72886218 :=
  literalCCX_eq_of_tCount _ (b3aAddWindow_zeroOtherT W start) (fun _ => false) (fun _ => false) 72886218
    (by rw [b3aAddWindow_tCount_uniform])

theorem literalCCX_b3aAddWindow_eq (W : A3AddWindow) (start : Nat) :
    literalCCX ((b3aAddWindow W).program start) = literalCCX ((o3bAddWindow W).program start) := by
  rw [literalCCX_b3aAddWindow, literalCCX_o3bAddWindow]

/-! ## Static support: the scratch wire 839 is fresh -/

/-- A3's first block mentions only its bank, its first window and the wires of its two Fourier banks. -/
theorem b3d_straightWires_a3FirstBlock (start : Nat) (S : List Wire) (hb : a3BankWires.toList ⊆ S)
    (hw : straightWires (a3FirstWindow.program start) ⊆ S) (hl : a3FirstLeftWires ⊆ S)
    (hr : a3FirstRightWires ⊆ S) : straightWires (a3FirstBlock start) ⊆ S := by
  intro x hx
  simp only [a3FirstBlock, straightWires_castFinish, straightWires_append,
    c2_straightWires_prepareOuterBank, List.mem_append, List.mem_reverse] at hx
  rcases hx with (hx | hx) | hx | hx
  · exact hb hx
  · exact hw hx
  · exact hl (c2_straightWires_fourierProgram _ _ _ _ _ hx)
  · rcases c2_mem_straightWires_offsetPhases 12 a3FirstRightWires 0 _ x hx with hx | hx
    · exact hr hx
    · exact hr (c2_straightWires_fourierProgram _ _ _ _ _ hx)

theorem b3d_bank_b3bFirstSupport : a3BankWires.toList ⊆ b3bFirstSupport := by
  intro w hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b3bFirstSupport]
  omega

theorem b3d_firstLeft_b3bFirstSupport : a3FirstLeftWires ⊆ b3bFirstSupport := by
  intro w hw
  simp only [a3FirstLeftWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b3bFirstSupport]
  omega

theorem b3d_firstRight_b3bFirstSupport : a3FirstRightWires ⊆ b3bFirstSupport := by
  intro w hw
  simp only [a3FirstRightWires, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b3bFirstSupport]
  omega

/-- **The swapped first block, statically.** The first block avoids 837 (`resetWires`) and 7 (`b3bFirstSupport`), so
the swap of 838 and 7 moves it into the 853 labels. -/
theorem b3abFirstBlock_straightWires (start : Nat) :
    straightWires (relabelStraight b3bSwap (a3FirstBlock start)) ⊆ b3abSupport := by
  have h1 := b3d_straightWires_a3FirstBlock start resetWires b3aBank_support
    (a3FirstWindow_support_static start) b3aFirstLeft_support b3aFirstRight_support
  have h2 := b3d_straightWires_a3FirstBlock start b3bFirstSupport b3d_bank_b3bFirstSupport
    (b3bFirstWindow_support start) b3d_firstLeft_b3bFirstSupport b3d_firstRight_b3bFirstSupport
  rw [straightWires_relabel]
  intro w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact b3abSwap_mem v (h1 hv) (h2 hv)

/-- The shape of a B3b round inside its final cast: `X q`, the first block, `H β`, the read of `β`, two axes, `X q`
and a reset. -/
theorem b3d_straightWires_roundShape {n s a b c d f : Nat} (h : d = f) (q β : Wire) (first : Straight n s a)
    (left : Straight n (a+1) b) (right : Straight n b c) (reset : Straight n c d) (S : List Wire)
    (hq : q ∈ S) (hβ : β ∈ S) (h1 : straightWires first ⊆ S) (h2 : straightWires left ⊆ S)
    (h3 : straightWires right ⊆ S) (h4 : straightWires reset ⊆ S) :
    straightWires (castFinish h (.gate (.literal (.X q)) (first.append (.gate (.literal (.H β))
      (.measure β (left.append (right.append (.gate (.literal (.X q)) reset)))))))) ⊆ S := by
  intro x hx
  simp only [straightWires_castFinish, straightWires, templateGateWires, gateWires, straightWires_append,
    List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | rfl | rfl | hx | hx | rfl | hx
  · exact hq
  · exact h1 hx
  · exact hβ
  · exact hβ
  · exact h2 hx
  · exact h3 hx
  · exact hq
  · exact h4 hx

/-- **B3ab's round mentions only the 853 labels**, statically: every gate, guarded or not, and every measurement. -/
theorem b3abRound_straightWires (start : Nat) : straightWires (b3abRound start) ⊆ b3abSupport := by
  rw [b3abRound]
  apply b3d_straightWires_roundShape
  · rw [mem_b3abSupport]; omega
  · rw [mem_b3abSupport]; omega
  · exact b3abFirstBlock_straightWires start
  · exact c2_straightWires_outerAxis a3BankWires b3abSupport b3abBank_support b3aLeftAdditions
      (fun w hw s => by
        obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
        exact b3abAddWindow_support W s) _ _
  · exact c2_straightWires_outerAxis a3BankWires b3abSupport b3abBank_support b3aRightAxisWindows
      (fun w hw s => by
        obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem w hw
        exact c2_straightWires_offsetWindow _ _ _ _ s b3abSupport b3abBank_support
          (b3abAddWindow_support W s)) _ _
  · rw [resetProgram_support_static]
    exact b3bResetWires_subset_b3abSupport

/-- **B3ab's program mentions only the 853 labels**, statically. -/
theorem b3abEntry_straightWires : straightWires b3abEntry.program ⊆ b3abSupport := by
  rw [b3abEntry, c2_straightWires_fixedTableEntry]
  exact b3abRound_straightWires 0

/-- **Freshness of the scratch wire.** Wire 839 occurs nowhere in B3ab's program: no gate, guarded gate or
measurement mentions it. -/
theorem b3abEntry_fresh839 : 839 ∉ straightWires b3abEntry.program := by
  intro h
  have hm := (mem_b3abSupport 839).mp (b3abEntry_straightWires h)
  omega

/-! ## Literal Toffolis -/

/-- Each window of an axis contributes its literal Toffolis, and the Fourier banks contribute none. The exact form of
C2a's `literalCCX_outerAxis_ge`. -/
theorem literalCCX_outerAxis_eq {n : Nat} (wires : Vector Wire 16) (c : Nat) (ws : List (OuterWindow n))
    (h : ∀ w ∈ ws, ∀ s, literalCCX (w.program s) = c) (start : Nat) (prior : List (Fin start)) :
    literalCCX (outerAxis wires ws start prior) = ws.length * c := by
  induction ws generalizing start prior with
  | nil => simp only [outerAxis, literalCCX, List.length_nil, Nat.zero_mul]
  | cons w ws ih =>
    simp only [outerAxis, literalCCX_castFinish, literalCCX_append, literalCCX_prepareOuterBank,
      literalCCX_fourierProgram, List.length_cons, Nat.succ_mul, Nat.zero_add]
    have h1 := h w List.mem_cons_self start
    have h2 := ih (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) (start + w.count + 16)
      (nextBankPrior w.count prior)
    omega

/-- The literal Toffolis of a B3b round shape: the inserted `H` and read add none. -/
theorem literalCCX_b3dShape {n s a b c d f : Nat} (h : d = f) (q β : Wire) (first : Straight n s a)
    (left : Straight n (a+1) b) (right : Straight n b c) (reset : Straight n c d) :
    literalCCX (castFinish h (.gate (.literal (.X q)) (first.append (.gate (.literal (.H β))
      (.measure β (left.append (right.append (.gate (.literal (.X q)) reset)))))))) =
      literalCCX first + literalCCX left + literalCCX right + literalCCX reset := by
  simp only [literalCCX_castFinish, literalCCX, templateLiteralCCX, c2ToffoliWeight, literalCCX_append]
  omega

/-- **B3ab's round**: the first block's literal Toffolis and 29 windows of 72,886,218. -/
theorem literalCCX_b3abRound (start : Nat) :
    literalCCX (b3abRound start) = literalCCX (a3FirstBlock start) + 2113700322 := by
  have hl := literalCCX_outerAxis_eq a3BankWires 72886218 b3aLeftAdditions
    (fun w hw s => by
      obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
      exact literalCCX_b3aAddWindow W s) (start + 65551 + 1) (b3bLeftPrior start)
  have hr := literalCCX_outerAxis_eq a3BankWires 72886218 b3aRightAxisWindows
    (fun w hw s => by
      obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem w hw
      rw [literalCCX_offsetWindow]
      exact literalCCX_b3aAddWindow W s) (start + 65551 + 1 + axisCount b3aLeftAdditions)
      (b3abRightPrior start)
  rw [b3aLeftAdditions_length] at hl
  rw [b3aRightAxisWindows_length] at hr
  -- The closing arithmetic goes to `omega`: a `rw` that ends in `rfl` on `a + 16 * k + 13 * k + 0 = a + 29 * k`
  -- passes the elaborator's offset check but sends the kernel into deep `Nat.add` recursion.
  rw [b3abRound, literalCCX_b3dShape, literalCCX_relabelStraight, literalCCX_resetProgram]
  omega

/-- **R34's round**: the same first block and 29 windows of 72,886,218. -/
theorem literalCCX_o3bRound_eq (start : Nat) :
    literalCCX (o3bRound start) = literalCCX (a3FirstBlock start) + 2113700322 := by
  have hl := literalCCX_outerAxis_eq a3BankWires 72886218 o3bLeftAdditions
    (fun w hw s => by
      obtain ⟨W, rfl⟩ := o3bLeftAdditions_mem w hw
      exact literalCCX_o3bAddWindow W s) (start + 65551) (a3LeftPrior start)
  have hr := literalCCX_outerAxis_eq a3BankWires 72886218 o3bRightAxisWindows
    (fun w hw s => by
      obtain ⟨k, W, rfl⟩ := o3bRightAxisWindows_mem w hw
      rw [literalCCX_offsetWindow]
      exact literalCCX_o3bAddWindow W s) (start + 65551 + axisCount o3bLeftAdditions)
      (a3RightPrior start (axisCount o3bLeftAdditions))
  rw [o3bLeftAdditions_length] at hl
  rw [o3bRightAxisWindows_length] at hr
  rw [o3bRound, literalCCX_roundShape, literalCCX_resetProgram]
  omega

theorem literalCCX_b3abRound_eq_o3bRound (start : Nat) :
    literalCCX (b3abRound start) = literalCCX (o3bRound start) := by
  rw [literalCCX_b3abRound, literalCCX_o3bRound_eq]

theorem literalCCX_b3abEntry : literalCCX b3abEntry.program = literalCCX (b3abRound 0) := by
  rw [b3abEntry]
  exact literalCCX_fixedTableEntry _ _

/-- **B3ab has R34's literal Toffolis**: the hosts add `X 836` and relabel, and the swap, `H 7` and the read add
none. -/
theorem literalCCX_b3abEntry_eq : literalCCX b3abEntry.program = literalCCX o3bEntry.program := by
  rw [literalCCX_b3abEntry, literalCCX_o3bEntry, literalCCX_b3abRound_eq_o3bRound]

/-- **The lower bound from the 29 B3a windows**: at least 29 × 72,886,218 literal Toffolis. -/
theorem literalCCX_b3abEntry_ge : 2113700322 ≤ literalCCX b3abEntry.program := by
  rw [literalCCX_b3abEntry, literalCCX_b3abRound]
  omega

/-- **The upper bound from the T bound**: at most ⌊14,796,419,403 / 7⌋ literal Toffolis (`b3abEntry_tModel`). -/
theorem literalCCX_b3abEntry_le : literalCCX b3abEntry.program ≤ 2113774200 := by
  have h1 := literalCCX_le_tCount b3abEntry.program (readConstant b3abEntry.coefficients.get 0) Fin.elim0
  have h2 := b3abEntry_tModel 0
  rw [c2_resources_tModel, c2_entry_instantiate] at h2
  omega

/-- B3ab's entry has between 2,113,700,322 and 2,113,774,200 literal Toffolis, R36's interval for R34. -/
theorem literalCCX_b3abEntry_bounds :
    2113700322 ≤ literalCCX b3abEntry.program ∧ literalCCX b3abEntry.program ≤ 2113774200 :=
  ⟨literalCCX_b3abEntry_ge, literalCCX_b3abEntry_le⟩

/-! ## No guarded Toffoli -/

/-- Relabelling wires keeps the guards' gates. -/
theorem c2NoGuardedCCX_relabelStraight {n s t : Nat} (e : Wire ≃ Wire) (p : Straight n s t) :
    C2NoGuardedCCX (relabelStraight e p) ↔ C2NoGuardedCCX p := by
  induction p with
  | done => exact Iff.rfl
  | gate g p ih =>
    cases g <;> simp only [relabelStraight, relabelTemplateGate, C2NoGuardedCCX, C2TemplateNoGuardedCCX,
      c2ToffoliWeight_relabel, ih]
  | recordGate i v g p ih => simp only [relabelStraight, C2NoGuardedCCX, c2ToffoliWeight_relabel, ih]
  | measure w p ih => simp only [relabelStraight, C2NoGuardedCCX, ih]

/-- A measurement node adds no gate. -/
theorem c2NoGuardedCCX_measure {n s e : Nat} (q : Wire) (next : Straight n (s+1) e) :
    C2NoGuardedCCX (Straight.measure q next) ↔ C2NoGuardedCCX next := Iff.rfl

/-- The shape of a B3b round, without its final cast. -/
theorem c2NoGuardedCCX_b3dShape {n s a b c d : Nat} (q β : Wire) (first : Straight n s a)
    (left : Straight n (a+1) b) (right : Straight n b c) (reset : Straight n c d)
    (h1 : C2NoGuardedCCX first) (h2 : C2NoGuardedCCX left) (h3 : C2NoGuardedCCX right)
    (h4 : C2NoGuardedCCX reset) :
    C2NoGuardedCCX (.gate (.literal (.X q)) (first.append (.gate (.literal (.H β))
      (.measure β (left.append (right.append (.gate (.literal (.X q)) reset))))))) :=
  ⟨trivial, (c2NoGuardedCCX_append _ _).mpr ⟨h1, trivial, (c2NoGuardedCCX_measure _ _).mpr
    ((c2NoGuardedCCX_append _ _).mpr ⟨h2, (c2NoGuardedCCX_append _ _).mpr ⟨h3, trivial, h4⟩⟩)⟩⟩

theorem b3aAddWindow_noGuardedCCX (W : A3AddWindow) (start : Nat) :
    C2NoGuardedCCX ((b3aAddWindow W).program start) :=
  c2NoGuardedCCX_of_zeroOtherT _ (b3aAddWindow_zeroOtherT W start)

section Guards

/- Closing a goal `C2NoGuardedCCX P` can unfold `P` through its final cast, whose index equation then evaluates the
lookup operations, the axis counts or the reset list (C2e §4). -/
attribute [local irreducible] a3FirstLookupProgram b3abRound b3aLeftAdditions b3aRightAxisWindows b3bResetWires
  resetWires

/-- **B3ab's round has no guarded Toffoli**: the swapped first block, both B3a axes (the 29 addition windows and the
right axis's literal offset phases), the Fourier banks and the reset. -/
theorem b3abRound_noGuardedCCX (start : Nat) : C2NoGuardedCCX (b3abRound start) := by
  rw [b3abRound, c2NoGuardedCCX_castFinish]
  apply c2NoGuardedCCX_b3dShape
  · rw [c2NoGuardedCCX_relabelStraight]
    exact a3FirstBlock_noGuardedCCX start
  · exact c2NoGuardedCCX_outerAxis a3BankWires b3aLeftAdditions
      (fun w hw s => by
        obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
        exact b3aAddWindow_noGuardedCCX W s) _ _
  · exact c2NoGuardedCCX_outerAxis a3BankWires b3aRightAxisWindows
      (fun w hw s => by
        obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem w hw
        exact c2NoGuardedCCX_offsetWindow _ _ _ _ (b3aAddWindow_noGuardedCCX W) s) _ _
  · exact c2NoGuardedCCX_resetProgram _ _ _

/-- **B3ab's program has no guarded Toffoli.** -/
theorem b3abEntry_noGuardedCCX : C2NoGuardedCCX b3abEntry.program := by
  rw [b3abEntry, c2NoGuardedCCX_fixedTableEntry]
  exact b3abRound_noGuardedCCX 0

end Guards

/-! ## B3ab's protected diagnostics -/

section Diagnostics

attribute [local irreducible] b3abEntry

/-- **B3ab's protected Toffoli count is its literal count** `L = literalCCX b3abEntry.program`, for every `Q`. -/
theorem b3abEntry_toffoli_eq (Q : Point) :
    (resources (b3abEntry.instantiate Q)).toffoli = literalCCX b3abEntry.program :=
  c2_toffoliCount_eq_literalCCX b3abEntry.program b3abEntry_noGuardedCCX _ Fin.elim0

/-- B3ab's protected Toffoli count, for every `Q`: R36's interval. -/
theorem b3abEntry_toffoli (Q : Point) :
    2113700322 ≤ (resources (b3abEntry.instantiate Q)).toffoli ∧
      (resources (b3abEntry.instantiate Q)).toffoli ≤ 2113774200 := by
  rw [b3abEntry_toffoli_eq]
  exact literalCCX_b3abEntry_bounds

/-- B3ab's protected non-Clifford count, for every `Q`: at least its literal Toffolis, and at most its T bound less 6
per literal Toffoli. -/
theorem b3abEntry_nonClifford (Q : Point) :
    2113700322 ≤ (resources (b3abEntry.instantiate Q)).nonClifford ∧
      (resources (b3abEntry.instantiate Q)).nonClifford ≤ 2114217471 := by
  have h1 := c2_literalCCX_le_nonClifford b3abEntry Q
  have h2 := c2_nonClifford_add_literalCCX_le_tModel b3abEntry Q
  have h3 := b3abEntry_tModel Q
  have h4 := literalCCX_b3abEntry_ge
  omega

end Diagnostics

end ShorECDLP.Paper2607_13816.ChallengeMigration
