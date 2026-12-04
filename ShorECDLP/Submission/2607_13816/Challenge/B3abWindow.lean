import ShorECDLP.Submission.«2607_13816».Challenge.B3aRound
import ShorECDLP.Submission.«2607_13816».Challenge.B3bSupport
import ShorECDLP.Submission.«2607_13816».Challenge.B3bTransfer

/-!
# B3ab, part 1: B3a's addition windows meet B3b's window premises

Design: `research/notes/B3-design.md` §6 (revision 2, the 853 row), task D-029. B3ab runs B3b's round (the infinity
bit read after the first block, both axes one cursor later, 838 dropped from the reset; `Challenge/B3bCertificate.lean`)
with B3a's addition windows (the zero flag hosted on `ctrl` 836; `Challenge/B3aWindow.lean`, `Challenge/B3aRound.lean`).
B3b's generic transfer `b3b_transfer` and slot lemma `b3b_outerAxis_slots` take premises about the windows. This file
discharges them for B3a's 16 left and 13 right windows.

* **838 stays out** (`b3abLeftAxis_support`, `b3abRightAxis_support`). B3a's hosted wrapper `b3aHost` relabels the
  zero-allowed wrapper's support `range 836 ++ [837]` by `swap 836 837` and adds `X 836`, so it lies in `range 837`
  (`b3abHost_support`). Every other piece of the coordinate program is R34's and lies in B3b's `b3bCore`, which has no
  838 (`b3abCoordinate_support`). With B3a's own bound (`resetWires`, which has no 837), each window lies in
  `b3abSupport = range 837 ++ range' 855 16`: 853 labels, neither 837 nor 838 (`b3abAddWindow_support`).
* **Cursor-free instruments** (`b3ab_leftWindows_run`, `b3ab_rightWindows_run`). B3a's windows are closed windows
  (`b3aRowWindow` is a `closedWindow`), on the right followed by literal offset gates. B3b's `b3b_closedWindow_run`
  and `b3b_offsetWindow_run` apply. This is the premise `hws` of `b3b_outerAxis_run`, which excludes the review's
  `cursorCounterexample`; it is not claimed for an arbitrary `OuterWindow`.
* **Cursor-free slots** (`b3ab_windows_slots`). Each B3a window has R34's slots at the same rows plus four, at any
  two cursors (`b3aAddWindow_slots`), so its slots do not depend on the cursor. This is the window-slot premise of
  `b3b_outerAxis_slots` (R41 review note 3).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge

/-! ## The 853 labels -/

/-- B3ab's labels: `0..836` and the bank `855..870`. B1's 855 labels without the zero flag 837 and the infinity
flag 838. -/
def b3abSupport : List Wire := List.range 837 ++ List.range' 855 16

theorem mem_b3abSupport (w : Nat) : w ∈ b3abSupport ↔ w < 837 ∨ (855 ≤ w ∧ w < 871) := by
  simp only [b3abSupport, List.mem_append, List.mem_range, List.mem_range'_1]

theorem b3abSupport_length : b3abSupport.length = 853 := by
  simp [b3abSupport]

theorem b3abSupport_nodup : b3abSupport.Nodup := by
  rw [b3abSupport, List.nodup_append]
  refine ⟨List.nodup_range, List.nodup_range', ?_⟩
  intro w hw v hv he
  subst v
  simp only [List.mem_range, List.mem_range'_1] at hw hv
  omega

theorem b3abSupport_837 : (837 : Wire) ∉ b3abSupport := by
  rw [mem_b3abSupport]; omega

theorem b3abSupport_838 : (838 : Wire) ∉ b3abSupport := by
  rw [mem_b3abSupport]; omega

/-- A label in B3a's `resetWires` (no 837) and in B3b's `b3bSupport` (no 838) is in `b3abSupport`. -/
theorem b3ab_inter (w : Nat) (h1 : w ∈ resetWires) (h2 : w ∈ b3bSupport) : w ∈ b3abSupport := by
  simp only [resetWires, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1] at h1
  rw [mem_b3bSupport] at h2
  rw [mem_b3abSupport]
  omega

/-! ## The hosted coordinate program avoids 838 -/

/-- **B3a's host stays in `range 837`.** The wrapper's support `range 836 ++ [837]` moves by `swap 836 837` into
`range 837`, and the two `X 836` name 836. -/
theorem b3abHost_support {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (hp : straightWires p.2 ⊆ zeroAllowedLayout) : straightWires (b3aHost p).2 ⊆ List.range 837 := by
  unfold b3aHost
  rw [surroundCompiled_support, relabelCompiled_support]
  have hx : circuitWires ([Gate.X 836] : Circuit) ⊆ List.range 837 := by
    intro w hw
    simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
      List.mem_singleton] at hw
    subst w
    simp
  refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨hx, ?_⟩, hx⟩
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  have hv' := hp hv
  simp only [zeroAllowedLayout, List.mem_append, List.mem_range, List.mem_singleton] at hv'
  rcases hv' with hv' | rfl
  · have h1 : v ≠ 836 := by dsimp only [Wire] at *; omega
    have h2 : v ≠ 837 := by dsimp only [Wire] at *; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, List.mem_range]
    omega
  · rw [Equiv.swap_apply_right, List.mem_range]
    omega

private theorem b3ab_range837_core : List.range 837 ⊆ b3bCore := by
  intro w hw
  rw [List.mem_range] at hw
  rw [mem_b3bCore]
  omega

attribute [local irreducible] fieldLookupAddProgram signedFieldProgram zeroDivisionProgram
  pointSquareProgram zeroMultiplicationProgram xNegateProgram

/-- **B3a's coordinate program avoids 838**: the hosted wrappers stay in `range 837`, and R34's other seven pieces
stay in `b3bCore` (`b3bFieldLookupAdd_support`, `b3bSignedField_support`, `b3bPointSquare_support`,
`b3bXNegate_support`). -/
theorem b3abCoordinate_support (start : Nat) :
    straightWires (b3aCoordinateProgram start).2 ⊆ b3bCore := by
  have ha : List.range' 263 256 ⊆ b3bCore := by
    intro w hw
    simp only [List.mem_range'_1] at hw
    rw [mem_b3bCore]
    omega
  have hf field cursor := b3bFieldLookupAdd_support field _ ha (by simp) cursor
  unfold b3aCoordinateProgram
  apply sequenceProgram_support
  intro seg hseg cursor
  simp only [b3aCoordinateSegments, List.mem_cons, List.mem_nil_iff, or_false] at hseg
  rcases hseg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hf _ _
  · exact b3bSignedField_support _ _
  · exact (b3abHost_support (zeroDivisionProgram 32768 cursor)
      (zeroDivisionProgram_support_b3a 32768 cursor)).trans b3ab_range837_core
  · exact b3bPointSquare_support _ _
  · exact hf _ _
  · exact (b3abHost_support (zeroMultiplicationProgram 32768 cursor)
      (zeroMultiplicationProgram_support_b3a 32768 cursor)).trans b3ab_range837_core
  · exact b3bXNegate_support _ _
  · exact hf _ _
  · exact b3bSignedField_support _ _

attribute [local irreducible] b3aCoordinateProgram

/-- **A B3a window avoids 838.** B3a's row window at any rows, with its signed-address surround and bank
relabeling, uses only `b3bSupport`. -/
theorem b3abRowWindow_support (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    straightWires ((b3aRowWindow ρ).program start) ⊆ b3bSupport := by
  simp only [b3aRowWindow, closedWindow, straightWires_shift, straightWires_relabel,
    b3aRowWindowPrepared, surroundCompiled_support, List.map_append, List.append_subset]
  refine ⟨⟨b3bSignedAddress_support, ?_⟩, b3bSignedAddress_support⟩
  simp only [reindexCompiled_support]
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact b3bCore_relocated v (b3abCoordinate_support 0 hv)

/-- **A B3a addition lies in the 853 labels**: B3a's bound (`resetWires`, no 837) and the bound above (no 838). -/
theorem b3abAddWindow_support (W : A3AddWindow) (start : Nat) :
    straightWires ((b3aAddWindow W).program start) ⊆ b3abSupport := by
  intro w hw
  exact b3ab_inter w (b3aAddWindow_support_static W start hw) (b3abRowWindow_support W.rows start hw)

/-! ## Both B3a axes inside the 853 labels -/

theorem b3abBank_support : a3BankWires.toList ⊆ b3abSupport := by
  intro w hw
  rw [a3BankWires_toList, List.mem_reverse, List.mem_range'_1] at hw
  rw [mem_b3abSupport]
  omega

theorem b3abWindows_support (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ b3aLeftAdditions ++ b3aRightAxisWindows, ∀ s h,
      ((w.program s).instantiate read h).wires ⊆ b3abSupport := by
  intro w hw s h
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
    exact (straight_instantiate_support _ read h).trans (b3abAddWindow_support W s)
  · obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem w hw
    exact offsetWindow_support _ _ _ _ read b3abSupport b3abBank_support s h
      (fun h' => (straight_instantiate_support _ read h').trans (b3abAddWindow_support W s))

/-- **B3a's left axis avoids 837 and 838**, at every cursor, prior and history. -/
theorem b3abLeftAxis_support (read : ConstantBit 983040 → Bool) (start : Nat) (prior : List (Fin start))
    (history : Fin start → Bool) :
    ((outerAxis a3BankWires b3aLeftAdditions start prior).instantiate read history).wires ⊆ b3abSupport :=
  outerAxis_support _ _ b3abSupport read b3abBank_support
    (fun w hw => b3abWindows_support read w (List.mem_append_left _ hw)) _ _ _

/-- **B3a's right axis avoids 837 and 838**, at every cursor, prior and history. -/
theorem b3abRightAxis_support (read : ConstantBit 983040 → Bool) (start : Nat) (prior : List (Fin start))
    (history : Fin start → Bool) :
    ((outerAxis a3BankWires b3aRightAxisWindows start prior).instantiate read history).wires ⊆ b3abSupport :=
  outerAxis_support _ _ b3abSupport read b3abBank_support
    (fun w hw => b3abWindows_support read w (List.mem_append_right _ hw)) _ _ _

/-! ## Cursor-free instruments and slots -/

/-- B3a's 16 left additions are closed windows: their instrument depends neither on the cursor nor on the history. -/
theorem b3ab_leftWindows_run (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ b3aLeftAdditions, ∀ (s s' : Nat) (h : Fin s → Bool) (h' : Fin s' → Bool),
      ((w.program s').instantiate read h').run = ((w.program s).instantiate read h).run := by
  intro w hw s s' h h'
  obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
  exact b3b_closedWindow_run _ read s s' h h'

/-- B3a's 13 right additions are closed windows followed by literal offset gates. -/
theorem b3ab_rightWindows_run (read : ConstantBit 983040 → Bool) :
    ∀ w ∈ b3aRightAxisWindows, ∀ (s s' : Nat) (h : Fin s → Bool) (h' : Fin s' → Bool),
      ((w.program s').instantiate read h').run = ((w.program s).instantiate read h).run := by
  intro w hw s s' h h'
  obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem w hw
  exact b3b_offsetWindow_run _ _ _ _ read (fun s s' h h' => b3b_closedWindow_run _ read s s' h h') s s' h h'

/-- **Window-slot invariance** for B3a's 29 windows (the premise of `b3b_outerAxis_slots`, R41 review note 3). -/
theorem b3ab_windows_slots :
    ∀ w ∈ b3aLeftAdditions ++ b3aRightAxisWindows, ∀ s s', (w.program s').gateSlots = (w.program s).gateSlots := by
  intro w hw s s'
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨W, rfl⟩ := b3aLeftAdditions_mem w hw
    rw [b3aAddWindow_slots W s' 0, b3aAddWindow_slots W s 0]
  · obtain ⟨k, W, rfl⟩ := b3aRightAxisWindows_mem w hw
    rw [offsetWindow_slots, offsetWindow_slots, b3aAddWindow_slots W s' 0, b3aAddWindow_slots W s 0]

end ShorECDLP.Paper2607_13816.ChallengeMigration
