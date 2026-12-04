import ShorECDLP.Submission.«2607_13816».Challenge.B1Table
import ShorECDLP.Submission.«2607_13816».Challenge.B1Axis

/-!
# B1.3: the basis maps of B1's windows

`B1Table.lean` gives B1's programs. This file gives their basis maps and the four facts that
B1.5 needs to instantiate `selectedSourceTwoAxesOf_basis_mass` (`B1Axis.lean`):

- **Coherence.** `b1OddSource Q w` coherently implements `b1WindowState Q w` on
  `BatchedPointReady` (`b1OddSource_coherent`), and `b1FirstSource` implements the direct load
  `b1FirstWindowState` on `FirstWindowInput` (`b1FirstSource_coherent_input`). Neither needs
  `Q ≠ 0`, `order • Q = 0` or a non-exceptional input: the coordinate program is a valid basis
  map on every `PointLookupValid` state (review N3 of `notes/review-B1.0.md`).
- **Validity without R0's ∃P clause.** `V_B1 = BatchedPointReady` survives bank writes
  (`batchedPointReady_bankStable`), every window (`b1WindowState_ready`) and the first window
  (`b1FirstWindowState_ready`). B1's window applies `fig14EncodedEquiv` to an exceptional
  encoding too, so R0's `BatchedWindowValid` (which asks for a curve point) is not kept.
- **The bank.** `b1WindowState` changes only the X and Y registers (`b1WindowState_frame`), so
  `BankPreserving BatchedPointReady (b1WindowState Q)` holds (`b1WindowState_bankPreserving`).
- **Exactness off the event.** On a point input `P ∉ fig14ExceptionalPoints C`, where `C` is the
  signed addend `windowDigitPoint Q w (windowRawDigit 0 s)`, B1's window is R0's window
  (`b1WindowState_eq_actual`) and adds `C` (`b1WindowState_digit`), by
  `fig14EncodedEquiv_nonexceptional`. The step forms for B1.5's `WalkAgrees` are
  `b1_window_assigned_clear` and `b1_windowStep_eq_actual`.

`b1SourcesTwoAxes_basis_mass` discharges every hypothesis of
`selectedSourceTwoAxesOf_basis_mass` for B1's sources; it is the non-vacuity check.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Classical Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
noncomputable section
local instance : Fact (Nat.Prime ShorECDLP.p) := ⟨p_prime⟩

/-! ## Basis maps -/

/-- The coordinate program's basis map at window `w` (`signedLookupCoordinateState`). -/
def b1CoordinateState (Q : Point) (w : OddWindow) : BasisState → BasisState :=
  signedLookupCoordinateState (fun a => fieldValue (windowPoint Q w a) .x)
    (fun a => fieldValue (windowPoint Q w a) .y)

/-- The coordinate map inside the signed-address surround. -/
def b1PreparedState (Q : Point) (w : OddWindow) (s : BasisState) : BasisState :=
  batchPrepareState (b1CoordinateState Q w (batchPrepareState s))

/-- B1's addition window on basis states: R0's `actualBatchedWindowState` with the coordinate
map in place of R0's corrected four-segment map. -/
def b1WindowState (Q : Point) (w : OddWindow) (s : BasisState) : BasisState :=
  relabelBasis (windowAddressPerm 855 (by decide))
    (b1PreparedState Q w (relabelBasis (windowAddressPerm 855 (by decide)).symm s))

/-- B1's first window on basis states: the direct load of the Q-free table. -/
def b1FirstWindowState (s : BasisState) : BasisState :=
  pointWrite (firstWindowTable 0 ((2^(16*15)) • G) (tableAddressValue (List.range' 855 16) s)) s

theorem windowAddressPerm_855_symm :
    (windowAddressPerm 855 (by decide)).symm = windowAddressPerm 855 (by decide) := rfl

/-! ## Validity: `BatchedPointReady`, without R0's ∃P clause -/

theorem batchedPointReady_bankStable : BankStable BatchedPointReady := by
  intro s hs w hw b
  have hw' : 855 ≤ w ∧ w < 871 := by simpa [streamAddress, List.mem_range'_1] using hw
  have hcore (v : Wire) (hv : v < 839) : (s[w ↦ b]) v = s v := by
    simp only [upd]
    rw [if_neg (by dsimp only [Wire] at *; omega)]
  have hx : wireValues (List.range' 263 256) (s[w ↦ b]) = wireValues (List.range' 263 256) s := by
    apply List.map_congr_left
    intro v hv
    exact hcore v (by simp only [List.mem_range'_1] at hv; dsimp only [Wire] at *; omega)
  have hy : wireValues (List.range' 580 256) (s[w ↦ b]) = wireValues (List.range' 580 256) s := by
    apply List.map_congr_left
    intro v hv
    exact hcore v (by simp only [List.mem_range'_1] at hv; dsimp only [Wire] at *; omega)
  obtain ⟨⟨⟨hclean, hzero, hxbound, hybound⟩, hq⟩, hworkspace⟩ := hs
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro v hv
    rw [hcore v (by simp only [List.mem_append, List.mem_range'_1] at hv; dsimp only [Wire] at *; omega)]
    exact hclean v hv
  · rw [hcore 837 (by decide)]; exact hzero
  · rw [hx]; exact hxbound
  · rw [hy]; exact hybound
  · rw [hcore 836 (by decide)]; exact hq
  · intro v hv
    have hv' : 1024 ≤ v := by
      simp only [batchWorkspace, List.mem_append, List.mem_range'_1] at hv; dsimp only [Wire] at *; omega
    have hne : v ≠ w := by dsimp only [Wire] at *; omega
    simpa only [upd, if_neg hne] using hworkspace v hv

theorem b1CoordinateState_ready (Q : Point) (w : OddWindow) (s : BasisState)
    (hs : BatchedPointReady s) : BatchedPointReady (b1CoordinateState Q w s) :=
  signedLookupCoordinateState_batchedReady _ _ s hs

theorem b1PreparedState_ready (Q : Point) (w : OddWindow) (s : BasisState)
    (hs : BatchedPointReady s) : BatchedPointReady (b1PreparedState Q w s) :=
  batchPrepareState_ready _ (b1CoordinateState_ready Q w _ (batchPrepareState_ready s hs))

/-- B1's window keeps `BatchedPointReady` on every valid input, exceptional ones included. -/
theorem b1WindowState_ready (Q : Point) (w : OddWindow) (s : BasisState)
    (hs : BatchedPointReady s) : BatchedPointReady (b1WindowState Q w s) := by
  have h := actualWindow_pullback_ready _
    (b1PreparedState_ready Q w _ (actualWindow_pullback_ready s hs))
  rwa [windowAddressPerm_855_symm] at h

theorem b1FirstWindowState_ready (s : BasisState) (hs : FirstWindowInput s) :
    BatchedPointReady (b1FirstWindowState s) :=
  pointWrite_batchedReady _ s (firstWindowInput_ready s hs)

/-! ## The frame: only the X and Y registers change -/

private theorem b1_prepare_local (t t' : BasisState) (w : Wire) (h : t w = t' w)
    (h836 : t 836 = t' 836) (h854 : t 854 = t' 854) :
    batchPrepareState t w = batchPrepareState t' w := by
  simp only [batchPrepareState, signedAddressState, tableXorState, h, h836, h854]

theorem b1PreparedState_frame (Q : Point) (w : OddWindow) (s : BasisState)
    (hs : BatchedPointReady s) (v : Wire) (hx : v ∉ List.range' 263 256)
    (hy : v ∉ List.range' 580 256) : b1PreparedState Q w s v = s v := by
  have hv := batchPrepareState_ready s hs
  have hc (u : Wire) (hux : u ∉ List.range' 263 256) (huy : u ∉ List.range' 580 256) :
      b1CoordinateState Q w (batchPrepareState s) u = batchPrepareState s u :=
    signedLookupCoordinateState_frame _ _ _ hv.1 u hux huy
  unfold b1PreparedState
  rw [b1_prepare_local _ (batchPrepareState s) v (hc v hx hy)
      (hc 836 (by simp only [List.mem_range'_1]; omega) (by simp only [List.mem_range'_1]; omega))
      (hc 854 (by simp only [List.mem_range'_1]; omega) (by simp only [List.mem_range'_1]; omega)),
    batchPrepareState_involution]

private theorem b1_perm_preimage (v : Wire) (S : List Wire) (hS : ∀ u ∈ S, u < 839)
    (hv : v ∉ S) : (windowAddressPerm 855 (by decide)).symm v ∉ S := by
  intro hm
  apply hv
  have h := windowAddressPerm_core 855 (by decide) _ (hS _ hm)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact hm

/-- B1's window changes only the X and Y registers, on every valid input. -/
theorem b1WindowState_frame (Q : Point) (w : OddWindow) (s : BasisState)
    (hs : BatchedPointReady s) (v : Wire) (hx : v ∉ List.range' 263 256)
    (hy : v ∉ List.range' 580 256) : b1WindowState Q w s v = s v := by
  have hb := b1PreparedState_frame Q w _ (actualWindow_pullback_ready s hs) _
    (b1_perm_preimage v _ (fun u hu => by
      simp only [List.mem_range'_1] at hu; dsimp only [Wire] at *; omega) hx)
    (b1_perm_preimage v _ (fun u hu => by
      simp only [List.mem_range'_1] at hu; dsimp only [Wire] at *; omega) hy)
  show b1PreparedState Q w (relabelBasis (windowAddressPerm 855 (by decide)).symm s)
    ((windowAddressPerm 855 (by decide)).symm v) = s v
  rw [hb]
  show s ((windowAddressPerm 855 (by decide)).symm.symm ((windowAddressPerm 855 (by decide)).symm v)) = s v
  rw [Equiv.symm_symm, Equiv.apply_symm_apply]

theorem b1WindowState_bankPreserving (Q : Point) :
    BankPreserving BatchedPointReady (b1WindowState Q) where
  valid w s hs := b1WindowState_ready Q w s hs
  bank w s hs v hv := by
    have hv' : 855 ≤ v ∧ v < 871 := by simpa [streamAddress, List.mem_range'_1] using hv
    exact b1WindowState_frame Q w s hs v
      (by simp only [List.mem_range'_1]; dsimp only [Wire] at *; omega)
      (by simp only [List.mem_range'_1]; dsimp only [Wire] at *; omega)

theorem b1FirstWindowState_bank (t : BasisState) (_ : FirstWindowInput t) (v : Wire)
    (hv : v ∈ streamAddress) : b1FirstWindowState t v = t v := by
  have hp := (show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv
  simp only [b1FirstWindowState, pointWrite, if_neg hp]

/-! ## Coherence -/

private theorem b1_restrict {a : AdaptiveCircuit} {v : State →ₗ[ℂ] State}
    {P R : BasisState → Prop} (h : CoherentlyImplementsOn a v R) (hp : ∀ s, P s → R s) :
    CoherentlyImplementsOn a v P := by
  obtain ⟨cs, hc, hm⟩ := h
  exact ⟨cs, hc.imp (fun _ _ hb s hs => hb s (hp s hs)), hm⟩

theorem b1BatchPrepare_coherent : CoherentlyImplementsOn
    (.unitary (signedAddressCircuit 836 854 pointLookupAddress) .done)
    (Finsupp.lmapDomain ℂ ℂ batchPrepareState) BatchedPointReady := by
  have h := CoherentlyImplementsOn.unitary (signedAddressCircuit 836 854 pointLookupAddress)
    BatchedPointReady
  apply h.congrIdeal
  intro s _
  simpa only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ket, batchPrepareState] using
    signedAddressCircuit_ket 836 854 pointLookupAddress (by decide) (by decide) (by decide) s

theorem b1WindowPreparedSource_coherent (Q : Point) (w : OddWindow) :
    CoherentlyImplementsOn (b1WindowPreparedSource Q w)
      (Finsupp.lmapDomain ℂ ℂ (b1PreparedState Q w)) BatchedPointReady := by
  have hcoord : CoherentlyImplementsOn
      (signedLookupCoordinateProgram (fun l => fieldValue (windowPoint Q w l) .x)
        (fun l => fieldValue (windowPoint Q w l) .y))
      (Finsupp.lmapDomain ℂ ℂ (b1CoordinateState Q w)) BatchedPointReady :=
    b1_restrict (signedLookupCoordinateProgram_coherent _ _) (fun s hs => hs.1)
  have hc := composeCoherent hcoord b1BatchPrepare_coherent (b1CoordinateState_ready Q w)
  exact composeCoherent (f := batchPrepareState)
    (g := fun s => batchPrepareState (b1CoordinateState Q w s))
    b1BatchPrepare_coherent hc batchPrepareState_ready

/-- B1's addition source implements `b1WindowState` on every `BatchedPointReady` input. -/
theorem b1OddSource_coherent (Q : Point) (w : OddWindow) :
    CoherentlyImplementsOn (b1OddSource Q w)
      (Finsupp.lmapDomain ℂ ℂ (b1WindowState Q w)) BatchedPointReady := by
  have h := (b1WindowPreparedSource_coherent Q w).relabel (windowAddressPerm 855 (by decide))
  have hr : CoherentlyImplementsOn (b1OddSource Q w)
      ((relabelState (windowAddressPerm 855 (by decide))).comp
        ((Finsupp.lmapDomain ℂ ℂ (b1PreparedState Q w)).comp
          (relabelState (windowAddressPerm 855 (by decide)).symm))) BatchedPointReady := by
    obtain ⟨cs, hc, hm⟩ := h
    exact ⟨cs, hc.imp (fun _ _ hb s hs => hb s (actualWindow_pullback_ready s hs)), hm⟩
  apply hr.congrIdeal
  intro s _
  simp [b1WindowState, LinearMap.comp_apply, relabelState, ket]

theorem b1Window_coherent (Q : Point) (hQ : order • Q = 0) (w : OddWindow) (start : Nat)
    (history : Fin start → Bool) :
    CoherentlyImplementsOn
      (((b1Window w).program start).instantiate (readConstant b1CoefficientAt Q) history)
      (Finsupp.lmapDomain ℂ ℂ (b1WindowState Q w)) BatchedPointReady := by
  have h := b1OddSource_coherent Q w
  unfold CoherentlyImplementsOn at h ⊢
  rw [b1Window_run w start Q hQ history]
  exact h

theorem b1FirstSource_coherent_input :
    CoherentlyImplementsOn b1FirstSource (Finsupp.lmapDomain ℂ ℂ b1FirstWindowState)
      FirstWindowInput := by
  obtain ⟨cs, ha, hm⟩ := physicalPointLookup_coherent (firstWindowTable 0 ((2^(16*15)) • G))
  exact ⟨cs, ha.imp (fun _ _ hb s hs => hb s (firstWindowInput_lookup s hs)), hm⟩

theorem b1FirstWindow_coherent (Q : Point) (hQ : order • Q = 0) (start : Nat)
    (history : Fin start → Bool) :
    CoherentlyImplementsOn
      ((actualFirstWindow.program start).instantiate (readConstant b1CoefficientAt Q) history)
      (Finsupp.lmapDomain ℂ ℂ b1FirstWindowState) FirstWindowInput := by
  have h := b1FirstSource_coherent_input
  unfold CoherentlyImplementsOn at h ⊢
  rw [b1FirstWindow_run start Q hQ history]
  exact h

/-! ## Exactness off the exceptional event -/

theorem fig14ExceptionalPoints_neg_mem (C P : Point) :
    -P ∈ fig14ExceptionalPoints C ↔ P ∈ fig14ExceptionalPoints (-C) := by
  simp only [fig14ExceptionalPoints, Finset.mem_insert, Finset.mem_singleton, neg_neg,
    neg_add_rev, neg_eq_iff_eq_neg]
  tauto

/-- A valid state with point coordinates, equal to `s` off the point word, is a point write. -/
theorem eq_pointWrite_of_coordinates (t s : BasisState) (P : Point)
    (ht : Secp256k1ZeroAllowedInputValid t) (hP : pointStateCoordinates t = fig14PointEncoding P)
    (hf : ∀ v, v ∉ pointLogicalWires → t v = s v) : t = pointWrite P s := by
  funext v
  by_cases hv : v ∈ pointLogicalWires
  · have hw : wireValues pointLogicalWires t = wireValues pointLogicalWires (pointWrite P s) := by
      rw [pointStateCoordinates_word t ht, hP, pointWrite_word]
    exact List.map_inj_left.mp hw v hv
  · rw [pointWrite_frame P s v hv]
    exact hf v hv

/-- The coordinate map adds the signed addend to every non-exceptional point
(`fig14EncodedEquiv_nonexceptional`). -/
theorem b1CoordinateState_finite (Q : Point) (w : OddWindow) (s : BasisState)
    (hs : PointLookupValid s) {x y : Fp} (hC : curve.toAffine.Nonsingular x y)
    (hr : windowPoint Q w (tableAddressValue pointLookupAddress s) = .some hC)
    (P : Point) (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (if s 854 then .some hC else -(.some hC))) :
    b1CoordinateState Q w s = pointWrite (P + if s 854 then .some hC else -(.some hC)) s := by
  let xs := fun a => fieldValue (windowPoint Q w a) .x
  let ys := fun a => fieldValue (windowPoint Q w a) .y
  have hx : xs (tableAddressValue pointLookupAddress s) = x.val := by
    simp [xs, hr, fieldValue, pointCoordinates]
  have hy : ys (tableAddressValue pointLookupAddress s) = y.val := by
    simp [ys, hr, fieldValue, pointCoordinates]
  have hyv : signedPointTableValue ys s = (if s 854 then y else -y).val := by
    unfold signedPointTableValue
    rw [hy]
    cases s 854 <;> simp [ZMod.neg_val']
  have hd : pointStateCoordinates (b1CoordinateState Q w s) =
      fig14EncodedEquiv x (if s 854 then y else -y) (fig14PointEncoding P) := by
    change pointStateCoordinates (signedLookupCoordinateState xs ys s) = _
    rw [signedLookupCoordinateState_eq xs ys s hs, hx, hyv,
      fig14CoordinateState_encoded x (if s 854 then y else -y) s hs.1 hs.2, hP]
  have he : fig14EncodedEquiv x (if s 854 then y else -y) (fig14PointEncoding P) =
      fig14PointEncoding (P + if s 854 then .some hC else -(.some hC)) := by
    cases hsg : s 854
    · simp only [hsg, Bool.false_eq_true, if_false] at hout ⊢
      have hout' : -P ∉ fig14ExceptionalPoints (.some hC) := by
        rw [fig14ExceptionalPoints_neg_mem]
        exact hout
      have h1 := fig14EncodedEquiv_negY x y (fig14PointEncoding P)
      rw [← fig14PointEncoding_neg, fig14EncodedEquiv_nonexceptional hC (-P) hout'] at h1
      have h2 := congrArg encodedNegY h1
      rw [encodedNegY_involution, ← fig14PointEncoding_neg] at h2
      rw [h2, neg_add, neg_neg]
    · simp only [hsg, if_true] at hout ⊢
      exact fig14EncodedEquiv_nonexceptional hC P hout
  apply eq_pointWrite_of_coordinates _ s _ (signedLookupCoordinateState_ready xs ys s hs).1
    (hd.trans he)
  intro v hv
  exact signedLookupCoordinateState_frame xs ys s hs v
    (fun h => hv (List.mem_append_left _ h))
    (fun h => hv (List.mem_append_right _ (List.mem_append_left _ h)))

theorem b1PreparedState_finite (Q : Point) (w : OddWindow) (u : BasisState)
    (hu : BatchedPointReady u) {x y : Fp} (hC : curve.toAffine.Nonsingular x y)
    (hr : windowPoint Q w (tableAddressValue pointLookupAddress (batchPrepareState u)) = .some hC)
    (P : Point) (hP : pointStateCoordinates u = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (if u 854 then .some hC else -(.some hC))) :
    b1PreparedState Q w u = pointWrite (P + if u 854 then .some hC else -(.some hC)) u := by
  have h854 : batchPrepareState u 854 = u 854 := batchPrepareState_frame u 854 (by decide)
  have hv := batchPrepareState_ready u hu
  unfold b1PreparedState
  rw [b1CoordinateState_finite Q w _ hv.1 hC hr P ((batchPrepareState_coordinates u).trans hP)
      (by rw [h854]; exact hout), batchPrepareState_pointWrite, batchPrepareState_involution, h854]

private theorem b1_point_bank_bound (w : Wire) (hw : w ∈ pointLogicalWires) : w < 839 := by
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

private theorem b1_relabel_pointWrite (P : Point) (s : BasisState) :
    relabelBasis (windowAddressPerm 855 (by decide))
      (pointWrite P (relabelBasis (windowAddressPerm 855 (by decide)).symm s)) = pointWrite P s := by
  funext w
  by_cases hw : w ∈ pointLogicalWires
  · have he := windowAddressPerm_core 855 (by decide) w (b1_point_bank_bound w hw)
    simp [relabelBasis, windowAddressPerm_855_symm, he, pointWrite, hw]
  · have hn : (windowAddressPerm 855 (by decide)).symm w ∉ pointLogicalWires := by
      intro h
      have he := windowAddressPerm_core 855 (by decide) _ (b1_point_bank_bound _ h)
      rw [Equiv.apply_symm_apply] at he
      exact hw (he ▸ h)
    simp [relabelBasis, pointWrite, hw, hn]

private theorem b1_relabel_coordinates (s : BasisState) :
    pointStateCoordinates (relabelBasis (windowAddressPerm 855 (by decide)).symm s) =
      pointStateCoordinates s := by
  have he (bits : List Wire) (hb : ∀ w ∈ bits, w < 839) :
      wireValues bits (relabelBasis (windowAddressPerm 855 (by decide)).symm s) = wireValues bits s := by
    apply List.map_congr_left
    intro w hw
    simp only [relabelBasis, Equiv.symm_symm, windowAddressPerm_core 855 (by decide) w (hb w hw)]
  have hx := he (List.range' 263 256) (by
    intro w hw; simp only [List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
  have hy := he (List.range' 580 256) (by
    intro w hw; simp only [List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
  simp only [pointStateCoordinates, hx, hy, relabelBasis, Equiv.symm_symm,
    windowAddressPerm_core 855 (by decide) 838 (by decide)]

/-- On a non-exceptional point input, B1's window adds R0's selected signed addend. -/
theorem b1WindowState_selected (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (w : OddWindow)
    (s : BasisState) (hs : BatchedPointReady s) (P : Point)
    (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints
      (if s 870 then windowPoint Q w (signedTableAddress 32768 (windowRawDigit 0 s))
        else -windowPoint Q w (signedTableAddress 32768 (windowRawDigit 0 s)))) :
    b1WindowState Q w s = pointWrite
      (P + if s 870 then windowPoint Q w (signedTableAddress 32768 (windowRawDigit 0 s))
        else -windowPoint Q w (signedTableAddress 32768 (windowRawDigit 0 s))) s := by
  have hu := actualWindow_pullback_ready s hs
  have ha := actualWindow_selected_address s hs
  have h854 : relabelBasis (windowAddressPerm 855 (by decide)).symm s 854 = s 870 := by
    simp only [relabelBasis, Equiv.symm_symm]
    exact congrArg s (windowAddressPerm_address 855 (by decide) 15 (by decide))
  cases he : windowPoint Q w (signedTableAddress 32768 (windowRawDigit 0 s)) with
  | zero => exact False.elim (windowPoint_ne_zero Q hQ hn w _ he)
  | some hC =>
    rw [he] at hout
    unfold b1WindowState
    rw [b1PreparedState_finite Q w _ hu hC (by rw [ha]; exact he) P
        ((b1_relabel_coordinates s).trans hP) (by rw [h854]; exact hout), h854,
      b1_relabel_pointWrite]

/-- Off the exceptional set of its addend, B1's window adds the window digit point, exactly as
R0's window does (`actual_window_digit`). -/
theorem b1WindowState_digit (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (w : OddWindow)
    (s : BasisState) (hs : BatchedPointReady s) (P : Point)
    (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (windowDigitPoint Q w (windowRawDigit 0 s))) :
    b1WindowState Q w s = pointWrite (P + windowDigitPoint Q w (windowRawDigit 0 s)) s := by
  have hsel := actualBatchedWindowState_selected Q hQ hn w s hs P hP
  have hdig := actual_window_digit Q hQ hn w s hs P hP
  have hc : (if s 870 then windowPoint Q w (signedTableAddress 32768 (windowRawDigit 0 s))
      else -windowPoint Q w (signedTableAddress 32768 (windowRawDigit 0 s))) =
      windowDigitPoint Q w (windowRawDigit 0 s) :=
    add_left_cancel (pointWrite_injective s (hsel.symm.trans hdig))
  rw [← hc] at hout ⊢
  exact b1WindowState_selected Q hQ hn w s hs P hP hout

/-- B1.3 (i): off the exceptional event, B1's window is R0's window. -/
theorem b1WindowState_eq_actual (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (w : OddWindow)
    (s : BasisState) (hs : BatchedPointReady s) (P : Point)
    (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (windowDigitPoint Q w (windowRawDigit 0 s))) :
    b1WindowState Q w s = actualBatchedWindowState Q w s :=
  (b1WindowState_digit Q hQ hn w s hs P hP hout).trans (actual_window_digit Q hQ hn w s hs P hP).symm

/-- One B1 window step on a point-written state with a clean bank, off the event. -/
theorem b1_window_assigned_clear (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : OddWindow) (P : Point) (s : BasisState) (hs : FirstWindowInput s)
    (hz : Clean streamAddress s) (input : List Bool) (hi : input.length = 16)
    (hout : P ∉ fig14ExceptionalPoints (windowDigitPoint Q w (boolWordToNat input))) :
    windowStep (b1WindowState Q) w input (pointWrite P s) =
      pointWrite (P + windowDigitPoint Q w (boolWordToNat input)) s := by
  have hi' : input.length = streamAddress.length := hi.trans (by decide +kernel)
  have hv : BatchedPointReady (phaseWordState streamAddress input (pointWrite P s)) :=
    phaseWordState_preserves BatchedPointReady streamAddress batchedPointReady_bankStable
      input _ (pointWrite_batchedReady P s (firstWindowInput_ready s hs))
  have hc : Clean streamAddress (pointWrite P s) := by
    intro v hv
    have hp := (show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv
    simpa only [pointWrite, if_neg hp] using hz v hv
  have hd := assigned_window_digit input hi' (pointWrite P s)
  rw [windowStep, b1WindowState_digit Q hQ hn w _ hv P (assigned_point_coordinates input s P)
      (by rw [hd]; exact hout), hd,
    clear_assigned_point streamAddress input (pointWrite P s) hc (by decide +kernel),
    pointWrite_overwrite]

/-- The step form of B1.3 (i), for B1.5's `WalkAgrees`. -/
theorem b1_windowStep_eq_actual (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : OddWindow) (P : Point) (s : BasisState) (hs : FirstWindowInput s)
    (hz : Clean streamAddress s) (input : List Bool) (hi : input.length = 16)
    (hout : P ∉ fig14ExceptionalPoints (windowDigitPoint Q w (boolWordToNat input))) :
    windowStep (b1WindowState Q) w input (pointWrite P s) =
      windowStep (actualBatchedWindowState Q) w input (pointWrite P s) :=
  (b1_window_assigned_clear Q hQ hn w P s hs hz input hi hout).trans
    (windowStep_actual Q hQ hn w P s hs hz input hi).symm

/-- The first step: B1's first window loads row `boolWordToNat input` of the Q-free table. -/
theorem b1_first_assigned_clear (s : BasisState) (hz : Clean streamAddress s)
    (input : List Bool) (hi : input.length = 16) :
    mapStep b1FirstWindowState input s =
      pointWrite (firstWindowTable 0 ((2^(16*15)) • G) (boolWordToNat input)) s := by
  have hi' : input.length = streamAddress.length := hi.trans (by decide +kernel)
  have ha : tableAddressValue (List.range' 855 16) (phaseWordState streamAddress input s) =
      boolWordToNat input := by
    have word := phaseWordState_word streamAddress (by decide +kernel) input hi' s
    change boolWordToNat (wireValues streamAddress (phaseWordState streamAddress input s)) = _
    rw [word]
  rw [mapStep, b1FirstWindowState, ha,
    clear_assigned_point streamAddress input s hz (by decide +kernel)]

/-! ## Non-vacuity of the agreement -/

/-- Every addend leaves one of `0•G, …, 4•G` outside its exceptional set (it has at most four
points, and `G` has order `order > 4`). -/
theorem exists_nonexceptional_multiple (C : Point) :
    ∃ k : Nat, k < 5 ∧ k • G ∉ fig14ExceptionalPoints C := by
  classical
  by_contra h
  push_neg at h
  have hinj : Set.InjOn (fun k : Nat => k • G) ↑(Finset.range 5) := by
    intro a ha b hb hab
    have hlt : ∀ c ∈ (↑(Finset.range 5) : Set Nat), c ∈ Set.Iio (addOrderOf G) := by
      intro c hc
      simp only [Finset.coe_range, Set.mem_Iio] at hc ⊢
      rw [generator_order]
      exact lt_of_lt_of_le hc (by decide)
    exact nsmul_injOn_Iio_addOrderOf (hlt a ha) (hlt b hb) hab
  have hsub : (Finset.range 5).image (fun k : Nat => k • G) ⊆ fig14ExceptionalPoints C := by
    intro P hP
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hP
    exact h k (Finset.mem_range.mp hk)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
  have := fig14ExceptionalPoints_card_le C
  omega

/-- The hypotheses of `b1_windowStep_eq_actual` are satisfiable for every key, window and
input word, on R0's start state. -/
theorem b1_windowStep_eq_actual_nonvacuous (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : OddWindow) (input : List Bool) (hi : input.length = 16) :
    ∃ P : Point, P ∉ fig14ExceptionalPoints (windowDigitPoint Q w (boolWordToNat input)) ∧
      windowStep (b1WindowState Q) w input (pointWrite P (zeroBasisState[836 ↦ true])) =
        windowStep (actualBatchedWindowState Q) w input (pointWrite P (zeroBasisState[836 ↦ true])) := by
  obtain ⟨k, _, hk⟩ := exists_nonexceptional_multiple (windowDigitPoint Q w (boolWordToNat input))
  refine ⟨k • G, hk, b1_windowStep_eq_actual Q hQ hn w _ _ firstWindowInput_start ?_ input hi hk⟩
  intro v hv
  have hb : 855 ≤ v ∧ v < 871 := by simpa [streamAddress, List.mem_range'_1] using hv
  simp [upd, zeroBasisState, show v ≠ 836 by dsimp only [Wire] at *; omega]

/-! ## The deferred round form for B1's sources (non-vacuity check) -/

/-- Every hypothesis of `selectedSourceTwoAxesOf_basis_mass` holds for B1's sources, for every
`Q`: the B1 two-axis program has the Born mass of `twoAxesBasisState` along each output path. -/
theorem b1SourcesTwoAxes_basis_mass (Q : Point) (left right : List OddWindow)
    (terminal : List Bool → List Bool → Instrument) :
    (selectedSourceTwoAxes b1FirstSource (b1OddSource Q) left right terminal).bornMass
      (ket (zeroBasisState[836 ↦ true])) =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths left).map (fun lp =>
          ((windowOutputPaths right).map (fun rp =>
            (terminal ((lp.map Prod.snd).flatten.reverse ++ firstOut.reverse)
              (rp.map Prod.snd).flatten.reverse).bornMass
                (twoAxesBasisState b1FirstWindowState (b1WindowState Q)
                  firstOut lp rp (zeroBasisState[836 ↦ true])))).sum)).sum)).sum :=
  selectedSourceTwoAxesOf_basis_mass firstWindowInput_bankStable batchedPointReady_bankStable
    b1FirstWindowState_ready b1FirstWindowState_bank (b1WindowState_bankPreserving Q) _
    b1FirstSource_coherent_input _ left right (fun w _ => b1OddSource_coherent Q w) terminal _
    firstWindowInput_start
    (by
      intro v hv
      have hb : 855 ≤ v ∧ v < 871 := by simpa [streamAddress, List.mem_range'_1] using hv
      simp [upd, zeroBasisState, show v ≠ 836 by dsimp only [Wire] at *; omega])

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
