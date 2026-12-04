import ShorECDLP.Submission.«2607_13816».Challenge.B3aSupport
import ShorECDLP.Submission.«2607_13816».Challenge.B3aAgree
import ShorECDLP.Submission.«2607_13816».Challenge.O3bProgram
import ShorECDLP.Submission.«2607_13816».Challenge.B1Window

/-!
# B3a, part 3: the hosted coordinate program and the B3a addition window

B3a (`research/notes/B3a.md`) changes one thing in each O3b addition window: the zero-allowed division and
the zero-allowed multiplication of `coordinateSegments` are hosted on `ctrl` 836,

    b3aHost W = X 836 ; relabelStraight (swap 836 837) W ; X 836      (`surroundCompiled`)

Everything else is R34's (`Challenge/Coordinate.lean`, `Challenge/O3bProgram.lean`).

- `b3aCoordinateProgram`, `b3aRowWindow`, `b3aAddWindow`: the new programs.
- `b3aCoordinateProgram_run`, `b3aRowWindow_run`: under a window's table the new window runs as
  `b3aOddSource`, R34's `b1OddSource` with the two hosted sources (`hostCircuit 836 837 …`).
- `b3aCoordinateSources_agree`: the hosted coordinate sources agree branch by branch with R34's on every state
  supported on `PointLookupValid` (`Secp256k1ZeroAllowedInputValid` and `ctrl` 836 = 1). Each stage keeps
  `PointLookupValid` by its coherence and readiness lemmas (`Window/SignedCoordinate.lean`), and the two
  wrappers return the flag 837 clean on it (`zeroAllowedDivisionOutputState_frame`).
- `b3aOddSource_agree`: the new window source agrees with R34's on every state supported on
  `BatchedPointReady`, the validity R34's success proof carries through both axes (`b1OddSource_coherent`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

local instance : NeZero ShorECDLP.p := ⟨by decide⟩

attribute [local irreducible] divisionProgram multiplicationProgram squareSubtractProgram modularNegateProgram
  secp256k1InPlaceDivision secp256k1InPlaceMultiplication

/-! ## The hosted wrappers -/

/-- B3a's host: `X 836; W[836 ↔ 837]; X 836`. -/
def b3aHost {n start : Nat} (p : (count : Nat) × Straight n start (start+count)) :
    (count : Nat) × Straight n start (start+count) :=
  surroundCompiled ([Gate.X 836] : Circuit) ([Gate.X 836] : Circuit) (relabelCompiled (Equiv.swap 836 837) p)

def b3aZeroDivisionProgram (n start : Nat) : (count : Nat) × Straight n start (start+count) :=
  b3aHost (zeroDivisionProgram n start)

def b3aZeroMultiplicationProgram (n start : Nat) : (count : Nat) × Straight n start (start+count) :=
  b3aHost (zeroMultiplicationProgram n start)

theorem b3aHost_run {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (target : AdaptiveCircuit) (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (hp : compiledRun p read history = target.run) :
    compiledRun (b3aHost p) read history = (hostCircuit 836 837 target).run := by
  unfold b3aHost hostCircuit
  exact surroundCompiled_run _ _ _ _ read history (relabelCompiled_run _ _ _ read history hp)

theorem b3aZeroDivisionProgram_run (n start : Nat) (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    compiledRun (b3aZeroDivisionProgram n start) read history =
      (hostCircuit 836 837 secp256k1ZeroAllowedDivision).run :=
  b3aHost_run _ _ read history (zeroDivisionProgram_run n start read history)

theorem b3aZeroMultiplicationProgram_run (n start : Nat) (read : ConstantBit n → Bool)
    (history : Fin start → Bool) :
    compiledRun (b3aZeroMultiplicationProgram n start) read history =
      (hostCircuit 836 837 secp256k1ZeroAllowedMultiplication).run :=
  b3aHost_run _ _ read history (zeroMultiplicationProgram_run n start read history)

/-! ## The hosted coordinate program -/

def b3aCoordinateSegments : List (FixedSegment 32768) :=
  [fieldLookupAddProgram .negX (List.range' 263 256), signedFieldProgram .negY,
   b3aZeroDivisionProgram 32768, pointSquareProgram 32768,
   fieldLookupAddProgram .tripleX (List.range' 263 256), b3aZeroMultiplicationProgram 32768,
   xNegateProgram 32768, fieldLookupAddProgram .x (List.range' 263 256), signedFieldProgram .negY]

def b3aCoordinateProgram (start : Nat) : (count : Nat) × Straight 32768 start (start+count) :=
  sequenceProgram 32768 b3aCoordinateSegments start

/-- R34's coordinate sources (`coordinateSources`) with the two zero-allowed wrappers hosted on 836. -/
def b3aCoordinateSources (Q : Point) (w : OddWindow) : List AdaptiveCircuit :=
  [fig14LookupX (fun l => baseFieldValue (windowPoint Q w l) .negX),
   signedPointLookupY (fun l => baseFieldValue (windowPoint Q w l) .negY),
   hostCircuit 836 837 secp256k1ZeroAllowedDivision, fig14SquareSubtract,
   fig14LookupX (fun l => baseFieldValue (windowPoint Q w l) .tripleX),
   hostCircuit 836 837 secp256k1ZeroAllowedMultiplication, fig14Negate,
   fig14LookupX (fun l => baseFieldValue (windowPoint Q w l) .x),
   signedPointLookupY (fun l => baseFieldValue (windowPoint Q w l) .negY)]

attribute [local irreducible] zeroDivisionProgram zeroMultiplicationProgram

theorem b3aCoordinateProgram_run (w : OddWindow) (start : Nat) (Q : Point) (hQ : order • Q = 0)
    (history : Fin start → Bool) :
    compiledRun (b3aCoordinateProgram start) (readConstant (oddWindowCoefficients w) Q) history =
      (sequenceCircuit (b3aCoordinateSources Q w)).run := by
  unfold b3aCoordinateProgram
  apply sequenceProgram_run
  unfold b3aCoordinateSegments b3aCoordinateSources
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ (List.Forall₂.nil)))))))))
  · intro cursor h
    exact fig14LookupX_compiled w .negX cursor Q hQ h
  · intro cursor h
    exact signedFieldProgram_run w .negY cursor Q hQ h
  · intro cursor h
    exact b3aZeroDivisionProgram_run 32768 cursor _ h
  · intro cursor h
    exact pointSquareProgram_run 32768 cursor _ h
  · intro cursor h
    exact fig14LookupX_compiled w .tripleX cursor Q hQ h
  · intro cursor h
    exact b3aZeroMultiplicationProgram_run 32768 cursor _ h
  · intro cursor h
    exact xNegateProgram_run 32768 cursor _ h
  · intro cursor h
    exact fig14LookupX_compiled w .x cursor Q hQ h
  · intro cursor h
    exact signedFieldProgram_run w .negY cursor Q hQ h

/-! ## Agreement of the coordinate sources on `PointLookupValid` -/

theorem sequenceCircuit_agree (P : State → Prop) (news olds : List AdaptiveCircuit)
    (h : List.Forall₂ (fun a' a => BranchAgree P a'.run a.run ∧ BranchesPreserve P P a.run) news olds) :
    BranchAgree P (sequenceCircuit news).run (sequenceCircuit olds).run := by
  induction h with
  | nil => exact branchAgree_refl _ _
  | cons hab _ ih =>
    simp only [sequenceCircuit, AdaptiveCircuit.run_seq]
    exact hab.1.seq hab.2 ih

private theorem b3a_restrict {a : AdaptiveCircuit} {v : State →ₗ[ℂ] State}
    {P R : BasisState → Prop} (h : CoherentlyImplementsOn a v R) (hp : ∀ s, P s → R s) :
    CoherentlyImplementsOn a v P := by
  obtain ⟨cs, hc, hm⟩ := h
  exact ⟨cs, hc.imp (fun _ _ hb s hs => hb s (hp s hs)), hm⟩

private theorem b3a_pres {a : AdaptiveCircuit} {f : BasisState → BasisState}
    (h : CoherentlyImplementsOn a (Finsupp.lmapDomain ℂ ℂ f) PointLookupValid)
    (hf : ∀ s, PointLookupValid s → PointLookupValid (f s)) :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn PointLookupValid) a.run :=
  branchesPreserve_of_coherent h (fun ψ hψ => lmapDomain_supported hf ψ hψ)

private theorem b3a_field_lt (P : Point) (f : PointField)
    (hf : f = .negX ∨ f = .negY ∨ f = .tripleX ∨ f = .x) :
    baseFieldValue P f < ShorECDLP.p := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact ZMod.val_lt (-(pointCoordinates P).2.1)
  · exact ZMod.val_lt (-(pointCoordinates P).2.2)
  · exact ZMod.val_lt (3 * (pointCoordinates P).2.1)
  · exact ZMod.val_lt (pointCoordinates P).2.1

private theorem b3a_lookupX_pres (Q : Point) (w : OddWindow) (f : PointField)
    (hf : f = .negX ∨ f = .negY ∨ f = .tripleX ∨ f = .x) :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn PointLookupValid)
      (fig14LookupX (fun l => baseFieldValue (windowPoint Q w l) f)).run :=
  b3a_pres (fig14LookupX_coherent _ (fun _ => b3a_field_lt _ f hf))
    (fig14LookupXState_ready _ (fun _ => b3a_field_lt _ f hf))

private theorem b3a_lookupY_pres (Q : Point) (w : OddWindow) :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn PointLookupValid)
      (signedPointLookupY (fun l => baseFieldValue (windowPoint Q w l) .negY)).run :=
  b3a_pres (signedPointLookupY_coherent _ (fun _ => b3a_field_lt _ .negY (by simp)))
    (signedPointLookupYState_ready _ (fun _ => b3a_field_lt _ .negY (by simp)))

private theorem b3a_division_ready (s : BasisState) (hs : PointLookupValid s) :
    PointLookupValid (zeroAllowedDivisionOutputState s) := by
  refine ⟨fig14Division_ready s hs.1, ?_⟩
  rw [zeroAllowedDivisionOutputState_frame s hs.1]
  simpa using hs.2

private theorem b3a_multiplication_ready (s : BasisState) (hs : PointLookupValid s) :
    PointLookupValid (zeroAllowedMultiplicationOutputState s) := by
  refine ⟨fig14Multiplication_ready s hs.1, ?_⟩
  rw [zeroAllowedMultiplicationOutputState_frame s hs.1]
  simpa using hs.2

private theorem b3a_square_ready (s : BasisState) (hs : PointLookupValid s) :
    PointLookupValid (fig14SquareSubtractState s) :=
  ⟨fig14SquareSubtractState_ready s hs.1,
    ((fig14SquareSubtractState_correct s hs.1).2 836 (by decide +kernel)).trans hs.2⟩

private theorem b3a_negate_ready (s : BasisState) (hs : PointLookupValid s) :
    PointLookupValid (fig14NegateState s) :=
  ⟨fig14NegateState_ready s hs.1,
    ((fig14NegateState_correct s hs.1).2 836 (by decide +kernel)).trans hs.2⟩

private theorem b3a_division_pres :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn PointLookupValid)
      secp256k1ZeroAllowedDivision.run :=
  b3a_pres (b3a_restrict secp256k1ZeroAllowedDivision_coherent (fun _ hs => hs.1)) b3a_division_ready

private theorem b3a_multiplication_pres :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn PointLookupValid)
      secp256k1ZeroAllowedMultiplication.run :=
  b3a_pres (b3a_restrict secp256k1ZeroAllowedMultiplication_coherent (fun _ hs => hs.1))
    b3a_multiplication_ready

private theorem b3a_square_pres :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn PointLookupValid) fig14SquareSubtract.run :=
  b3a_pres (b3a_restrict fig14SquareSubtract_coherent (fun _ hs => hs.1)) b3a_square_ready

private theorem b3a_negate_pres :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn PointLookupValid) fig14Negate.run :=
  b3a_pres (b3a_restrict fig14Negate_coherent (fun _ hs => hs.1)) b3a_negate_ready

/-- The zero-allowed division returns the flag 837 clean on `PointLookupValid`. -/
theorem zeroDivision_flagClean :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn (fun s => s 837 = false))
      secp256k1ZeroAllowedDivision.run := by
  refine branchesPreserve_of_coherent
    (b3a_restrict (P := PointLookupValid) secp256k1ZeroAllowedDivision_coherent (fun _ hs => hs.1)) ?_
  intro ψ hψ
  refine lmapDomain_supported (V' := fun s => s 837 = false) ?_ ψ hψ
  intro s hs
  rw [zeroAllowedDivisionOutputState_frame s hs.1]
  simpa using hs.1.2.1

/-- The zero-allowed multiplication returns the flag 837 clean on `PointLookupValid`. -/
theorem zeroMultiplication_flagClean :
    BranchesPreserve (SupportedOn PointLookupValid) (SupportedOn (fun s => s 837 = false))
      secp256k1ZeroAllowedMultiplication.run := by
  refine branchesPreserve_of_coherent
    (b3a_restrict (P := PointLookupValid) secp256k1ZeroAllowedMultiplication_coherent (fun _ hs => hs.1)) ?_
  intro ψ hψ
  refine lmapDomain_supported (V' := fun s => s 837 = false) ?_ ψ hψ
  intro s hs
  rw [zeroAllowedMultiplicationOutputState_frame s hs.1]
  simpa using hs.1.2.1

theorem zeroDivision_source_not836 : 836 ∉ secp256k1ZeroAllowedDivision.wires := by
  intro h
  have := secp256k1ZeroAllowedDivision_wires_subset h
  simp [zeroAllowedLayout] at this

theorem zeroMultiplication_source_not836 : 836 ∉ secp256k1ZeroAllowedMultiplication.wires := by
  intro h
  have := secp256k1ZeroAllowedMultiplication_wires_subset h
  simp [zeroAllowedLayout] at this

/-- **The hosted division agrees with R34's** on every `PointLookupValid` state, branch by branch. -/
theorem b3aZeroDivision_agree :
    BranchAgree (SupportedOn PointLookupValid) (hostCircuit 836 837 secp256k1ZeroAllowedDivision).run
      secp256k1ZeroAllowedDivision.run :=
  hostCircuit_agree 836 837 (by decide) _ zeroDivision_source_not836 PointLookupValid
    (fun _ hs => ⟨hs.2, hs.1.2.1⟩) zeroDivision_flagClean

/-- **The hosted multiplication agrees with R34's** on every `PointLookupValid` state, branch by branch. -/
theorem b3aZeroMultiplication_agree :
    BranchAgree (SupportedOn PointLookupValid) (hostCircuit 836 837 secp256k1ZeroAllowedMultiplication).run
      secp256k1ZeroAllowedMultiplication.run :=
  hostCircuit_agree 836 837 (by decide) _ zeroMultiplication_source_not836 PointLookupValid
    (fun _ hs => ⟨hs.2, hs.1.2.1⟩) zeroMultiplication_flagClean

/-- **The hosted coordinate sources agree with R34's** on every `PointLookupValid` state. -/
theorem b3aCoordinateSources_agree (Q : Point) (w : OddWindow) :
    BranchAgree (SupportedOn PointLookupValid) (sequenceCircuit (b3aCoordinateSources Q w)).run
      (sequenceCircuit (coordinateSources Q w)).run := by
  apply sequenceCircuit_agree
  unfold b3aCoordinateSources coordinateSources
  refine List.Forall₂.cons ⟨branchAgree_refl _ _, b3a_lookupX_pres Q w .negX (by simp)⟩
    (List.Forall₂.cons ⟨branchAgree_refl _ _, b3a_lookupY_pres Q w⟩
    (List.Forall₂.cons ⟨b3aZeroDivision_agree, b3a_division_pres⟩
    (List.Forall₂.cons ⟨branchAgree_refl _ _, b3a_square_pres⟩
    (List.Forall₂.cons ⟨branchAgree_refl _ _, b3a_lookupX_pres Q w .tripleX (by simp)⟩
    (List.Forall₂.cons ⟨b3aZeroMultiplication_agree, b3a_multiplication_pres⟩
    (List.Forall₂.cons ⟨branchAgree_refl _ _, b3a_negate_pres⟩
    (List.Forall₂.cons ⟨branchAgree_refl _ _, b3a_lookupX_pres Q w .x (by simp)⟩
    (List.Forall₂.cons ⟨branchAgree_refl _ _, b3a_lookupY_pres Q w⟩ List.Forall₂.nil))))))))

/-! ## The window -/

/-- R34's prepared row window (`b1RowWindowPrepared`) with the hosted coordinate program. -/
def b3aRowWindowPrepared (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (count : Nat) × Straight 983040 start (start+count) :=
  surroundCompiled (signedAddressCircuit 836 854 pointLookupAddress)
    (signedAddressCircuit 836 854 pointLookupAddress) (reindexCompiled ρ (b3aCoordinateProgram start))

/-- R34's row window (`b1RowWindow`) with the hosted coordinate program. -/
def b3aRowWindow (ρ : Fin 32768 → Fin 983040) : OuterWindow 983040 :=
  closedWindow (relabelStraight (windowAddressPerm 855 (by decide)) (b3aRowWindowPrepared ρ 0).2)

/-- B3a's addition `W`: R34's `o3bAddWindow W` with the two wrappers hosted on 836. -/
def b3aAddWindow (W : A3AddWindow) : OuterWindow 983040 := b3aRowWindow W.rows

noncomputable def b3aWindowPreparedSource (Q : Point) (w : OddWindow) : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 pointLookupAddress) .done).seq
    ((sequenceCircuit (b3aCoordinateSources Q w)).seq
      (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 pointLookupAddress) .done))

/-- R34's `b1OddSource` with the two hosted wrappers. -/
noncomputable def b3aOddSource (Q : Point) (w : OddWindow) : AdaptiveCircuit :=
  (b3aWindowPreparedSource Q w).relabel (windowAddressPerm 855 (by decide))

theorem b3aRowCoordinate_run (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    compiledRun (reindexCompiled ρ (b3aCoordinateProgram start)) (readConstant C Q) history =
      (sequenceCircuit (b3aCoordinateSources Q' w)).run := by
  simp only [reindexCompiled, compiledRun, reindexStraight_instantiate]
  rw [show readConstant C Q ∘ reindexBit ρ = readConstant (oddWindowCoefficients w) Q' from h]
  exact b3aCoordinateProgram_run w start Q' hQ' history

/-- A B3a row window whose rows look like R0's window `w` under `Q'` runs as `b3aOddSource Q' w`. -/
theorem b3aRowWindow_run (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    (((b3aRowWindow ρ).program start).instantiate (readConstant C Q) history).run =
      (b3aOddSource Q' w).run := by
  simp only [b3aRowWindow, b3aOddSource, closedWindow_run, relabelStraight_instantiate,
    AdaptiveCircuit.run_relabel]
  exact congrArg (List.map (InstrumentBranch.relabel (windowAddressPerm 855 (by decide))))
    (surroundCompiled_run _ _ _ _ _ _ (b3aRowCoordinate_run C Q ρ w Q' hQ' h 0 Fin.elim0))

/-- Each B3a addition runs as `b3aOddSource` under the window's key (R34's `o3bAddWindow_run`). -/
theorem b3aAddWindow_run (W : A3AddWindow) (Q : Point) (hQ : order • Q = 0)
    (start : Nat) (history : Fin start → Bool) :
    (((b3aAddWindow W).program start).instantiate (readConstant a3CoefficientAt Q) history).run =
      (b3aOddSource (W.key Q) W.template).run :=
  b3aRowWindow_run a3CoefficientAt Q W.rows W.template (W.key Q) (W.key_order Q hQ) (W.rowsLike Q hQ)
    start history

/-! ## Agreement of the window sources on `BatchedPointReady` -/

/-- Relabeling carries agreement, with the predicate pulled back. -/
theorem BranchAgree.relabel {P P' : State → Prop} {I J : Instrument} (e : Wire ≃ Wire)
    (h : BranchAgree P' I J) (hP : ∀ ψ, P ψ → P' (relabelState e.symm ψ)) :
    BranchAgree P (I.map (InstrumentBranch.relabel e)) (J.map (InstrumentBranch.relabel e)) := by
  rw [BranchAgree, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine h.imp (fun a b hab => ⟨hab.1, fun ψ hψ => ?_⟩)
  change relabelState e (a.kraus (relabelState e.symm ψ)) = relabelState e (b.kraus (relabelState e.symm ψ))
  rw [hab.2 _ (hP ψ hψ)]

private theorem b3a_pullback (ψ : State) (hψ : SupportedOn BatchedPointReady ψ) :
    SupportedOn BatchedPointReady (relabelState (windowAddressPerm 855 (by decide)).symm ψ) := by
  apply b3a_support_linear BatchedPointReady BatchedPointReady _ ?_ ψ hψ
  intro s hs
  rw [relabelState_ket]
  exact supportedOn_ket _ _ (actualWindow_pullback_ready s hs)

private theorem b3a_prepare_pres :
    BranchesPreserve (SupportedOn BatchedPointReady) (SupportedOn PointLookupValid)
      (AdaptiveCircuit.unitary (signedAddressCircuit 836 854 pointLookupAddress) .done).run :=
  branchesPreserve_of_coherent b1BatchPrepare_coherent
    (fun ψ hψ => lmapDomain_supported (fun s hs => (batchPrepareState_ready s hs).1) ψ hψ)

theorem b3aWindowPreparedSource_agree (Q : Point) (w : OddWindow) :
    BranchAgree (SupportedOn BatchedPointReady) (b3aWindowPreparedSource Q w).run
      (b1WindowPreparedSource Q w).run := by
  rw [b3aWindowPreparedSource, b1WindowPreparedSource, ← coordinateSources_eq, AdaptiveCircuit.run_seq,
    AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_seq]
  refine (branchAgree_refl _ _).seq b3a_prepare_pres ?_
  exact (b3aCoordinateSources_agree Q w).seq (P' := fun _ => True) (fun _ _ _ _ => trivial)
    (branchAgree_refl _ _)

/-- **The B3a window source agrees with R34's** on every state supported on `BatchedPointReady`. -/
theorem b3aOddSource_agree (Q : Point) (w : OddWindow) :
    BranchAgree (SupportedOn BatchedPointReady) (b3aOddSource Q w).run (b1OddSource Q w).run := by
  rw [b3aOddSource, b1OddSource, AdaptiveCircuit.run_relabel, AdaptiveCircuit.run_relabel]
  exact (b3aWindowPreparedSource_agree Q w).relabel _ b3a_pullback

/-! ## Window resources: the host keeps T and records and adds two gate slots -/

theorem hostCircuit_tCount (c f : Wire) (a : AdaptiveCircuit) : (hostCircuit c f a).tCount = a.tCount := by
  simp [hostCircuit, AdaptiveCircuit.tCount, adaptive_tCount_seq, ShorECDLP.tCount, tCost]

theorem b3aHost_tCount {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (target : AdaptiveCircuit) (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (hp : compiledTCount p read history = target.tCount) :
    compiledTCount (b3aHost p) read history = (hostCircuit 836 837 target).tCount := by
  unfold b3aHost hostCircuit
  exact surroundCompiled_tCount _ _ _ _ read history (relabelCompiled_tCount _ _ _ read history hp)

theorem b3aHost_count {n start : Nat} (p : (count : Nat) × Straight n start (start+count)) :
    (b3aHost p).1 = p.1 := by
  unfold b3aHost
  exact surroundCompiled_count _ _ _

theorem b3aHost_slots {n start : Nat} (p : (count : Nat) × Straight n start (start+count)) :
    (b3aHost p).2.gateSlots = p.2.gateSlots + 2 := by
  unfold b3aHost
  rw [surroundCompiled_slots, relabelCompiled_slots]
  simp only [List.length_singleton]
  omega

theorem b3aHost_support {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (hp : straightWires p.2 ⊆ zeroAllowedLayout) : straightWires (b3aHost p).2 ⊆ windowBaseSupport := by
  unfold b3aHost
  rw [surroundCompiled_support, relabelCompiled_support]
  have h836 : (836 : Wire) ∈ windowBaseSupport := by simp [windowBaseSupport]
  have hx : circuitWires ([Gate.X 836] : Circuit) ⊆ windowBaseSupport := by
    intro w hw
    simp only [circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires,
      List.mem_singleton] at hw
    subst w
    exact h836
  refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨hx, ?_⟩, hx⟩
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  have hv' := hp hv
  simp only [zeroAllowedLayout, List.mem_append, List.mem_range, List.mem_singleton] at hv'
  rcases hv' with hv' | rfl
  · have h1 : v ≠ 836 := by dsimp only [Wire] at *; omega
    have h2 : v ≠ 837 := by dsimp only [Wire] at *; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp only [windowBaseSupport, List.mem_append, List.mem_range, List.mem_singleton, List.mem_range'_1]
    dsimp only [Wire] at *
    omega
  · rw [Equiv.swap_apply_right]
    exact h836

theorem b3aHost_wellFormed {n start : Nat} (p : (count : Nat) × Straight n start (start+count))
    (hp : p.2.WellFormed) : (b3aHost p).2.WellFormed := by
  unfold b3aHost
  have hx : CircuitWellFormed ([Gate.X 836] : Circuit) := by simp [CircuitWellFormed, Gate.WellFormed]
  exact surroundCompiled_wellFormed _ _ _ hx hx ((relabelCompiled_wellFormed _ _).mpr hp)

/- UniformT's private per-segment T lemmas (`Challenge/UniformT.lean`), restated for the hosted program. -/

private theorem b3a_leaf_t_zero {n : Nat} (q : Wire) (ports : List (ConstantBit n × Wire))
    (read : ConstantBit n → Bool) :
    ShorECDLP.tCount ((lookupLeafGates q ports).flatMap (TemplateGate.instantiate read)) = 0 := by
  rw [lookupLeafGates_instantiate]
  induction ports.filter (fun p => read p.1) with
  | nil => rfl
  | cons p ps ih => simpa [ShorECDLP.tCount, tCost] using ih

private theorem b3a_unary_t_congr (tree : UnaryActionTree) (f g : Nat → Wire → Circuit)
    (h : ∀ l w, ShorECDLP.tCount (f l w) = ShorECDLP.tCount (g l w))
    (q : Wire) (anc : List Wire) :
    (unaryAction .inc f tree q anc).tCount = (unaryAction .inc g tree q anc).tCount := by
  induction tree generalizing q anc with
  | leaf l => simp [unaryAction,AdaptiveCircuit.tCount,h]
  | node b z o ihz iho => cases anc <;>
      simp only [unaryAction,AdaptiveCircuit.tCount,adaptive_tCount_seq,ihz,iho]

private theorem b3a_field_load_uniform (field : PointField) (start : Nat)
    (read : ConstantBit 32768 → Bool) (history : Fin start → Bool) :
    ((fieldLoadProgram field start).instantiate read history).tCount = 229369 := by
  have he : ((fieldLoadProgram field start).instantiate read history).tCount =
      ((fieldLoadProgram field start).instantiate (readConstant (oddWindowCoefficients (.left 0)) 0) history).tCount := by
    simp only [fieldLoadProgram,castFinish_instantiate,lookupProgram_tCount,fieldLoadOps,unaryLookupOps_circuit]
    apply b3a_unary_t_congr
    intro l w
    simp only [fieldLeaf,b3a_leaf_t_zero]
  exact he.trans (fieldLoadProgram_tCount (.left 0) field start 0 (by simp) history)

attribute [local irreducible] fieldLoadProgram modularAddProgram

private theorem b3a_field_add_uniform (field : PointField) (acc : List Wire)
    (start : Nat) (read : ConstantBit 32768 → Bool) (hl : acc.length = 256)
    (history : Fin start → Bool) :
    compiledTCount (fieldLookupAddProgram field acc start) read history =
      229369 + (controlledModularAdd (List.range' 7 256) acc secp256k1ReductionConstantBits
        ShorECDLP.p 836 559 560 561 558).tCount + 229369 := by
  let add := modularAddProgram 32768 (start+32767) (List.range' 7 256) acc
    secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558
  let target := controlledModularAdd (List.range' 7 256) acc secp256k1ReductionConstantBits
    ShorECDLP.p 836 559 560 561 558
  have addT : ∀ h, (add.2.instantiate read h).tCount = target.tCount := by
    intro h
    exact modularAddProgram_tCount 32768 _ _ acc _ _ _ _ _ _ _
      (by simp [hl]) (by simp [secp256k1ReductionConstantBits, hl]) (by omega) read h
  have suffixT : ∀ h, compiledTCount
      (appendCompiled add ⟨32767, fieldLoadProgram field (start+32767+add.1)⟩) read h =
      target.tCount + 229369 := by
    intro h
    rw [appendCompiled_tCount add ⟨32767, fieldLoadProgram field (start+32767+add.1)⟩ read h 229369
      (fun h => b3a_field_load_uniform field _ read h), addT h]
  change compiledTCount
    (appendCompiled ⟨32767, fieldLoadProgram field start⟩
      (appendCompiled add ⟨32767, fieldLoadProgram field (start+32767+add.1)⟩)) read history = _
  rw [appendCompiled_tCount _ _ _ _ (target.tCount+229369) suffixT,
    b3a_field_load_uniform field start read history]
  exact (Nat.add_assoc _ _ _).symm

private theorem b3a_field_add_source (field : PointField) (acc : List Wire)
    (start : Nat) (read : ConstantBit 32768 → Bool) (hl : acc.length = 256)
    (history : Fin start → Bool) :
    compiledTCount (fieldLookupAddProgram field acc start) read history =
      (lookupModularAddProgram (fun l => fieldValue (windowPoint 0 (.left 0) l) field)
        pointLookupAddress pointLookupPath (List.range' 7 256) acc secp256k1ReductionConstantBits
        ShorECDLP.p 836 559 560 561 558).tCount := by
  rw [b3a_field_add_uniform field acc start read hl history]
  simp only [lookupModularAddProgram, adaptive_tCount_seq]
  rw [tableLookupProgram_tCount _ _ _ _ (by decide) (by decide)]
  rfl

private theorem b3a_signed_field_uniform (field : PointField) (start : Nat)
    (read : ConstantBit 32768 → Bool) (history : Fin start → Bool) :
    compiledTCount (signedFieldProgram field start) read history =
      (signedPointLookupY (fun l => fieldValue (windowPoint 0 (.left 0) l) field)).tCount := by
  unfold signedFieldProgram
  dsimp only
  unfold signedPointLookupY signedLookupModularAddProgram
  simp only [List.length_range']
  rw [adaptive_seq_assoc]
  apply appendCompiled_tCount_eq
  · exact yNegateProgram_tCount start _ history
  · intro h
    apply appendCompiled_tCount_eq
    · exact b3a_field_add_source field _ _ read (by simp) h
    · intro h
      exact yNegateProgram_tCount _ _ h

theorem sequenceCircuit_tCount_congr (news olds : List AdaptiveCircuit)
    (h : List.Forall₂ (fun a' a => a'.tCount = a.tCount) news olds) :
    (sequenceCircuit news).tCount = (sequenceCircuit olds).tCount := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [sequenceCircuit, adaptive_tCount_seq, hab, ih]

/-- The hosted coordinate program costs R34's 510,203,526 T under every read. -/
theorem b3aCoordinateProgram_tCount_uniform (start : Nat) (read : ConstantBit 32768 → Bool)
    (history : Fin start → Bool) :
    compiledTCount (b3aCoordinateProgram start) read history = 510203526 := by
  have h : compiledTCount (b3aCoordinateProgram start) read history =
      (sequenceCircuit (b3aCoordinateSources 0 (.left 0))).tCount := by
    unfold b3aCoordinateProgram
    apply sequenceProgram_tCount
    unfold b3aCoordinateSegments b3aCoordinateSources
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.nil)))))))))
    · intro cursor h
      exact b3a_field_add_source .negX _ cursor read (by simp) h
    · intro cursor h
      exact b3a_signed_field_uniform .negY cursor read h
    · intro cursor h
      exact b3aHost_tCount _ _ read h (zeroDivisionProgram_tCount 32768 cursor _ h)
    · intro cursor h
      exact pointSquareProgram_tCount 32768 cursor _ h
    · intro cursor h
      exact b3a_field_add_source .tripleX _ cursor read (by simp) h
    · intro cursor h
      exact b3aHost_tCount _ _ read h (zeroMultiplicationProgram_tCount 32768 cursor _ h)
    · intro cursor h
      exact xNegateProgram_tCount 32768 cursor _ h
    · intro cursor h
      exact b3a_field_add_source .x _ cursor read (by simp) h
    · intro cursor h
      exact b3a_signed_field_uniform .negY cursor read h
  have hc : (sequenceCircuit (b3aCoordinateSources 0 (.left 0))).tCount =
      (sequenceCircuit (coordinateSources 0 (.left 0))).tCount := by
    apply sequenceCircuit_tCount_congr
    unfold b3aCoordinateSources coordinateSources
    exact List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons (hostCircuit_tCount _ _ _)
      (List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons (hostCircuit_tCount _ _ _)
      (List.Forall₂.cons rfl (List.Forall₂.cons rfl (List.Forall₂.cons rfl List.Forall₂.nil))))))))
  rw [h, hc, coordinateSources_eq]
  exact (coordinate_numeric_counts _ _).1

theorem sequenceProgram_count_congr (n : Nat) (ps qs : List (FixedSegment n))
    (h : List.Forall₂ (fun p q => ∀ s, (p s).1 = (q s).1) ps qs) (start : Nat) :
    (sequenceProgram n ps start).1 = (sequenceProgram n qs start).1 := by
  induction h generalizing start with
  | nil => rfl
  | @cons p q ps qs hpq _ ih =>
    show (p start).1 + (sequenceProgram n ps (start + (p start).1)).1 =
      (q start).1 + (sequenceProgram n qs (start + (q start).1)).1
    rw [ih, hpq start]

/-- Segments annotated with their extra gate slots: the sequence gains the sum. -/
theorem sequenceProgram_slots_congr (n : Nat) (ann : List (FixedSegment n × Nat)) (qs : List (FixedSegment n))
    (h : List.Forall₂ (fun a q => (∀ s, (a.1 s).1 = (q s).1) ∧
      ∀ s, (a.1 s).2.gateSlots = (q s).2.gateSlots + a.2) ann qs) (start : Nat) :
    (sequenceProgram n (ann.map Prod.fst) start).2.gateSlots =
      (sequenceProgram n qs start).2.gateSlots + (ann.map Prod.snd).sum := by
  induction h generalizing start with
  | nil => rfl
  | @cons a q as qs haq _ ih =>
    simp only [List.map_cons, List.sum_cons, sequenceProgram, appendCompiled_slots]
    rw [ih, haq.2 start, haq.1 start]
    omega

theorem b3a_reindexCompiled_count {n m start : Nat} (f : Fin n → Fin m)
    (p : (count : Nat) × Straight n start (start+count)) : (reindexCompiled f p).1 = p.1 := rfl

theorem coordinateProgram_count (start : Nat) : (coordinateProgram start).1 = 30272702 :=
  (b3a_reindexCompiled_count (Fin.castLE (by decide)) _).symm.trans
    (rowCoordinate_count (Fin.castLE (by decide)) start)

/-- The hosted coordinate program has R34's 30,272,702 records. -/
theorem b3aCoordinateProgram_count (start : Nat) : (b3aCoordinateProgram start).1 = 30272702 := by
  have h := sequenceProgram_count_congr 32768 b3aCoordinateSegments coordinateSegments (by
    unfold b3aCoordinateSegments coordinateSegments
    exact List.Forall₂.cons (fun _ => rfl) (List.Forall₂.cons (fun _ => rfl)
      (List.Forall₂.cons (fun _ => b3aHost_count _) (List.Forall₂.cons (fun _ => rfl)
      (List.Forall₂.cons (fun _ => rfl) (List.Forall₂.cons (fun _ => b3aHost_count _)
      (List.Forall₂.cons (fun _ => rfl) (List.Forall₂.cons (fun _ => rfl)
      (List.Forall₂.cons (fun _ => rfl) List.Forall₂.nil))))))))) start
  exact h.trans (coordinateProgram_count start)

/-- The hosted coordinate segments with their extra slots: two per hosted wrapper. -/
def b3aCoordinateAnnotated : List (FixedSegment 32768 × Nat) :=
  [(fieldLookupAddProgram .negX (List.range' 263 256), 0), (signedFieldProgram .negY, 0),
   (b3aZeroDivisionProgram 32768, 2), (pointSquareProgram 32768, 0),
   (fieldLookupAddProgram .tripleX (List.range' 263 256), 0), (b3aZeroMultiplicationProgram 32768, 2),
   (xNegateProgram 32768, 0), (fieldLookupAddProgram .x (List.range' 263 256), 0), (signedFieldProgram .negY, 0)]

/-- The hosted coordinate program has R34's gate slots plus the four `X 836`. -/
theorem b3aCoordinateProgram_slots (start : Nat) :
    (b3aCoordinateProgram start).2.gateSlots = (coordinateProgram start).2.gateSlots + 4 := by
  have h := sequenceProgram_slots_congr 32768 b3aCoordinateAnnotated coordinateSegments (by
    unfold b3aCoordinateAnnotated coordinateSegments
    exact List.Forall₂.cons ⟨fun _ => rfl, fun _ => (Nat.add_zero _).symm⟩
      (List.Forall₂.cons ⟨fun _ => rfl, fun _ => (Nat.add_zero _).symm⟩
      (List.Forall₂.cons ⟨fun _ => b3aHost_count _, fun _ => b3aHost_slots _⟩
      (List.Forall₂.cons ⟨fun _ => rfl, fun _ => (Nat.add_zero _).symm⟩
      (List.Forall₂.cons ⟨fun _ => rfl, fun _ => (Nat.add_zero _).symm⟩
      (List.Forall₂.cons ⟨fun _ => b3aHost_count _, fun _ => b3aHost_slots _⟩
      (List.Forall₂.cons ⟨fun _ => rfl, fun _ => (Nat.add_zero _).symm⟩
      (List.Forall₂.cons ⟨fun _ => rfl, fun _ => (Nat.add_zero _).symm⟩
      (List.Forall₂.cons ⟨fun _ => rfl, fun _ => (Nat.add_zero _).symm⟩ List.Forall₂.nil))))))))) start
  have hf : b3aCoordinateAnnotated.map Prod.fst = b3aCoordinateSegments := rfl
  have hs : (b3aCoordinateAnnotated.map Prod.snd).sum = 4 := rfl
  rw [hf, hs] at h
  exact h

/-- The hosted coordinate program stays in `windowBaseSupport`, which has no 837. -/
theorem b3aCoordinateProgram_support_static (start : Nat) :
    straightWires (b3aCoordinateProgram start).2 ⊆ windowBaseSupport := by
  have ha : List.range' 263 256 ⊆ windowBaseSupport := by
    intro w hw
    simp only [List.mem_range'_1] at hw
    simp only [windowBaseSupport,List.mem_append,List.mem_range,List.mem_singleton,List.mem_range'_1]
    omega
  unfold b3aCoordinateProgram
  apply sequenceProgram_support
  intro seg hseg cursor
  simp only [b3aCoordinateSegments,List.mem_cons,List.mem_nil_iff,or_false] at hseg
  rcases hseg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fieldLookupAddProgram_support_static _ _ ha (by simp) cursor
  · exact signedFieldProgram_support_static _ cursor
  · exact b3aHost_support _ (zeroDivisionProgram_support_b3a _ _)
  · exact pointSquareProgram_support_static _ _
  · exact fieldLookupAddProgram_support_static _ _ ha (by simp) cursor
  · exact b3aHost_support _ (zeroMultiplicationProgram_support_b3a _ _)
  · exact xNegateProgram_support_static _ _
  · exact fieldLookupAddProgram_support_static _ _ ha (by simp) cursor
  · exact signedFieldProgram_support_static _ cursor

attribute [local irreducible] fieldLookupAddProgram signedFieldProgram pointSquareProgram xNegateProgram

theorem b3aCoordinateProgram_wellFormed (start : Nat) : (b3aCoordinateProgram start).2.WellFormed := by
  unfold b3aCoordinateProgram
  apply sequenceProgram_wellFormed
  intro p hp cursor
  simp only [b3aCoordinateSegments,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fieldLookupXProgram_wellFormed _ _
  · exact signedFieldProgram_wellFormed _ _
  · exact b3aHost_wellFormed _ (zeroDivisionProgram_wellFormed _ _)
  · exact pointSquareProgram_wellFormed _ _
  · exact fieldLookupXProgram_wellFormed _ _
  · exact b3aHost_wellFormed _ (zeroMultiplicationProgram_wellFormed _ _)
  · exact xNegateProgram_wellFormed _ _
  · exact fieldLookupXProgram_wellFormed _ _
  · exact signedFieldProgram_wellFormed _ _

/-! ## The B3a window's resources -/

theorem b3aRowWindow_count (ρ : Fin 32768 → Fin 983040) : (b3aRowWindow ρ).count = 30272702 := by
  unfold b3aRowWindow closedWindow
  change 0 + (b3aRowWindowPrepared ρ 0).1 = 30272702
  rw [Nat.zero_add]
  have hp : (b3aRowWindowPrepared ρ 0).1 = (reindexCompiled ρ (b3aCoordinateProgram 0)).1 := by
    unfold b3aRowWindowPrepared
    exact surroundCompiled_count _ _ _
  rw [hp, b3a_reindexCompiled_count]
  exact b3aCoordinateProgram_count 0

theorem b3aRowCoordinate_tCount_uniform (ρ : Fin 32768 → Fin 983040) (start : Nat)
    (read : ConstantBit 983040 → Bool) (history : Fin start → Bool) :
    compiledTCount (reindexCompiled ρ (b3aCoordinateProgram start)) read history = 510203526 := by
  simp only [reindexCompiled, compiledTCount, reindexStraight_instantiate]
  exact b3aCoordinateProgram_tCount_uniform start _ history

theorem b3aRowWindowPrepared_tCount_uniform (ρ : Fin 32768 → Fin 983040) (read : ConstantBit 983040 → Bool) :
    compiledTCount (b3aRowWindowPrepared ρ 0) read Fin.elim0 = 510203526 := by
  unfold b3aRowWindowPrepared
  exact signedAddressSurround_tCount _ read Fin.elim0 _
    (b3aRowCoordinate_tCount_uniform ρ 0 read Fin.elim0)

/-- A B3a window costs R34's 510,203,526 T under every constant read. -/
theorem b3aRowWindow_tCount_uniform (ρ : Fin 32768 → Fin 983040) (start : Nat)
    (read : ConstantBit 983040 → Bool) (history : Fin start → Bool) :
    (((b3aRowWindow ρ).program start).instantiate read history).tCount = 510203526 := by
  simp only [b3aRowWindow, closedWindow_run, relabelStraight_instantiate,
    AdaptiveCircuit.relabel_tCount]
  exact b3aRowWindowPrepared_tCount_uniform ρ read

/-- A B3a window has the gate slots of R34's window at the same rows plus four, at any two cursors. -/
theorem b3aRowWindow_slots (ρ : Fin 32768 → Fin 983040) (start start' : Nat) :
    ((b3aRowWindow ρ).program start).gateSlots = ((b1RowWindow ρ).program start').gateSlots + 4 := by
  simp only [b3aRowWindow, b1RowWindow, closedWindow, shiftStraight_gateSlots, relabelStraight_slots,
    b3aRowWindowPrepared, b1RowWindowPrepared, surroundCompiled_slots, reindexCompiled_slots,
    b3aCoordinateProgram_slots]
  omega

/-- A B3a window, with its surround and relabeling, uses only `resetWires`: 854 labels, no 837. -/
theorem b3aRowWindow_support_static (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    straightWires ((b3aRowWindow ρ).program start) ⊆ resetWires := by
  simp only [b3aRowWindow, closedWindow, straightWires_shift, straightWires_relabel,
    b3aRowWindowPrepared, surroundCompiled_support, List.map_append, List.append_subset]
  refine ⟨⟨b1SignedAddress_support_static, ?_⟩, b1SignedAddress_support_static⟩
  simp only [reindexCompiled_support]
  intro z hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact windowBaseSupport_relocated v (b3aCoordinateProgram_support_static 0 hv)

theorem b3aRowWindowPrepared_wellFormed (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (b3aRowWindowPrepared ρ start).2.WellFormed := by
  unfold b3aRowWindowPrepared
  exact surroundCompiled_wellFormed _ _ _
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    (signedAddressCircuit_wellFormed _ _ _ (by decide) (by decide))
    ((reindexCompiled_wellFormed _ _).mpr (b3aCoordinateProgram_wellFormed start))

theorem b3aRowWindow_wellFormed (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    ((b3aRowWindow ρ).program start).WellFormed := by
  apply shiftStraight_wellFormed
  exact (relabelStraight_wellFormed _ _).mpr (b3aRowWindowPrepared_wellFormed ρ 0)

theorem b3aAddWindow_count (W : A3AddWindow) : (b3aAddWindow W).count = 30272702 :=
  b3aRowWindow_count W.rows

theorem b3aAddWindow_tCount_uniform (W : A3AddWindow) (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    (((b3aAddWindow W).program start).instantiate read history).tCount = 510203526 :=
  b3aRowWindow_tCount_uniform W.rows start read history

theorem b3aAddWindow_slots (W : A3AddWindow) (start start' : Nat) :
    ((b3aAddWindow W).program start).gateSlots = ((o3bAddWindow W).program start').gateSlots + 4 :=
  b3aRowWindow_slots W.rows start start'

theorem b3aAddWindow_support_static (W : A3AddWindow) (start : Nat) :
    straightWires ((b3aAddWindow W).program start) ⊆ resetWires :=
  b3aRowWindow_support_static W.rows start

theorem b3aAddWindow_wellFormed (W : A3AddWindow) (start : Nat) :
    ((b3aAddWindow W).program start).WellFormed :=
  b3aRowWindow_wellFormed W.rows start

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
