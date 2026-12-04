import ShorECDLP.Submission.«2607_13816».Challenge.WindowCounts

/-!
# A3.3a: R0's addition window at any 32,768 rows, under any key

R0's batched addition window `actualBatchedWindow w` depends on its `OddWindow` only through the
32,768 table rows it reads (`windowIndex w`, `batchWindowRows w`). `rowWindow ρ` is the same program
with the rows given by an arbitrary map `ρ`, and `rowWindow (windowIndex w) = actualBatchedWindow w`
holds by `rfl`.

R0's window lemmas hold for every key `Q'` of order dividing `order`, not only for the public key.
So if the 32,768 rows `ρ` of a table `C` hold, at the public key `Q`, exactly the points that R0's
window `w` reads at a key `Q'` (`RowsLike C Q ρ w Q'`), then `rowWindow ρ` under `(C, Q)` runs as
R0's window `w` under `(coefficientAt, Q')` (`rowWindow_run_eq`). It also has R0's T-count and its
record count (`rowWindow_tCount`, `rowWindow_count`).

This covers every A3 addition table whose points are `(2a+1)·2^k·h·P` for one point `P`: for
example a left table at weight `2^k` is R0's right window 0 under the key `2^k • G`.
It does not cover a table that mixes `G` and `Q`, and no lemma here assumes anything about such a
table. See `research/notes/A3.3a.md`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

def rowBatchRows (ρ : Fin 32768 → Fin 983040) (label : Nat) : Fin 983040 :=
  ρ ⟨label % 32768, Nat.mod_lt _ (by decide)⟩

def rowWindowSegments (ρ : Fin 32768 → Fin 983040) : List (FixedSegment 983040) :=
  [fun start => reindexCompiled ρ (coordinateProgram start),
   fun start => reindexCompiled ρ (yNegateProgram start),
   fun start => relabelCompiled batchPlacement
     (batchedEndpointProgram (rowBatchRows ρ) 1024 batchWindowTree 836 pointLookupPath start),
   fun start => reindexCompiled ρ (yNegateProgram start)]

def rowWindowCore (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (count : Nat) × Straight 983040 start (start+count) :=
  sequenceProgram 983040 (rowWindowSegments ρ) start

def rowWindowPrepared (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (count : Nat) × Straight 983040 start (start+count) :=
  surroundCompiled (signedAddressCircuit 836 854 pointLookupAddress)
    (signedAddressCircuit 836 854 pointLookupAddress) (rowWindowCore ρ start)

def rowWindow (ρ : Fin 32768 → Fin 983040) : OuterWindow 983040 :=
  closedWindow (relabelStraight (windowAddressPerm 855 (by decide)) (rowWindowPrepared ρ 0).2)

/-- R0's addition window is the row window at R0's rows. -/
theorem rowWindow_windowIndex (w : OddWindow) : rowWindow (windowIndex w) = actualBatchedWindow w := rfl

theorem endpointFieldWord_reindex {n m : Nat} (f : Fin n → Fin m) (row : Fin n) (tag : EndpointBit n)
    (fx fy : Option PointField) (i : Fin 513) :
    endpointFieldWord (f row) (Sum.map id (reindexBit f) tag) fx fy i =
      Sum.map id (reindexBit f) (endpointFieldWord row tag fx fy i) := by
  unfold endpointFieldWord
  split_ifs <;> first | rfl | (cases fx <;> rfl) | (cases fy <;> rfl)

theorem endpointWords_map {n m : Nat} (f : Fin n → Fin m) (row : Fin n) (k : Fin 8) (i : Fin 513) :
    exceptionalEndpointWords (f row) k i = Sum.map id (reindexBit f) (exceptionalEndpointWords row k i) := by
  fin_cases k
  · exact endpointFieldWord_reindex f row (.inl true) (some .exceptionalZeroX) (some .exceptionalZeroY) i
  · exact endpointFieldWord_reindex f row (.inl false) (some .negDoubleX) (some .negY) i
  · exact endpointFieldWord_reindex f row (.inl false) (some .exceptionalNegX) (some .exceptionalNegY) i
  · exact endpointFieldWord_reindex f row (.inr ⟨row, .doubleInfinity, 0⟩)
      (some .exceptionalNegDoubleX) (some .exceptionalNegDoubleY) i
  · exact endpointFieldWord_reindex f row (.inl false) (some .x) (some .y) i
  · exact endpointFieldWord_reindex f row (.inr ⟨row, .doubleInfinity, 0⟩) (some .doubleX) (some .doubleY) i
  · exact endpointFieldWord_reindex f row (.inl true) none none i
  · exact endpointFieldWord_reindex f row (.inl false) (some .x) (some .negY) i

theorem endpointBit_read_map {n m : Nat} (read : ConstantBit m → Bool) (f : Fin n → Fin m) (e : EndpointBit n) :
    EndpointBit.read read (Sum.map id (reindexBit f) e) = EndpointBit.read (read ∘ reindexBit f) e := by
  cases e <;> rfl

theorem endpointWords_reindex {n m : Nat} (read : ConstantBit m → Bool) (f : Fin n → Fin m)
    (row : Fin n) (k : Fin 8) (i : Fin 513) :
    EndpointBit.read read (exceptionalEndpointWords (f row) k i) =
      EndpointBit.read (read ∘ reindexBit f) (exceptionalEndpointWords row k i) := by
  rw [endpointWords_map, endpointBit_read_map]

theorem batchPorts_reindex {n m : Nat} (f : Fin n → Fin m) (row : Fin n) (base : Wire)
    (sel : List (Fin 8 × Fin 5)) :
    batchPorts (f row) base sel =
      (batchPorts row base sel).map (fun p => (p.1, Sum.map id (reindexBit f) p.2)) := by
  simp only [batchPorts, List.map_flatMap, List.map_ofFn, Function.comp_def, endpointWords_map]

theorem endpointRawMask_map {n m : Nat} (read : ConstantBit m → Bool) (f : Fin n → Fin m)
    (L : List (Wire × EndpointBit n)) :
    endpointRawMask read (L.map (fun p => (p.1, Sum.map id (reindexBit f) p.2))) =
      endpointRawMask (read ∘ reindexBit f) L := by
  simp only [endpointRawMask, List.filter_map, List.map_map, Function.comp_def, endpointBit_read_map]

theorem batchLeafCircuit_reindex {n m : Nat} (read : ConstantBit m → Bool) (f : Fin n → Fin m)
    (row : Fin n) (base control : Wire) (sel : List (Fin 8 × Fin 5)) :
    batchLeafCircuit read (f row) base control sel =
      batchLeafCircuit (read ∘ reindexBit f) row base control sel := by
  unfold batchLeafCircuit
  rw [batchPorts_reindex, endpointRawMask_map]
  rfl

theorem batchSource_reindex {n m : Nat} (read : ConstantBit m → Bool) (f : Fin n → Fin m)
    (rows : Nat → Fin n) (base : Wire) (tree : UnaryActionTree) (control : Wire) (paths : List Wire)
    (ops : List BatchOp) :
    batchSource read (fun l => f (rows l)) base tree control paths ops =
      batchSource (read ∘ reindexBit f) rows base tree control paths ops := by
  induction ops with
  | nil => rfl
  | cons op xs ih =>
    cases op with
    | query sources target =>
      simp only [batchSource, ih, batchLeafCircuit_reindex]
    | swap source target => simp only [batchSource, ih]

/-- The read of a re-keyed window: its 32,768 rows under (C, Q) look like R0's window `w` under the key `Q'`. -/
def RowsLike (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040) (w : OddWindow) (Q' : Point) : Prop :=
  readConstant C Q ∘ reindexBit ρ = readConstant (oddWindowCoefficients w) Q'

theorem rowsLike_of_points (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point)
    (h : ∀ a, constantPoint Q (C (ρ a)) = constantPoint Q' (oddWindowCoefficients w a)) :
    RowsLike C Q ρ w Q' := by
  funext bit
  simp only [Function.comp_def, readConstant, reindexBit, h]

theorem rowsLike_windowIndex (w : OddWindow) (Q : Point) : RowsLike coefficientAt Q (windowIndex w) w Q :=
  readConstant_reindex _ _ _ Q (coefficientAt_window w)

theorem rowBatchSource_eq (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (h : RowsLike C Q ρ w Q') :
    batchSource (readConstant C Q) (rowBatchRows ρ) 1024 batchWindowTree 836 pointLookupPath batchSchedule =
      batchSource (readConstant coefficientAt Q') (batchWindowRows w) 1024 batchWindowTree 836 pointLookupPath
        batchSchedule := by
  have hl := batchSource_reindex (readConstant C Q) ρ (fun l => ⟨l % 32768, Nat.mod_lt _ (by decide)⟩)
    1024 batchWindowTree 836 pointLookupPath batchSchedule
  have hr := batchSource_reindex (readConstant coefficientAt Q') (windowIndex w)
    (fun l => ⟨l % 32768, Nat.mod_lt _ (by decide)⟩) 1024 batchWindowTree 836 pointLookupPath batchSchedule
  unfold RowsLike at h
  rw [rowsLike_windowIndex w Q', ← h] at hr
  exact hl.trans hr.symm

theorem rowWindowCore_run (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    compiledRun (rowWindowCore ρ start) (readConstant C Q) history =
      (sequenceCircuit (batchedWindowSources Q' w)).run := by
  apply sequenceProgram_run
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
  · intro cursor hist
    simp only [reindexCompiled, compiledRun, reindexStraight_instantiate]
    rw [show readConstant C Q ∘ reindexBit ρ = readConstant (oddWindowCoefficients w) Q' from h]
    exact coordinateProgram_run w cursor Q' hQ' hist
  · intro cursor hist
    simp only [reindexCompiled, compiledRun, reindexStraight_instantiate]
    exact yNegateProgram_run cursor _ hist
  · intro cursor hist
    unfold placedBatchSource
    rw [← rowBatchSource_eq C Q ρ w Q' h]
    exact relabelCompiled_run _ _ _ _ _
      (batchedEndpointProgram_run _ (rowBatchRows ρ) 1024 batchWindowTree 836 pointLookupPath cursor hist)
  · intro cursor hist
    simp only [reindexCompiled, compiledRun, reindexStraight_instantiate]
    exact yNegateProgram_run cursor _ hist

theorem rowWindow_run (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    (((rowWindow ρ).program start).instantiate (readConstant C Q) history).run =
      ((batchedWindowPreparedSource Q' w).relabel (windowAddressPerm 855 (by decide))).run := by
  simp only [rowWindow, closedWindow_run, relabelStraight_instantiate, AdaptiveCircuit.run_relabel]
  exact congrArg (List.map (InstrumentBranch.relabel (windowAddressPerm 855 (by decide))))
    (surroundCompiled_run _ _ _ _ _ _ (rowWindowCore_run C Q ρ w Q' hQ' h 0 Fin.elim0))

/-- So the re-keyed window runs exactly as R0's window `w` does under the key `Q'`. -/
theorem rowWindow_run_eq (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    (((rowWindow ρ).program start).instantiate (readConstant C Q) history).run =
      (((actualBatchedWindow w).program start).instantiate (readConstant coefficientAt Q') history).run := by
  rw [rowWindow_run C Q ρ w Q' hQ' h, actualBatchedWindow_run w start Q' hQ' history]

theorem rowWindowCore_tCount (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    compiledTCount (rowWindowCore ρ start) (readConstant C Q) history =
      (sequenceCircuit (batchedWindowSources Q' w)).tCount := by
  apply sequenceProgram_tCount
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
  · intro cursor hist
    simp only [reindexCompiled, compiledTCount, reindexStraight_instantiate]
    rw [show readConstant C Q ∘ reindexBit ρ = readConstant (oddWindowCoefficients w) Q' from h]
    exact coordinateProgram_tCount w cursor Q' hQ' hist
  · intro cursor hist
    simp only [reindexCompiled, compiledTCount, reindexStraight_instantiate]
    exact yNegateProgram_tCount cursor _ hist
  · intro cursor hist
    unfold placedBatchSource
    rw [← rowBatchSource_eq C Q ρ w Q' h]
    simp only [relabelCompiled, compiledTCount, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount,
      batchedEndpointProgram, lookupProgram_tCount, batchOps_source]
  · intro cursor hist
    simp only [reindexCompiled, compiledTCount, reindexStraight_instantiate]
    exact yNegateProgram_tCount cursor _ hist

theorem rowWindow_tCount (C : Fin 983040 → PointCoeff) (Q : Point) (ρ : Fin 32768 → Fin 983040)
    (w : OddWindow) (Q' : Point) (hQ' : order • Q' = 0) (h : RowsLike C Q ρ w Q')
    (start : Nat) (history : Fin start → Bool) :
    (((rowWindow ρ).program start).instantiate (readConstant C Q) history).tCount = 514030776 := by
  have hc := surroundCompiled_tCount (signedAddressCircuit 836 854 pointLookupAddress)
    (signedAddressCircuit 836 854 pointLookupAddress) (rowWindowCore ρ 0)
    (sequenceCircuit (batchedWindowSources Q' w)) (readConstant C Q) Fin.elim0
    (rowWindowCore_tCount C Q ρ w Q' hQ' h 0 Fin.elim0)
  simp only [AdaptiveCircuit.tCount, adaptive_tCount_seq, signedAddressCircuit_tCount,
    Nat.zero_add, Nat.add_zero, batchedWindowSources_tCount] at hc
  simp only [rowWindow, closedWindow_run, relabelStraight_instantiate, AdaptiveCircuit.relabel_tCount]
  change compiledTCount (rowWindowPrepared ρ 0) (readConstant C Q) Fin.elim0 = _
  unfold rowWindowPrepared
  exact hc

theorem rowCoordinate_count (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (reindexCompiled ρ (coordinateProgram start)).1 = 30272702 :=
  sharedCoordinateProgram_count (.left 0) start

theorem rowYNegate_count (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (reindexCompiled ρ (yNegateProgram start)).1 = 1022 :=
  sharedYNegateProgram_count (.left 0) start

theorem rowPlacedBatch_count (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (relabelCompiled batchPlacement
      (batchedEndpointProgram (rowBatchRows ρ) 1024 batchWindowTree 836 pointLookupPath start)).1 = 458738 := by
  simp only [relabelCompiled]
  rw [batchedEndpointProgram_count _ _ _ _ _ _ batchWindowTree_layout]
  have h := tableAddressTree_nodes pointLookupAddress 0 1
  change batchWindowTree.internalNodes + 1 = 32768 at h
  omega

theorem rowWindowCore_count (ρ : Fin 32768 → Fin 983040) (start : Nat) :
    (rowWindowCore ρ start).1 = 30733484 := by
  simp only [rowWindowCore, rowWindowSegments, sequenceProgram, appendCompiled,
    rowCoordinate_count, rowYNegate_count, rowPlacedBatch_count]

theorem rowWindow_count (ρ : Fin 32768 → Fin 983040) : (rowWindow ρ).count = 30733484 := by
  unfold rowWindow closedWindow
  change 0 + (rowWindowPrepared ρ 0).1 = 30733484
  rw [Nat.zero_add]
  unfold rowWindowPrepared
  rw [surroundCompiled_count, rowWindowCore_count]
end ShorECDLP.Paper2607_13816.ChallengeMigration
