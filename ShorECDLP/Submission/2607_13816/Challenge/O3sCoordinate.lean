import ShorECDLP.Submission.«2607_13816».Challenge.B1Resources

/-!
# B1.9a: B1's coordinate program with parametric wiring

R0's coordinate program (`coordinateProgram`, `sharedCoordinateProgram`) hard-codes a 15-bit
address bank (`pointLookupAddress`, wires 839–853), a 15-wire lookup path (`pointLookupPath`,
519–533), the sign wire 854 and the row map of a 32,768-row window table. Layout O3s
(`research/notes/B1.9-design.md` §3) needs two narrow instances inside one 16-wire bank: a 9-bit
addition (8 address wires and a sign) and a 7-bit addition (6 address wires and a sign).

This file rebuilds the one-segment coordinate program on R0's parametric lookup core
(`lookupProgram n`, `unaryLookupOps`, `tableAddressTree`, `lookupModularAddProgram`,
`signedLookupModularAddProgram`) with the address wires `addr`, the lookup path `path`, the sign
wire `sign`, the table size `n` and the row map `row : Nat → Fin n` as parameters:

- **Programs.** `fieldLoadAt`, `fieldLookupAddAt`, `yNegateAt`, `signedFieldAt`,
  `coordinateSegmentsAt`, `coordinateProgramAt` (the parametric `coordinateProgram`).
- **Sources.** `lookupXAt`, `signedLookupYAt`, `coordinateSourceAt` (the parametric
  `signedLookupCoordinateProgram`); at R0's wiring the source is R0's, by `rfl`
  (`coordinateSourceAt_standard`).
- **Run.** `coordinateProgramAt_run`: read from any coefficient table, the program runs as the source
  over the point table `pointTableAt coeffs Q row`. No hypothesis on `Q`.
- **Counts**, for every address/path layout with `addr.length ≤ path.length` and
  `(836 :: addr ++ path).Nodup`:
  - T: `coordinateSourceAt_tCount`, `coordinateProgramAt_tCount_uniform` (every constant read):
    `507909836 + 70 * (2^addr.length - 1)`;
  - records: `coordinateSourceAt_measurementCount`, `coordinateProgramAt_count`:
    `29945032 + 10 * (2^addr.length - 1)`;
  - gate slots: `coordinateProgramAt_slots`: at most `1367966936 + 2660 * 2^addr.length`;
  - support: `coordinateProgramAt_support_static` (inside `coordinateBaseSupport` when the wiring is).
  At 15 address bits the counts are R0's 510,203,526 T and 30,272,702 records
  (`coordinateProgramAt_tCount_standard`), at 8 bits 507,927,686 and 29,947,582, at 6 bits 507,914,246
  and 29,945,662.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## The parametric programs -/

/-- R0's `fieldLoadOps` with the address wires, path and row map as parameters. -/
def fieldLoadOpsAt (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (field : PointField) :
    List (LookupOp n) :=
  unaryLookupOps (fun l q => fieldLeaf (row l) field q) (tableAddressTree addr 0 1) 836 path

/-- One field-word load; its record count is the lookup's (`fieldLoadAt_count`). -/
def fieldLoadAt (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (field : PointField)
    (start : Nat) : (count : Nat) × Straight n start (start+count) :=
  ⟨lookupMeasurements (fieldLoadOpsAt n row addr path field),
    lookupProgram n (fieldLoadOpsAt n row addr path field) start⟩

/-- R0's `fieldLookupAddProgram`: load, modular addition into `acc`, clear. -/
def fieldLookupAddAt (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (field : PointField)
    (acc : List Wire) (start : Nat) : (count : Nat) × Straight n start (start+count) :=
  let load := fieldLoadAt n row addr path field start
  let add := modularAddProgram n (start+load.1) (List.range' 7 256) acc
    secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558
  appendCompiled load (appendCompiled add (fieldLoadAt n row addr path field (start+load.1+add.1)))

/-- R0's `yNegateProgram` with the sign wire as a parameter. -/
def yNegateAt (n : Nat) (sign : Wire) (start : Nat) : (count : Nat) × Straight n start (start+count) :=
  negativeNegateProgram n start (List.range' 580 256) (List.range' 7 256)
    (constantBits 256 ShorECDLP.p) sign 559 560 561 558

/-- R0's `signedFieldProgram`: the Y lookup-add between two sign-controlled negations. -/
def signedFieldAt (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (sign : Wire)
    (field : PointField) (start : Nat) : (count : Nat) × Straight n start (start+count) :=
  let before := yNegateAt n sign start
  let lookup := fieldLookupAddAt n row addr path field (List.range' 580 256) (start+before.1)
  let after := yNegateAt n sign (start+before.1+lookup.1)
  appendCompiled before (appendCompiled lookup after)

/-- R0's nine coordinate segments (`coordinateSegments`) with parametric wiring. -/
def coordinateSegmentsAt (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (sign : Wire) :
    List (FixedSegment n) :=
  [fieldLookupAddAt n row addr path .negX (List.range' 263 256), signedFieldAt n row addr path sign .negY,
   zeroDivisionProgram n, pointSquareProgram n,
   fieldLookupAddAt n row addr path .tripleX (List.range' 263 256), zeroMultiplicationProgram n,
   xNegateProgram n, fieldLookupAddAt n row addr path .x (List.range' 263 256),
   signedFieldAt n row addr path sign .negY]

/-- B1's one-segment coordinate program with parametric wiring and rows. -/
def coordinateProgramAt (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (sign : Wire)
    (start : Nat) : (count : Nat) × Straight n start (start+count) :=
  sequenceProgram n (coordinateSegmentsAt n row addr path sign) start

/-! ## The parametric sources -/

noncomputable section

/-- R0's `fig14LookupX` with the address wires and path as parameters. -/
def lookupXAt (addr path : List Wire) (table : Nat → Nat) : AdaptiveCircuit :=
  lookupModularAddProgram table addr path (List.range' 7 256) (List.range' 263 256)
    secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558

/-- R0's `signedPointLookupY` with the address wires, path and sign wire as parameters. -/
def signedLookupYAt (addr path : List Wire) (sign : Wire) (table : Nat → Nat) : AdaptiveCircuit :=
  signedLookupModularAddProgram table addr path (List.range' 7 256) (List.range' 580 256)
    secp256k1ReductionConstantBits ShorECDLP.p 836 sign 559 560 561 558

/-- R0's `signedLookupCoordinateProgram` with parametric wiring. -/
def coordinateSourceAt (addr path : List Wire) (sign : Wire) (x y : Nat → Nat) : AdaptiveCircuit :=
  ((((((((lookupXAt addr path (fun a => (ShorECDLP.p-x a)%ShorECDLP.p)).seq
    (signedLookupYAt addr path sign (fun a => (ShorECDLP.p-y a)%ShorECDLP.p))).seq
    secp256k1ZeroAllowedDivision).seq fig14SquareSubtract).seq
    (lookupXAt addr path (fun a => (3*x a)%ShorECDLP.p))).seq
    secp256k1ZeroAllowedMultiplication).seq fig14Negate).seq
    (lookupXAt addr path (fun a => x a%ShorECDLP.p))).seq
    (signedLookupYAt addr path sign (fun a => (ShorECDLP.p-y a)%ShorECDLP.p))

/-- At R0's wiring the parametric source is R0's source. -/
theorem coordinateSourceAt_standard (x y : Nat → Nat) :
    coordinateSourceAt pointLookupAddress pointLookupPath 854 x y = signedLookupCoordinateProgram x y :=
  rfl

/-- The point table read by the leaves: label `l` reads row `row l`. -/
def pointTableAt {n : Nat} (coeffs : Fin n → PointCoeff) (Q : Point) (row : Nat → Fin n) :
    Nat → Point :=
  fun l => constantPoint Q (coeffs (row l))

/-- The nine sources, stage by stage, with field-valued tables (R0's `coordinateSources`). -/
def coordinateSourcesAt (addr path : List Wire) (sign : Wire) (T : Nat → Point) :
    List AdaptiveCircuit :=
  [lookupXAt addr path (fun l => fieldValue (T l) .negX),
   signedLookupYAt addr path sign (fun l => fieldValue (T l) .negY),
   secp256k1ZeroAllowedDivision, fig14SquareSubtract,
   lookupXAt addr path (fun l => fieldValue (T l) .tripleX),
   secp256k1ZeroAllowedMultiplication, fig14Negate,
   lookupXAt addr path (fun l => fieldValue (T l) .x),
   signedLookupYAt addr path sign (fun l => fieldValue (T l) .negY)]

theorem coordinateSourcesAt_eq (addr path : List Wire) (sign : Wire) (T : Nat → Point) :
    sequenceCircuit (coordinateSourcesAt addr path sign T) =
      coordinateSourceAt addr path sign (fun l => fieldValue (T l) .x) (fun l => fieldValue (T l) .y) := by
  simp only [coordinateSourcesAt, sequenceCircuit, coordinateSourceAt, adaptive_seq_assoc,
    adaptive_seq_done, field_negX, field_negY, field_tripleX, field_x_mod]

end

/-! ## Run lemmas -/

theorem fieldLoadOpsAt_circuit (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (coeffs : Fin n → PointCoeff) (Q : Point) :
    lookupCircuit (readConstant coeffs Q) (fieldLoadOpsAt n row addr path field) =
      tableLookupProgram
        (fun l => tableWordMask (List.range' 7 256) (fieldValue (pointTableAt coeffs Q row l) field))
        addr 836 path := by
  rw [fieldLoadOpsAt, unaryLookupOps_circuit]
  unfold tableLookupProgram tableLookup
  apply unaryAction_leaf_congr
  intro l _ q
  rw [fieldLeaf_instantiate]
  rfl

theorem fieldLoadAt_run (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (start : Nat) (coeffs : Fin n → PointCoeff) (Q : Point)
    (history : Fin start → Bool) :
    ((fieldLoadAt n row addr path field start).2.instantiate (readConstant coeffs Q) history).run =
      (tableLookupProgram
        (fun l => tableWordMask (List.range' 7 256) (fieldValue (pointTableAt coeffs Q row l) field))
        addr 836 path).run := by
  simp only [fieldLoadAt]
  rw [lookupProgram_run, fieldLoadOpsAt_circuit]

attribute [local irreducible] fieldLoadAt modularAddProgram

theorem fieldLookupAddAt_run (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (acc : List Wire) (start : Nat) (coeffs : Fin n → PointCoeff) (Q : Point)
    (hl : acc.length = 256) (history : Fin start → Bool) :
    compiledRun (fieldLookupAddAt n row addr path field acc start) (readConstant coeffs Q) history =
      (lookupModularAddProgram (fun l => fieldValue (pointTableAt coeffs Q row l) field)
        addr path (List.range' 7 256) acc secp256k1ReductionConstantBits
        ShorECDLP.p 836 559 560 561 558).run := by
  let read := readConstant coeffs Q
  let lookup := tableLookupProgram
    (fun l => tableWordMask (List.range' 7 256) (fieldValue (pointTableAt coeffs Q row l) field))
    addr 836 path
  let load := fieldLoadAt n row addr path field start
  let add := modularAddProgram n (start+load.1) (List.range' 7 256) acc
    secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558
  let target := controlledModularAdd (List.range' 7 256) acc secp256k1ReductionConstantBits
    ShorECDLP.p 836 559 560 561 558
  have addRun : ∀ h, (add.2.instantiate read h).run = target.run := by
    intro h
    exact modularAddProgram_run n _ _ acc _ _ _ _ _ _ _
      (by simp [hl]) (by simp [secp256k1ReductionConstantBits, hl]) (by omega) read h
  have suffixRun : ∀ h, compiledRun
      (appendCompiled add (fieldLoadAt n row addr path field (start+load.1+add.1))) read h =
      (target.seq lookup).run := by
    intro h
    rw [appendCompiled_run add (fieldLoadAt n row addr path field (start+load.1+add.1)) read h lookup
      (fun h => fieldLoadAt_run n row addr path field _ coeffs Q h),
      AdaptiveCircuit.run_seq, addRun h, ← AdaptiveCircuit.run_seq]
  change compiledRun
    (appendCompiled load
      (appendCompiled add (fieldLoadAt n row addr path field (start+load.1+add.1)))) read history = _
  rw [appendCompiled_run _ _ _ _ (target.seq lookup) suffixRun, AdaptiveCircuit.run_seq,
    fieldLoadAt_run n row addr path field start coeffs Q history, ← AdaptiveCircuit.run_seq,
    ← adaptive_seq_assoc]
  rfl

theorem yNegateAt_run (n : Nat) (sign : Wire) (start : Nat) (read : ConstantBit n → Bool)
    (history : Fin start → Bool) :
    compiledRun (yNegateAt n sign start) read history =
      (negativeControlledModularNegate (List.range' 580 256) (List.range' 7 256)
        (constantBits 256 ShorECDLP.p) sign 559 560 561 558).run := by
  exact negativeNegateProgram_run n start _ _ _ _ _ _ _ _
    (by simp) (by rw [constantBits_length, List.length_range']) (by simp) read history

attribute [local irreducible] fieldLookupAddAt yNegateAt

theorem signedFieldAt_run (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (sign : Wire)
    (field : PointField) (start : Nat) (coeffs : Fin n → PointCoeff) (Q : Point)
    (history : Fin start → Bool) :
    compiledRun (signedFieldAt n row addr path sign field start) (readConstant coeffs Q) history =
      (signedLookupYAt addr path sign (fun l => fieldValue (pointTableAt coeffs Q row l) field)).run := by
  unfold signedFieldAt
  dsimp only
  unfold signedLookupYAt signedLookupModularAddProgram
  simp only [List.length_range']
  rw [adaptive_seq_assoc]
  apply appendCompiled_run_eq
  · exact yNegateAt_run n sign start _ history
  · intro h
    apply appendCompiled_run_eq
    · exact fieldLookupAddAt_run n row addr path field _ _ coeffs Q (by simp) h
    · intro h
      exact yNegateAt_run n sign _ _ h

attribute [local irreducible] signedFieldAt

/-- The parametric coordinate program runs as the parametric source over the point table read
from the coefficient rows. -/
theorem coordinateProgramAt_run (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (sign : Wire)
    (start : Nat) (coeffs : Fin n → PointCoeff) (Q : Point) (history : Fin start → Bool) :
    compiledRun (coordinateProgramAt n row addr path sign start) (readConstant coeffs Q) history =
      (coordinateSourceAt addr path sign (fun l => fieldValue (pointTableAt coeffs Q row l) .x)
        (fun l => fieldValue (pointTableAt coeffs Q row l) .y)).run := by
  unfold coordinateProgramAt
  rw [← coordinateSourcesAt_eq]
  apply sequenceProgram_run
  unfold coordinateSegmentsAt coordinateSourcesAt
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ (List.Forall₂.nil)))))))))
  · intro cursor h
    exact fieldLookupAddAt_run n row addr path .negX _ cursor coeffs Q (by simp) h
  · intro cursor h
    exact signedFieldAt_run n row addr path sign .negY cursor coeffs Q h
  · intro cursor h
    exact zeroDivisionProgram_run n cursor _ h
  · intro cursor h
    exact pointSquareProgram_run n cursor _ h
  · intro cursor h
    exact fieldLookupAddAt_run n row addr path .tripleX _ cursor coeffs Q (by simp) h
  · intro cursor h
    exact zeroMultiplicationProgram_run n cursor _ h
  · intro cursor h
    exact xNegateProgram_run n cursor _ h
  · intro cursor h
    exact fieldLookupAddAt_run n row addr path .x _ cursor coeffs Q (by simp) h
  · intro cursor h
    exact signedFieldAt_run n row addr path sign .negY cursor coeffs Q h

/-! ## T counts for every constant read -/

private theorem o3s_leaf_t_zero {n : Nat} (q : Wire) (ports : List (ConstantBit n × Wire))
    (read : ConstantBit n → Bool) :
    ShorECDLP.tCount ((lookupLeafGates q ports).flatMap (TemplateGate.instantiate read)) = 0 := by
  rw [lookupLeafGates_instantiate]
  induction ports.filter (fun p => read p.1) with
  | nil => rfl
  | cons p ps ih => simpa [ShorECDLP.tCount, tCost] using ih

private theorem o3s_unary_t_congr (tree : UnaryActionTree) (f g : Nat → Wire → Circuit)
    (h : ∀ l w, ShorECDLP.tCount (f l w) = ShorECDLP.tCount (g l w))
    (q : Wire) (anc : List Wire) :
    (unaryAction .inc f tree q anc).tCount = (unaryAction .inc g tree q anc).tCount := by
  induction tree generalizing q anc with
  | leaf l => simp [unaryAction, AdaptiveCircuit.tCount, h]
  | node b z o ihz iho => cases anc <;>
      simp only [unaryAction, AdaptiveCircuit.tCount, adaptive_tCount_seq, ihz, iho]

/-- A field load costs `7 * (2^addr.length - 1)` T under every constant read: its leaves are
CX gates. -/
theorem fieldLoadAt_tCount (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (start : Nat) (hl : addr.length ≤ path.length)
    (hn : (836 :: addr ++ path).Nodup) (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    compiledTCount (fieldLoadAt n row addr path field start) read history =
      7 * (2^addr.length - 1) := by
  have he : compiledTCount (fieldLoadAt n row addr path field start) read history =
      (tableLookupProgram (fun _ => []) addr 836 path).tCount := by
    unfold fieldLoadAt compiledTCount
    rw [lookupProgram_tCount, fieldLoadOpsAt, unaryLookupOps_circuit]
    unfold tableLookupProgram tableLookup
    apply o3s_unary_t_congr
    intro l w
    simp only [fieldLeaf, o3s_leaf_t_zero, tableXorGates, List.map_nil]
    rfl
  rw [he, tableLookupProgram_tCount _ _ _ _ hl hn]

theorem fieldLookupAddAt_tCount (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (acc : List Wire) (start : Nat) (hl : addr.length ≤ path.length)
    (hn : (836 :: addr ++ path).Nodup) (ha : acc.length = 256) (read : ConstantBit n → Bool)
    (history : Fin start → Bool) :
    compiledTCount (fieldLookupAddAt n row addr path field acc start) read history =
      (controlledModularAdd (List.range' 7 256) acc secp256k1ReductionConstantBits
        ShorECDLP.p 836 559 560 561 558).tCount + 14 * (2^addr.length - 1) := by
  let load := fieldLoadAt n row addr path field start
  let add := modularAddProgram n (start+load.1) (List.range' 7 256) acc
    secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558
  let target := controlledModularAdd (List.range' 7 256) acc secp256k1ReductionConstantBits
    ShorECDLP.p 836 559 560 561 558
  have addT : ∀ h, (add.2.instantiate read h).tCount = target.tCount := by
    intro h
    exact modularAddProgram_tCount n _ _ acc _ _ _ _ _ _ _
      (by simp [ha]) (by simp [secp256k1ReductionConstantBits, ha]) (by omega) read h
  have suffixT : ∀ h, compiledTCount
      (appendCompiled add (fieldLoadAt n row addr path field (start+load.1+add.1))) read h =
      target.tCount + 7 * (2^addr.length - 1) := by
    intro h
    rw [appendCompiled_tCount add (fieldLoadAt n row addr path field (start+load.1+add.1)) read h
      (7 * (2^addr.length - 1)) (fun h => fieldLoadAt_tCount n row addr path field _ hl hn read h),
      addT h]
  unfold fieldLookupAddAt
  change compiledTCount
    (appendCompiled load
      (appendCompiled add (fieldLoadAt n row addr path field (start+load.1+add.1)))) read history = _
  rw [appendCompiled_tCount _ _ _ _ (target.tCount + 7 * (2^addr.length - 1)) suffixT]
  have h0 := fieldLoadAt_tCount n row addr path field start hl hn read history
  unfold compiledTCount at h0
  rw [h0]
  dsimp only [target]
  omega

theorem yNegateAt_tCount (n : Nat) (sign : Wire) (start : Nat) (read : ConstantBit n → Bool)
    (history : Fin start → Bool) :
    compiledTCount (yNegateAt n sign start) read history =
      (negativeControlledModularNegate (List.range' 580 256) (List.range' 7 256)
        (constantBits 256 ShorECDLP.p) sign 559 560 561 558).tCount := by
  unfold yNegateAt
  exact negativeNegateProgram_tCount n start _ _ _ _ _ _ _ _
    (by simp) (by rw [constantBits_length, List.length_range']) (by simp) read history

/-- R0's sign negation has the same counts for every sign wire (its primitive vector does not
depend on the control). -/
theorem o3s_negate_counts (sign : Wire) :
    (negativeControlledModularNegate (List.range' 580 256) (List.range' 7 256)
      (constantBits 256 ShorECDLP.p) sign 559 560 561 558).tCount = 21434 ∧
    (negativeControlledModularNegate (List.range' 580 256) (List.range' 7 256)
      (constantBits 256 ShorECDLP.p) sign 559 560 561 558).measurementCount = 1022 := by
  have h := controlledModularNegate256_primitive_exact (List.range' 580 256) (List.range' 7 256)
    (constantBits 256 ShorECDLP.p) sign 559 560 561 558 (by simp) (by simp) (by simp)
  have he : primitiveResources (controlledModularNegate (List.range' 580 256) (List.range' 7 256)
      (constantBits 256 ShorECDLP.p) sign 559 560 561 558) = ⟨3068,4088,12983,3062,0,1022⟩ := by
    rw [h]
    decide +kernel
  have ht := primitiveResources_T_of_no_phase _ (congrArg PrimitiveResources.phase he)
  rw [he] at ht
  have hm := congrArg PrimitiveResources.measurements he
  have hn := negativeControlledModularNegate_resources (List.range' 580 256) (List.range' 7 256)
    (constantBits 256 ShorECDLP.p) sign 559 560 561 558
  rw [hn.1, hn.2]
  exact ⟨ht, by simpa only [primitiveResources] using hm⟩

theorem signedFieldAt_tCount (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (sign : Wire)
    (field : PointField) (start : Nat) (hl : addr.length ≤ path.length)
    (hn : (836 :: addr ++ path).Nodup) (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    compiledTCount (signedFieldAt n row addr path sign field start) read history =
      2 * 21434 + (controlledModularAdd (List.range' 7 256) (List.range' 580 256)
        secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558).tCount +
        14 * (2^addr.length - 1) := by
  let before := yNegateAt n sign start
  let lookup := fieldLookupAddAt n row addr path field (List.range' 580 256) (start+before.1)
  let after := yNegateAt n sign (start+before.1+lookup.1)
  have hneg := (o3s_negate_counts sign).1
  have suffixT : ∀ h, compiledTCount (appendCompiled lookup after) read h =
      (controlledModularAdd (List.range' 7 256) (List.range' 580 256)
        secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558).tCount +
        14 * (2^addr.length - 1) + 21434 := by
    intro h
    rw [appendCompiled_tCount lookup after read h 21434
      (fun h => (yNegateAt_tCount n sign _ read h).trans hneg)]
    have hf := fieldLookupAddAt_tCount n row addr path field (List.range' 580 256) (start+before.1)
      hl hn (by simp) read h
    unfold compiledTCount at hf
    rw [hf]
  unfold signedFieldAt
  change compiledTCount (appendCompiled before (appendCompiled lookup after)) read history = _
  rw [appendCompiled_tCount _ _ _ _ _ suffixT]
  have hb := (yNegateAt_tCount n sign start read history).trans hneg
  unfold compiledTCount at hb
  rw [hb]
  omega

/-- The parametric source costs `507909836 + 70 * (2^addr.length - 1)` T: R0's 510,203,526 minus
ten 15-bit lookups plus ten `addr`-bit lookups. -/
theorem coordinateSourceAt_tCount (addr path : List Wire) (sign : Wire) (x y : Nat → Nat)
    (hl : addr.length ≤ path.length) (hn : (836 :: addr ++ path).Nodup) :
    (coordinateSourceAt addr path sign x y).tCount = 507909836 + 70 * (2^addr.length - 1) := by
  have h0 := (coordinate_numeric_counts x y).1
  rw [← coordinateSourceAt_standard] at h0
  have hX (a p : List Wire) (hl : a.length ≤ p.length) (hn : (836 :: a ++ p).Nodup)
      (t : Nat → Nat) : (lookupXAt a p t).tCount =
      (controlledModularAdd (List.range' 7 256) (List.range' 263 256) secp256k1ReductionConstantBits
        ShorECDLP.p 836 559 560 561 558).tCount + 14 * (2^a.length - 1) :=
    (lookupModularAddProgram_resources t a p _ _ _ _ _ _ _ _ _ hl hn).1
  have hY (a p : List Wire) (sg : Wire) (hl : a.length ≤ p.length) (hn : (836 :: a ++ p).Nodup)
      (t : Nat → Nat) : (signedLookupYAt a p sg t).tCount =
      2 * 21434 + (controlledModularAdd (List.range' 7 256) (List.range' 580 256)
        secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558).tCount +
        14 * (2^a.length - 1) := by
    have h := (signedLookupModularAddProgram_resources t a p (List.range' 7 256) (List.range' 580 256)
      secp256k1ReductionConstantBits ShorECDLP.p 836 sg 559 560 561 558 hl hn).1
    simp only [List.length_range'] at h
    rw [(o3s_negate_counts sg).1] at h
    exact h
  have hl0 : pointLookupAddress.length ≤ pointLookupPath.length := by decide
  have hn0 : (836 :: pointLookupAddress ++ pointLookupPath).Nodup := by decide
  simp only [coordinateSourceAt, adaptive_tCount_seq] at h0 ⊢
  simp only [hX _ _ hl hn, hY _ _ _ hl hn]
  simp only [hX _ _ hl0 hn0, hY _ _ _ hl0 hn0] at h0
  simp only [pointLookupAddress, List.length_range'] at h0
  norm_num at h0
  omega

theorem coordinateSourceAt_measurementCount (addr path : List Wire) (sign : Wire) (x y : Nat → Nat)
    (hl : addr.length ≤ path.length) (hn : (836 :: addr ++ path).Nodup) :
    (coordinateSourceAt addr path sign x y).measurementCount =
      29945032 + 10 * (2^addr.length - 1) := by
  have h0 := (coordinate_numeric_counts x y).2
  rw [← coordinateSourceAt_standard] at h0
  have hX (a p : List Wire) (hl : a.length ≤ p.length) (hn : (836 :: a ++ p).Nodup)
      (t : Nat → Nat) : (lookupXAt a p t).measurementCount =
      (controlledModularAdd (List.range' 7 256) (List.range' 263 256) secp256k1ReductionConstantBits
        ShorECDLP.p 836 559 560 561 558).measurementCount + 2 * (2^a.length - 1) :=
    (lookupModularAddProgram_resources t a p _ _ _ _ _ _ _ _ _ hl hn).2
  have hY (a p : List Wire) (sg : Wire) (hl : a.length ≤ p.length) (hn : (836 :: a ++ p).Nodup)
      (t : Nat → Nat) : (signedLookupYAt a p sg t).measurementCount =
      2 * 1022 + (controlledModularAdd (List.range' 7 256) (List.range' 580 256)
        secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558).measurementCount +
        2 * (2^a.length - 1) := by
    have h := (signedLookupModularAddProgram_resources t a p (List.range' 7 256) (List.range' 580 256)
      secp256k1ReductionConstantBits ShorECDLP.p 836 sg 559 560 561 558 hl hn).2
    simp only [List.length_range'] at h
    rw [(o3s_negate_counts sg).2] at h
    exact h
  have hl0 : pointLookupAddress.length ≤ pointLookupPath.length := by decide
  have hn0 : (836 :: pointLookupAddress ++ pointLookupPath).Nodup := by decide
  simp only [coordinateSourceAt, modularMeasurements_seq] at h0 ⊢
  simp only [hX _ _ hl hn, hY _ _ _ hl hn]
  simp only [hX _ _ hl0 hn0, hY _ _ _ hl0 hn0] at h0
  simp only [pointLookupAddress, List.length_range'] at h0
  norm_num at h0
  omega

/-- The parametric program costs exactly the source's T under every constant read. -/
theorem coordinateProgramAt_tCount_uniform (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (sign : Wire) (start : Nat) (hl : addr.length ≤ path.length) (hn : (836 :: addr ++ path).Nodup)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    compiledTCount (coordinateProgramAt n row addr path sign start) read history =
      507909836 + 70 * (2^addr.length - 1) := by
  have hX (field : PointField) (acc : List Wire) (ha : acc.length = 256) (cursor : Nat)
      (h : Fin cursor → Bool) (t : Nat → Nat) (hacc : acc = List.range' 263 256) :
      compiledTCount (fieldLookupAddAt n row addr path field acc cursor) read h =
        (lookupXAt addr path t).tCount := by
    subst hacc
    rw [fieldLookupAddAt_tCount n row addr path field _ cursor hl hn ha read h]
    exact (lookupModularAddProgram_resources t addr path _ _ _ _ _ _ _ _ _ hl hn).1.symm
  have hY (field : PointField) (cursor : Nat) (h : Fin cursor → Bool) (t : Nat → Nat) :
      compiledTCount (signedFieldAt n row addr path sign field cursor) read h =
        (signedLookupYAt addr path sign t).tCount := by
    rw [signedFieldAt_tCount n row addr path sign field cursor hl hn read h]
    have h := (signedLookupModularAddProgram_resources t addr path (List.range' 7 256)
      (List.range' 580 256) secp256k1ReductionConstantBits ShorECDLP.p 836 sign 559 560 561 558 hl hn).1
    simp only [List.length_range'] at h
    rw [(o3s_negate_counts sign).1] at h
    exact h.symm
  have hseq : compiledTCount (coordinateProgramAt n row addr path sign start) read history =
      (sequenceCircuit (coordinateSourcesAt addr path sign (fun _ => 0))).tCount := by
    unfold coordinateProgramAt
    apply sequenceProgram_tCount
    unfold coordinateSegmentsAt coordinateSourcesAt
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.nil)))))))))
    · intro cursor h; exact hX .negX _ (by simp) cursor h _ rfl
    · intro cursor h; exact hY .negY cursor h _
    · intro cursor h; exact zeroDivisionProgram_tCount n cursor _ h
    · intro cursor h; exact pointSquareProgram_tCount n cursor _ h
    · intro cursor h; exact hX .tripleX _ (by simp) cursor h _ rfl
    · intro cursor h; exact zeroMultiplicationProgram_tCount n cursor _ h
    · intro cursor h; exact xNegateProgram_tCount n cursor _ h
    · intro cursor h; exact hX .x _ (by simp) cursor h _ rfl
    · intro cursor h; exact hY .negY cursor h _
  rw [hseq, coordinateSourcesAt_eq, coordinateSourceAt_tCount _ _ _ _ _ hl hn]

/-- The parametric program's record count. -/
theorem coordinateProgramAt_count (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (sign : Wire) (start : Nat) (hl : addr.length ≤ path.length) (hn : (836 :: addr ++ path).Nodup) :
    (coordinateProgramAt n row addr path sign start).1 = 29945032 + 10 * (2^addr.length - 1) := by
  have h := compiled_count_of_run (coordinateProgramAt n row addr path sign start)
    (readConstant (fun _ => coefficients 0 0) (0 : Point)) (fun _ => false) _
    (coordinateProgramAt_run n row addr path sign start (fun _ => coefficients 0 0) 0 (fun _ => false))
  exact h.trans (coordinateSourceAt_measurementCount _ _ _ _ _ hl hn)

/-- At R0's 15-bit wiring the counts are R0's (`coordinate_numeric_counts`). -/
theorem coordinateProgramAt_tCount_standard :
    507909836 + 70 * (2^pointLookupAddress.length - 1) = 510203526 ∧
    29945032 + 10 * (2^pointLookupAddress.length - 1) = 30272702 := by
  decide

/-! ## Gate slots -/

theorem fieldLoadAt_slots (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (start : Nat) :
    (fieldLoadAt n row addr path field start).2.gateSlots ≤
      256 * 2^addr.length + 10 * (2^addr.length - 1) := by
  simp only [fieldLoadAt, lookupProgram_slots, fieldLoadOpsAt]
  have h := unaryLookupOps_slots_le (fun l q => fieldLeaf (row l) field q) 256
    (fun l q => (fieldLeaf_slots _ field q).le) (tableAddressTree addr 0 1) 836 path
  have hn := tableAddressTree_nodes addr 0 1
  omega

theorem fieldLookupAddAt_slots (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (acc : List Wire) (start : Nat) (ha : acc.length = 256) :
    (fieldLookupAddAt n row addr path field acc start).2.gateSlots ≤
      2 * (256 * 2^addr.length + 10 * (2^addr.length - 1)) + 16903 := by
  have h (s : Nat) := fieldLoadAt_slots n row addr path field s
  have ha' (s : Nat) := modularAddProgram_slots256 n s (List.range' 7 256) acc
    secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558
    (by simp only [List.length_range']) ha (by simp [secp256k1ReductionConstantBits])
  simp only [fieldLookupAddAt, appendCompiled_slots]
  grind only

theorem yNegateAt_slots (n : Nat) (sign : Wire) (start : Nat) :
    (yNegateAt n sign start).2.gateSlots ≤ 26372 := by
  have h := negativeNegateProgram_slots_le n start (List.range' 580 256) (List.range' 7 256)
    (constantBits 256 ShorECDLP.p) sign 559 560 561 558
    (by simp only [List.length_range']) (by rw [constantBits_length, List.length_range'])
    (by simp only [List.length_range']; decide)
  simp only [yNegateAt]
  simpa only [List.length_range'] using h

theorem signedFieldAt_slots (n : Nat) (row : Nat → Fin n) (addr path : List Wire) (sign : Wire)
    (field : PointField) (start : Nat) :
    (signedFieldAt n row addr path sign field start).2.gateSlots ≤
      2 * (256 * 2^addr.length + 10 * (2^addr.length - 1)) + 16903 + 2 * 26372 := by
  simp only [signedFieldAt, appendCompiled_slots]
  refine le_trans (Nat.add_le_add (yNegateAt_slots n sign _) (Nat.add_le_add
    (fieldLookupAddAt_slots n row addr path field (List.range' 580 256) _
      (by simp only [List.length_range'])) (yNegateAt_slots n sign _))) ?_
  omega

attribute [local irreducible] divisionProgram multiplicationProgram zeroDivisionProgram
  zeroMultiplicationProgram modularNegateProgram squareSubtractProgram pointSquareProgram
  xNegateProgram coordinateProgramAt

/-- Gate slots of the parametric program: R0's `coordinateProgram_slots` stage bounds with
`addr`-bit lookups. At 15 bits the bound is R0's stage sum 1,455,129,816. -/
theorem coordinateProgramAt_slots (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (sign : Wire) (start : Nat) :
    (coordinateProgramAt n row addr path sign start).2.gateSlots ≤
      1367966936 + 2660 * 2^addr.length := by
  have h := sequenceProgram_slots_le n (coordinateSegmentsAt n row addr path sign)
    ([2 * (256 * 2^addr.length + 10 * (2^addr.length - 1)) + 16903,
      2 * (256 * 2^addr.length + 10 * (2^addr.length - 1)) + 16903 + 2 * 26372,
      676000000, 15750663,
      2 * (256 * 2^addr.length + 10 * (2^addr.length - 1)) + 16903,
      676000000, 26370,
      2 * (256 * 2^addr.length + 10 * (2^addr.length - 1)) + 16903,
      2 * (256 * 2^addr.length + 10 * (2^addr.length - 1)) + 16903 + 2 * 26372] : List Nat) (by
      unfold coordinateSegmentsAt
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
        (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
        (List.Forall₂.cons ?_ List.Forall₂.nil))))))))
      · intro s; exact fieldLookupAddAt_slots _ _ _ _ _ _ s (by simp)
      · intro s; exact signedFieldAt_slots _ _ _ _ _ _ s
      · intro s; exact zeroDivisionProgram_slots _ s
      · intro s; exact pointSquareProgram_slots _ s
      · intro s; exact fieldLookupAddAt_slots _ _ _ _ _ _ s (by simp)
      · intro s; exact zeroMultiplicationProgram_slots _ s
      · intro s; exact xNegateProgram_slots _ s
      · intro s; exact fieldLookupAddAt_slots _ _ _ _ _ _ s (by simp)
      · intro s; exact signedFieldAt_slots _ _ _ _ _ _ s) start
  -- `rw`, not `simp`: simp's implicit defeq proof of the symbolic list sum makes the kernel
  -- peel the literals by `Nat.succ` (deep recursion).
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons,
    List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil] at h
  have hp : 1 ≤ 2^addr.length := Nat.one_le_two_pow
  unfold coordinateProgramAt
  omega

/-! ## Support -/

private theorem o3s_window_in_coordinate : windowBaseSupport ⊆ coordinateBaseSupport :=
  List.subset_cons_of_subset 837 (List.Subset.refl _)

theorem fieldLoadAt_support_static (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (start : Nat) (haddr : addr ⊆ windowBaseSupport)
    (hpath : path ⊆ windowBaseSupport) :
    straightWires (fieldLoadAt n row addr path field start).2 ⊆ windowBaseSupport := by
  have hl : ∀ op ∈ fieldLoadOpsAt n row addr path field, lookupOpWires op ⊆ windowBaseSupport := by
    apply unaryLookupOps_support
    · simp [windowBaseSupport]
    · exact hpath
    · intro z hz
      exact haddr ((tableAddressTree_mem_index addr 0 1 z).mp hz)
    · intro label q hq
      apply lookupLeafGates_support _ _ _ hq
      intro p hp
      have h := (List.of_mem_zip hp).2
      simp only [List.mem_range'_1] at h
      simp only [windowBaseSupport, List.mem_append, List.mem_range, List.mem_singleton,
        List.mem_range'_1]
      (try dsimp only [Wire] at *); omega
  simp only [fieldLoadAt, lookupProgram_support]
  intro z hz
  obtain ⟨op, hop, hz⟩ := List.mem_flatMap.mp hz
  exact hl op hop hz

theorem fieldLookupAddAt_support_static (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (acc : List Wire) (start : Nat) (haddr : addr ⊆ windowBaseSupport)
    (hpath : path ⊆ windowBaseSupport) (ha : acc ⊆ windowBaseSupport) (hlen : acc.length = 256) :
    straightWires (fieldLookupAddAt n row addr path field acc start).2 ⊆ windowBaseSupport := by
  have had cursor : straightWires (modularAddProgram n cursor (List.range' 7 256) acc
      secp256k1ReductionConstantBits ShorECDLP.p 836 559 560 561 558).2 ⊆ windowBaseSupport := by
    apply modularAddProgram_support
    all_goals try exact ha
    all_goals try simp [hlen, secp256k1ReductionConstantBits, windowBaseSupport]
    · intro w hw
      simp only [List.mem_range'_1] at hw
      simp only [List.mem_append, List.mem_range, List.mem_cons, List.mem_range'_1]
      (try dsimp only [Wire] at *); omega
  simp only [fieldLookupAddAt, appendCompiled_support, List.append_subset]
  exact ⟨fieldLoadAt_support_static _ _ _ _ _ _ haddr hpath, had _,
    fieldLoadAt_support_static _ _ _ _ _ _ haddr hpath⟩

theorem yNegateAt_support_static (n : Nat) (sign : Wire) (start : Nat)
    (hsign : sign ∈ windowBaseSupport) :
    straightWires (yNegateAt n sign start).2 ⊆ windowBaseSupport := by
  unfold yNegateAt
  apply negativeNegateProgram_support
  all_goals try exact hsign
  all_goals try simp [windowBaseSupport]
  all_goals intro w hw
  all_goals simp only [List.mem_append, List.mem_cons, List.mem_range'_1, List.mem_range] at hw ⊢
  all_goals (try dsimp only [Wire] at *); omega

theorem signedFieldAt_support_static (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (sign : Wire) (field : PointField) (start : Nat) (haddr : addr ⊆ windowBaseSupport)
    (hpath : path ⊆ windowBaseSupport) (hsign : sign ∈ windowBaseSupport) :
    straightWires (signedFieldAt n row addr path sign field start).2 ⊆ windowBaseSupport := by
  have hy : List.range' 580 256 ⊆ windowBaseSupport := by
    intro w hw
    simp only [List.mem_range'_1] at hw
    simp only [windowBaseSupport, List.mem_append, List.mem_range, List.mem_singleton,
      List.mem_range'_1]
    omega
  simp only [signedFieldAt, appendCompiled_support, List.append_subset]
  exact ⟨yNegateAt_support_static _ _ _ hsign,
    fieldLookupAddAt_support_static _ _ _ _ _ _ _ haddr hpath hy (by simp) ,
    yNegateAt_support_static _ _ _ hsign⟩

/-- With its wiring inside R0's source bank, the parametric program stays inside
`coordinateBaseSupport` (R0's `coordinateProgram_support_static`). -/
theorem coordinateProgramAt_support_static (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (sign : Wire) (start : Nat) (haddr : addr ⊆ windowBaseSupport)
    (hpath : path ⊆ windowBaseSupport) (hsign : sign ∈ windowBaseSupport) :
    straightWires (coordinateProgramAt n row addr path sign start).2 ⊆ coordinateBaseSupport := by
  have ha : List.range' 263 256 ⊆ windowBaseSupport := by
    intro w hw
    simp only [List.mem_range'_1] at hw
    simp only [windowBaseSupport, List.mem_append, List.mem_range, List.mem_singleton,
      List.mem_range'_1]
    omega
  have hf field cursor := (fieldLookupAddAt_support_static n row addr path field _ cursor haddr hpath
    ha (by simp)).trans o3s_window_in_coordinate
  have hs field cursor := (signedFieldAt_support_static n row addr path sign field cursor haddr hpath
    hsign).trans o3s_window_in_coordinate
  unfold coordinateProgramAt
  apply sequenceProgram_support
  intro seg hseg cursor
  simp only [coordinateSegmentsAt, List.mem_cons, List.mem_nil_iff, or_false] at hseg
  rcases hseg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hf _ _
  · exact hs _ _
  · exact zeroDivisionProgram_support_static _ _
  · exact (pointSquareProgram_support_static _ _).trans o3s_window_in_coordinate
  · exact hf _ _
  · exact zeroMultiplicationProgram_support_static _ _
  · exact (xNegateProgram_support_static _ _).trans o3s_window_in_coordinate
  · exact hf _ _
  · exact hs _ _

/-! ## Well-formedness -/

theorem fieldLoadOpsAt_physical (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (hl : addr.length ≤ path.length) (hn : (836 :: addr ++ path).Nodup)
    (hd : ∀ w ∈ 836 :: path, w ∉ List.range' 7 256) :
    ∀ op ∈ fieldLoadOpsAt n row addr path field, op.Physical := by
  apply unaryLookupOps_physical
  · exact tableAddressTree_layout _ _ _ _ _ hl hn
  · intro label control hc g hg
    simp only [fieldLeaf, lookupLeafGates, List.mem_map] at hg
    obtain ⟨⟨ref, target⟩, hm, rfl⟩ := hg
    have ht := (List.of_mem_zip hm).2
    change control ≠ target
    intro he
    subst he
    exact hd _ hc ht

theorem fieldLoadAt_wellFormed (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (start : Nat) (hl : addr.length ≤ path.length)
    (hn : (836 :: addr ++ path).Nodup) (hd : ∀ w ∈ 836 :: path, w ∉ List.range' 7 256) :
    (fieldLoadAt n row addr path field start).2.WellFormed := by
  unfold fieldLoadAt
  exact lookupProgram_wellFormed _ (fieldLoadOpsAt_physical n row addr path field hl hn hd) _

private theorem o3s_accumulator_layout (base : Nat) (hb : base = 263 ∨ base = 580) :
    ([836,559,560,561,558] ++ List.range' 7 256 ++ List.range' base 256).Nodup := by
  rcases hb with rfl | rfl
  all_goals
    simp only [List.nodup_append]
    refine ⟨⟨by decide, List.nodup_range', ?_⟩, List.nodup_range', ?_⟩
    all_goals
      intro a ha b hb he
      subst a
      simp at ha hb
      rcases ha with h | h | h | h | h
      all_goals omega

theorem fieldLookupAddAt_wellFormed (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (field : PointField) (acc : List Wire) (start : Nat) (hl : addr.length ≤ path.length)
    (hn : (836 :: addr ++ path).Nodup) (hd : ∀ w ∈ 836 :: path, w ∉ List.range' 7 256)
    (ha : acc.length = 256) (hnd : ([836,559,560,561,558] ++ List.range' 7 256 ++ acc).Nodup) :
    (fieldLookupAddAt n row addr path field acc start).2.WellFormed := by
  unfold fieldLookupAddAt
  dsimp only
  refine appendCompiled_wellFormed _ _ (fieldLoadAt_wellFormed n row addr path field start hl hn hd)
    (appendCompiled_wellFormed _ _ ?_ (fieldLoadAt_wellFormed n row addr path field _ hl hn hd))
  exact modularAddProgram_wellFormed _ _ _ _ _ _ _ _ _ _ _
    (by simpa using ha.symm) (by omega) (by simp [ha, secp256k1ReductionConstantBits]) hnd

theorem yNegateAt_wellFormed (n : Nat) (sign : Wire) (start : Nat)
    (hsign : ([sign,559,560,561,558] ++ List.range' 580 256 ++ List.range' 7 256).Nodup) :
    (yNegateAt n sign start).2.WellFormed := by
  unfold yNegateAt
  exact negativeNegateProgram_wellFormed _ _ _ _ _ _ _ _ _ _ (by simp [constantBits_length])
    (by simp) (by simp) hsign

theorem signedFieldAt_wellFormed (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (sign : Wire) (field : PointField) (start : Nat) (hl : addr.length ≤ path.length)
    (hn : (836 :: addr ++ path).Nodup) (hd : ∀ w ∈ 836 :: path, w ∉ List.range' 7 256)
    (hsign : ([sign,559,560,561,558] ++ List.range' 580 256 ++ List.range' 7 256).Nodup) :
    (signedFieldAt n row addr path sign field start).2.WellFormed := by
  unfold signedFieldAt
  exact appendCompiled_wellFormed _ _ (yNegateAt_wellFormed n sign _ hsign)
    (appendCompiled_wellFormed _ _
      (fieldLookupAddAt_wellFormed n row addr path field _ _ hl hn hd (by simp)
        (o3s_accumulator_layout _ (Or.inr rfl)))
      (yNegateAt_wellFormed n sign _ hsign))

/-- The parametric program is well formed for every lookup layout whose control and path avoid
the lookup word, and every sign wire outside the negation's registers. -/
theorem coordinateProgramAt_wellFormed (n : Nat) (row : Nat → Fin n) (addr path : List Wire)
    (sign : Wire) (start : Nat) (hl : addr.length ≤ path.length) (hn : (836 :: addr ++ path).Nodup)
    (hd : ∀ w ∈ 836 :: path, w ∉ List.range' 7 256)
    (hsign : ([sign,559,560,561,558] ++ List.range' 580 256 ++ List.range' 7 256).Nodup) :
    (coordinateProgramAt n row addr path sign start).2.WellFormed := by
  unfold coordinateProgramAt
  apply sequenceProgram_wellFormed
  intro p hp cursor
  simp only [coordinateSegmentsAt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fieldLookupAddAt_wellFormed n row addr path _ _ cursor hl hn hd (by simp)
      (o3s_accumulator_layout _ (Or.inl rfl))
  · exact signedFieldAt_wellFormed n row addr path sign _ cursor hl hn hd hsign
  · exact zeroDivisionProgram_wellFormed _ _
  · exact pointSquareProgram_wellFormed _ _
  · exact fieldLookupAddAt_wellFormed n row addr path _ _ cursor hl hn hd (by simp)
      (o3s_accumulator_layout _ (Or.inl rfl))
  · exact zeroMultiplicationProgram_wellFormed _ _
  · exact xNegateProgram_wellFormed _ _
  · exact fieldLookupAddAt_wellFormed n row addr path _ _ cursor hl hn hd (by simp)
      (o3s_accumulator_layout _ (Or.inl rfl))
  · exact signedFieldAt_wellFormed n row addr path sign _ cursor hl hn hd hsign

end ShorECDLP.Paper2607_13816.ChallengeMigration
