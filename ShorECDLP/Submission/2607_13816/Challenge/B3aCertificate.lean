import ShorECDLP.Submission.«2607_13816».Challenge.B3aRound

/-!
# B3a, part 5: the certificate (R40 candidate)

**B3a's one-round certificate** (`b3aEntry_certificate_unconditional`): the protected
`Certificate officialLimits o3bLayout b3aEntry b3aBounds` with `b3aBounds = ⟨854, 14796419403, 877975227⟩`
(qubits, T-model, measurements). It is R34's entry (`o3bEntry`, `Challenge/O3bCertificate.lean`) with the
zero-divisor flag 837 hosted on `ctrl` 836 inside all 58 zero-allowed wrappers.

- Qubits ≤ 854: the round touches only `resetWires` (`b3aRound_support`); 837 never appears
  (`b3aEntry_not837`).
- T-model ≤ 14,796,419,403 (R34's bound) and exactly 877,975,227 measurements (R34's count): `X` costs no T
  and relabeling keeps both (`b3aAddWindow_tCount_uniform`, `b3aStride_split`).
- Gate slots: exactly R34's plus 116 (`b3aEntry_gateSlots_eq`).
- Success: R34's bound transferred by the exact branchwise agreement (`b3aEntry_success`, from
  `b3aEntry_bornMass_eq`). The layout is R34's `o3bLayout`: no record moves.
- The declared score equals R34's (`b3aEntry_declaredScore`): a qubit improvement at equal score.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local irreducible] b3aRound o3bRound

private theorem b3a_resources_tModel (c : AdaptiveCircuit) : (resources c).tModel = c.tCount := rfl
private theorem b3a_resources_qubits (c : AdaptiveCircuit) : (resources c).qubits = c.qubitCount := rfl

theorem b3aEntry_tModel (Q : Point) : (resources (b3aEntry.instantiate Q)).tModel ≤ 14796419403 := by
  rw [b3a_resources_tModel, b3aEntry_instantiate]
  exact b3aRound_tCount_le _ 0 Fin.elim0

theorem b3aEntry_finalCursor : b3aEntry.finalCursor = 877975227 := by
  rw [b3aEntry, fixedTableEntry_cursor, Nat.zero_add, o3bStride_eq]

/-- Exactly R34's 877,975,227 records, for every public key. -/
theorem b3aEntry_measurements (Q : Point) :
    (resources (b3aEntry.instantiate Q)).measurements = 877975227 := by
  rw [b3aEntry, fixedTableEntry_measurements, Nat.zero_add, o3bStride_eq]

/-- At most 854 qubits for every public key: every label lies in `resetWires`. -/
theorem b3aEntry_qubitCount (Q : Point) : (b3aEntry.instantiate Q).qubitCount ≤ 854 := by
  rw [b3aEntry_instantiate]
  have hs := b3aRound_support (readConstant a3CoefficientAt Q) 0 Fin.elim0
  have hfin : ((b3aRound 0).instantiate (readConstant a3CoefficientAt Q) Fin.elim0).wires.toFinset ⊆
      resetWires.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hw))
  have hc := (Finset.card_le_card hfin).trans ((List.toFinset_card_le _).trans_eq resetWires_length)
  simpa only [AdaptiveCircuit.qubitCount, List.card_toFinset] using hc

/-- The zero-divisor flag 837 is not a wire of the instantiated B3a entry, for any public key. -/
theorem b3aEntry_not837 (Q : Point) : 837 ∉ (b3aEntry.instantiate Q).wires := by
  rw [b3aEntry_instantiate]
  intro h
  have h' := (resetWires_mem_iff 837).mp (b3aRound_support (readConstant a3CoefficientAt Q) 0 Fin.elim0 h)
  dsimp only [Wire] at h'
  omega

/-- **Gate slots**: exactly R34's plus 116, two `X 836` around each of the 58 hosted wrappers. -/
theorem b3aEntry_gateSlots_eq : b3aEntry.program.gateSlots = o3bEntry.program.gateSlots + 116 := by
  rw [b3aEntry, o3bEntry, fixedTableEntry_slots, fixedTableEntry_slots]
  exact b3aRound_slots 0

theorem b3aEntry_gateSlots : b3aEntry.program.gateSlots ≤ 43534336576 := by
  have h1 := b3aEntry_gateSlots_eq
  have h2 := o3bEntry_gateSlots
  omega

theorem b3aEntry_tableBudget : b3aEntry.coefficients.length ≤ officialLimits.coefficientRows := by
  rw [b3aEntry, fixedTableEntry_rows]
  exact Nat.le_refl _

theorem b3aEntry_wellFormed : b3aEntry.program.WellFormed :=
  (fixedTableEntry_wellFormed a3CoefficientAt (b3aRound 0)).mpr (b3aRound_wellFormed 0)

/-- **B3a's one-round certificate** (R40 candidate): the protected certificate with
`⟨854, 14796419403, 877975227⟩` and R34's decoder layout. -/
theorem b3aEntry_certificate_unconditional : Certificate officialLimits o3bLayout b3aEntry b3aBounds where
  gateBudget := by
    have h := b3aEntry_gateSlots
    show b3aEntry.program.gateSlots ≤ 4000000000000000
    omega
  recordBudget := by
    rw [b3aEntry_finalCursor]
    show 877975227 ≤ 50000000000
    norm_num
  tableBudget := b3aEntry_tableBudget
  candidateBudget := o3bLayout_candidateBudget
  wellFormed := b3aEntry_wellFormed
  resources := fun Q => ⟨by rw [b3a_resources_qubits]; exact b3aEntry_qubitCount Q, b3aEntry_tModel Q,
    (b3aEntry_measurements Q).le⟩
  success := b3aEntry_success

/-- The declared score is the T-model bound: R34's. -/
theorem b3aEntry_declaredScore : declaredScore b3aBounds = 14796419403 := rfl

/-- Against R34: one qubit fewer, the same T-model bound and the same record count. -/
theorem b3aBounds_vs_o3bBounds :
    b3aBounds.qubits + 1 = o3bBounds.qubits ∧ b3aBounds.tModel = o3bBounds.tModel ∧
      b3aBounds.measurements = o3bBounds.measurements :=
  ⟨rfl, rfl, rfl⟩

/-! ## Non-vacuity -/

/-- The generator `Q = G` (`d = 1`) meets the success hypotheses. -/
theorem b3aEntry_success_generator :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((b3aEntry.instantiate G).run.filter
      (fun b => (verifiedCandidate o3bLayout G b.history).isSome)) (ket zeroBasisState) :=
  b3aEntry_success G 1 G_ne_zero (one_nsmul G).symm

/-- The agreement hypothesis `order • Q = 0` holds at the generator. -/
theorem b3aEntry_agree_generator :
    BranchAgree (fun ψ => ψ = ket zeroBasisState) (b3aEntry.instantiate G).run (o3bEntry.instantiate G).run :=
  b3aEntry_agree G generator_nsmul_eq_zero

/-- The flag moved: R34's coordinate program names 837 (`coordinateProgram_touches837`); B3a's does not. -/
theorem b3aCoordinateProgram_not837 (start : Nat) : 837 ∉ straightWires (b3aCoordinateProgram start).2 := by
  intro h
  have h' := b3aCoordinateProgram_support_static start h
  simp [windowBaseSupport] at h'

/-- The hosted division names `ctrl` 836 (its `X 836` gates and the relabeled flag). -/
theorem b3aZeroDivisionProgram_touches836 (n start : Nat) :
    836 ∈ straightWires (b3aZeroDivisionProgram n start).2 := by
  simp only [b3aZeroDivisionProgram, b3aHost, surroundCompiled_support, List.mem_append]
  left; left
  simp [circuitWires, gateWires]

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
