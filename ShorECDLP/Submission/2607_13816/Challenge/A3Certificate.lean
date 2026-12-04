import ShorECDLP.Submission.«2607_13816».Challenge.A3SuccessBound
import ShorECDLP.Submission.«2607_13816».Challenge.A3IdealDistribution

/-!
# A3.3e: the one-round A3 certificate (layout O3)

`a3Entry_certificate_unconditional : Certificate officialLimits a3Layout a3Entry a3Bounds`, with no hypothesis.

- Success (`a3Entry_success`): for every public key `Q ≠ 0`, `Q = d • G`, one round of `a3Entry` is accepted by the protected
  `verifiedCandidate a3Layout Q` with probability at least 99/100. The round's accepted mass is the offset pair law summed over
  the accepted outputs (`a3Entry_accepted_mass`, A3.3d), and that sum is at least 99/100 (`a3AcceptedMass_ge`, A3.2b).
- Every other field comes from `a3Entry_certificate_of_success` (A3.3c): T-model ≤ 14,907,409,653 for every key, 891,340,982
  records, ≤ 3,932 qubits, the gate-slot, record, table and candidate budgets, and well-formedness.
- The numbers that STATE and RESULTS quote are the theorems `a3Bounds_declaredScore`, `a3Bounds_qubits`, `a3Bounds_measurements`;
  one round is `a3Entry_rounds` (one decoder trial), with `a3Entry_instantiate` (the entry runs `a3Round 0`).

Like R3–R5, the entry lives in the paper-port layer (`Submission/2607_13816/`), so it is not submittable as is.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-- One round of the A3 entry succeeds with probability at least 99/100, for every nonzero public key. -/
theorem a3Entry_success (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (99 : ℝ) / 100 ≤ Instrument.bornMass
      ((a3Entry.instantiate Q).run.filter (fun b => (verifiedCandidate a3Layout Q b.history).isSome))
      (ket zeroBasisState) := by
  rw [a3Entry_accepted_mass Q d hn hd]
  exact a3AcceptedMass_ge Q d hn hd

/-- Vacuity witness: the success theorem's hypotheses hold for the key `Q = G`, `d = 1`. -/
theorem a3Entry_success_generator :
    (99 : ℝ) / 100 ≤ Instrument.bornMass
      ((a3Entry.instantiate G).run.filter (fun b => (verifiedCandidate a3Layout G b.history).isSome))
      (ket zeroBasisState) :=
  a3Entry_success G 1 G_ne_zero (one_nsmul G).symm

/-- The unconditional protected certificate of the one-round A3 entry. -/
theorem a3Entry_certificate_unconditional : Certificate officialLimits a3Layout a3Entry a3Bounds :=
  a3Entry_certificate_of_success a3Entry_success

/-! ## The numbers the scoreboard quotes -/

/-- The declared score (the T-model bound): 14,907,409,653. -/
theorem a3Bounds_declaredScore : declaredScore a3Bounds = 14907409653 := rfl

theorem a3Bounds_tModel : a3Bounds.tModel = 14907409653 := rfl

theorem a3Bounds_qubits : a3Bounds.qubits = 3932 := rfl

theorem a3Bounds_measurements : a3Bounds.measurements = 891340982 := rfl

/-- One round: one decoder trial. The entry instantiates to the single round `a3Round 0` (`a3Entry_instantiate`), whose
891,340,982 records are the entry's final cursor (`a3Entry_finalCursor`). -/
theorem a3Entry_rounds : a3Layout.trials.length = 1 := a3Layout_trials_length

end ShorECDLP.Paper2607_13816.ChallengeMigration
