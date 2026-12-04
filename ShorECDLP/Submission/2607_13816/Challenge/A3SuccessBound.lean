import ShorECDLP.Submission.«2607_13816».Challenge.A3DecoderBridge
import ShorECDLP.Submission.«2607_13816».OrderFinding.OffsetAverage

/-!
# The one-round A3 success bound at the decoder (A3.2b, decoder form)

For every public key `Q = d • G` with `Q ≠ 0`, the protected `wrappedShift` decoder at `a3DecoderParams` ⟨265, 203⟩,
reading the declared right word `y / 2^12`, accepts with probability at least 99/100 under the offset law
`offsetPairMass order 265 215 d (halfBinOffset 215 12)` (`a3AcceptedMass_ge`). This combines the bridge
`a3AcceptedMass_eq` (A3.1b) with `a3CoverageMass_secp` (A3.2b). A3.3d proves that the A3 round's outcome law is this
offset law; A3.3e then needs only `a3Entry_certificate_of_success`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
open scoped BigOperators

/-- A nonzero public key `Q = d • G` has `order ∤ d`. -/
theorem not_order_dvd_of_ne_zero (Q : Point) (d : Nat) (hQ : Q ≠ 0) (hQd : Q = d • G) : ¬ order ∣ d := by
  rintro ⟨c, rfl⟩
  apply hQ
  rw [hQd, mul_nsmul, generator_nsmul_eq_zero, nsmul_zero]

/-- One A3 round: the protected decoder recovers `d` with probability at least 99/100 under the offset law, for
every nonzero public key. -/
theorem a3AcceptedMass_ge (Q : Point) (d : Nat) (hQ : Q ≠ 0) (hQd : Q = d • G) :
    (99:ℝ)/100 ≤ ∑ out : Fin (2^265) × Fin (2^215),
      (if wrappedPairAccept a3DecoderParams Q out.1.val (out.2.val / 2^12) = true
        then offsetPairMass order 265 215 d (halfBinOffset 215 12) out else 0) := by
  rw [a3AcceptedMass_eq Q d hQd]
  exact a3CoverageMass_secp d (not_order_dvd_of_ne_zero Q d hQ hQd)

/-- Vacuity witness: the hypotheses hold for the key `Q = G`, `d = 1`. -/
theorem a3AcceptedMass_ge_generator :
    (99:ℝ)/100 ≤ ∑ out : Fin (2^265) × Fin (2^215),
      (if wrappedPairAccept a3DecoderParams G out.1.val (out.2.val / 2^12) = true
        then offsetPairMass order 265 215 1 (halfBinOffset 215 12) out else 0) :=
  a3AcceptedMass_ge G 1 G_ne_zero (one_nsmul G).symm

end ShorECDLP.Paper2607_13816.ChallengeMigration
