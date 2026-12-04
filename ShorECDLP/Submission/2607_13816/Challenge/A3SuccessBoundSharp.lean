import ShorECDLP.Submission.«2607_13816».Challenge.A3SuccessBound
import ShorECDLP.Submission.«2607_13816».OrderFinding.OffsetAverageSharp

/-!
# The one-round A3 success bound at the decoder, with the sharp kernel constant (R17′, task B1.10f)

For every public key `Q = d • G` with `Q ≠ 0`, the protected `wrappedShift` decoder at `a3DecoderParams` ⟨265, 203⟩,
reading the declared right word `y / 2^12`, accepts with probability at least 9983/10000 under the offset law
`offsetPairMass order 265 215 d (halfBinOffset 215 12)` (`a3AcceptedMass_ge_sharp`). This combines R15's bridge
`a3AcceptedMass_eq` with `a3CoverageMass_secp_sharp`. R17's `a3AcceptedMass_ge` states the same at 99/100.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
open scoped BigOperators

/-- R17′ at the decoder: one A3 round recovers `d` with probability at least 9983/10000 under the offset law, for
every nonzero public key. -/
theorem a3AcceptedMass_ge_sharp (Q : Point) (d : Nat) (hQ : Q ≠ 0) (hQd : Q = d • G) :
    (9983:ℝ)/10000 ≤ ∑ out : Fin (2^265) × Fin (2^215),
      (if wrappedPairAccept a3DecoderParams Q out.1.val (out.2.val / 2^12) = true
        then offsetPairMass order 265 215 d (halfBinOffset 215 12) out else 0) := by
  rw [a3AcceptedMass_eq Q d hQd]
  exact a3CoverageMass_secp_sharp d (not_order_dvd_of_ne_zero Q d hQ hQd)

/-- Vacuity witness: the hypotheses hold for the key `Q = G`, `d = 1`. -/
theorem a3AcceptedMass_ge_generator_sharp :
    (9983:ℝ)/10000 ≤ ∑ out : Fin (2^265) × Fin (2^215),
      (if wrappedPairAccept a3DecoderParams G out.1.val (out.2.val / 2^12) = true
        then offsetPairMass order 265 215 1 (halfBinOffset 215 12) out else 0) :=
  a3AcceptedMass_ge_sharp G 1 G_ne_zero (one_nsmul G).symm

end ShorECDLP.Paper2607_13816.ChallengeMigration
