import ShorECDLP.Submission.Naive.Distributed.Certificate
import ShorECDLP.Challenge.Distributed

/-! EDITABLE. 3-QPU distributed Shor entrant for secp256k1 ECDLP. -/

namespace ShorECDLP.Entrant
open ShorECDLP.Challenge ShorECDLP.NaiveDistributed
noncomputable section

def entry : DistributedEntry := distributedNaiveEntry
def layout : DecodeLayout := distributedDecodeLayout
def bounds : DistributedBounds := distributedNaiveBounds

theorem certificate : DistributedCertificate officialDistributedLimits layout entry bounds :=
  distributedNaiveEntry_certificate

end
end ShorECDLP.Entrant
