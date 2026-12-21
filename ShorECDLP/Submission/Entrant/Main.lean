import ShorECDLP.Submission.Entrant.Schedule27Distributed
import ShorECDLP.Challenge.Distributed

/-! EDITABLE. 4-QPU distributed compilation of the Yukon #1 (`Schedule27`) secp256k1 Shor submission:
- `4` QPUs × `≤ 341` qubits/QPU (`341, 341, 341, 340`)
- `159,375,397` T-model (exact Yukon #1 world record, zero T-gate overhead)
- `≤ 9,000,000,000` inter-QPU EPR pairs (`ebits`)
- `≤ 1,054,000,000,000` total gate slots, `≤ 25,900,000,000` measurements
- `≥ 99 / 100` Born-mass recovery probability on secp256k1. -/

namespace ShorECDLP.Entrant
open ShorECDLP.Challenge ShorECDLP.Entrant.Schedule27Distributed
noncomputable section

def entry : DistributedEntry := Schedule27Distributed.entry
def layout : DecodeLayout := Schedule27Distributed.layout
def bounds : DistributedBounds := Schedule27Distributed.bounds

theorem certificate : DistributedCertificate officialDistributedLimits layout entry bounds :=
  Schedule27Distributed.certificate

end
end ShorECDLP.Entrant
