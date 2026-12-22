import ShorECDLP.Submission.Entrant.Schedule27Distributed
import ShorECDLP.Challenge.Distributed

/-! EDITABLE. 8-QPU Shared-Control Cat-State Batched distributed compilation of the Yukon #1 (`Schedule27`) secp256k1 Shor submission:
- `8` QPUs × `≤ 172` qubits/QPU (`172, 172, 172, 171, 171, 171, 171, 171`; `1,371` total physical qubits)
- `159,375,397` T-model (exact Yukon #1 world record, zero T-gate overhead)
- `≤ 1,600,000,000` inter-QPU EPR pairs (`ebits` — 5.6× less than 4-QPU unbatched!)
- `≤ 1,010,000,000,000` total gate slots, `≤ 11,100,000,000` measurements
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
