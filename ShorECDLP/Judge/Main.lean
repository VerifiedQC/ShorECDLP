import ShorECDLP.Challenge.Distributed

/-! Protected acceptance predicates. This module never imports entrant code.
The external trusted judge constructs applications of these constants as Expr
and checks them with the kernel, without elaborating syntax after importing an
entrant. Qualified names alone do not defend against imported macros. -/
namespace ShorECDLP.Judge
open Challenge

def acceptance (e : DistributedEntry) (layout : DecodeLayout) (bounds : DistributedBounds) : Prop :=
  DistributedCertificate officialDistributedLimits layout e bounds

def extendedAcceptance (e : DistributedEntry) (layout : DecodeLayout)
    (bounds : DistributedBounds) (extra : ExtendedBounds) : Prop :=
  DistributedExtendedCertificate officialDistributedLimits layout e bounds extra

theorem derive_diagnostics {e : DistributedEntry} {layout : DecodeLayout}
    {bounds : DistributedBounds} (h : acceptance e layout bounds) :
    extendedAcceptance e layout bounds ⟨bounds.tModel / 7, bounds.allGates⟩ :=
  h.extend

end ShorECDLP.Judge
