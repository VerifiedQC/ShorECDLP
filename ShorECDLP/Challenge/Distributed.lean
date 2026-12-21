import ShorECDLP.Framework.Distributed
import ShorECDLP.Challenge.Contract
import ShorECDLP.Challenge.ExtendedContract
import ShorECDLP.Challenge.Official

namespace ShorECDLP.Challenge
open Quantum Secp256k1 Distributed

/-- The underlying primitive gate carried by a template gate slot. -/
def templateSlotGate {n : Nat} : TemplateGate n → Gate
  | .literal g => g
  | .whenBit _ _ g => g

theorem templateGate_mem_instantiate {n : Nat} (g : TemplateGate n)
    (read : ConstantBit n → Bool) (x : Gate) (hx : x ∈ g.instantiate read) :
    x = templateSlotGate g := by
  cases g with
  | literal g =>
    simp only [TemplateGate.instantiate, List.mem_singleton] at hx
    exact hx
  | whenBit ref val g =>
    simp only [TemplateGate.instantiate] at hx
    by_cases h : read ref = val
    · simp only [if_pos h, List.mem_singleton] at hx
      exact hx
    · simp only [if_neg h, List.not_mem_nil] at hx

theorem templateGate_tCount_le {n : Nat} (g : TemplateGate n)
    (read : ConstantBit n → Bool) :
    ShorECDLP.tCount (g.instantiate read) ≤ tCost (templateSlotGate g) := by
  cases g with
  | literal g =>
    simp [TemplateGate.instantiate, templateSlotGate]
  | whenBit ref val g =>
    simp only [TemplateGate.instantiate, templateSlotGate]
    by_cases h : read ref = val
    · simp [if_pos h]
    · simp [if_neg h]

/-- First-order straight-line distributed program indexed by its starting and
ending measurement cursors. A record control is statically a `Fin` of the
current cursor, and cross-QPU entanglement is explicitly requested via `epr`. -/
inductive DistributedStraight (n : Nat) : Nat → Nat → Type
  | done {cursor : Nat} : DistributedStraight n cursor cursor
  | gate {start finish : Nat} (gate : TemplateGate n)
      (next : DistributedStraight n start finish) :
      DistributedStraight n start finish
  | recordGate {start finish : Nat} (record : Fin start) (value : Bool) (gate : Gate)
      (next : DistributedStraight n start finish) :
      DistributedStraight n start finish
  | measure {start finish : Nat} (wire : Wire)
      (next : DistributedStraight n (start + 1) finish) :
      DistributedStraight n start finish
  | epr {start finish : Nat} (a b : Wire)
      (next : DistributedStraight n start finish) :
      DistributedStraight n start finish

def DistributedStraight.append {n a b c : Nat} :
    DistributedStraight n a b → DistributedStraight n b c → DistributedStraight n a c
  | .done, q => q
  | .gate g next, q => .gate g (next.append q)
  | .recordGate i v g next, q => .recordGate i v g (next.append q)
  | .measure w next, q => .measure w (next.append q)
  | .epr a b next, q => .epr a b (next.append q)

def DistributedStraight.castFinish {n s e f : Nat} (h : e = f)
    (p : DistributedStraight n s e) : DistributedStraight n s f :=
  h ▸ p

def DistributedStraight.castTable {n m s e : Nat} (h : n = m)
    (p : DistributedStraight n s e) : DistributedStraight m s e :=
  h ▸ p

def DistributedStraight.ofStraight {n s e : Nat} :
    Straight n s e → DistributedStraight n s e
  | .done => .done
  | .gate g next => .gate g (ofStraight next)
  | .recordGate i v g next => .recordGate i v g (ofStraight next)
  | .measure w next => .measure w (ofStraight next)

/-- Protected evaluator only. Both measurement branches share the exact same
submitted suffix, differing solely in the appended measurement bit. -/
def DistributedStraight.instantiate {n s e : Nat} (read : ConstantBit n → Bool)
    (history : Fin s → Bool) : DistributedStraight n s e → DistributedCircuit
  | .done => .done
  | .gate g next => .unitary (g.instantiate read) (next.instantiate read history)
  | .recordGate i v g next =>
      .unitary (if history i = v then [g] else []) (next.instantiate read history)
  | .measure w next => .xMeasureReset w
      (next.instantiate read (Fin.lastCases false history))
      (next.instantiate read (Fin.lastCases true history))
  | .epr a b next => .epr a b (next.instantiate read history)

def DistributedStraight.gateSlots {n s e : Nat} : DistributedStraight n s e → Nat
  | .done => 0
  | .gate _ next => 1 + next.gateSlots
  | .recordGate _ _ _ next => 1 + next.gateSlots
  | .measure _ next => next.gateSlots
  | .epr _ _ next => next.gateSlots

def DistributedStraight.eprSlots {n s e : Nat} : DistributedStraight n s e → Nat
  | .done => 0
  | .gate _ next => next.eprSlots
  | .recordGate _ _ _ next => next.eprSlots
  | .measure _ next => next.eprSlots
  | .epr _ _ next => 1 + next.eprSlots

def DistributedStraight.tSlots {n s e : Nat} : DistributedStraight n s e → Nat
  | .done => 0
  | .gate g next => tCost (templateSlotGate g) + next.tSlots
  | .recordGate _ _ g next => tCost g + next.tSlots
  | .measure _ next => next.tSlots
  | .epr _ _ next => next.tSlots

def DistributedStraight.Placed {n s e : Nat} (qpus : QpuLayout) :
    DistributedStraight n s e → Prop
  | .done => True
  | .gate g next =>
      g.WellFormed ∧ (∃ ws ∈ qpus, ∀ w ∈ gateWires (templateSlotGate g), w ∈ ws) ∧
        Placed qpus next
  | .recordGate _ _ g next =>
      g.WellFormed ∧ (∃ ws ∈ qpus, ∀ w ∈ gateWires g, w ∈ ws) ∧
        Placed qpus next
  | .measure w next =>
      w ∈ qpus.flatten ∧ Placed qpus next
  | .epr a b next =>
      (∃ i j : Fin qpus.length, i ≠ j ∧ a ∈ qpus[i] ∧ b ∈ qpus[j]) ∧
        Placed qpus next

theorem DistributedStraight.cursor_mono {n s e : Nat} (p : DistributedStraight n s e) :
    s ≤ e := by
  induction p with
  | done => exact Nat.le_refl _
  | gate _ _ ih => exact ih
  | recordGate _ _ _ _ ih => exact ih
  | measure _ _ ih => omega
  | epr _ _ _ ih => exact ih

theorem DistributedStraight.gateSlots_append {n a b c : Nat}
    (p : DistributedStraight n a b) (q : DistributedStraight n b c) :
    (p.append q).gateSlots = p.gateSlots + q.gateSlots := by
  induction p with
  | done => simp [DistributedStraight.append, DistributedStraight.gateSlots]
  | gate g p ih => simp [DistributedStraight.append, DistributedStraight.gateSlots, ih, Nat.add_assoc]
  | recordGate i v g p ih =>
      simp [DistributedStraight.append, DistributedStraight.gateSlots, ih, Nat.add_assoc]
  | measure w p ih => exact ih q
  | epr a b p ih => exact ih q

theorem DistributedStraight.eprSlots_append {n a b c : Nat}
    (p : DistributedStraight n a b) (q : DistributedStraight n b c) :
    (p.append q).eprSlots = p.eprSlots + q.eprSlots := by
  induction p with
  | done => simp [DistributedStraight.append, DistributedStraight.eprSlots]
  | gate g p ih => exact ih q
  | recordGate i v g p ih => exact ih q
  | measure w p ih => exact ih q
  | epr a b p ih =>
      simp [DistributedStraight.append, DistributedStraight.eprSlots, ih, Nat.add_assoc]

theorem DistributedStraight.tSlots_append {n a b c : Nat}
    (p : DistributedStraight n a b) (q : DistributedStraight n b c) :
    (p.append q).tSlots = p.tSlots + q.tSlots := by
  induction p with
  | done => simp [DistributedStraight.append, DistributedStraight.tSlots]
  | gate g p ih => simp [DistributedStraight.append, DistributedStraight.tSlots, ih, Nat.add_assoc]
  | recordGate i v g p ih =>
      simp [DistributedStraight.append, DistributedStraight.tSlots, ih, Nat.add_assoc]
  | measure w p ih => exact ih q
  | epr a b p ih => exact ih q

theorem DistributedStraight.placed_append {n a b c : Nat} {qpus : QpuLayout}
    {p : DistributedStraight n a b} {q : DistributedStraight n b c}
    (hp : p.Placed qpus) (hq : q.Placed qpus) :
    (p.append q).Placed qpus := by
  induction p with
  | done => exact hq
  | gate g p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 hq⟩
  | recordGate i v g p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 hq⟩
  | measure w p ih => exact ⟨hp.1, ih hp.2 hq⟩
  | epr a b p ih => exact ⟨hp.1, ih hp.2 hq⟩

theorem DistributedStraight.instantiate_castFinish {n s e f : Nat} (h : e = f)
    (p : DistributedStraight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.castFinish h).instantiate read history = p.instantiate read history := by
  subst h
  rfl

theorem DistributedStraight.instantiate_castTable {n m s e : Nat} (h : n = m)
    (p : DistributedStraight n s e) (read : ConstantBit m → Bool) (history : Fin s → Bool) :
    (p.castTable h).instantiate read history =
      p.instantiate (fun r => read ⟨Fin.cast h r.point, r.field, r.bit⟩) history := by
  subst h
  rfl

theorem DistributedStraight.placed_castFinish {n s e f : Nat} {qpus : QpuLayout} (h : e = f)
    (p : DistributedStraight n s e) :
    (p.castFinish h).Placed qpus ↔ p.Placed qpus := by
  subst h
  rfl

theorem DistributedStraight.placed_castTable {n m s e : Nat} {qpus : QpuLayout} (h : n = m)
    (p : DistributedStraight n s e) :
    (p.castTable h).Placed qpus ↔ p.Placed qpus := by
  subst h
  rfl

theorem DistributedStraight.gateSlots_castFinish {n s e f : Nat} (h : e = f)
    (p : DistributedStraight n s e) :
    (p.castFinish h).gateSlots = p.gateSlots := by
  subst h
  rfl

theorem DistributedStraight.gateSlots_castTable {n m s e : Nat} (h : n = m)
    (p : DistributedStraight n s e) :
    (p.castTable h).gateSlots = p.gateSlots := by
  subst h
  rfl

theorem DistributedStraight.eprSlots_castFinish {n s e f : Nat} (h : e = f)
    (p : DistributedStraight n s e) :
    (p.castFinish h).eprSlots = p.eprSlots := by
  subst h
  rfl

theorem DistributedStraight.eprSlots_castTable {n m s e : Nat} (h : n = m)
    (p : DistributedStraight n s e) :
    (p.castTable h).eprSlots = p.eprSlots := by
  subst h
  rfl

theorem DistributedStraight.tSlots_castFinish {n s e f : Nat} (h : e = f)
    (p : DistributedStraight n s e) :
    (p.castFinish h).tSlots = p.tSlots := by
  subst h
  rfl

theorem DistributedStraight.tSlots_castTable {n m s e : Nat} (h : n = m)
    (p : DistributedStraight n s e) :
    (p.castTable h).tSlots = p.tSlots := by
  subst h
  rfl

theorem DistributedStraight.ofStraight_instantiate {n s e : Nat}
    (p : Straight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (DistributedStraight.ofStraight p).instantiate read history =
      DistributedCircuit.ofAdaptive (p.instantiate read history) := by
  induction p with
  | done => rfl
  | gate g p ih =>
      simp only [DistributedStraight.ofStraight, DistributedStraight.instantiate,
        Straight.instantiate, DistributedCircuit.ofAdaptive, ih]
  | recordGate i v g p ih =>
      simp only [DistributedStraight.ofStraight, DistributedStraight.instantiate,
        Straight.instantiate, DistributedCircuit.ofAdaptive, ih]
  | measure w p ih =>
      simp only [DistributedStraight.ofStraight, DistributedStraight.instantiate,
        Straight.instantiate, DistributedCircuit.ofAdaptive, ih]

theorem DistributedStraight.ofStraight_gateSlots {n s e : Nat} (p : Straight n s e) :
    (DistributedStraight.ofStraight p).gateSlots = p.gateSlots := by
  induction p with
  | done => rfl
  | gate g p ih =>
      simp [DistributedStraight.ofStraight, DistributedStraight.gateSlots, Straight.gateSlots, ih]
  | recordGate i v g p ih =>
      simp [DistributedStraight.ofStraight, DistributedStraight.gateSlots, Straight.gateSlots, ih]
  | measure w p ih => exact ih

theorem DistributedStraight.ofStraight_eprSlots {n s e : Nat} (p : Straight n s e) :
    (DistributedStraight.ofStraight p).eprSlots = 0 := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih
  | recordGate _ _ _ _ ih => exact ih
  | measure _ _ ih => exact ih

theorem DistributedStraight.instantiate_placed {n s e : Nat} {qpus : QpuLayout}
    (p : DistributedStraight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool)
    (h : p.Placed qpus) : (p.instantiate read history).Placed qpus := by
  induction p with
  | done => trivial
  | gate g p ih =>
    rcases h with ⟨hwf, hqpu, hnext⟩
    refine ⟨?_, ih history hnext⟩
    intro x hx
    have hwf' : x.WellFormed := g.instantiate_wellFormed read hwf x hx
    have hxeq : x = templateSlotGate g := templateGate_mem_instantiate g read x hx
    exact ⟨hwf', by rw [hxeq]; exact hqpu⟩
  | recordGate i v g p ih =>
    rcases h with ⟨hwf, hqpu, hnext⟩
    refine ⟨?_, ih history hnext⟩
    intro x hx
    by_cases hcond : history i = v
    · simp only [if_pos hcond, List.mem_singleton] at hx
      rw [hx]
      exact ⟨hwf, hqpu⟩
    · simp only [if_neg hcond, List.not_mem_nil] at hx
  | measure w p ih =>
    rcases h with ⟨hw, hnext⟩
    exact ⟨hw, ih _ hnext, ih _ hnext⟩
  | epr a b p ih =>
    rcases h with ⟨hepr, hnext⟩
    exact ⟨hepr, ih history hnext⟩

/-- Static records: every branch produces the same number of measurements. -/
theorem DistributedStraight.measurementCount {n s e : Nat} (p : DistributedStraight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.instantiate read history).measurementCount = e - s := by
  induction p with
  | done => simp [DistributedStraight.instantiate, DistributedCircuit.measurementCount]
  | gate g p ih => exact ih history
  | recordGate i v g p ih => exact ih history
  | measure w p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.measurementCount, ih, max_self]
    have hm := p.cursor_mono
    omega
  | epr a b p ih => exact ih history

theorem DistributedStraight.allGateCount_le {n s e : Nat} (p : DistributedStraight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.instantiate read history).allGateCount ≤ p.gateSlots := by
  induction p with
  | done => exact Nat.le_refl 0
  | gate g p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.allGateCount,
      DistributedStraight.gateSlots]
    have h := templateGate_length g read
    have hnext := ih history
    omega
  | recordGate i v g p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.allGateCount,
      DistributedStraight.gateSlots]
    have hnext := ih history
    by_cases hcond : history i = v
    · simp only [if_pos hcond, List.length_singleton]; omega
    · simp only [if_neg hcond, List.length_nil]; omega
  | measure w p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.allGateCount,
      DistributedStraight.gateSlots]
    exact max_le (ih _) (ih _)
  | epr a b p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.allGateCount,
      DistributedStraight.gateSlots]
    exact ih history

theorem DistributedStraight.entanglementCount_eq {n s e : Nat} (p : DistributedStraight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.instantiate read history).entanglementCount = p.eprSlots := by
  induction p with
  | done => rfl
  | gate g p ih => exact ih history
  | recordGate i v g p ih => exact ih history
  | measure w p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.entanglementCount,
      DistributedStraight.eprSlots, ih, max_self]
  | epr a b p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.entanglementCount,
      DistributedStraight.eprSlots, ih]

theorem DistributedStraight.tCount_le {n s e : Nat} (p : DistributedStraight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.instantiate read history).tCount ≤ p.tSlots := by
  induction p with
  | done => exact Nat.le_refl 0
  | gate g p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.tCount,
      DistributedStraight.tSlots]
    have h := templateGate_tCount_le g read
    have hnext := ih history
    omega
  | recordGate i v g p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.tCount,
      DistributedStraight.tSlots]
    have hnext := ih history
    by_cases hcond : history i = v
    · simp only [if_pos hcond, tCount_cons, tCount_nil]; omega
    · simp only [if_neg hcond, tCount_nil]; omega
  | measure w p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.tCount,
      DistributedStraight.tSlots]
    exact max_le (ih _) (ih _)
  | epr a b p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.tCount,
      DistributedStraight.tSlots]
    exact ih history

/-- Submitted distributed program data: fixed QPU partition, fixed point
coefficient table, and straight-line distributed program. -/
structure DistributedEntry where
  qpus : QpuLayout
  coefficients : List PointCoeff
  finalCursor : Nat
  program : DistributedStraight coefficients.length 0 finalCursor

noncomputable def DistributedEntry.instantiate (e : DistributedEntry) (Q : Point) :
    DistributedCircuit :=
  e.program.instantiate (readConstant e.coefficients.get Q) Fin.elim0

/-- All distributed resource metrics computed from the same QPU partition and
instantiated distributed circuit. -/
structure DistributedResources where
  numQpus : Nat
  maxQubitsPerQpu : Nat
  tModel : Nat
  allGates : Nat
  entanglement : Nat
  measurements : Nat
  toffoli : Nat
  nonClifford : Nat
  deriving DecidableEq, Repr

def distributedResources (qpus : QpuLayout) (dc : DistributedCircuit) :
    DistributedResources where
  numQpus := qpus.length
  maxQubitsPerQpu := peakQubits qpus
  tModel := dc.tCount
  allGates := dc.allGateCount
  entanglement := dc.entanglementCount
  measurements := dc.measurementCount
  toffoli := dc.toffoliCount
  nonClifford := dc.nonCliffordCount

/-- Declared upper bounds for a distributed submission. -/
structure DistributedBounds where
  tModel : Nat
  allGates : Nat
  entanglement : Nat
  numQpus : Nat
  maxQubitsPerQpu : Nat
  measurements : Nat
  deriving DecidableEq, Repr

/-- Organizer-selected admission limits for distributed submissions. -/
structure DistributedLimits where
  gateSlots : Nat
  measurements : Nat
  coefficientRows : Nat
  candidateChecks : Nat
  entanglement : Nat
  maxQpus : Nat
  deriving DecidableEq, Repr

/-- PROTECTED organizer admission limits for the distributed challenge. -/
def officialDistributedLimits : DistributedLimits where
  gateSlots := 4000000000000000
  measurements := 47471340504
  coefficientRows := 983040
  candidateChecks := budget55
  entanglement := 4000000000000000
  maxQpus := 1000000

/-- Protected acceptance certificate for a distributed submission. All resource
and success bounds refer to the SAME instantiated distributed circuit. -/
structure DistributedCertificate (limits : DistributedLimits) (layout : DecodeLayout)
    (e : DistributedEntry) (bounds : DistributedBounds) : Prop where
  gateBudget : e.program.gateSlots ≤ limits.gateSlots
  recordBudget : e.finalCursor ≤ limits.measurements
  tableBudget : e.coefficients.length ≤ limits.coefficientRows
  candidateBudget :
    layout.trials.length * decoderCandidateLimit layout.kind layout.params ≤ limits.candidateChecks
  entanglementBudget : e.program.eprSlots ≤ limits.entanglement
  qpuBudget : e.qpus.length ≤ limits.maxQpus
  qpusNonempty : e.qpus ≠ []
  qpusDisjoint : e.qpus.flatten.Nodup
  placed : e.program.Placed e.qpus
  resources : ∀ Q : Point,
    (distributedResources e.qpus (e.instantiate Q)).numQpus ≤ bounds.numQpus ∧
    (distributedResources e.qpus (e.instantiate Q)).maxQubitsPerQpu ≤ bounds.maxQubitsPerQpu ∧
    (distributedResources e.qpus (e.instantiate Q)).tModel ≤ bounds.tModel ∧
    (distributedResources e.qpus (e.instantiate Q)).allGates ≤ bounds.allGates ∧
    (distributedResources e.qpus (e.instantiate Q)).entanglement ≤ bounds.entanglement ∧
    (distributedResources e.qpus (e.instantiate Q)).measurements ≤ bounds.measurements
  success : ∀ (Q : Point) (d : Nat), Q ≠ 0 → Q = d • G →
    (99 : ℝ) / 100 ≤ Instrument.bornMass
      ((e.instantiate Q).run.filter (fun b => (verifiedCandidate layout Q b.history).isSome))
      (ket zeroBasisState)

theorem DistributedCertificate.candidateChecks_le {limits : DistributedLimits}
    {layout : DecodeLayout} {e : DistributedEntry} {bounds : DistributedBounds}
    (h : DistributedCertificate limits layout e bounds)
    (history : List Bool) : (candidates layout history).length ≤ limits.candidateChecks :=
  (candidates_length_trials layout history).trans h.candidateBudget

theorem DistributedCertificate.totalQubits_le {limits : DistributedLimits}
    {layout : DecodeLayout} {e : DistributedEntry} {bounds : DistributedBounds}
    (h : DistributedCertificate limits layout e bounds) (Q : Point) :
    (e.instantiate Q).wires.dedup.length ≤ bounds.numQpus * bounds.maxQubitsPerQpu := by
  have hplaced : (e.instantiate Q).Placed e.qpus :=
    e.program.instantiate_placed _ _ h.placed
  have hsub : (e.instantiate Q).wires ⊆ e.qpus.flatten := hplaced.wires_subset
  have hs : (e.instantiate Q).wires.toFinset ⊆ e.qpus.flatten.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hw))
  have hc : (e.instantiate Q).wires.dedup.length ≤ e.qpus.flatten.length := by
    simpa only [List.card_toFinset] using
      (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  have hflat : e.qpus.flatten.length ≤ e.qpus.length * peakQubits e.qpus :=
    qpu_flatten_length_le e.qpus
  obtain ⟨hnum, hpeak, _, _, _, _⟩ := h.resources Q
  exact hc.trans (hflat.trans (Nat.mul_le_mul hnum hpeak))

/-- Diagnostic extension of `DistributedCertificate` checking Toffoli and
non-Clifford counts on the same instantiated distributed circuit. -/
structure DistributedExtendedCertificate (limits : DistributedLimits) (layout : DecodeLayout)
    (e : DistributedEntry) (bounds : DistributedBounds) (extra : ExtendedBounds) : Prop where
  certificate : DistributedCertificate limits layout e bounds
  diagnostics : ∀ Q : Point,
    (distributedResources e.qpus (e.instantiate Q)).toffoli ≤ extra.toffoli ∧
    (distributedResources e.qpus (e.instantiate Q)).nonClifford ≤ extra.nonClifford

/-- Conservative diagnostic extension derived directly from the certified
T-model and total-gate bounds. -/
theorem DistributedCertificate.extend {limits : DistributedLimits} {layout : DecodeLayout}
    {e : DistributedEntry} {bounds : DistributedBounds}
    (h : DistributedCertificate limits layout e bounds) :
    DistributedExtendedCertificate limits layout e bounds
      ⟨bounds.tModel / 7, bounds.allGates⟩ := by
  refine ⟨h, ?_⟩
  intro Q
  obtain ⟨_, _, htBound, haBound, _, _⟩ := h.resources Q
  constructor
  · have ht := DistributedCircuit.toffoliCount_mul_seven_le (e.instantiate Q)
    change (e.instantiate Q).tCount ≤ bounds.tModel at htBound
    change (e.instantiate Q).toffoliCount ≤ bounds.tModel / 7
    omega
  · have hn := DistributedCircuit.nonCliffordCount_le_allGateCount (e.instantiate Q)
    change (e.instantiate Q).allGateCount ≤ bounds.allGates at haBound
    exact hn.trans haBound

def declaredDistributedScore (bounds : DistributedBounds) : Nat := bounds.tModel

end ShorECDLP.Challenge
