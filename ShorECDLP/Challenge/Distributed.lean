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

theorem templateGate_realisticTCount_le {n : Nat} (g : TemplateGate n)
    (read : ConstantBit n → Bool) :
    ShorECDLP.realisticTCount (g.instantiate read) ≤ realisticTCost (templateSlotGate g) := by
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

def DistributedStraight.realisticTSlots {n s e : Nat} : DistributedStraight n s e → Nat
  | .done => 0
  | .gate g next => realisticTCost (templateSlotGate g) + next.realisticTSlots
  | .recordGate _ _ g next => realisticTCost g + next.realisticTSlots
  | .measure _ next => next.realisticTSlots
  | .epr _ _ next => next.realisticTSlots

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

/-- Realistic network placement: every unitary gate is local to one QPU, every
measurement acts on an allocated wire, and every `.epr a b` connects two
topologically adjacent distinct QPUs using their dedicated communication ports. -/
def DistributedStraight.NetworkPlaced {n s e : Nat} (qpus : QpuLayout)
    (topo : InterconnectTopology) (commPorts : QpuLayout) :
    DistributedStraight n s e → Prop
  | .done => True
  | .gate g next =>
      g.WellFormed ∧ (∃ ws ∈ qpus, ∀ w ∈ gateWires (templateSlotGate g), w ∈ ws) ∧
        NetworkPlaced qpus topo commPorts next
  | .recordGate _ _ g next =>
      g.WellFormed ∧ (∃ ws ∈ qpus, ∀ w ∈ gateWires g, w ∈ ws) ∧
        NetworkPlaced qpus topo commPorts next
  | .measure w next =>
      w ∈ qpus.flatten ∧ NetworkPlaced qpus topo commPorts next
  | .epr a b next =>
      (∃ i j : Fin qpus.length,
        topo.adjacent qpus.length i.val j.val = true ∧
        ∃ hi : i.val < commPorts.length, ∃ hj : j.val < commPorts.length,
          a ∈ commPorts[i.val]'hi ∧ b ∈ commPorts[j.val]'hj) ∧
        NetworkPlaced qpus topo commPorts next

/-- QPU index owning wire `w` under `qpus` (first matching QPU; unique when `qpus.flatten.Nodup`). -/
def wireOwner? (qpus : QpuLayout) (w : Wire) : Option Nat :=
  qpus.findIdx? (fun ws => ws.contains w)

/-- Primary QPU index of a primitive gate (the owner of its first wire). -/
def gateOwner? (qpus : QpuLayout) (g : Gate) : Option Nat :=
  match gateWires g with
  | w :: _ => wireOwner? qpus w
  | [] => none

/-- QPU owner recorded for every measurement index `0..e-1` after executing `p`. -/
def DistributedStraight.recordOwners {n s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) : DistributedStraight n s e → (Fin e → Option Nat)
  | .done => measOwners
  | .gate _ next => next.recordOwners qpus measOwners
  | .recordGate _ _ _ next => next.recordOwners qpus measOwners
  | .measure w next => next.recordOwners qpus (Fin.lastCases (wireOwner? qpus w) measOwners)
  | .epr _ _ next => next.recordOwners qpus measOwners

/-- Collect `(recordIdx, dstQpu)` for every `recordGate` whose target QPU differs from
the QPU that produced measurement `recordIdx`. Deduplicating counts each distinct
classical bit transmitted from a source QPU to a destination QPU once (e.g., `2` cbits
per teleported qubit, matching the standard `1 ebit + 2 cbits` law). -/
def DistributedStraight.crossQpuMsgs {n s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) : DistributedStraight n s e → List (Nat × Nat)
  | .done => []
  | .gate _ next => next.crossQpuMsgs qpus measOwners
  | .recordGate i _ g next =>
      let rest := next.crossQpuMsgs qpus measOwners
      match measOwners i, gateOwner? qpus g with
      | some sq, some dq => if sq ≠ dq then (i.val, dq) :: rest else rest
      | _, _ => rest
  | .measure w next =>
      next.crossQpuMsgs qpus (Fin.lastCases (wireOwner? qpus w) measOwners)
  | .epr _ _ next => next.crossQpuMsgs qpus measOwners

/-- Distinct cross-QPU classical communication bits (`cbits`) transmitted by `p`. -/
def DistributedStraight.crossQpuCbits {n s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (p : DistributedStraight n s e) : Nat :=
  (p.crossQpuMsgs qpus measOwners).dedup.length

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

theorem DistributedStraight.realisticTSlots_append {n a b c : Nat}
    (p : DistributedStraight n a b) (q : DistributedStraight n b c) :
    (p.append q).realisticTSlots = p.realisticTSlots + q.realisticTSlots := by
  induction p with
  | done => simp [DistributedStraight.append, DistributedStraight.realisticTSlots]
  | gate g p ih =>
      simp [DistributedStraight.append, DistributedStraight.realisticTSlots, ih, Nat.add_assoc]
  | recordGate i v g p ih =>
      simp [DistributedStraight.append, DistributedStraight.realisticTSlots, ih, Nat.add_assoc]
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

theorem DistributedStraight.networkPlaced_append {n a b c : Nat}
    {qpus : QpuLayout} {topo : InterconnectTopology} {commPorts : QpuLayout}
    {p : DistributedStraight n a b} {q : DistributedStraight n b c}
    (hp : p.NetworkPlaced qpus topo commPorts) (hq : q.NetworkPlaced qpus topo commPorts) :
    (p.append q).NetworkPlaced qpus topo commPorts := by
  induction p with
  | done => exact hq
  | gate g p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 hq⟩
  | recordGate i v g p ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 hq⟩
  | measure w p ih => exact ⟨hp.1, ih hp.2 hq⟩
  | epr a b p ih => exact ⟨hp.1, ih hp.2 hq⟩

theorem DistributedStraight.networkPlaced_placed {n s e : Nat}
    {qpus : QpuLayout} {topo : InterconnectTopology} {commPorts : QpuLayout}
    {p : DistributedStraight n s e}
    (hsub : ∀ (i : Fin qpus.length) (hi : i.val < commPorts.length),
      commPorts[i.val]'hi ⊆ qpus[i])
    (hp : p.NetworkPlaced qpus topo commPorts) : p.Placed qpus := by
  induction p with
  | done => trivial
  | gate _ _ ih => exact ⟨hp.1, hp.2.1, ih hp.2.2⟩
  | recordGate _ _ _ _ ih => exact ⟨hp.1, hp.2.1, ih hp.2.2⟩
  | measure _ _ ih => exact ⟨hp.1, ih hp.2⟩
  | epr _ _ _ ih =>
      obtain ⟨⟨i, j, hadj, hi, hj, ha, hb⟩, hnext⟩ := hp
      have hne : i ≠ j := fun heq =>
        topo.adjacent_ne qpus.length i.val j.val hadj (congrArg Fin.val heq)
      exact ⟨⟨i, j, hne, hsub i hi ha, hsub j hj hb⟩, ih hnext⟩

/-- Any local program (`eprSlots = 0`) that is `Placed` on `qpus` is automatically
`NetworkPlaced` under any interconnect topology and any communication-port layout. -/
theorem DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero {n s e : Nat}
    {qpus : QpuLayout} {topo : InterconnectTopology} {commPorts : QpuLayout}
    {p : DistributedStraight n s e} (hp : p.Placed qpus) (he : p.eprSlots = 0) :
    p.NetworkPlaced qpus topo commPorts := by
  induction p with
  | done => trivial
  | gate _ _ ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 he⟩
  | recordGate _ _ _ _ ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 he⟩
  | measure _ _ ih => exact ⟨hp.1, ih hp.2 he⟩
  | epr _ _ _ _ => simp [DistributedStraight.eprSlots] at he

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

theorem DistributedStraight.networkPlaced_castFinish {n s e f : Nat}
    {qpus : QpuLayout} {topo : InterconnectTopology} {commPorts : QpuLayout}
    (h : e = f) (p : DistributedStraight n s e) :
    (p.castFinish h).NetworkPlaced qpus topo commPorts ↔
      p.NetworkPlaced qpus topo commPorts := by
  subst h
  rfl

theorem DistributedStraight.networkPlaced_castTable {n m s e : Nat}
    {qpus : QpuLayout} {topo : InterconnectTopology} {commPorts : QpuLayout}
    (h : n = m) (p : DistributedStraight n s e) :
    (p.castTable h).NetworkPlaced qpus topo commPorts ↔
      p.NetworkPlaced qpus topo commPorts := by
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

theorem DistributedStraight.realisticTSlots_castFinish {n s e f : Nat} (h : e = f)
    (p : DistributedStraight n s e) :
    (p.castFinish h).realisticTSlots = p.realisticTSlots := by
  subst h
  rfl

theorem DistributedStraight.realisticTSlots_castTable {n m s e : Nat} (h : n = m)
    (p : DistributedStraight n s e) :
    (p.castTable h).realisticTSlots = p.realisticTSlots := by
  subst h
  rfl

theorem DistributedStraight.recordOwners_append {n a b c : Nat} (qpus : QpuLayout)
    (measOwners : Fin a → Option Nat)
    (p : DistributedStraight n a b) (q : DistributedStraight n b c) :
    (p.append q).recordOwners qpus measOwners =
      q.recordOwners qpus (p.recordOwners qpus measOwners) := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih measOwners q
  | recordGate _ _ _ _ ih => exact ih measOwners q
  | measure w _ ih => exact ih (Fin.lastCases (wireOwner? qpus w) measOwners) q
  | epr _ _ _ ih => exact ih measOwners q

theorem DistributedStraight.crossQpuMsgs_append {n a b c : Nat} (qpus : QpuLayout)
    (measOwners : Fin a → Option Nat)
    (p : DistributedStraight n a b) (q : DistributedStraight n b c) :
    (p.append q).crossQpuMsgs qpus measOwners =
      p.crossQpuMsgs qpus measOwners ++
        q.crossQpuMsgs qpus (p.recordOwners qpus measOwners) := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih measOwners q
  | recordGate i _ g _ ih =>
      simp only [DistributedStraight.append, DistributedStraight.crossQpuMsgs,
        DistributedStraight.recordOwners, ih]
      cases measOwners i <;> cases gateOwner? qpus g <;> simp
      split_ifs <;> rfl
  | measure w _ ih => exact ih (Fin.lastCases (wireOwner? qpus w) measOwners) q
  | epr _ _ _ ih => exact ih measOwners q

theorem DistributedStraight.crossQpuMsgs_castFinish {n s e f : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (h : e = f) (p : DistributedStraight n s e) :
    (p.castFinish h).crossQpuMsgs qpus measOwners = p.crossQpuMsgs qpus measOwners := by
  subst h; rfl

theorem DistributedStraight.crossQpuMsgs_castTable {n m s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (h : n = m) (p : DistributedStraight n s e) :
    (p.castTable h).crossQpuMsgs qpus measOwners = p.crossQpuMsgs qpus measOwners := by
  subst h; rfl

theorem DistributedStraight.crossQpuCbits_castFinish {n s e f : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (h : e = f) (p : DistributedStraight n s e) :
    (p.castFinish h).crossQpuCbits qpus measOwners = p.crossQpuCbits qpus measOwners := by
  subst h; rfl

theorem DistributedStraight.crossQpuCbits_castTable {n m s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (h : n = m) (p : DistributedStraight n s e) :
    (p.castTable h).crossQpuCbits qpus measOwners = p.crossQpuCbits qpus measOwners := by
  subst h; rfl

theorem DistributedStraight.crossQpuCbits_append_le {n a b c : Nat} (qpus : QpuLayout)
    (measOwners : Fin a → Option Nat)
    (p : DistributedStraight n a b) (q : DistributedStraight n b c) :
    (p.append q).crossQpuCbits qpus measOwners ≤
      p.crossQpuCbits qpus measOwners +
        q.crossQpuCbits qpus (p.recordOwners qpus measOwners) := by
  classical
  unfold DistributedStraight.crossQpuCbits
  rw [DistributedStraight.crossQpuMsgs_append]
  have h1 : ((p.crossQpuMsgs qpus measOwners ++
      q.crossQpuMsgs qpus (p.recordOwners qpus measOwners)).dedup).length =
      (p.crossQpuMsgs qpus measOwners ++
        q.crossQpuMsgs qpus (p.recordOwners qpus measOwners)).toFinset.card := by
    rw [List.card_toFinset]
  rw [h1, List.toFinset_append]
  exact (Finset.card_union_le _ _).trans (by rw [List.card_toFinset, List.card_toFinset])

theorem DistributedStraight.crossQpuCbits_le_of_subset {n s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (p : DistributedStraight n s e)
    (S : Finset (Nat × Nat))
    (hsub : ∀ x ∈ p.crossQpuMsgs qpus measOwners, x ∈ S) :
    p.crossQpuCbits qpus measOwners ≤ S.card := by
  classical
  unfold DistributedStraight.crossQpuCbits
  rw [← List.card_toFinset]
  exact Finset.card_le_card (fun x hx => hsub x (List.mem_toFinset.mp hx))

theorem wireOwner?_lt {qpus : QpuLayout} {w : Wire} {q : Nat}
    (h : wireOwner? qpus w = some q) : q < qpus.length :=
  List.findIdx?_eq_some_iff_findIdx_eq.mp h |>.1

theorem gateOwner?_lt {qpus : QpuLayout} {g : Gate} {q : Nat}
    (h : gateOwner? qpus g = some q) : q < qpus.length := by
  unfold gateOwner? at h
  cases hw : gateWires g with
  | nil => simp [hw] at h
  | cons w _ => simp only [hw] at h; exact wireOwner?_lt h

theorem DistributedStraight.recordOwners_castLE {n s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (p : DistributedStraight n s e) (i : Fin s) :
    p.recordOwners qpus measOwners (Fin.castLE p.cursor_mono i) = measOwners i := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih measOwners i
  | recordGate _ _ _ _ ih => exact ih measOwners i
  | measure w next ih =>
      have h := ih (Fin.lastCases (wireOwner? qpus w) measOwners) i.castSucc
      rw [Fin.lastCases_castSucc] at h
      exact h
  | epr _ _ _ ih => exact ih measOwners i

theorem DistributedStraight.crossQpuMsgs_mem_spec {n s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (p : DistributedStraight n s e)
    {k dq : Nat} (hm : (k, dq) ∈ p.crossQpuMsgs qpus measOwners) :
    ∃ hk : k < e, dq < qpus.length ∧ p.recordOwners qpus measOwners ⟨k, hk⟩ ≠ some dq := by
  induction p with
  | done => simp [DistributedStraight.crossQpuMsgs] at hm
  | gate _ _ ih => exact ih measOwners hm
  | recordGate i _ g next ih =>
      simp only [DistributedStraight.crossQpuMsgs] at hm
      cases hmo : measOwners i with
      | none => rw [hmo] at hm; exact ih measOwners hm
      | some sq =>
        cases hgo : gateOwner? qpus g with
        | none => rw [hmo, hgo] at hm; exact ih measOwners hm
        | some dq' =>
          rw [hmo, hgo] at hm
          dsimp only at hm
          by_cases hne : sq ≠ dq'
          · rw [if_pos hne, List.mem_cons] at hm
            rcases hm with heq | hrest
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              refine ⟨Nat.lt_of_lt_of_le i.isLt next.cursor_mono, gateOwner?_lt hgo, ?_⟩
              have hro := next.recordOwners_castLE qpus measOwners i
              change next.recordOwners qpus measOwners (Fin.castLE next.cursor_mono i) ≠ some dq
              rw [hro, hmo]
              intro h
              exact hne (Option.some.inj h)
            · exact ih measOwners hrest
          · rw [if_neg hne] at hm
            exact ih measOwners hm
  | measure w next ih =>
      simp only [DistributedStraight.crossQpuMsgs] at hm
      exact ih (Fin.lastCases (wireOwner? qpus w) measOwners) hm
  | epr _ _ _ ih => exact ih measOwners hm

/-- Universal upper bound: every distinct cross-QPU classical message targets a
QPU strictly different from the measuring QPU, so at most `e * (qpus.length - 1)`
distinct cross-QPU cbits can be sent across `e` measurements (when every measurement
is owned by some QPU). -/
theorem DistributedStraight.crossQpuCbits_le_mul_cursor {n e : Nat} (qpus : QpuLayout)
    (p : DistributedStraight n 0 e)
    (hown : ∀ k : Fin e, (p.recordOwners qpus Fin.elim0 k).isSome) :
    p.crossQpuCbits qpus Fin.elim0 ≤ e * (qpus.length - 1) := by
  classical
  let ro := p.recordOwners qpus Fin.elim0
  let S : Finset (Nat × Nat) :=
    (Finset.univ : Finset (Fin e)).biUnion fun k =>
      ((Finset.univ : Finset (Fin qpus.length)).filter (fun dq => ro k ≠ some dq.val)).map
        ⟨fun dq => (k.val, dq.val), fun a b h => Fin.ext (Prod.mk.inj h).2⟩
  have hsub : ∀ x ∈ p.crossQpuMsgs qpus Fin.elim0, x ∈ S := by
    rintro ⟨k, dq⟩ hm
    obtain ⟨hk, hdq, hne⟩ := p.crossQpuMsgs_mem_spec qpus Fin.elim0 hm
    refine Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
    exact ⟨⟨dq, hdq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
  refine (p.crossQpuCbits_le_of_subset qpus Fin.elim0 S hsub).trans ?_
  calc S.card
      ≤ ∑ k : Fin e,
          (((Finset.univ : Finset (Fin qpus.length)).filter (fun dq => ro k ≠ some dq.val)).map
            ⟨fun dq => (k.val, dq.val), fun a b h => Fin.ext (Prod.mk.inj h).2⟩).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin e, (qpus.length - 1) := by
        apply Finset.sum_le_sum
        intro k _
        rw [Finset.card_map]
        have his : (ro k).isSome := hown k
        rcases hro : ro k with _ | sq
        · rw [hro] at his; simp at his
        · by_cases hsq : sq < qpus.length
          · have hsub' : (Finset.univ.filter (fun dq : Fin qpus.length => some sq ≠ some dq.val)) ⊆
                Finset.univ.erase ⟨sq, hsq⟩ := by
              intro dq hdq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hdq
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro heq
              exact hdq (congrArg some (congrArg Fin.val heq).symm)
            exact (Finset.card_le_card hsub').trans (by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
          · exact absurd (by
              have hlt : ∀ {s' e' : Nat} (mo : Fin s' → Option Nat)
                  (hmo : ∀ i, ∀ q, mo i = some q → q < qpus.length)
                  (p' : DistributedStraight n s' e') (idx : Fin e') (q : Nat),
                  p'.recordOwners qpus mo idx = some q → q < qpus.length := by
                intro s' e' mo hmo p'
                induction p' with
                | done => exact fun idx q hq => hmo idx q hq
                | gate _ _ ih => exact ih mo hmo
                | recordGate _ _ _ _ ih => exact ih mo hmo
                | measure w _ ih =>
                    apply ih (Fin.lastCases (wireOwner? qpus w) mo)
                    intro idx q hq
                    refine Fin.lastCases ?_ ?_ idx hq
                    · intro h; simp only [Fin.lastCases_last] at h; exact wireOwner?_lt h
                    · intro i h; simp only [Fin.lastCases_castSucc] at h; exact hmo i q h
                | epr _ _ _ ih => exact ih mo hmo
              exact hlt Fin.elim0 (fun i => Fin.elim0 i) p k sq hro) hsq
    _ = e * (qpus.length - 1) := by simp

theorem wireOwner?_isSome_of_mem_flatten {qpus : QpuLayout} {w : Wire}
    (hw : w ∈ qpus.flatten) : (wireOwner? qpus w).isSome := by
  unfold wireOwner?
  rw [List.findIdx?_isSome, List.any_eq_true]
  obtain ⟨ws, hws, hmem⟩ := List.mem_flatten.mp hw
  exact ⟨ws, hws, List.contains_iff_mem.mpr hmem⟩

theorem DistributedStraight.recordOwners_isSome_of_placed {n s e : Nat}
    {qpus : QpuLayout} {measOwners : Fin s → Option Nat}
    (hmo : ∀ i, (measOwners i).isSome)
    {p : DistributedStraight n s e} (hp : p.Placed qpus) :
    ∀ k : Fin e, (p.recordOwners qpus measOwners k).isSome := by
  induction p with
  | done => exact hmo
  | gate _ _ ih => exact ih hmo hp.2.2
  | recordGate _ _ _ _ ih => exact ih hmo hp.2.2
  | measure w _ ih =>
      apply ih _ hp.2
      intro idx
      refine Fin.lastCases ?_ ?_ idx
      · simpa only [Fin.lastCases_last] using wireOwner?_isSome_of_mem_flatten hp.1
      · intro i; simpa only [Fin.lastCases_castSucc] using hmo i
  | epr _ _ _ ih => exact ih hmo hp.2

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

theorem DistributedStraight.instantiate_networkPlaced {n s e : Nat}
    {qpus : QpuLayout} {topo : InterconnectTopology} {commPorts : QpuLayout}
    (p : DistributedStraight n s e) (read : ConstantBit n → Bool) (history : Fin s → Bool)
    (h : p.NetworkPlaced qpus topo commPorts) :
    (p.instantiate read history).NetworkPlaced qpus topo commPorts := by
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

theorem DistributedStraight.realisticTCount_le {n s e : Nat} (p : DistributedStraight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    (p.instantiate read history).realisticTCount ≤ p.realisticTSlots := by
  induction p with
  | done => exact Nat.le_refl 0
  | gate g p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
      DistributedStraight.realisticTSlots]
    have h := templateGate_realisticTCount_le g read
    have hnext := ih history
    omega
  | recordGate i v g p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
      DistributedStraight.realisticTSlots]
    have hnext := ih history
    by_cases hcond : history i = v
    · simp only [if_pos hcond, realisticTCount_cons, realisticTCount_nil]; omega
    · simp only [if_neg hcond, realisticTCount_nil]; omega
  | measure w p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
      DistributedStraight.realisticTSlots]
    exact max_le (ih _) (ih _)
  | epr a b p ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
      DistributedStraight.realisticTSlots]
    exact ih history

/-- Submitted distributed program data: fixed QPU partition, physical interconnect
topology, per-QPU dedicated communication port wires, fixed point coefficient table,
and straight-line distributed program. -/
structure DistributedEntry where
  qpus : QpuLayout
  topology : InterconnectTopology
  commPorts : QpuLayout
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
  totalQubits : Nat
  maxQubitsPerQpu : Nat
  tModel : Nat
  realisticTModel : Nat
  allGates : Nat
  entanglement : Nat
  measurements : Nat
  toffoli : Nat
  nonClifford : Nat
  deriving DecidableEq, Repr

def distributedResources (qpus : QpuLayout) (dc : DistributedCircuit) :
    DistributedResources where
  numQpus := qpus.length
  totalQubits := totalQubits qpus
  maxQubitsPerQpu := peakQubits qpus
  tModel := dc.tCount
  realisticTModel := dc.realisticTCount
  allGates := dc.allGateCount
  entanglement := dc.entanglementCount
  measurements := dc.measurementCount
  toffoli := dc.toffoliCount
  nonClifford := dc.nonCliffordCount

/-- Declared upper bounds for a distributed submission. -/
structure DistributedBounds where
  tModel : Nat
  realisticTModel : Nat
  allGates : Nat
  entanglement : Nat
  crossQpuCbits : Nat
  numQpus : Nat
  totalQubits : Nat
  maxQubitsPerQpu : Nat
  maxCommQubitsPerQpu : Nat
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
  maxQubitsPerQpu : Nat
  maxCommQubitsPerQpu : Nat
  deriving DecidableEq, Repr

/-- PROTECTED organizer open admission limits for the distributed challenge. -/
def officialDistributedLimits : DistributedLimits where
  gateSlots := 4000000000000000
  measurements := 47471340504
  coefficientRows := 983040
  candidateChecks := budget55
  entanglement := 4000000000000000
  maxQpus := 1000000
  maxQubitsPerQpu := 1000000
  maxCommQubitsPerQpu := 1000000

/-- Realistic Hardware Track S: small modular QPUs (`≤ 100` qubits/QPU, `≤ 8` comm ports/QPU). -/
def trackSmallLimits : DistributedLimits :=
  { officialDistributedLimits with maxQubitsPerQpu := 100, maxCommQubitsPerQpu := 8 }

/-- Realistic Hardware Track M: medium modular QPUs (`≤ 200` qubits/QPU, `≤ 8` comm ports/QPU). -/
def trackMediumLimits : DistributedLimits :=
  { officialDistributedLimits with maxQubitsPerQpu := 200, maxCommQubitsPerQpu := 8 }

/-- Realistic Hardware Track L: large modular QPUs (`≤ 500` qubits/QPU, `≤ 16` comm ports/QPU). -/
def trackLargeLimits : DistributedLimits :=
  { officialDistributedLimits with maxQubitsPerQpu := 500, maxCommQubitsPerQpu := 16 }

/-- Parameterized realistic hardware profile mapping kernel-verified distributed bounds to
an effective weighted work and spacetime volume (`totalQubits × weightedWork`). -/
structure HardwareProfile where
  wGate : Nat
  wT : Nat
  wEpr : Nat
  wCbit : Nat
  deriving DecidableEq, Repr

/-- Profile 1: Modular Trapped-Ion / Neutral-Atom with Optical Switch (communication-dominated). -/
def ionOpticalProfile : HardwareProfile := ⟨1, 10, 100, 5⟩

/-- Profile 2: Cryo-Linked Superconducting Surface-Code Modules (compute/comm balanced). -/
def superconductingProfile : HardwareProfile := ⟨1, 15, 15, 2⟩

/-- Weighted operation cost under a hardware profile. -/
def HardwareProfile.weightedWork (p : HardwareProfile) (b : DistributedBounds) : Nat :=
  p.wGate * b.allGates + p.wT * b.realisticTModel +
    p.wEpr * b.entanglement + p.wCbit * b.crossQpuCbits

/-- Effective distributed spacetime volume (`totalQubits × weightedWork`). -/
def HardwareProfile.spacetimeVolume (p : HardwareProfile) (b : DistributedBounds) : Nat :=
  b.totalQubits * p.weightedWork b

/-- Protected acceptance certificate for a distributed submission. All resource,
network-placement, communication-port, and success bounds refer to the SAME
instantiated distributed circuit. -/
structure DistributedCertificate (limits : DistributedLimits) (layout : DecodeLayout)
    (e : DistributedEntry) (bounds : DistributedBounds) : Prop where
  gateBudget : e.program.gateSlots ≤ limits.gateSlots
  recordBudget : e.finalCursor ≤ limits.measurements
  tableBudget : e.coefficients.length ≤ limits.coefficientRows
  candidateBudget :
    layout.trials.length * decoderCandidateLimit layout.kind layout.params ≤ limits.candidateChecks
  entanglementBudget : e.program.eprSlots ≤ limits.entanglement
  qpuBudget : e.qpus.length ≤ limits.maxQpus
  maxQubitsBudget : peakQubits e.qpus ≤ limits.maxQubitsPerQpu
  maxCommBudget : peakQubits e.commPorts ≤ limits.maxCommQubitsPerQpu
  qpusNonempty : e.qpus ≠ []
  qpusAllNonempty : ∀ ws ∈ e.qpus, ws ≠ []
  qpusDisjoint : e.qpus.flatten.Nodup
  commPortsAligned : e.commPorts.length = e.qpus.length
  commPortsSubset : ∀ i : Fin e.qpus.length,
    e.commPorts[i.val]'(by rw [commPortsAligned]; exact i.isLt) ⊆ e.qpus[i]
  placed : e.program.NetworkPlaced e.qpus e.topology e.commPorts
  commBounds : peakQubits e.commPorts ≤ bounds.maxCommQubitsPerQpu
  cbitBounds : e.program.crossQpuCbits e.qpus Fin.elim0 ≤ bounds.crossQpuCbits
  resources : ∀ Q : Point,
    (distributedResources e.qpus (e.instantiate Q)).numQpus ≤ bounds.numQpus ∧
    (distributedResources e.qpus (e.instantiate Q)).totalQubits ≤ bounds.totalQubits ∧
    (distributedResources e.qpus (e.instantiate Q)).maxQubitsPerQpu ≤ bounds.maxQubitsPerQpu ∧
    (distributedResources e.qpus (e.instantiate Q)).tModel ≤ bounds.tModel ∧
    (distributedResources e.qpus (e.instantiate Q)).realisticTModel ≤ bounds.realisticTModel ∧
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
  have hsubComm : ∀ (i : Fin e.qpus.length) (hi : i.val < e.commPorts.length),
      e.commPorts[i.val]'hi ⊆ e.qpus[i] := fun i _ => h.commPortsSubset i
  have hplaced : (e.instantiate Q).Placed e.qpus :=
    (e.program.instantiate_networkPlaced _ _ h.placed).placed hsubComm
  have hsub : (e.instantiate Q).wires ⊆ e.qpus.flatten := hplaced.wires_subset
  have hs : (e.instantiate Q).wires.toFinset ⊆ e.qpus.flatten.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hw))
  have hc : (e.instantiate Q).wires.dedup.length ≤ e.qpus.flatten.length := by
    simpa only [List.card_toFinset] using
      (Finset.card_le_card hs).trans (List.toFinset_card_le _)
  have hflat : e.qpus.flatten.length ≤ e.qpus.length * peakQubits e.qpus :=
    qpu_flatten_length_le e.qpus
  obtain ⟨hnum, _, hpeak, _, _, _, _, _⟩ := h.resources Q
  exact hc.trans (hflat.trans (Nat.mul_le_mul hnum hpeak))

/-- Lift a certificate verified under stricter limits (e.g. Track M) to looser limits
(e.g. `officialDistributedLimits`). -/
theorem DistributedCertificate.weakenLimits {l₁ l₂ : DistributedLimits}
    {layout : DecodeLayout} {e : DistributedEntry} {bounds : DistributedBounds}
    (h : DistributedCertificate l₁ layout e bounds)
    (hgate : l₁.gateSlots ≤ l₂.gateSlots)
    (hmeas : l₁.measurements ≤ l₂.measurements)
    (htab : l₁.coefficientRows ≤ l₂.coefficientRows)
    (hcand : l₁.candidateChecks ≤ l₂.candidateChecks)
    (hent : l₁.entanglement ≤ l₂.entanglement)
    (hqpu : l₁.maxQpus ≤ l₂.maxQpus)
    (hmaxq : l₁.maxQubitsPerQpu ≤ l₂.maxQubitsPerQpu)
    (hcomm : l₁.maxCommQubitsPerQpu ≤ l₂.maxCommQubitsPerQpu) :
    DistributedCertificate l₂ layout e bounds where
  gateBudget := h.gateBudget.trans hgate
  recordBudget := h.recordBudget.trans hmeas
  tableBudget := h.tableBudget.trans htab
  candidateBudget := h.candidateBudget.trans hcand
  entanglementBudget := h.entanglementBudget.trans hent
  qpuBudget := h.qpuBudget.trans hqpu
  maxQubitsBudget := h.maxQubitsBudget.trans hmaxq
  maxCommBudget := h.maxCommBudget.trans hcomm
  qpusNonempty := h.qpusNonempty
  qpusAllNonempty := h.qpusAllNonempty
  qpusDisjoint := h.qpusDisjoint
  commPortsAligned := h.commPortsAligned
  commPortsSubset := h.commPortsSubset
  placed := h.placed
  commBounds := h.commBounds
  cbitBounds := h.cbitBounds
  resources := h.resources
  success := h.success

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
  obtain ⟨_, _, _, htBound, _, haBound, _, _⟩ := h.resources Q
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
