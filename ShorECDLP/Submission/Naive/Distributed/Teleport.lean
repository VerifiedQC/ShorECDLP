import ShorECDLP.Framework.DistributedTeleport
import ShorECDLP.Challenge.Distributed

/-!
# Straight-line teleportation templates for distributed Shor

Provides single-qubit (`teleportStraight`) and register-level
(`teleportRegStraight`) straight-line distributed programs, together with their
history-independent instantiations, exact instrument equivalence with
`teleportCircuit` / `teleportRegCircuit`, QPU placement proofs, and static
resource slot counts.
-/

namespace ShorECDLP.NaiveDistributed

open ShorECDLP.Quantum ShorECDLP.Distributed ShorECDLP.Challenge

theorem distributedStraight_append_constant {n s e f : Nat}
    (p : DistributedStraight n s e) (q : DistributedStraight n e f)
    (read : ConstantBit n → Bool) (c : DistributedCircuit)
    (hq : ∀ history, q.instantiate read history = c) (history : Fin s → Bool) :
    (p.append q).instantiate read history = (p.instantiate read history).seq c := by
  induction p with
  | done => exact hq history
  | gate g p ih =>
    simp only [DistributedStraight.append, DistributedStraight.instantiate, DistributedCircuit.seq]
    rw [ih q hq history]
  | recordGate r b g p ih =>
    simp only [DistributedStraight.append, DistributedStraight.instantiate, DistributedCircuit.seq]
    rw [ih q hq history]
  | measure w p ih =>
    simp only [DistributedStraight.append, DistributedStraight.instantiate, DistributedCircuit.seq]
    rw [ih q hq _, ih q hq _]
  | epr a b p ih =>
    simp only [DistributedStraight.append, DistributedStraight.instantiate, DistributedCircuit.seq]
    rw [ih q hq history]

/-- Straight-line quantum teleportation of `src` to `b` using local ancilla `a`.
Records the X-measurement outcome of `src` at cursor `cursor` and the
Z-measurement outcome of `a` (via H + X-measure) at `cursor + 1`, then applies
the conditional Pauli corrections `X^{mz} (H X H)^{mx}` on `b`. -/
def teleportStraight {n : Nat} (src a b : Wire) (cursor : Nat) :
    DistributedStraight n cursor (cursor + 2) :=
  .epr a b
    (.gate (.literal (.CX src a))
      (.measure src
        (.gate (.literal (.H a))
          (.measure a
            (.recordGate ⟨cursor + 1, by omega⟩ true (.X b)
              (.recordGate ⟨cursor, by omega⟩ true (.H b)
                (.recordGate ⟨cursor, by omega⟩ true (.X b)
                  (.recordGate ⟨cursor, by omega⟩ true (.H b) .done))))))))

/-- History-independent instantiation of `teleportStraight`. -/
def teleportStraightNative (src a b : Wire) : DistributedCircuit :=
  .epr a b
    (.unitary [.CX src a]
      (.xMeasureReset src
        (.unitary [.H a]
          (.xMeasureReset a
            (.unitary [] (.unitary [] (.unitary [] (.unitary [] .done))))
            (.unitary [.X b] (.unitary [] (.unitary [] (.unitary [] .done))))))
        (.unitary [.H a]
          (.xMeasureReset a
            (.unitary [] (.unitary [.H b] (.unitary [.X b] (.unitary [.H b] .done))))
            (.unitary [.X b] (.unitary [.H b] (.unitary [.X b] (.unitary [.H b] .done))))))))

private theorem fin_lastCases_second {cursor : Nat} (mx mz : Bool) (history : Fin cursor → Bool) :
    Fin.lastCases mz (Fin.lastCases mx history) ⟨cursor + 1, by omega⟩ = mz := by
  change Fin.lastCases mz (Fin.lastCases mx history) (Fin.last (cursor + 1)) = mz
  exact Fin.lastCases_last

private theorem fin_lastCases_first {cursor : Nat} (mx mz : Bool) (history : Fin cursor → Bool) :
    Fin.lastCases mz (Fin.lastCases mx history) ⟨cursor, by omega⟩ = mx := by
  change Fin.lastCases mz (Fin.lastCases mx history) (Fin.castSucc (Fin.last cursor)) = mx
  rw [Fin.lastCases_castSucc, Fin.lastCases_last]

theorem teleportStraight_instantiate {n : Nat} (src a b : Wire) (cursor : Nat)
    (read : ConstantBit n → Bool) (history : Fin cursor → Bool) :
    (teleportStraight src a b cursor).instantiate read history =
      teleportStraightNative src a b := by
  simp only [teleportStraight, DistributedStraight.instantiate, TemplateGate.instantiate,
    fin_lastCases_first, fin_lastCases_second, teleportStraightNative]
  rfl

private theorem run_unitary_nil (next : DistributedCircuit) :
    (DistributedCircuit.unitary [] next).run = next.run := by
  simp only [DistributedCircuit.run, Quantum.run, LinearMap.comp_id, List.map_id']

private theorem run_unitary_unitary (c₁ c₂ : Circuit) (next : DistributedCircuit) :
    (DistributedCircuit.unitary c₁ (.unitary c₂ next)).run =
      (DistributedCircuit.unitary (c₁ ++ c₂) next).run := by
  simp only [DistributedCircuit.run, List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_def, LinearMap.comp_assoc, run_append_map]

private theorem run_epr_congr (a b : Wire) {c₁ c₂ : DistributedCircuit} (h : c₁.run = c₂.run) :
    (DistributedCircuit.epr a b c₁).run = (DistributedCircuit.epr a b c₂).run := by
  simp only [DistributedCircuit.run, h]

private theorem run_unitary_congr (gs : Circuit) {c₁ c₂ : DistributedCircuit} (h : c₁.run = c₂.run) :
    (DistributedCircuit.unitary gs c₁).run = (DistributedCircuit.unitary gs c₂).run := by
  simp only [DistributedCircuit.run, h]

private theorem run_xMeasureReset_congr (w : Wire) {f₁ f₂ t₁ t₂ : DistributedCircuit}
    (hf : f₁.run = f₂.run) (ht : t₁.run = t₂.run) :
    (DistributedCircuit.xMeasureReset w f₁ t₁).run =
      (DistributedCircuit.xMeasureReset w f₂ t₂).run := by
  simp only [DistributedCircuit.run, hf, ht]

/-- The straight-line teleportation gadget has the exact same quantum instrument
as `teleportCircuit`. -/
theorem teleportStraightNative_run (src a b : Wire) :
    (teleportStraightNative src a b).run = (teleportCircuit src a b).run := by
  have h00 : (DistributedCircuit.unitary [] (.unitary [] (.unitary [] (.unitary [] .done)))).run =
      DistributedCircuit.done.run := by
    simp only [run_unitary_nil]
  have h01 : (DistributedCircuit.unitary [.X b] (.unitary [] (.unitary [] (.unitary [] .done)))).run =
      (DistributedCircuit.unitary [.X b] .done).run := by
    simp only [run_unitary_unitary, List.append_nil]
  have h10 : (DistributedCircuit.unitary [] (.unitary [.H b] (.unitary [.X b] (.unitary [.H b] .done)))).run =
      (DistributedCircuit.unitary [.H b, .X b, .H b] .done).run := by
    simp only [run_unitary_unitary, List.cons_append, List.nil_append]
  have h11 : (DistributedCircuit.unitary [.X b] (.unitary [.H b] (.unitary [.X b] (.unitary [.H b] .done)))).run =
      (DistributedCircuit.unitary [.X b, .H b, .X b, .H b] .done).run := by
    simp only [run_unitary_unitary, List.cons_append, List.nil_append]
  exact run_epr_congr a b <|
    run_unitary_congr [.CX src a] <|
    run_xMeasureReset_congr src
      (run_unitary_congr [.H a] (run_xMeasureReset_congr a h00 h01))
      (run_unitary_congr [.H a] (run_xMeasureReset_congr a h10 h11))

theorem teleportStraight_run {n : Nat} (src a b : Wire) (cursor : Nat)
    (read : ConstantBit n → Bool) (history : Fin cursor → Bool) :
    ((teleportStraight src a b cursor).instantiate read history).run =
      (teleportCircuit src a b).run := by
  rw [teleportStraight_instantiate, teleportStraightNative_run]

theorem teleportStraight_placed {n : Nat} (qpus : QpuLayout) (src a b : Wire) (cursor : Nat)
    (i j : Nat) (hi : i < qpus.length) (hj : j < qpus.length) (hne : i ≠ j)
    (hsrc : src ∈ qpus[i]) (ha : a ∈ qpus[i]) (hb : b ∈ qpus[j]) (hsa : src ≠ a) :
    (teleportStraight (n := n) src a b cursor).Placed qpus := by
  have hi_mem : qpus[i] ∈ qpus := List.getElem_mem hi
  have hj_mem : qpus[j] ∈ qpus := List.getElem_mem hj
  have hsrc_flat : src ∈ qpus.flatten := List.mem_flatten.mpr ⟨qpus[i], hi_mem, hsrc⟩
  have ha_flat : a ∈ qpus.flatten := List.mem_flatten.mpr ⟨qpus[i], hi_mem, ha⟩
  have hij : (⟨i, hi⟩ : Fin qpus.length) ≠ ⟨j, hj⟩ := fun h => hne (congrArg Fin.val h)
  simp only [teleportStraight, DistributedStraight.Placed, TemplateGate.WellFormed,
    Gate.WellFormed, templateSlotGate, gateWires, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, hij, ha, hb⟩,
    hsa, ⟨qpus[i], hi_mem, by rintro w (rfl | rfl) <;> assumption⟩,
    hsrc_flat,
    trivial, ⟨qpus[i], hi_mem, by rintro w rfl; exact ha⟩,
    ha_flat,
    trivial, ⟨qpus[j], hj_mem, by rintro w rfl; exact hb⟩,
    trivial, ⟨qpus[j], hj_mem, by rintro w rfl; exact hb⟩,
    trivial, ⟨qpus[j], hj_mem, by rintro w rfl; exact hb⟩,
    trivial, ⟨qpus[j], hj_mem, by rintro w rfl; exact hb⟩,
    trivial⟩

@[simp] theorem teleportStraight_gateSlots {n : Nat} (src a b : Wire) (cursor : Nat) :
    (teleportStraight (n := n) src a b cursor).gateSlots = 6 := rfl

@[simp] theorem teleportStraight_eprSlots {n : Nat} (src a b : Wire) (cursor : Nat) :
    (teleportStraight (n := n) src a b cursor).eprSlots = 1 := rfl

@[simp] theorem teleportStraight_tSlots {n : Nat} (src a b : Wire) (cursor : Nat) :
    (teleportStraight (n := n) src a b cursor).tSlots = 0 := rfl

/-- Straight-line teleportation of a register of `(src, dst)` wire pairs using
a single reusable communication ancilla `comm` on the source QPU. -/
def teleportRegStraight {n : Nat} (comm : Wire) :
    (pairs : List (Wire × Wire)) → (cursor : Nat) →
    DistributedStraight n cursor (cursor + 2 * pairs.length)
  | [], cursor => DistributedStraight.castFinish (by simp) .done
  | (src, dst) :: rest, cursor =>
    DistributedStraight.castFinish (by simp only [List.length_cons]; omega)
      ((teleportStraight src comm dst cursor).append
        (teleportRegStraight comm rest (cursor + 2)))

/-- History-independent instantiation of `teleportRegStraight`. -/
def teleportRegNative (comm : Wire) : List (Wire × Wire) → DistributedCircuit
  | [] => .done
  | (src, dst) :: rest => (teleportStraightNative src comm dst).seq (teleportRegNative comm rest)

theorem teleportRegStraight_instantiate {n : Nat} (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat)
    (read : ConstantBit n → Bool) (history : Fin cursor → Bool) :
    (teleportRegStraight comm pairs cursor).instantiate read history =
      teleportRegNative comm pairs := by
  induction pairs generalizing cursor with
  | nil =>
    simp [teleportRegStraight, teleportRegNative, DistributedStraight.instantiate_castFinish,
      DistributedStraight.instantiate]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [teleportRegStraight, DistributedStraight.instantiate_castFinish, teleportRegNative]
    rw [distributedStraight_append_constant _ _ read (teleportRegNative comm rest)
      (fun h => ih (cursor + 2) h), teleportStraight_instantiate]

theorem teleportRegNative_run (comm : Wire) (pairs : List (Wire × Wire)) :
    (teleportRegNative comm pairs).run = (teleportRegCircuit comm pairs).run := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [teleportRegNative, teleportRegCircuit, DistributedCircuit.run_seq,
      teleportStraightNative_run, ih]

theorem teleportRegStraight_run {n : Nat} (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat)
    (read : ConstantBit n → Bool) (history : Fin cursor → Bool) :
    ((teleportRegStraight comm pairs cursor).instantiate read history).run =
      (teleportRegCircuit comm pairs).run := by
  rw [teleportRegStraight_instantiate, teleportRegNative_run]

theorem teleportRegNative_history_length (comm : Wire) (pairs : List (Wire × Wire))
    (br : InstrumentBranch) (h : br ∈ (teleportRegNative comm pairs).run) :
    br.history.length = 2 * pairs.length := by
  rw [teleportRegNative_run] at h
  exact teleportRegCircuit_history_length comm pairs br h

theorem teleportRegStraight_placed {n : Nat} (qpus : QpuLayout) (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat)
    (i j : Nat) (hi : i < qpus.length) (hj : j < qpus.length) (hne : i ≠ j)
    (hcomm : comm ∈ qpus[i])
    (hpairs : ∀ p ∈ pairs, p.1 ∈ qpus[i] ∧ p.2 ∈ qpus[j] ∧ p.1 ≠ comm) :
    (teleportRegStraight (n := n) comm pairs cursor).Placed qpus := by
  induction pairs generalizing cursor with
  | nil =>
    simp [teleportRegStraight, DistributedStraight.placed_castFinish, DistributedStraight.Placed]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    have hp := hpairs (src, dst) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 ∈ qpus[i] ∧ q.2 ∈ qpus[j] ∧ q.1 ≠ comm :=
      fun q hq => hpairs q (List.mem_cons_of_mem _ hq)
    simp only [teleportRegStraight, DistributedStraight.placed_castFinish]
    exact DistributedStraight.placed_append
      (teleportStraight_placed qpus src comm dst cursor i j hi hj hne hp.1 hcomm hp.2.1 hp.2.2)
      (ih (cursor + 2) hrest)

@[simp] theorem teleportRegStraight_gateSlots {n : Nat} (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat) :
    (teleportRegStraight (n := n) comm pairs cursor).gateSlots = 6 * pairs.length := by
  induction pairs generalizing cursor with
  | nil =>
    simp [teleportRegStraight, DistributedStraight.gateSlots_castFinish,
      DistributedStraight.gateSlots]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [teleportRegStraight, DistributedStraight.gateSlots_castFinish,
      DistributedStraight.gateSlots_append, teleportStraight_gateSlots, ih, List.length_cons]
    omega

@[simp] theorem teleportRegStraight_eprSlots {n : Nat} (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat) :
    (teleportRegStraight (n := n) comm pairs cursor).eprSlots = pairs.length := by
  induction pairs generalizing cursor with
  | nil =>
    simp [teleportRegStraight, DistributedStraight.eprSlots_castFinish,
      DistributedStraight.eprSlots]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [teleportRegStraight, DistributedStraight.eprSlots_castFinish,
      DistributedStraight.eprSlots_append, teleportStraight_eprSlots, ih, List.length_cons]
    omega

@[simp] theorem teleportRegStraight_tSlots {n : Nat} (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat) :
    (teleportRegStraight (n := n) comm pairs cursor).tSlots = 0 := by
  induction pairs generalizing cursor with
  | nil =>
    simp [teleportRegStraight, DistributedStraight.tSlots_castFinish,
      DistributedStraight.tSlots]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [teleportRegStraight, DistributedStraight.tSlots_castFinish,
      DistributedStraight.tSlots_append, teleportStraight_tSlots, ih, Nat.zero_add]

theorem teleportStraight_networkPlaced {n : Nat} (qpus : QpuLayout)
    (topo : InterconnectTopology) (commPorts : QpuLayout) (src a b : Wire) (cursor : Nat)
    (i j : Nat) (hi : i < qpus.length) (hj : j < qpus.length)
    (hadj : topo.adjacent qpus.length i j = true)
    (hic : i < commPorts.length) (hjc : j < commPorts.length)
    (hsrc : src ∈ qpus[i]) (ha : a ∈ qpus[i]) (hb : b ∈ qpus[j])
    (hac : a ∈ commPorts[i]) (hbc : b ∈ commPorts[j]) (hsa : src ≠ a) :
    (teleportStraight (n := n) src a b cursor).NetworkPlaced qpus topo commPorts := by
  have hi_mem : qpus[i] ∈ qpus := List.getElem_mem hi
  have hj_mem : qpus[j] ∈ qpus := List.getElem_mem hj
  have hsrc_flat : src ∈ qpus.flatten := List.mem_flatten.mpr ⟨qpus[i], hi_mem, hsrc⟩
  have ha_flat : a ∈ qpus.flatten := List.mem_flatten.mpr ⟨qpus[i], hi_mem, ha⟩
  simp only [teleportStraight, DistributedStraight.NetworkPlaced, TemplateGate.WellFormed,
    Gate.WellFormed, templateSlotGate, gateWires, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, hadj, hic, hjc, hac, hbc⟩,
    hsa, ⟨qpus[i], hi_mem, by rintro w (rfl | rfl) <;> assumption⟩,
    hsrc_flat,
    trivial, ⟨qpus[i], hi_mem, by rintro w rfl; exact ha⟩,
    ha_flat,
    trivial, ⟨qpus[j], hj_mem, by rintro w rfl; exact hb⟩,
    trivial, ⟨qpus[j], hj_mem, by rintro w rfl; exact hb⟩,
    trivial, ⟨qpus[j], hj_mem, by rintro w rfl; exact hb⟩,
    trivial, ⟨qpus[j], hj_mem, by rintro w rfl; exact hb⟩,
    trivial⟩

theorem teleportRegStraight_networkPlaced {n : Nat} (qpus : QpuLayout)
    (topo : InterconnectTopology) (commPorts : QpuLayout) (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat)
    (i j : Nat) (hi : i < qpus.length) (hj : j < qpus.length)
    (hadj : topo.adjacent qpus.length i j = true)
    (hic : i < commPorts.length) (hjc : j < commPorts.length)
    (hcomm : comm ∈ qpus[i]) (hcommc : comm ∈ commPorts[i])
    (hpairs : ∀ p ∈ pairs, p.1 ∈ qpus[i] ∧ p.2 ∈ qpus[j] ∧ p.2 ∈ commPorts[j] ∧ p.1 ≠ comm) :
    (teleportRegStraight (n := n) comm pairs cursor).NetworkPlaced qpus topo commPorts := by
  induction pairs generalizing cursor with
  | nil =>
    simp [teleportRegStraight, DistributedStraight.networkPlaced_castFinish,
      DistributedStraight.NetworkPlaced]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    have hp := hpairs (src, dst) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.1 ∈ qpus[i] ∧ q.2 ∈ qpus[j] ∧ q.2 ∈ commPorts[j] ∧ q.1 ≠ comm :=
      fun q hq => hpairs q (List.mem_cons_of_mem _ hq)
    simp only [teleportRegStraight, DistributedStraight.networkPlaced_castFinish]
    exact DistributedStraight.networkPlaced_append
      (teleportStraight_networkPlaced qpus topo commPorts src comm dst cursor i j hi hj hadj
        hic hjc hp.1 hcomm hp.2.1 hcommc hp.2.2.1 hp.2.2.2)
      (ih (cursor + 2) hrest)

@[simp] theorem teleportStraight_realisticTSlots {n : Nat} (src a b : Wire) (cursor : Nat) :
    (teleportStraight (n := n) src a b cursor).realisticTSlots = 0 := rfl

@[simp] theorem teleportRegStraight_realisticTSlots {n : Nat} (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat) :
    (teleportRegStraight (n := n) comm pairs cursor).realisticTSlots = 0 := by
  induction pairs generalizing cursor with
  | nil =>
    simp [teleportRegStraight, DistributedStraight.realisticTSlots_castFinish,
      DistributedStraight.realisticTSlots]
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    simp only [teleportRegStraight, DistributedStraight.realisticTSlots_castFinish,
      DistributedStraight.realisticTSlots_append, teleportStraight_realisticTSlots, ih, Nat.zero_add]

/-- Every single-qubit teleportation transmits at most `2` distinct cross-QPU classical bits
(`1 ebit + 2 cbits`), regardless of how many local Pauli correction gates read each bit. -/
theorem teleportStraight_crossQpuCbits_le {n : Nat} (qpus : QpuLayout) (src a b : Wire)
    (cursor : Nat) (mo : Fin cursor → Option Nat) :
    (teleportStraight (n := n) src a b cursor).crossQpuCbits qpus mo ≤ 2 := by
  classical
  let step : Option Nat → Option Nat → Nat → List (Nat × Nat) → List (Nat × Nat) :=
    fun srcO dstO idx rest =>
      match srcO, dstO with
      | some sq, some dq => if sq ≠ dq then (idx, dq) :: rest else rest
      | _, _ => rest
  have hstep : ∀ (srcO dstO : Option Nat) (idx : Nat) (rest : List (Nat × Nat))
      (S : Finset (Nat × Nat)),
      (∀ dq, dstO = some dq → (idx, dq) ∈ S) →
      (∀ x ∈ rest, x ∈ S) →
      ∀ x ∈ step srcO dstO idx rest, x ∈ S := by
    intro srcO dstO idx rest S hidx hrest x hx
    unfold step at hx
    cases srcO with
    | none => exact hrest x hx
    | some sq =>
      cases dstO with
      | none => exact hrest x hx
      | some dq =>
        dsimp only at hx
        split_ifs at hx with hne
        · rcases List.mem_cons.mp hx with rfl | hr
          · exact hidx dq rfl
          · exact hrest x hr
        · exact hrest x hx
  let S : Finset (Nat × Nat) :=
    match wireOwner? qpus b with
    | some dq => {(cursor + 1, dq), (cursor, dq)}
    | none => ∅
  have hsub : ∀ x ∈ (teleportStraight (n := n) src a b cursor).crossQpuMsgs qpus mo, x ∈ S := by
    intro x hx
    simp only [teleportStraight, DistributedStraight.crossQpuMsgs, gateOwner?, gateWires] at hx
    have h0 : ∀ y ∈ ([] : List (Nat × Nat)), y ∈ S := by intro y hy; cases hy
    exact hstep _ (wireOwner? qpus b) (cursor + 1) _ S (fun dq hdq => by simp [S, hdq])
      (hstep _ (wireOwner? qpus b) cursor _ S (fun dq hdq => by simp [S, hdq])
        (hstep _ (wireOwner? qpus b) cursor _ S (fun dq hdq => by simp [S, hdq])
          (hstep _ (wireOwner? qpus b) cursor ([] : List (Nat × Nat)) S (fun dq hdq => by simp [S, hdq]) h0))) x hx
  refine (DistributedStraight.crossQpuCbits_le_of_subset qpus mo _ S hsub).trans ?_
  dsimp only [S]
  cases wireOwner? qpus b with
  | none => simp
  | some dq => exact (Finset.card_insert_le _ _).trans (by simp)

theorem teleportRegStraight_crossQpuCbits_le {n : Nat} (qpus : QpuLayout) (comm : Wire)
    (pairs : List (Wire × Wire)) (cursor : Nat) (mo : Fin cursor → Option Nat) :
    (teleportRegStraight (n := n) comm pairs cursor).crossQpuCbits qpus mo ≤ 2 * pairs.length := by
  induction pairs generalizing cursor with
  | nil =>
      rw [teleportRegStraight, DistributedStraight.crossQpuCbits_castFinish]
      exact Nat.zero_le _
  | cons p rest ih =>
      rcases p with ⟨src, dst⟩
      simp only [teleportRegStraight, DistributedStraight.crossQpuCbits_castFinish, List.length_cons]
      have h1 := DistributedStraight.crossQpuCbits_append_le qpus mo
        (teleportStraight (n := n) src comm dst cursor)
        (teleportRegStraight (n := n) comm rest (cursor + 2))
      have h2 := teleportStraight_crossQpuCbits_le (n := n) qpus src comm dst cursor mo
      have h3 := ih (cursor + 2)
        (DistributedStraight.recordOwners qpus mo (teleportStraight (n := n) src comm dst cursor))
      omega

end ShorECDLP.NaiveDistributed
