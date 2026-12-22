import ShorECDLP.Challenge.Distributed
import ShorECDLP.Framework.DistributedTeleport

namespace ShorECDLP.Challenge.DistributedSmoke
open Quantum Distributed Challenge

/-- Two-QPU layout: QPU 0 holds data wire 0 and comm wire 1; QPU 1 holds target wire 2. -/
def smokeQpus : QpuLayout := [[0, 1], [2]]

example : smokeQpus.length = 2 := rfl
example : peakQubits smokeQpus = 2 := rfl
example : smokeQpus.flatten.Nodup := by decide

/-- Straight-line quantum teleportation from `src` to `dst` using communication wire `comm`
(colocated with `src`), consuming 1 EPR pair, 6 Clifford gates, 0 T gates, and 2 measurements. -/
def teleportStraight {n s : Nat} (src comm dst : Wire) :
    DistributedStraight n s (s + 2) :=
  .epr comm dst (
  .gate (.literal (.CX src comm)) (
  .measure src (
  .gate (.literal (.H comm)) (
  .measure comm (
  .recordGate (Fin.last (s + 1)) true (.X dst) (
  .recordGate (Fin.castSucc (Fin.last s)) true (.H dst) (
  .recordGate (Fin.castSucc (Fin.last s)) true (.X dst) (
  .recordGate (Fin.castSucc (Fin.last s)) true (.H dst) .done))))))))

/-- 2-QPU smoke program: prepare `|1⟩` on wire 0 (QPU 0), teleport wire 0 → wire 2
via comm wire 1, then Z-observe wire 2 on QPU 1. -/
def teleportSmokeProgram : DistributedStraight 0 0 3 :=
  .gate (.literal (.X 0)) (
    (teleportStraight 0 1 2).append (
      .gate (.literal (.H 2)) (
        .measure 2 .done)))

theorem teleportSmokeProgram_placed : teleportSmokeProgram.Placed smokeQpus := by
  refine ⟨trivial, ⟨[0, 1], by decide, by decide⟩, ?_⟩
  refine ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩, ?_⟩
  refine ⟨show (0 : Wire) ≠ 1 by decide, ⟨[0, 1], by decide, by decide⟩, ?_⟩
  refine ⟨by decide, ?_⟩
  refine ⟨trivial, ⟨[0, 1], by decide, by decide⟩, ?_⟩
  refine ⟨by decide, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  exact ⟨by decide, trivial⟩

example : teleportSmokeProgram.eprSlots = 1 := rfl
example : teleportSmokeProgram.gateSlots = 8 := rfl
example : teleportSmokeProgram.tSlots = 0 := rfl

example (read : ConstantBit 0 → Bool) :
    (distributedResources smokeQpus (teleportSmokeProgram.instantiate read Fin.elim0)).numQpus = 2 :=
  rfl

example (read : ConstantBit 0 → Bool) :
    (distributedResources smokeQpus (teleportSmokeProgram.instantiate read Fin.elim0)).maxQubitsPerQpu = 2 :=
  rfl

example (read : ConstantBit 0 → Bool) :
    (distributedResources smokeQpus (teleportSmokeProgram.instantiate read Fin.elim0)).tModel = 0 :=
  rfl

example (read : ConstantBit 0 → Bool) :
    (distributedResources smokeQpus (teleportSmokeProgram.instantiate read Fin.elim0)).allGates = 8 := by
  simp only [distributedResources, teleportSmokeProgram, teleportStraight,
    DistributedStraight.append, DistributedStraight.instantiate, TemplateGate.instantiate,
    DistributedCircuit.allGateCount, Fin.lastCases_last, Fin.lastCases_castSucc]
  decide

example (read : ConstantBit 0 → Bool) :
    (distributedResources smokeQpus (teleportSmokeProgram.instantiate read Fin.elim0)).entanglement = 1 :=
  rfl

example (read : ConstantBit 0 → Bool) :
    (distributedResources smokeQpus (teleportSmokeProgram.instantiate read Fin.elim0)).measurements = 3 :=
  rfl

/-- Local Z-observation of wire 2 on QPU 1 (`H 2` followed by X-measure/reset). -/
def zObserve2 : DistributedCircuit :=
  DistributedCircuit.ofAdaptive (.unitary [.H 2] (.xMeasureReset 2 .done .done))

private theorem run_unitary_nil (next : DistributedCircuit) :
    (DistributedCircuit.unitary [] next).run = next.run := by
  simp only [DistributedCircuit.run]
  have hid : (fun b : InstrumentBranch =>
      ({ history := b.history, kraus := b.kraus.comp (Quantum.run []) } : InstrumentBranch)) = id := by
    funext b
    cases b
    simp [Quantum.run]
  rw [hid, List.map_id]

private theorem run_unitary_unitary (c₁ c₂ : Circuit) (next : DistributedCircuit) :
    (DistributedCircuit.unitary c₁ (.unitary c₂ next)).run =
      (DistributedCircuit.unitary (c₁ ++ c₂) next).run := by
  simp only [DistributedCircuit.run, List.map_map]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, Quantum.run_append_map, LinearMap.comp_assoc]

private theorem run_unitary_congr {gs : Circuit} {a b : DistributedCircuit}
    (h : a.run = b.run) :
    (DistributedCircuit.unitary gs a).run = (DistributedCircuit.unitary gs b).run := by
  simp only [DistributedCircuit.run, h]

private theorem run_xMeasureReset_congr {w : Wire} {f₁ f₂ t₁ t₂ : DistributedCircuit}
    (hf : f₁.run = f₂.run) (ht : t₁.run = t₂.run) :
    (DistributedCircuit.xMeasureReset w f₁ t₁).run =
      (DistributedCircuit.xMeasureReset w f₂ t₂).run := by
  simp only [DistributedCircuit.run, hf, ht]

private theorem run_epr_congr {x y : Wire} {a b : DistributedCircuit}
    (h : a.run = b.run) :
    (DistributedCircuit.epr x y a).run = (DistributedCircuit.epr x y b).run := by
  simp only [DistributedCircuit.run, h]

/-- The instantiated straight-line smoke program has the exact same instrument
semantics as `X 0` followed by `teleportCircuit 0 1 2` and `zObserve2`. -/
theorem teleportSmokeProgram_run (read : ConstantBit 0 → Bool) :
    (teleportSmokeProgram.instantiate read Fin.elim0).run =
      ((DistributedCircuit.unitary [.X 0] .done).seq
        ((teleportCircuit 0 1 2).seq zObserve2)).run := by
  have h00 :
      (DistributedCircuit.unitary []
        (.unitary [] (.unitary [] (.unitary [] zObserve2)))).run = zObserve2.run := by
    rw [run_unitary_nil, run_unitary_nil, run_unitary_nil, run_unitary_nil]
  have h01 :
      (DistributedCircuit.unitary [.X 2]
        (.unitary [] (.unitary [] (.unitary [] zObserve2)))).run =
        (DistributedCircuit.unitary [.X 2] zObserve2).run := by
    rw [run_unitary_unitary, run_unitary_unitary, run_unitary_unitary]
    rfl
  have h10 :
      (DistributedCircuit.unitary []
        (.unitary [.H 2] (.unitary [.X 2] (.unitary [.H 2] zObserve2)))).run =
        (DistributedCircuit.unitary [.H 2, .X 2, .H 2] zObserve2).run := by
    rw [run_unitary_nil, run_unitary_unitary, run_unitary_unitary]
    rfl
  have h11 :
      (DistributedCircuit.unitary [.X 2]
        (.unitary [.H 2] (.unitary [.X 2] (.unitary [.H 2] zObserve2)))).run =
        (DistributedCircuit.unitary [.X 2, .H 2, .X 2, .H 2] zObserve2).run := by
    rw [run_unitary_unitary, run_unitary_unitary, run_unitary_unitary]
    rfl
  exact run_unitary_congr (run_epr_congr (run_unitary_congr
    (run_xMeasureReset_congr
      (run_unitary_congr (run_xMeasureReset_congr h00 h01))
      (run_unitary_congr (run_xMeasureReset_congr h10 h11)))))

/-- Observing wire 2 in the Z basis on `|001⟩` yields outcome `true` with Born mass 1. -/
theorem zObserve2_bornMass_true :
    Instrument.bornMass
      (zObserve2.run.filter (fun b => b.history == [true]))
      (ket (zeroBasisState[2 ↦ true])) = 1 := by
  have hrun : zObserve2.run =
      (AdaptiveCircuit.unitary [.H 2] (.xMeasureReset 2 .done .done)).run :=
    DistributedCircuit.run_ofAdaptive _
  rw [hrun]
  have hseq :
      (AdaptiveCircuit.unitary [.H 2] (.xMeasureReset 2 .done .done)).run =
        Instrument.seq
          (AdaptiveCircuit.unitary [.H 2] .done).run
          (AdaptiveCircuit.xMeasureReset 2 .done .done).run := by
    simpa [AdaptiveCircuit.seq] using
      (AdaptiveCircuit.run_seq (.unitary [.H 2] .done) (.xMeasureReset 2 .done .done)).symm
  rw [hseq, AdaptiveCircuit.run_unitary_done, AdaptiveCircuit.run_xMeasureReset_done]
  simp only [Instrument.seq, InstrumentBranch.seq, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, List.nil_append,
    List.filter_cons, List.filter_nil]
  have hfalse : (([false] : List Bool) == [true]) = false := rfl
  have htrue : (([true] : List Bool) == [true]) = true := rfl
  simp only [hfalse, htrue, Bool.false_eq_true, ↓reduceIte,
    Instrument.bornMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change normSq (xResetKraus 2 true (Quantum.run [.H 2] (ket (zeroBasisState[2 ↦ true])))) = 1
  rw [Quantum.run_singleton, xResetKraus_apply_H, zResetKraus_ket]
  simp only [upd_same, ↓reduceIte]
  exact normSq_ket _

/-- Teleporting `|1⟩` from wire 0 (QPU 0) to wire 2 (QPU 1) via comm wire 1, then
Z-observing wire 2, measures `true` as the final bit with Born mass 1. -/
theorem teleportSmoke_bornMass_eq_one (read : ConstantBit 0 → Bool) :
    Instrument.bornMass
      ((teleportSmokeProgram.instantiate read Fin.elim0).run.filter
        (fun b => b.history.drop 2 == [true]))
      (ket zeroBasisState) = 1 := by
  rw [teleportSmokeProgram_run read]
  have hprep :
      Quantum.run [.X 0] (ket zeroBasisState) = ket (zeroBasisState[0 ↦ true]) := by
    rw [Quantum.run_singleton, applyGate_X_ket]
    simp [zeroBasisState]
  have hrelabel :
      Distributed.relabelState (Equiv.swap 0 2) (ket (zeroBasisState[0 ↦ true])) =
        ket (zeroBasisState[2 ↦ true]) := by
    rw [Distributed.relabelState_ket]
    congr 1
    funext w
    simp only [Distributed.relabelBasis, Equiv.symm_swap]
    by_cases hw2 : w = 2
    · subst hw2
      simp [Equiv.swap_apply_right, upd]
    · by_cases hw0 : w = 0
      · subst hw0
        simp [Equiv.swap_apply_left, upd]
      · simp [Equiv.swap_apply_of_ne_of_ne hw0 hw2, upd, hw0, hw2]
  rw [DistributedCircuit.run_seq, DistributedCircuit.run_seq]
  have hX : (DistributedCircuit.unitary [.X 0] .done).run =
      [{ history := [], kraus := Quantum.run [.X 0] }] := by
    have hof : (DistributedCircuit.unitary [.X 0] .done) =
        DistributedCircuit.ofAdaptive (.unitary [.X 0] .done) := rfl
    rw [hof, DistributedCircuit.run_ofAdaptive, AdaptiveCircuit.run_unitary_done]
  rw [hX]
  rw [Instrument.seq]
  simp only [InstrumentBranch.seq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append]
  rw [List.filter_map]
  simp only [Instrument.bornMass, List.map_map]
  have hcomp :
      ((Instrument.seq (teleportCircuit 0 1 2).run zObserve2.run).filter
        (fun b => b.history.drop 2 == [true])).map
        (fun b => normSq ((b.kraus.comp (Quantum.run [.X 0])) (ket zeroBasisState))) =
      ((Instrument.seq (teleportCircuit 0 1 2).run zObserve2.run).filter
        (fun b => b.history.drop 2 == [true])).map
        (fun b => normSq (b.kraus (ket (zeroBasisState[0 ↦ true])))) := by
    apply List.map_congr_left
    intro b _
    simp only [LinearMap.comp_apply, hprep]
  change (((Instrument.seq (teleportCircuit 0 1 2).run zObserve2.run).filter
      (fun b => b.history.drop 2 == [true])).map
      (fun b => normSq ((b.kraus.comp (Quantum.run [.X 0])) (ket zeroBasisState)))).sum = 1
  rw [hcomp]
  change Instrument.bornMass
      ((Instrument.seq (teleportCircuit 0 1 2).run zObserve2.run).filter
        (fun b => b.history.drop 2 == [true]))
      (ket (zeroBasisState[0 ↦ true])) = 1
  rw [teleportCircuit_run_seq_bornMass 0 1 2 (by decide) (by decide) (by decide)
    (ket (zeroBasisState[0 ↦ true]))
    (by
      intro s hs
      have heq : zeroBasisState[0 ↦ true] = s := by
        by_contra hne
        exact hs (ket_ne hne)
      subst heq
      rfl)
    (by
      intro s hs
      have heq : zeroBasisState[0 ↦ true] = s := by
        by_contra hne
        exact hs (ket_ne hne)
      subst heq
      rfl)
    zObserve2.run
    (fun b => b.history.drop 2 == [true])
    (fun b => b.history == [true])
    (by
      intro b1 hb1 b2 _
      simp only [InstrumentBranch.seq]
      rw [← teleportCircuit_history_length 0 1 2 b1 hb1, List.drop_left])]
  rw [hrelabel]
  exact zObserve2_bornMass_true

/-! ## Placement and layout soundness canaries -/

/-- A multi-qubit gate spanning two distinct QPUs cannot be placed. -/
theorem crossQpu_cx_not_placed :
    ¬ ((DistributedStraight.gate (.literal (.CX 0 1)) .done : DistributedStraight 0 0 0).Placed
        [[0], [1]]) := by
  rintro ⟨_, ⟨ws, hws, hsub⟩, _⟩
  have h0 : (0 : Wire) ∈ ws := hsub 0 (by decide)
  have h1 : (1 : Wire) ∈ ws := hsub 1 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hws
  rcases hws with rfl | rfl <;> simp at h0 h1

/-- An EPR pair whose endpoints lie on a single-QPU layout cannot be placed. -/
theorem sameQpu_epr_not_placed :
    ¬ ((DistributedStraight.epr 0 1 .done : DistributedStraight 0 0 0).Placed [[0, 1]]) := by
  rintro ⟨⟨i, j, hij, _, _⟩, _⟩
  have hi := i.isLt
  have hj := j.isLt
  simp only [List.length_cons, List.length_nil] at hi hj
  exact hij (Fin.ext (by omega))

/-- A QPU layout sharing a physical wire across two QPUs violates disjointness. -/
theorem sharedWire_qpus_not_nodup :
    ¬ (([[0, 1], [1, 2]] : QpuLayout).flatten.Nodup) := by
  decide

/-! ## Realistic network-setting canaries (topology, comm ports, realistic T-cost, cbits) -/

/-- Dedicated communication ports for `smokeQpus`: wire 1 on QPU 0, wire 2 on QPU 1. -/
def smokeCommPorts : QpuLayout := [[1], [2]]

/-- `teleportSmokeProgram` satisfies `NetworkPlaced` on a 2-QPU ring with 1 comm port per QPU. -/
theorem teleportSmokeProgram_networkPlaced :
    teleportSmokeProgram.NetworkPlaced smokeQpus .ring smokeCommPorts := by
  refine ⟨trivial, ⟨[0, 1], by decide, by decide⟩, ?_⟩
  refine ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  refine ⟨show (0 : Wire) ≠ 1 by decide, ⟨[0, 1], by decide, by decide⟩, ?_⟩
  refine ⟨by decide, ?_⟩
  refine ⟨trivial, ⟨[0, 1], by decide, by decide⟩, ?_⟩
  refine ⟨by decide, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  refine ⟨trivial, ⟨[2], by decide, by decide⟩, ?_⟩
  exact ⟨by decide, trivial⟩

/-- Teleportation consumes exactly `2` distinct cross-QPU classical bits (`1 ebit + 2 cbits`). -/
example : teleportSmokeProgram.crossQpuCbits smokeQpus Fin.elim0 = 2 := by decide

/-- Non-adjacent QPUs (0 and 2 on a 4-QPU ring) cannot directly execute `.epr`. -/
theorem nonAdjacent_ring_epr_not_placed :
    ¬ ((DistributedStraight.epr 0 2 .done : DistributedStraight 0 0 0).NetworkPlaced
        ([[0], [1], [2], [3]] : QpuLayout) .ring ([[0], [1], [2], [3]] : QpuLayout)) := by
  rintro ⟨⟨i, j, hadj, hi, hj, ha, hb⟩, _⟩
  fin_cases i <;> fin_cases j <;> simp_all [InterconnectTopology.adjacent]

/-- Diagonal QPUs (0 and 3 on a 2×2 grid) cannot directly execute `.epr`. -/
theorem diagonal_grid2D_epr_not_placed :
    ¬ ((DistributedStraight.epr 0 3 .done : DistributedStraight 0 0 0).NetworkPlaced
        ([[0], [1], [2], [3]] : QpuLayout) (.grid2D 2 2) ([[0], [1], [2], [3]] : QpuLayout)) := by
  rintro ⟨⟨i, j, hadj, hi, hj, ha, hb⟩, _⟩
  fin_cases i <;> fin_cases j <;> simp_all [InterconnectTopology.adjacent]

/-- A compute wire outside `commPorts` cannot be used as an `.epr` endpoint. -/
theorem nonCommPort_epr_not_placed :
    ¬ ((DistributedStraight.epr 0 2 .done : DistributedStraight 0 0 0).NetworkPlaced
        smokeQpus .allToAll smokeCommPorts) := by
  rintro ⟨⟨i, j, _, hi, hj, ha, hb⟩, _⟩
  fin_cases i <;> fin_cases j <;> simp_all [smokeCommPorts]

/-- Realistic T-cost charges `0` for Clifford `Z`/`S`, `1` for `T`, and `3*k` for `k ≥ 4`. -/
example : realisticTCost (.P .forward 1 0) = 0 := rfl
example : realisticTCost (.P .forward 2 0) = 0 := rfl
example : realisticTCost (.P .forward 3 0) = 1 := rfl
example : realisticTCost (.P .forward 10 0) = 30 := rfl

end ShorECDLP.Challenge.DistributedSmoke
