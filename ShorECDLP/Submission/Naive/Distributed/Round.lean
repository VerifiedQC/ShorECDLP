import ShorECDLP.Submission.Naive.Distributed.Layout
import ShorECDLP.Submission.Naive.Distributed.Teleport
import ShorECDLP.Submission.Naive.Challenge.RepeatedEntry
import ShorECDLP.Submission.Naive.Challenge.NumericCosts
import ShorECDLP.Submission.Naive.Challenge.NumericLengths
import ShorECDLP.Submission.Naive.Challenge.NumericQubits

/-!
# One round of 3-QPU distributed Shor's algorithm for secp256k1 ECDLP

Implements one full round across the 3-QPU architecture:
1. Local Hadamard layers on `remoteAReg` (QPU 1) and `remoteBReg` (QPU 2).
2. Register teleportation `remoteAReg → bitcoinAReg` (QPU 1 → QPU 0, 256 ebits)
   and `remoteBReg → bitcoinBReg` (QPU 2 → QPU 0, 256 ebits).
3. Local secp256k1 ECDLP oracle (`scalarGates` for G and Q) on QPU 0.
4. Register teleportation `bitcoinAReg → remoteAReg` (QPU 0 → QPU 1, 256 ebits)
   and `bitcoinBReg → remoteBReg` (QPU 0 → QPU 2, 256 ebits).
5. Local inverse QFTs on `remoteAReg` (QPU 1) and `remoteBReg` (QPU 2).
6. Local Z-basis readouts of `remoteAReg` (QPU 1) and `remoteBReg` (QPU 2).
7. Full reset of all 207,140 wires across all 3 QPUs to `|0⟩`.

Proves QPU placement, exact resource counts (1,024 ebits, 209,700 measurements,
343,001,514,760,448 T-model, ≤ 139,264,031,910,912 gate slots), total Born mass 1,
clean state restoration to `|0⟩`, and exact Born-mass equivalence with single-QPU
`naiveObserved Q`.
-/

namespace ShorECDLP.NaiveDistributed

open Classical
open ShorECDLP.Quantum ShorECDLP.Secp256k1 ShorECDLP.Distributed
open ShorECDLP.Challenge ShorECDLP.NaiveChallenge

local instance : Fact (Nat.Prime p) := ⟨p_prime⟩

noncomputable section

/-! ## Distributed straight-line local building blocks -/

def distConstantGateProgram {n : Nat} :
    List (TemplateGate n) → (cursor : Nat) → DistributedStraight n cursor cursor
  | [], _ => .done
  | g :: gs, cursor => .gate g (distConstantGateProgram gs cursor)

theorem distConstantGateProgram_instantiate {n : Nat} (gs : List (TemplateGate n))
    (cursor : Nat) (read : ConstantBit n → Bool) (history : Fin cursor → Bool) :
    (distConstantGateProgram gs cursor).instantiate read history =
      DistributedCircuit.ofAdaptive (gateNative read gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [distConstantGateProgram, DistributedStraight.instantiate,
      gateNative, DistributedCircuit.ofAdaptive, ih]

@[simp] theorem distConstantGateProgram_gateSlots {n : Nat} (gs : List (TemplateGate n))
    (cursor : Nat) :
    (distConstantGateProgram gs cursor).gateSlots = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [distConstantGateProgram, DistributedStraight.gateSlots, List.length_cons, ih]
    omega

@[simp] theorem distConstantGateProgram_eprSlots {n : Nat} (gs : List (TemplateGate n))
    (cursor : Nat) :
    (distConstantGateProgram gs cursor).eprSlots = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact ih

@[simp] theorem distConstantGateProgram_tSlots {n : Nat} (gs : List (TemplateGate n))
    (cursor : Nat) :
    (distConstantGateProgram gs cursor).tSlots = templateT gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hslot : templateSlotGate g = slotGate g := by cases g <;> rfl
    simp only [distConstantGateProgram, DistributedStraight.tSlots, ih, templateT,
      List.map_cons, List.sum_cons, hslot]

@[simp] theorem distConstantGateProgram_crossQpuCbits {n : Nat} (qpus : QpuLayout)
    (gs : List (TemplateGate n)) (cursor : Nat) (mo : Fin cursor → Option Nat) :
    (distConstantGateProgram gs cursor).crossQpuCbits qpus mo = 0 := by
  have h : (distConstantGateProgram gs cursor).crossQpuMsgs qpus mo = [] := by
    induction gs with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp [DistributedStraight.crossQpuCbits, h]

theorem distConstantGateProgram_placed {n : Nat} (qpus : QpuLayout) (q : List Wire)
    (hq : q ∈ qpus) (gs : List (TemplateGate n)) (cursor : Nat)
    (hg : ∀ g ∈ gs, g.WellFormed ∧ ∀ w ∈ gateWires (templateSlotGate g), w ∈ q) :
    (distConstantGateProgram gs cursor).Placed qpus := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    have h1 := hg g List.mem_cons_self
    have h2 : ∀ a ∈ gs, a.WellFormed ∧ ∀ w ∈ gateWires (templateSlotGate a), w ∈ q :=
      fun a ha => hg a (List.mem_cons_of_mem _ ha)
    exact ⟨h1.1, ⟨q, hq, h1.2⟩, ih h2⟩

def distObserveWires {n : Nat} :
    (ws : List Wire) → (cursor : Nat) → DistributedStraight n cursor (cursor + ws.length)
  | [], cursor => DistributedStraight.castFinish (by simp) .done
  | w :: ws, cursor =>
    .gate (.literal (.H w))
      (.measure w
        (.recordGate (Fin.last cursor) true (.X w)
          (DistributedStraight.castFinish (by simp only [List.length_cons]; omega)
            (distObserveWires ws (cursor + 1)))))

theorem distObserveWires_instantiate {n : Nat} (ws : List Wire) (cursor : Nat)
    (read : ConstantBit n → Bool) (history : Fin cursor → Bool) :
    (distObserveWires ws cursor).instantiate read history =
      DistributedCircuit.ofAdaptive (zObserve ws) := by
  induction ws generalizing cursor with
  | nil =>
    simp [distObserveWires, DistributedStraight.instantiate_castFinish,
      DistributedStraight.instantiate, zObserve, DistributedCircuit.ofAdaptive]
  | cons w ws ih =>
    simp only [distObserveWires, DistributedStraight.instantiate, TemplateGate.instantiate,
      DistributedStraight.instantiate_castFinish, Fin.lastCases_last, zObserve,
      DistributedCircuit.ofAdaptive, ih]
    rfl

@[simp] theorem distObserveWires_gateSlots {n : Nat} (ws : List Wire) (cursor : Nat) :
    (distObserveWires (n := n) ws cursor).gateSlots = 2 * ws.length := by
  induction ws generalizing cursor with
  | nil =>
    simp [distObserveWires, DistributedStraight.gateSlots_castFinish,
      DistributedStraight.gateSlots]
  | cons w ws ih =>
    simp only [distObserveWires, DistributedStraight.gateSlots,
      DistributedStraight.gateSlots_castFinish, ih, List.length_cons]
    omega

@[simp] theorem distObserveWires_eprSlots {n : Nat} (ws : List Wire) (cursor : Nat) :
    (distObserveWires (n := n) ws cursor).eprSlots = 0 := by
  induction ws generalizing cursor with
  | nil =>
    simp [distObserveWires, DistributedStraight.eprSlots_castFinish,
      DistributedStraight.eprSlots]
  | cons w ws ih =>
    simp only [distObserveWires, DistributedStraight.eprSlots,
      DistributedStraight.eprSlots_castFinish, ih]

@[simp] theorem distObserveWires_tSlots {n : Nat} (ws : List Wire) (cursor : Nat) :
    (distObserveWires (n := n) ws cursor).tSlots = 0 := by
  induction ws generalizing cursor with
  | nil =>
    simp [distObserveWires, DistributedStraight.tSlots_castFinish,
      DistributedStraight.tSlots]
  | cons w ws ih =>
    simp only [distObserveWires, DistributedStraight.tSlots,
      DistributedStraight.tSlots_castFinish, templateSlotGate, tCost, Nat.zero_add, ih]

@[simp] theorem distObserveWires_crossQpuCbits {n : Nat} (qpus : QpuLayout)
    (ws : List Wire) (cursor : Nat) (mo : Fin cursor → Option Nat) :
    (distObserveWires (n := n) ws cursor).crossQpuCbits qpus mo = 0 := by
  have h : ∀ (ws : List Wire) (c : Nat) (m : Fin c → Option Nat),
      (distObserveWires (n := n) ws c).crossQpuMsgs qpus m = [] := by
    intro ws
    induction ws with
    | nil => intro c m; simp [distObserveWires, DistributedStraight.crossQpuMsgs_castFinish, DistributedStraight.crossQpuMsgs]
    | cons w ws ih =>
      intro c m
      simp only [distObserveWires, DistributedStraight.crossQpuMsgs, Fin.lastCases_last,
        gateOwner?, gateWires, DistributedStraight.crossQpuMsgs_castFinish, ih]
      cases wireOwner? qpus w <;> simp
  simp [DistributedStraight.crossQpuCbits, h]

theorem distObserveWires_placed {n : Nat} (qpus : QpuLayout) (q : List Wire)
    (hq : q ∈ qpus) (ws : List Wire) (cursor : Nat) (hws : ∀ w ∈ ws, w ∈ q) :
    (distObserveWires (n := n) ws cursor).Placed qpus := by
  induction ws generalizing cursor with
  | nil =>
    simp [distObserveWires, DistributedStraight.placed_castFinish, DistributedStraight.Placed]
  | cons w ws ih =>
    have hw : w ∈ q := hws w List.mem_cons_self
    have hw_flat : w ∈ qpus.flatten := List.mem_flatten.mpr ⟨q, hq, hw⟩
    have hrest : ∀ v ∈ ws, v ∈ q := fun v hv => hws v (List.mem_cons_of_mem _ hv)
    simp only [distObserveWires, DistributedStraight.Placed, TemplateGate.WellFormed,
      Gate.WellFormed, templateSlotGate, gateWires, List.mem_cons, List.not_mem_nil, or_false,
      DistributedStraight.placed_castFinish]
    exact ⟨trivial, ⟨q, hq, by rintro v rfl; exact hw⟩,
      hw_flat,
      trivial, ⟨q, hq, by rintro v rfl; exact hw⟩,
      ih (cursor + 1) hrest⟩

def distResetWireProgram {n : Nat} :
    (ws : List Wire) → (cursor : Nat) → DistributedStraight n cursor (cursor + ws.length)
  | [], cursor => DistributedStraight.castFinish (by simp) .done
  | w :: ws, cursor =>
    .measure w
      (DistributedStraight.castFinish (by simp only [List.length_cons]; omega)
        (distResetWireProgram ws (cursor + 1)))

theorem distResetWireProgram_instantiate {n : Nat} (ws : List Wire) (cursor : Nat)
    (read : ConstantBit n → Bool) (history : Fin cursor → Bool) :
    (distResetWireProgram ws cursor).instantiate read history =
      DistributedCircuit.ofAdaptive (resetNative ws) := by
  induction ws generalizing cursor with
  | nil =>
    simp [distResetWireProgram, DistributedStraight.instantiate_castFinish,
      DistributedStraight.instantiate, resetNative, DistributedCircuit.ofAdaptive]
  | cons w ws ih =>
    simp only [distResetWireProgram, DistributedStraight.instantiate,
      DistributedStraight.instantiate_castFinish, resetNative, DistributedCircuit.ofAdaptive, ih]

@[simp] theorem distResetWireProgram_gateSlots {n : Nat} (ws : List Wire) (cursor : Nat) :
    (distResetWireProgram (n := n) ws cursor).gateSlots = 0 := by
  induction ws generalizing cursor with
  | nil =>
    simp [distResetWireProgram, DistributedStraight.gateSlots_castFinish,
      DistributedStraight.gateSlots]
  | cons w ws ih =>
    simp only [distResetWireProgram, DistributedStraight.gateSlots,
      DistributedStraight.gateSlots_castFinish, ih]

@[simp] theorem distResetWireProgram_eprSlots {n : Nat} (ws : List Wire) (cursor : Nat) :
    (distResetWireProgram (n := n) ws cursor).eprSlots = 0 := by
  induction ws generalizing cursor with
  | nil =>
    simp [distResetWireProgram, DistributedStraight.eprSlots_castFinish,
      DistributedStraight.eprSlots]
  | cons w ws ih =>
    simp only [distResetWireProgram, DistributedStraight.eprSlots,
      DistributedStraight.eprSlots_castFinish, ih]

@[simp] theorem distResetWireProgram_crossQpuCbits {n : Nat} (qpus : QpuLayout)
    (ws : List Wire) (cursor : Nat) (mo : Fin cursor → Option Nat) :
    (distResetWireProgram (n := n) ws cursor).crossQpuCbits qpus mo = 0 := by
  have h : ∀ (ws : List Wire) (c : Nat) (m : Fin c → Option Nat),
      (distResetWireProgram (n := n) ws c).crossQpuMsgs qpus m = [] := by
    intro ws
    induction ws with
    | nil => intro c m; simp [distResetWireProgram, DistributedStraight.crossQpuMsgs_castFinish, DistributedStraight.crossQpuMsgs]
    | cons w ws ih =>
      intro c m
      simp only [distResetWireProgram, DistributedStraight.crossQpuMsgs,
        DistributedStraight.crossQpuMsgs_castFinish, ih]
  simp [DistributedStraight.crossQpuCbits, h]

@[simp] theorem distResetWireProgram_tSlots {n : Nat} (ws : List Wire) (cursor : Nat) :
    (distResetWireProgram (n := n) ws cursor).tSlots = 0 := by
  induction ws generalizing cursor with
  | nil =>
    simp [distResetWireProgram, DistributedStraight.tSlots_castFinish,
      DistributedStraight.tSlots]
  | cons w ws ih =>
    simp only [distResetWireProgram, DistributedStraight.tSlots,
      DistributedStraight.tSlots_castFinish, ih]

theorem distResetWireProgram_placed {n : Nat} (qpus : QpuLayout)
    (ws : List Wire) (cursor : Nat) (hws : ∀ w ∈ ws, w ∈ qpus.flatten) :
    (distResetWireProgram (n := n) ws cursor).Placed qpus := by
  induction ws generalizing cursor with
  | nil =>
    simp [distResetWireProgram, DistributedStraight.placed_castFinish, DistributedStraight.Placed]
  | cons w ws ih =>
    have hw : w ∈ qpus.flatten := hws w List.mem_cons_self
    have hrest : ∀ v ∈ ws, v ∈ qpus.flatten := fun v hv => hws v (List.mem_cons_of_mem _ hv)
    simp only [distResetWireProgram, DistributedStraight.Placed,
      DistributedStraight.placed_castFinish]
    exact ⟨hw, ih (cursor + 1) hrest⟩

/-! ## Distributed round definition -/

def remoteHadamardAGates : List (TemplateGate 512) :=
  (PhaseEstimation.hadamards remoteAReg).map TemplateGate.literal

def remoteHadamardBGates : List (TemplateGate 512) :=
  (PhaseEstimation.hadamards remoteBReg).map TemplateGate.literal

def oracleGates : List (TemplateGate 512) :=
  scalarGates bitcoinPointReg bitcoinWorkStart bitcoinAReg gPowerRows ++
    scalarGates bitcoinPointReg bitcoinWorkStart bitcoinBReg qPowerRows

def remoteIqftAGates : List (TemplateGate 512) :=
  (iqft remoteAReg remoteQFTAncA).map TemplateGate.literal

def remoteIqftBGates : List (TemplateGate 512) :=
  (iqft remoteBReg remoteQFTAncB).map TemplateGate.literal

def distributedRoundProgramRaw (cursor : Nat) :
    DistributedStraight 512 cursor
      ((((((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
        2 * (remoteBReg.zip bitcoinBReg).length) +
        2 * (bitcoinAReg.zip remoteAReg).length) +
        2 * (bitcoinBReg.zip remoteBReg).length) +
        remoteAReg.length) + remoteBReg.length + allDistributedWires.length) :=
  (distConstantGateProgram remoteHadamardAGates cursor).append <|
  (distConstantGateProgram remoteHadamardBGates cursor).append <|
  (teleportRegStraight comm1 (remoteAReg.zip bitcoinAReg) cursor).append <|
  (teleportRegStraight comm2 (remoteBReg.zip bitcoinBReg)
    (cursor + 2 * (remoteAReg.zip bitcoinAReg).length)).append <|
  (distConstantGateProgram oracleGates
    ((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length)).append <|
  (teleportRegStraight comm0 (bitcoinAReg.zip remoteAReg)
    ((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length)).append <|
  (teleportRegStraight comm0 (bitcoinBReg.zip remoteBReg)
    (((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length) +
      2 * (bitcoinAReg.zip remoteAReg).length)).append <|
  (distConstantGateProgram remoteIqftAGates
    ((((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length) +
      2 * (bitcoinAReg.zip remoteAReg).length) +
      2 * (bitcoinBReg.zip remoteBReg).length)).append <|
  (distConstantGateProgram remoteIqftBGates
    ((((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length) +
      2 * (bitcoinAReg.zip remoteAReg).length) +
      2 * (bitcoinBReg.zip remoteBReg).length)).append <|
  (distObserveWires remoteAReg
    ((((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length) +
      2 * (bitcoinAReg.zip remoteAReg).length) +
      2 * (bitcoinBReg.zip remoteBReg).length)).append <|
  (distObserveWires remoteBReg
    (((((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length) +
      2 * (bitcoinAReg.zip remoteAReg).length) +
      2 * (bitcoinBReg.zip remoteBReg).length) +
      remoteAReg.length)).append <|
  (distResetWireProgram allDistributedWires
    ((((((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length) +
      2 * (bitcoinAReg.zip remoteAReg).length) +
      2 * (bitcoinBReg.zip remoteBReg).length) +
      remoteAReg.length) + remoteBReg.length))

theorem distributedRoundEnd (cursor : Nat) :
    ((((((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length) +
      2 * (bitcoinAReg.zip remoteAReg).length) +
      2 * (bitcoinBReg.zip remoteBReg).length) +
      remoteAReg.length) + remoteBReg.length + allDistributedWires.length) =
    cursor + 209700 := by
  have hba : bitcoinAReg.length = 256 := by simp only [bitcoinAReg, List.length_range']
  have hbb : bitcoinBReg.length = 256 := by simp only [bitcoinBReg, List.length_range']
  have hra : remoteAReg.length = 256 := remoteAReg_length
  have hrb : remoteBReg.length = 256 := remoteBReg_length
  have hall : allDistributedWires.length = 207140 := by
    simp only [allDistributedWires, List.length_range]
  calc
    ((((((cursor + 2 * (remoteAReg.zip bitcoinAReg).length) +
      2 * (remoteBReg.zip bitcoinBReg).length) +
      2 * (bitcoinAReg.zip remoteAReg).length) +
      2 * (bitcoinBReg.zip remoteBReg).length) +
      remoteAReg.length) + remoteBReg.length + allDistributedWires.length)
      = ((((((cursor + 2 * 256) + 2 * 256) + 2 * 256) + 2 * 256) + 256) + 256) + 207140 := by
        simp only [List.length_zip, hba, hbb, hra, hrb, hall, Nat.min_self]
    _ = cursor + 209700 := by omega

/-- One full 3-QPU distributed Shor round (`209,700` measurements). -/
def distributedRoundProgram (cursor : Nat) :
    DistributedStraight 512 cursor (cursor + 209700) :=
  DistributedStraight.castFinish (distributedRoundEnd cursor)
    (distributedRoundProgramRaw cursor)

/-- Instantiated 1-round distributed circuit, independent of prior measurement history. -/
def distributedRoundNative (read : ConstantBit 512 → Bool) : DistributedCircuit :=
  (DistributedCircuit.ofAdaptive (gateNative read remoteHadamardAGates)).seq <|
  (DistributedCircuit.ofAdaptive (gateNative read remoteHadamardBGates)).seq <|
  (teleportRegNative comm1 (remoteAReg.zip bitcoinAReg)).seq <|
  (teleportRegNative comm2 (remoteBReg.zip bitcoinBReg)).seq <|
  (DistributedCircuit.ofAdaptive (gateNative read oracleGates)).seq <|
  (teleportRegNative comm0 (bitcoinAReg.zip remoteAReg)).seq <|
  (teleportRegNative comm0 (bitcoinBReg.zip remoteBReg)).seq <|
  (DistributedCircuit.ofAdaptive (gateNative read remoteIqftAGates)).seq <|
  (DistributedCircuit.ofAdaptive (gateNative read remoteIqftBGates)).seq <|
  (DistributedCircuit.ofAdaptive (zObserve remoteAReg)).seq <|
  (DistributedCircuit.ofAdaptive (zObserve remoteBReg)).seq <|
  (DistributedCircuit.ofAdaptive (resetNative allDistributedWires))

theorem distributedRoundProgram_instantiate (cursor : Nat) (read : ConstantBit 512 → Bool)
    (history : Fin cursor → Bool) :
    (distributedRoundProgram cursor).instantiate read history =
      distributedRoundNative read := by
  have hstep : ∀ {s e f : Nat} (p : DistributedStraight 512 s e) (q : DistributedStraight 512 e f)
      (a b : DistributedCircuit)
      (hp : ∀ h, p.instantiate read h = a) (hq : ∀ h, q.instantiate read h = b)
      (h : Fin s → Bool),
      (p.append q).instantiate read h = a.seq b := by
    intro s e f p q a b hp hq h
    rw [distributedStraight_append_constant p q read b hq h, hp h]
  unfold distributedRoundProgram distributedRoundProgramRaw distributedRoundNative
  rw [DistributedStraight.instantiate_castFinish]
  refine hstep _ _ _ _ (distConstantGateProgram_instantiate _ _ read) (fun _ => ?_) history
  refine hstep _ _ _ _ (distConstantGateProgram_instantiate _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (teleportRegStraight_instantiate _ _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (teleportRegStraight_instantiate _ _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (distConstantGateProgram_instantiate _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (teleportRegStraight_instantiate _ _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (teleportRegStraight_instantiate _ _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (distConstantGateProgram_instantiate _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (distConstantGateProgram_instantiate _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (distObserveWires_instantiate _ _ read) (fun _ => ?_) _
  refine hstep _ _ _ _ (distObserveWires_instantiate _ _ read)
    (distResetWireProgram_instantiate _ _ read) _

/-! ## QPU placement proofs for one round -/

private theorem slotWires_fieldLoad {n : Nat} (row : Fin n) (f : PointField)
    (ws : List Wire) (i : Nat) (g : TemplateGate n)
    (hg : g ∈ fieldLoadGates row f ws i) :
    ∀ w ∈ gateWires (templateSlotGate g), w ∈ ws := by
  induction ws generalizing i with
  | nil => simp [fieldLoadGates] at hg
  | cons v vs ih =>
    simp only [fieldLoadGates, List.mem_append] at hg
    rcases hg with hg | hg
    · split at hg
      · simp only [List.mem_singleton] at hg
        subst hg
        simp [templateSlotGate, gateWires]
      · simp at hg
    · intro w hw
      exact List.mem_cons_of_mem _ (ih (i + 1) hg w hw)

private theorem slotWires_packedLoad {n : Nat} (row : Fin n)
    (ws : List Wire) (i : Nat) (g : TemplateGate n)
    (hg : g ∈ packedLoadGates row ws i) :
    ∀ w ∈ gateWires (templateSlotGate g), w ∈ ws := by
  induction ws generalizing i with
  | nil => simp [packedLoadGates] at hg
  | cons v vs ih =>
    simp only [packedLoadGates, List.mem_append] at hg
    rcases hg with hg | hg
    · unfold packedGate at hg
      split at hg
      · simp only [List.mem_singleton] at hg; subst hg; simp [templateSlotGate, gateWires]
      · split at hg
        · simp only [List.mem_singleton] at hg; subst hg; simp [templateSlotGate, gateWires]
        · split at hg
          · simp only [List.mem_singleton] at hg; subst hg; simp [templateSlotGate, gateWires]
          · simp at hg
    · intro w hw
      exact List.mem_cons_of_mem _ (ih (i + 1) hg w hw)

private theorem templateSlotGate_guardSlot {n : Nat} (row : Fin n) (g : TemplateGate n) :
    templateSlotGate (guardSlot row g) = templateSlotGate g := by
  cases g <;> rfl

private theorem templateSlotGate_reindexSlot {m n : Nat} (f : ConstantBit m → ConstantBit n)
    (g : TemplateGate m) :
    templateSlotGate (reindexSlot f g) = templateSlotGate g := by
  cases g <;> rfl

private theorem pointAddConst_lt : ∀ w ∈ pointAddConst 2052, w < 206624 := by
  intro w hw
  change w ∈ List.range' 3851 256 at hw
  exact (List.mem_range'_1.mp hw).2.trans (by decide)

private theorem pointAddCandidate_lt : ∀ w ∈ pointAddCandidate 2052, w < 206624 := by
  intro w hw
  change w ∈ List.range' 5138 513 at hw
  exact (List.mem_range'_1.mp hw).2.trans (by decide)

private theorem arithReg1_lt :
    ∀ w ∈ shiftWires (pointAddArithmeticOffset 2052) (Secp256k1Instance.reg 1).wires,
      w < 206624 := by
  intro w hw
  simp only [shiftWires, List.mem_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  change v ∈ List.range' 257 257 at hv
  have h1 := (List.mem_range'_1.mp hv).2
  have h2 : pointAddArithmeticOffset 2052 = 6164 := rfl
  rw [h2]
  exact Nat.lt_trans (Nat.add_lt_add_left h1 6164) (by decide)

private theorem gateUsesOnly_mem {support : List Wire} {g : Gate}
    (h : g.UsesOnly support) : ∀ w ∈ gateWires g, w ∈ support := by
  cases g <;> simp_all [Gate.UsesOnly, gateWires]

private theorem controlledPointGates_slot_in_oracleQpu {n : Nat} (row : Fin n)
    (control : Wire) (hctrl : control < 206624)
    (g : TemplateGate n)
    (hg : g ∈ controlledPointGates row control bitcoinPointReg bitcoinWorkStart) :
    ∀ w ∈ gateWires (templateSlotGate g), w ∈ oracleQpu := by
  have hsupport : ∀ w ∈ [control] ++ bitcoinPointReg ++ controlledPointAddWork bitcoinWorkStart,
      w ∈ oracleQpu := by
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | hp) | hwork
    · exact (mem_oracleQpu _).mpr hctrl
    · have hmem := bitcoinDeclaredWires_subset w (by simp [hp])
      change w ∈ List.range bitcoinQubitCount at hmem
      simpa [oracleQpu, bitcoinQubitCount] using hmem
    · have hmem := bitcoinDeclaredWires_subset w (by simp [scalarMulWork, hwork])
      change w ∈ List.range bitcoinQubitCount at hmem
      simpa [oracleQpu, bitcoinQubitCount] using hmem
  have hfires : ∀ (a : TemplateGate n), a ∈ controlledPointGates row control bitcoinPointReg bitcoinWorkStart →
      (a.instantiate (readConstant (fun _ : Fin n => qCoefficient) G) ≠ [] ∨
       a.instantiate (readConstant (fun _ : Fin n => qCoefficient) 0) ≠ []) →
      ∀ w ∈ gateWires (templateSlotGate a), w ∈ oracleQpu := by
    intro a ha hne w hw
    have hmem_of : ∀ (P : Point), a.instantiate (readConstant (fun _ : Fin n => qCoefficient) P) ≠ [] →
        w ∈ oracleQpu := by
      intro P hP
      have hgate : templateSlotGate a ∈ a.instantiate (readConstant (fun _ : Fin n => qCoefficient) P) := by
        cases a with
        | literal x => simp [TemplateGate.instantiate, templateSlotGate]
        | whenBit r b x =>
          simp only [TemplateGate.instantiate, templateSlotGate] at hP ⊢
          split at hP
          · simp_all
          · contradiction
      have hcirc : templateSlotGate a ∈ controlledPointAdd control bitcoinPointReg bitcoinWorkStart P := by
        rw [← qCoefficient_point P, ← controlledPointGates_source (fun _ : Fin n => qCoefficient) P row]
        exact List.mem_flatMap.mpr ⟨a, ha, hgate⟩
      have huses := controlledPointAdd_usesOnly control bitcoinPointReg bitcoinWorkStart P
        (templateSlotGate a) hcirc
      have hw' : w ∈ [control] ++ bitcoinPointReg ++ controlledPointAddWork bitcoinWorkStart :=
        gateUsesOnly_mem huses w hw
      exact hsupport w hw'
    rcases hne with hG | h0
    · exact hmem_of G hG
    · exact hmem_of 0 h0
  have haux : controlledPointAddPointWorkStart (controlledPointAddAuxStart bitcoinWorkStart) = 2052 := rfl
  have hnonload_or_load :
      (g.instantiate (readConstant (fun _ : Fin n => qCoefficient) G) ≠ [] ∨
       g.instantiate (readConstant (fun _ : Fin n => qCoefficient) 0) ≠ []) ∨
      (∀ w ∈ gateWires (templateSlotGate g), w < 206624) := by
    have hload_out : ∀ {m : Nat} (r : Fin m) (a : TemplateGate m),
        a ∈ controlledOutGates r control bitcoinPointReg
          (controlledPointAddTemp bitcoinWorkStart) (controlledPointAddAuxStart bitcoinWorkStart) →
        ((∃ g0, a = .literal g0) ∨ (∃ ref b g0, a = .whenBit ref b g0 ∧ ref.field = .infinity ∧ ref.bit.val = 0)) ∨
        (∀ w ∈ gateWires (templateSlotGate a), w < 206624) := by
      intro m r a ha
      simp only [controlledOutGates, List.mem_append, List.mem_map] at ha
      rcases ha with ⟨a0, ha0, rfl⟩ | ⟨g0, _, rfl⟩
      · cases a0 with
        | literal g0 => exact Or.inl (Or.inr ⟨⟨r, .infinity, 0⟩, false, g0, rfl, rfl, rfl⟩)
        | whenBit ref b g0 =>
          have hfin : ∀ (u : TemplateGate m),
              u ∈ finiteControlledOutGates r control bitcoinPointReg
                (controlledPointAddTemp bitcoinWorkStart) (controlledPointAddAuxStart bitcoinWorkStart) →
              (∃ x, u = .literal x) ∨ (∀ w ∈ gateWires (templateSlotGate u), w < 206624) := by
            intro u hu
            have hsub : ∀ (row' : Fin m) (fld : PointField) (lhs out : List Wire) (v : TemplateGate m),
                v ∈ fieldSubConstGates row' fld (pointAddArithmeticOffset 2052) lhs out →
                (∃ x, v = .literal x) ∨ (∀ w ∈ gateWires (templateSlotGate v), w < 206624) := by
              intro row' fld lhs out v hv
              simp only [fieldSubConstGates, List.mem_append, List.mem_map] at hv
              rcases hv with ((((⟨x, _, rfl⟩ | hv) | ⟨x, _, rfl⟩) | hv) | ⟨x, _, rfl⟩)
              · exact Or.inl ⟨x, rfl⟩
              · exact Or.inr fun w hw => arithReg1_lt w (slotWires_fieldLoad _ _ _ _ v hv w hw)
              · exact Or.inl ⟨x, rfl⟩
              · exact Or.inr fun w hw => arithReg1_lt w (slotWires_fieldLoad _ _ _ _ v hv w hw)
              · exact Or.inl ⟨x, rfl⟩
            have hgen : ∀ (v : TemplateGate m), v ∈ genericPointGates r 2052 →
                (∃ x, v = .literal x) ∨ (∀ w ∈ gateWires (templateSlotGate v), w < 206624) := by
              intro v hv
              simp only [genericPointGates, List.mem_append, List.mem_reverse, List.mem_map] at hv
              rcases hv with ((((((((((((((hv | hv) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | hv) | hv) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | hv) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩)
              all_goals first
                | exact Or.inl ⟨_, rfl⟩
                | exact hsub _ _ _ _ v hv
            have hflg : ∀ (v : TemplateGate m), v ∈ pointFlagGates r bitcoinPointReg 2052 →
                (∃ x, v = .literal x) ∨ (∀ w ∈ gateWires (templateSlotGate v), w < 206624) := by
              intro v hv
              simp only [pointFlagGates, List.mem_append, List.mem_map] at hv
              rcases hv with (((((((⟨x, _, rfl⟩ | hv) | ⟨x, _, rfl⟩) | hv) | hv) | ⟨x, _, rfl⟩) | hv) | ⟨x, _, rfl⟩)
              all_goals first
                | exact Or.inl ⟨_, rfl⟩
                | exact Or.inr fun w hw => pointAddConst_lt w (slotWires_fieldLoad _ _ _ _ v hv w hw)
            have hgb : ∀ (v : TemplateGate m), v ∈ genericBranchGates r 2052 →
                (∃ x, v = .literal x) ∨ (∀ w ∈ gateWires (templateSlotGate v), w < 206624) := by
              intro v hv
              simp only [genericBranchGates, List.mem_append, List.mem_reverse, List.mem_map] at hv
              rcases hv with ((((hv | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | hv)
              all_goals first | exact Or.inl ⟨_, rfl⟩ | exact hgen v hv
            have hib : ∀ (v : TemplateGate m), v ∈ infinityBranchGates r 2052 →
                (∃ x, v = .literal x) ∨ (∀ w ∈ gateWires (templateSlotGate v), w < 206624) := by
              intro v hv
              simp only [infinityBranchGates, List.mem_append, List.mem_map] at hv
              rcases hv with (hv | ⟨x, _, rfl⟩) | hv
              · exact Or.inr fun w hw => pointAddCandidate_lt w (slotWires_packedLoad _ _ _ v hv w hw)
              · exact Or.inl ⟨x, rfl⟩
              · exact Or.inr fun w hw => pointAddCandidate_lt w (slotWires_packedLoad _ _ _ v hv w hw)
            have hfc : ∀ (v : TemplateGate m), v ∈ finiteComputeGates r bitcoinPointReg 2052 →
                (∃ x, v = .literal x) ∨ (∀ w ∈ gateWires (templateSlotGate v), w < 206624) := by
              intro v hv
              simp only [finiteComputeGates, List.mem_append, List.mem_map] at hv
              rcases hv with ((((⟨x, _, rfl⟩ | hv) | hv) | ⟨x, _, rfl⟩) | hv)
              · exact Or.inl ⟨x, rfl⟩
              · exact hflg v hv
              · exact hgb v hv
              · exact Or.inl ⟨x, rfl⟩
              · exact hib v hv
            simp only [finiteControlledOutGates, haux, List.mem_append, List.mem_reverse,
              List.mem_map] at hu
            rcases hu with (((hu | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) | (hu | ⟨x, _, rfl⟩))
            · exact hfc u hu
            · exact Or.inl ⟨x, rfl⟩
            · exact Or.inl ⟨x, rfl⟩
            · exact hfc u hu
            · exact Or.inl ⟨x, rfl⟩
          rcases hfin _ ha0 with ⟨x, hx⟩ | hlt
          · exact nomatch hx
          · exact Or.inr fun w hw => hlt w (by simpa only [templateSlotGate_guardSlot] using hw)
      · exact Or.inl (Or.inr ⟨⟨r, .infinity, 0⟩, true, g0, rfl, rfl, rfl⟩)
    have hcase_fires : ∀ (a : TemplateGate n),
        ((∃ g0, a = .literal g0) ∨ (∃ ref b g0, a = .whenBit ref b g0 ∧ ref.field = .infinity ∧ ref.bit.val = 0)) →
        (a.instantiate (readConstant (fun _ : Fin n => qCoefficient) G) ≠ [] ∨
         a.instantiate (readConstant (fun _ : Fin n => qCoefficient) 0) ≠ []) := by
      intro a h
      rcases h with ⟨g0, rfl⟩ | ⟨ref, b, g0, rfl, hf, hb⟩
      · exact Or.inl (by simp [TemplateGate.instantiate])
      · have href : ref = ⟨ref.point, .infinity, 0⟩ := by
          cases ref with
          | mk pt fld bt =>
            simp only [ConstantBit.mk.injEq, true_and, Fin.ext_iff, Fin.val_zero] at hf hb ⊢
            exact ⟨hf, hb⟩
        cases b with
        | false =>
          left
          rw [href]
          simp [TemplateGate.instantiate, qCoefficient_infinity_G]
        | true =>
          right
          rw [href]
          simp [TemplateGate.instantiate, qCoefficient_infinity_zero]
    simp only [controlledPointGates, negControlledOutGates, List.mem_append, List.mem_reverse,
      List.mem_map] at hg
    rcases hg with (hg | ⟨g0, _, rfl⟩) | ⟨a, ha, rfl⟩
    · rcases hload_out row g hg with h | h
      · exact Or.inl (hcase_fires g h)
      · exact Or.inr h
    · exact Or.inl (hcase_fires (.literal g0) (Or.inl ⟨g0, rfl⟩))
    · rcases hload_out (0 : Fin 1) a ha with h | h
      · left
        apply hcase_fires (reindexSlot (negRowRef row) a)
        rcases h with ⟨g0, rfl⟩ | ⟨ref, b, g0, rfl, hf, hb⟩
        · exact Or.inl ⟨g0, rfl⟩
        · exact Or.inr ⟨negRowRef row ref, b, g0, rfl, by simp [negRowRef, hf, negPointField], hb⟩
      · exact Or.inr fun w hw => h w (by simpa only [templateSlotGate_reindexSlot] using hw)
  rcases hnonload_or_load with hne | hlt
  · exact hfires g hg hne
  · intro w hw
    exact (mem_oracleQpu w).mpr (hlt w hw)

private theorem scalarGates_slot_in_oracleQpu {n : Nat} (cs : List Wire) (rs : List (Fin n))
    (hcs : ∀ c ∈ cs, c < 206624)
    (g : TemplateGate n) (hg : g ∈ scalarGates bitcoinPointReg bitcoinWorkStart cs rs) :
    ∀ w ∈ gateWires (templateSlotGate g), w ∈ oracleQpu := by
  induction cs generalizing rs with
  | nil => simp [scalarGates] at hg
  | cons c cs ih =>
    cases rs with
    | nil => simp [scalarGates] at hg
    | cons r rs =>
      simp only [scalarGates, List.mem_append] at hg
      rcases hg with hg | hg
      · exact controlledPointGates_slot_in_oracleQpu r c (hcs c List.mem_cons_self) g hg
      · exact ih rs (fun v hv => hcs v (List.mem_cons_of_mem _ hv)) hg

private theorem oracleGates_placed_spec :
    ∀ g ∈ oracleGates, g.WellFormed ∧ ∀ w ∈ gateWires (templateSlotGate g), w ∈ oracleQpu := by
  obtain ⟨_, _, hp, hn, _⟩ := bitcoinWireLayout
  have hn' : ((bitcoinAReg ++ bitcoinBReg) ++
      (bitcoinPointReg ++ controlledPointAddWork bitcoinWorkStart)).Nodup := by
    simpa only [scalarMulWork, List.append_assoc] using hn
  have ha' : (bitcoinAReg ++ (bitcoinPointReg ++ controlledPointAddWork bitcoinWorkStart)).Nodup :=
    (List.sublist_append_left bitcoinAReg bitcoinBReg).append (List.Sublist.refl _) |>.nodup hn'
  have hb' : (bitcoinBReg ++ (bitcoinPointReg ++ controlledPointAddWork bitcoinWorkStart)).Nodup :=
    (List.sublist_append_right bitcoinAReg bitcoinBReg).append (List.Sublist.refl _) |>.nodup hn'
  intro g hg
  simp only [oracleGates, List.mem_append] at hg
  rcases hg with hg | hg
  · refine ⟨scalarGates_wellFormed _ _ _ _ hp ha' g hg, ?_⟩
    exact scalarGates_slot_in_oracleQpu bitcoinAReg gPowerRows
      (fun c hc => by
        have h : (c : Nat) < 256 := (mem_bitcoinAReg c).mp hc
        exact h.trans (by decide)) g hg
  · refine ⟨scalarGates_wellFormed _ _ _ _ hp hb' g hg, ?_⟩
    exact scalarGates_slot_in_oracleQpu bitcoinBReg qPowerRows
      (fun c hc => by
        have h : (c : Nat) < 512 := ((mem_bitcoinBReg c).mp hc).2
        exact h.trans (by decide)) g hg

private theorem literalCircuit_placed_spec {n : Nat} (c : Circuit) (q : List Wire)
    (hwf : CircuitWellFormed c) (huses : CircuitUsesOnly q c) :
    ∀ g ∈ c.map (TemplateGate.literal (tableSize := n)),
      g.WellFormed ∧ ∀ w ∈ gateWires (templateSlotGate g), w ∈ q := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact ⟨hwf a ha, gateUsesOnly_mem (huses a ha)⟩

private theorem mem_oracleQpu_distributedQpus : oracleQpu ∈ distributedQpus :=
  List.mem_cons_self

private theorem mem_aQpu_distributedQpus : aQpu ∈ distributedQpus :=
  List.mem_cons_of_mem _ List.mem_cons_self

private theorem mem_bQpu_distributedQpus : bQpu ∈ distributedQpus :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

attribute [local irreducible] distributedQpus oracleQpu aQpu bQpu allDistributedWires
  teleportRegStraight distConstantGateProgram distObserveWires distResetWireProgram

theorem distributedRoundProgram_placed (cursor : Nat) :
    (distributedRoundProgram cursor).Placed distributedQpus := by
  unfold distributedRoundProgram distributedRoundProgramRaw
  rw [DistributedStraight.placed_castFinish]
  have h0 : oracleQpu ∈ distributedQpus := mem_oracleQpu_distributedQpus
  have h1 : aQpu ∈ distributedQpus := mem_aQpu_distributedQpus
  have h2 : bQpu ∈ distributedQpus := mem_bQpu_distributedQpus
  have hha : (distConstantGateProgram remoteHadamardAGates cursor).Placed distributedQpus := by
    apply distConstantGateProgram_placed distributedQpus aQpu h1
    apply literalCircuit_placed_spec
    · intro g hg; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; trivial
    · apply Arithmetic.usesOnly_mono (hadamards_usesOnly remoteAReg)
      intro w hw
      have h : 206624 ≤ (w : Nat) ∧ (w : Nat) < 206880 := (mem_remoteAReg w).mp hw
      exact (mem_aQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩
  have hhb : (distConstantGateProgram remoteHadamardBGates cursor).Placed distributedQpus := by
    apply distConstantGateProgram_placed distributedQpus bQpu h2
    apply literalCircuit_placed_spec
    · intro g hg; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; trivial
    · apply Arithmetic.usesOnly_mono (hadamards_usesOnly remoteBReg)
      intro w hw
      have h : 206882 ≤ (w : Nat) ∧ (w : Nat) < 207138 := (mem_remoteBReg w).mp hw
      exact (mem_bQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩
  have ht1 : (teleportRegStraight (n := 512) comm1 (remoteAReg.zip bitcoinAReg) cursor).Placed
      distributedQpus := by
    apply teleportRegStraight_placed distributedQpus comm1 (remoteAReg.zip bitcoinAReg) cursor 1 0
      (by rw [distributedQpus_length]; omega) (by rw [distributedQpus_length]; omega) (by decide)
      (by rw [distributedQpus_get_1]; exact comm1_mem_aQpu)
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1' : 206624 ≤ (p.1 : Nat) ∧ (p.1 : Nat) < 206880 := (mem_remoteAReg p.1).mp hmem.1
    have h2' : (p.2 : Nat) < 256 := (mem_bitcoinAReg p.2).mp hmem.2
    rw [distributedQpus_get_1, distributedQpus_get_0]
    exact ⟨(mem_aQpu p.1).mpr ⟨h1'.1, h1'.2.trans (by decide)⟩,
      (mem_oracleQpu p.2).mpr (h2'.trans (by decide)),
      by intro heq; rw [heq] at h1'; simp [comm1] at h1'⟩
  have ht2 : ∀ c, (teleportRegStraight (n := 512) comm2 (remoteBReg.zip bitcoinBReg) c).Placed
      distributedQpus := by
    intro c
    apply teleportRegStraight_placed distributedQpus comm2 (remoteBReg.zip bitcoinBReg) c 2 0
      (by rw [distributedQpus_length]; omega) (by rw [distributedQpus_length]; omega) (by decide)
      (by rw [distributedQpus_get_2]; exact comm2_mem_bQpu)
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1' : 206882 ≤ (p.1 : Nat) ∧ (p.1 : Nat) < 207138 := (mem_remoteBReg p.1).mp hmem.1
    have h2' : 256 ≤ (p.2 : Nat) ∧ (p.2 : Nat) < 512 := (mem_bitcoinBReg p.2).mp hmem.2
    rw [distributedQpus_get_2, distributedQpus_get_0]
    exact ⟨(mem_bQpu p.1).mpr ⟨h1'.1, h1'.2.trans (by decide)⟩,
      (mem_oracleQpu p.2).mpr (h2'.2.trans (by decide)),
      by intro heq; rw [heq] at h1'; simp [comm2] at h1'⟩
  have hor : ∀ c, (distConstantGateProgram oracleGates c).Placed distributedQpus := fun c =>
    distConstantGateProgram_placed distributedQpus oracleQpu h0 oracleGates c oracleGates_placed_spec
  have ht3 : ∀ c, (teleportRegStraight (n := 512) comm0 (bitcoinAReg.zip remoteAReg) c).Placed
      distributedQpus := by
    intro c
    apply teleportRegStraight_placed distributedQpus comm0 (bitcoinAReg.zip remoteAReg) c 0 1
      (by rw [distributedQpus_length]; omega) (by rw [distributedQpus_length]; omega) (by decide)
      (by rw [distributedQpus_get_0]; exact comm0_mem_oracleQpu)
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1' : (p.1 : Nat) < 256 := (mem_bitcoinAReg p.1).mp hmem.1
    have h2' : 206624 ≤ (p.2 : Nat) ∧ (p.2 : Nat) < 206880 := (mem_remoteAReg p.2).mp hmem.2
    rw [distributedQpus_get_0, distributedQpus_get_1]
    exact ⟨(mem_oracleQpu p.1).mpr (h1'.trans (by decide)),
      (mem_aQpu p.2).mpr ⟨h2'.1, h2'.2.trans (by decide)⟩,
      by intro heq; rw [heq] at h1'; simp [comm0] at h1'⟩
  have ht4 : ∀ c, (teleportRegStraight (n := 512) comm0 (bitcoinBReg.zip remoteBReg) c).Placed
      distributedQpus := by
    intro c
    apply teleportRegStraight_placed distributedQpus comm0 (bitcoinBReg.zip remoteBReg) c 0 2
      (by rw [distributedQpus_length]; omega) (by rw [distributedQpus_length]; omega) (by decide)
      (by rw [distributedQpus_get_0]; exact comm0_mem_oracleQpu)
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1' : 256 ≤ (p.1 : Nat) ∧ (p.1 : Nat) < 512 := (mem_bitcoinBReg p.1).mp hmem.1
    have h2' : 206882 ≤ (p.2 : Nat) ∧ (p.2 : Nat) < 207138 := (mem_remoteBReg p.2).mp hmem.2
    rw [distributedQpus_get_0, distributedQpus_get_2]
    exact ⟨(mem_oracleQpu p.1).mpr (h1'.2.trans (by decide)),
      (mem_bQpu p.2).mpr ⟨h2'.1, h2'.2.trans (by decide)⟩,
      by intro heq; rw [heq] at h1'; simp [comm0] at h1'⟩
  have hqa : ∀ c, (distConstantGateProgram remoteIqftAGates c).Placed distributedQpus := by
    intro c
    apply distConstantGateProgram_placed distributedQpus aQpu h1
    apply literalCircuit_placed_spec
    · exact iqft_wellFormed remoteAReg remoteQFTAncA remoteQFTAncA_not_mem_remoteAReg remoteAReg_nodup
    · apply Arithmetic.usesOnly_mono (iqft_usesOnly remoteAReg remoteQFTAncA)
      intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl
      · have h : 206624 ≤ (w : Nat) ∧ (w : Nat) < 206880 := (mem_remoteAReg w).mp hw
        exact (mem_aQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩
      · exact remoteQFTAncA_mem_aQpu
  have hqb : ∀ c, (distConstantGateProgram remoteIqftBGates c).Placed distributedQpus := by
    intro c
    apply distConstantGateProgram_placed distributedQpus bQpu h2
    apply literalCircuit_placed_spec
    · exact iqft_wellFormed remoteBReg remoteQFTAncB remoteQFTAncB_not_mem_remoteBReg remoteBReg_nodup
    · apply Arithmetic.usesOnly_mono (iqft_usesOnly remoteBReg remoteQFTAncB)
      intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl
      · have h : 206882 ≤ (w : Nat) ∧ (w : Nat) < 207138 := (mem_remoteBReg w).mp hw
        exact (mem_bQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩
      · exact remoteQFTAncB_mem_bQpu
  have hoa : ∀ c, (distObserveWires (n := 512) remoteAReg c).Placed distributedQpus := fun c =>
    distObserveWires_placed distributedQpus aQpu h1 remoteAReg c (fun w hw => by
      have h : 206624 ≤ (w : Nat) ∧ (w : Nat) < 206880 := (mem_remoteAReg w).mp hw
      exact (mem_aQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩)
  have hob : ∀ c, (distObserveWires (n := 512) remoteBReg c).Placed distributedQpus := fun c =>
    distObserveWires_placed distributedQpus bQpu h2 remoteBReg c (fun w hw => by
      have h : 206882 ≤ (w : Nat) ∧ (w : Nat) < 207138 := (mem_remoteBReg w).mp hw
      exact (mem_bQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩)
  have hrst : ∀ c, (distResetWireProgram (n := 512) allDistributedWires c).Placed distributedQpus := fun c =>
    distResetWireProgram_placed distributedQpus allDistributedWires c (fun w hw => by
      rw [distributedQpus_flatten]; exact hw)
  exact DistributedStraight.placed_append hha <|
    DistributedStraight.placed_append hhb <|
    DistributedStraight.placed_append ht1 <|
    DistributedStraight.placed_append (ht2 _) <|
    DistributedStraight.placed_append (hor _) <|
    DistributedStraight.placed_append (ht3 _) <|
    DistributedStraight.placed_append (ht4 _) <|
    DistributedStraight.placed_append (hqa _) <|
    DistributedStraight.placed_append (hqb _) <|
    DistributedStraight.placed_append (hoa _) <|
    DistributedStraight.placed_append (hob _) (hrst _)

/-! ## Resource counts for one round -/

theorem distributedRoundProgram_gateSlots_le (cursor : Nat) :
    (distributedRoundProgram cursor).gateSlots ≤ 139264031910912 := by
  have hp : bitcoinPointReg.length = 513 := by simp only [bitcoinPointReg, List.length_range']; rfl
  have h1 := scalarGates_length_le bitcoinPointReg bitcoinWorkStart bitcoinAReg gPowerRows hp
  have h2 := scalarGates_length_le bitcoinPointReg bitcoinWorkStart bitcoinBReg qPowerRows hp
  have h3 := iqft_length_le remoteAReg remoteQFTAncA
  have h4 := iqft_length_le remoteBReg remoteQFTAncB
  have hba : bitcoinAReg.length = 256 := by simp [bitcoinAReg]
  have hbb : bitcoinBReg.length = 256 := by simp [bitcoinBReg]
  rw [hba] at h1
  rw [hbb] at h2
  rw [remoteAReg_length] at h3
  rw [remoteBReg_length] at h4
  norm_num at h3 h4
  simp only [distributedRoundProgram, distributedRoundProgramRaw,
    DistributedStraight.gateSlots_castFinish,
    DistributedStraight.gateSlots_append, distConstantGateProgram_gateSlots,
    teleportRegStraight_gateSlots, distObserveWires_gateSlots, distResetWireProgram_gateSlots,
    remoteHadamardAGates, remoteHadamardBGates, oracleGates, remoteIqftAGates, remoteIqftBGates,
    PhaseEstimation.hadamards, List.length_map, List.length_append, List.length_zip,
    hba, hbb, remoteAReg_length, remoteBReg_length, Nat.min_self]
  omega

theorem distributedRoundProgram_eprSlots (cursor : Nat) :
    (distributedRoundProgram cursor).eprSlots = 1024 := by
  have hba : bitcoinAReg.length = 256 := by simp [bitcoinAReg]
  have hbb : bitcoinBReg.length = 256 := by simp [bitcoinBReg]
  simp only [distributedRoundProgram, distributedRoundProgramRaw,
    DistributedStraight.eprSlots_castFinish,
    DistributedStraight.eprSlots_append, distConstantGateProgram_eprSlots,
    teleportRegStraight_eprSlots, distObserveWires_eprSlots, distResetWireProgram_eprSlots,
    List.length_zip, hba, hbb, remoteAReg_length, remoteBReg_length, Nat.min_self]

theorem distributedRoundProgram_tSlots (cursor : Nat) :
    (distributedRoundProgram cursor).tSlots = 343001514760448 := by
  have hh (ws : List Wire) : tCount (PhaseEstimation.hadamards ws) = 0 := by
    induction ws with
    | nil => rfl
    | cons w ws ih => simpa [PhaseEstimation.hadamards, tCount, tCost] using ih
  have hp : bitcoinPointReg.length = pointWidth := by simp [bitcoinPointReg, pointWidth]
  have hba : bitcoinAReg.length = 256 := by simp [bitcoinAReg]
  have hbb : bitcoinBReg.length = 256 := by simp [bitcoinBReg]
  simp only [distributedRoundProgram, distributedRoundProgramRaw,
    DistributedStraight.tSlots_castFinish,
    DistributedStraight.tSlots_append, distConstantGateProgram_tSlots,
    teleportRegStraight_tSlots, distObserveWires_tSlots, distResetWireProgram_tSlots,
    remoteHadamardAGates, remoteHadamardBGates, oracleGates, remoteIqftAGates, remoteIqftBGates,
    templateT_append, templateT_literal, hh, scalarGates_templateT _ _ hp,
    tCount_iqft, hba, hbb, remoteAReg_length, remoteBReg_length,
    gPowerRows, qPowerRows, List.length_ofFn]
  norm_num

/-- One round satisfies `NetworkPlaced` on the 3-QPU ring with dedicated communication ports. -/
theorem distributedRoundProgram_networkPlaced (cursor : Nat) :
    (distributedRoundProgram cursor).NetworkPlaced
      distributedQpus .ring distributedCommPorts := by
  unfold distributedRoundProgram distributedRoundProgramRaw
  rw [DistributedStraight.networkPlaced_castFinish]
  have h0 : oracleQpu ∈ distributedQpus := mem_oracleQpu_distributedQpus
  have h1 : aQpu ∈ distributedQpus := mem_aQpu_distributedQpus
  have h2 : bQpu ∈ distributedQpus := mem_bQpu_distributedQpus
  have hha : (distConstantGateProgram remoteHadamardAGates cursor).NetworkPlaced
      distributedQpus .ring distributedCommPorts :=
    DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero
      (distConstantGateProgram_placed distributedQpus aQpu h1 _ _
        (literalCircuit_placed_spec _ _ (fun g hg => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; trivial)
          (Arithmetic.usesOnly_mono (hadamards_usesOnly remoteAReg) (fun w hw => by
            have h := (mem_remoteAReg w).mp hw
            exact (mem_aQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩))))
      (distConstantGateProgram_eprSlots _ _)
  have hhb : (distConstantGateProgram remoteHadamardBGates cursor).NetworkPlaced
      distributedQpus .ring distributedCommPorts :=
    DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero
      (distConstantGateProgram_placed distributedQpus bQpu h2 _ _
        (literalCircuit_placed_spec _ _ (fun g hg => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg; trivial)
          (Arithmetic.usesOnly_mono (hadamards_usesOnly remoteBReg) (fun w hw => by
            have h := (mem_remoteBReg w).mp hw
            exact (mem_bQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩))))
      (distConstantGateProgram_eprSlots _ _)
  have ht1 : (teleportRegStraight (n := 512) comm1 (remoteAReg.zip bitcoinAReg) cursor).NetworkPlaced
      distributedQpus .ring distributedCommPorts := by
    apply teleportRegStraight_networkPlaced distributedQpus .ring distributedCommPorts
      comm1 (remoteAReg.zip bitcoinAReg) cursor 1 0
      (by rw [distributedQpus_length]; omega) (by rw [distributedQpus_length]; omega)
      (by rw [distributedQpus_length]; decide)
      (by rw [distributedCommPorts_length]; omega) (by rw [distributedCommPorts_length]; omega)
      (by rw [distributedQpus_get_1]; exact comm1_mem_aQpu)
      (by simp [distributedCommPorts, aCommPorts])
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1' : 206624 ≤ (p.1 : Nat) ∧ (p.1 : Nat) < 206880 := (mem_remoteAReg p.1).mp hmem.1
    have h2' : (p.2 : Nat) < 256 := (mem_bitcoinAReg p.2).mp hmem.2
    rw [distributedQpus_get_1, distributedQpus_get_0]
    exact ⟨(mem_aQpu p.1).mpr ⟨h1'.1, h1'.2.trans (by decide)⟩,
      (mem_oracleQpu p.2).mpr (h2'.trans (by decide)),
      by simp [distributedCommPorts, oracleCommPorts, hmem.2],
      by intro heq; rw [heq] at h1'; simp [comm1] at h1'⟩
  have ht2 : ∀ c, (teleportRegStraight (n := 512) comm2 (remoteBReg.zip bitcoinBReg) c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := by
    intro c
    apply teleportRegStraight_networkPlaced distributedQpus .ring distributedCommPorts
      comm2 (remoteBReg.zip bitcoinBReg) c 2 0
      (by rw [distributedQpus_length]; omega) (by rw [distributedQpus_length]; omega)
      (by rw [distributedQpus_length]; decide)
      (by rw [distributedCommPorts_length]; omega) (by rw [distributedCommPorts_length]; omega)
      (by rw [distributedQpus_get_2]; exact comm2_mem_bQpu)
      (by simp [distributedCommPorts, bCommPorts])
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1' : 206882 ≤ (p.1 : Nat) ∧ (p.1 : Nat) < 207138 := (mem_remoteBReg p.1).mp hmem.1
    have h2' : 256 ≤ (p.2 : Nat) ∧ (p.2 : Nat) < 512 := (mem_bitcoinBReg p.2).mp hmem.2
    rw [distributedQpus_get_2, distributedQpus_get_0]
    exact ⟨(mem_bQpu p.1).mpr ⟨h1'.1, h1'.2.trans (by decide)⟩,
      (mem_oracleQpu p.2).mpr (h2'.2.trans (by decide)),
      by simp [distributedCommPorts, oracleCommPorts, hmem.2],
      by intro heq; rw [heq] at h1'; simp [comm2] at h1'⟩
  have hor : ∀ c, (distConstantGateProgram oracleGates c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := fun c =>
    DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero
      (distConstantGateProgram_placed distributedQpus oracleQpu h0 oracleGates c oracleGates_placed_spec)
      (distConstantGateProgram_eprSlots _ _)
  have ht3 : ∀ c, (teleportRegStraight (n := 512) comm0 (bitcoinAReg.zip remoteAReg) c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := by
    intro c
    apply teleportRegStraight_networkPlaced distributedQpus .ring distributedCommPorts
      comm0 (bitcoinAReg.zip remoteAReg) c 0 1
      (by rw [distributedQpus_length]; omega) (by rw [distributedQpus_length]; omega)
      (by rw [distributedQpus_length]; decide)
      (by rw [distributedCommPorts_length]; omega) (by rw [distributedCommPorts_length]; omega)
      (by rw [distributedQpus_get_0]; exact comm0_mem_oracleQpu)
      (by simp [distributedCommPorts, oracleCommPorts])
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1' : (p.1 : Nat) < 256 := (mem_bitcoinAReg p.1).mp hmem.1
    have h2' : 206624 ≤ (p.2 : Nat) ∧ (p.2 : Nat) < 206880 := (mem_remoteAReg p.2).mp hmem.2
    rw [distributedQpus_get_0, distributedQpus_get_1]
    exact ⟨(mem_oracleQpu p.1).mpr (h1'.trans (by decide)),
      (mem_aQpu p.2).mpr ⟨h2'.1, h2'.2.trans (by decide)⟩,
      by simp [distributedCommPorts, aCommPorts, hmem.2],
      by intro heq; rw [heq] at h1'; simp [comm0] at h1'⟩
  have ht4 : ∀ c, (teleportRegStraight (n := 512) comm0 (bitcoinBReg.zip remoteBReg) c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := by
    intro c
    apply teleportRegStraight_networkPlaced distributedQpus .ring distributedCommPorts
      comm0 (bitcoinBReg.zip remoteBReg) c 0 2
      (by rw [distributedQpus_length]; omega) (by rw [distributedQpus_length]; omega)
      (by rw [distributedQpus_length]; decide)
      (by rw [distributedCommPorts_length]; omega) (by rw [distributedCommPorts_length]; omega)
      (by rw [distributedQpus_get_0]; exact comm0_mem_oracleQpu)
      (by simp [distributedCommPorts, oracleCommPorts])
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1' : 256 ≤ (p.1 : Nat) ∧ (p.1 : Nat) < 512 := (mem_bitcoinBReg p.1).mp hmem.1
    have h2' : 206882 ≤ (p.2 : Nat) ∧ (p.2 : Nat) < 207138 := (mem_remoteBReg p.2).mp hmem.2
    rw [distributedQpus_get_0, distributedQpus_get_2]
    exact ⟨(mem_oracleQpu p.1).mpr (h1'.2.trans (by decide)),
      (mem_bQpu p.2).mpr ⟨h2'.1, h2'.2.trans (by decide)⟩,
      by simp [distributedCommPorts, bCommPorts, hmem.2],
      by intro heq; rw [heq] at h1'; simp [comm0] at h1'⟩
  have hqa : ∀ c, (distConstantGateProgram remoteIqftAGates c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := fun c =>
    DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero
      (distConstantGateProgram_placed distributedQpus aQpu h1 _ _
        (literalCircuit_placed_spec _ _
          (iqft_wellFormed remoteAReg remoteQFTAncA remoteQFTAncA_not_mem_remoteAReg remoteAReg_nodup)
          (Arithmetic.usesOnly_mono (iqft_usesOnly remoteAReg remoteQFTAncA) (fun w hw => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with hw | rfl
            · have h := (mem_remoteAReg w).mp hw; exact (mem_aQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩
            · exact remoteQFTAncA_mem_aQpu))))
      (distConstantGateProgram_eprSlots _ _)
  have hqb : ∀ c, (distConstantGateProgram remoteIqftBGates c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := fun c =>
    DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero
      (distConstantGateProgram_placed distributedQpus bQpu h2 _ _
        (literalCircuit_placed_spec _ _
          (iqft_wellFormed remoteBReg remoteQFTAncB remoteQFTAncB_not_mem_remoteBReg remoteBReg_nodup)
          (Arithmetic.usesOnly_mono (iqft_usesOnly remoteBReg remoteQFTAncB) (fun w hw => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with hw | rfl
            · have h := (mem_remoteBReg w).mp hw; exact (mem_bQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩
            · exact remoteQFTAncB_mem_bQpu))))
      (distConstantGateProgram_eprSlots _ _)
  have hoa : ∀ c, (distObserveWires (n := 512) remoteAReg c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := fun c =>
    DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero
      (distObserveWires_placed distributedQpus aQpu h1 remoteAReg c (fun w hw => by
        have h := (mem_remoteAReg w).mp hw; exact (mem_aQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩))
      (distObserveWires_eprSlots _ _)
  have hob : ∀ c, (distObserveWires (n := 512) remoteBReg c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := fun c =>
    DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero
      (distObserveWires_placed distributedQpus bQpu h2 remoteBReg c (fun w hw => by
        have h := (mem_remoteBReg w).mp hw; exact (mem_bQpu w).mpr ⟨h.1, h.2.trans (by decide)⟩))
      (distObserveWires_eprSlots _ _)
  have hrst : ∀ c, (distResetWireProgram (n := 512) allDistributedWires c).NetworkPlaced
      distributedQpus .ring distributedCommPorts := fun c =>
    DistributedStraight.networkPlaced_of_placed_of_eprSlots_zero
      (distResetWireProgram_placed distributedQpus allDistributedWires c (fun w hw => by
        rw [distributedQpus_flatten]; exact hw))
      (distResetWireProgram_eprSlots _ _)
  exact DistributedStraight.networkPlaced_append hha <|
    DistributedStraight.networkPlaced_append hhb <|
    DistributedStraight.networkPlaced_append ht1 <|
    DistributedStraight.networkPlaced_append (ht2 _) <|
    DistributedStraight.networkPlaced_append (hor _) <|
    DistributedStraight.networkPlaced_append (ht3 _) <|
    DistributedStraight.networkPlaced_append (ht4 _) <|
    DistributedStraight.networkPlaced_append (hqa _) <|
    DistributedStraight.networkPlaced_append (hqb _) <|
    DistributedStraight.networkPlaced_append (hoa _) <|
    DistributedStraight.networkPlaced_append (hob _) (hrst _)

/-- One round transmits at most `2,048` distinct cross-QPU classical bits (`2` per teleported qubit). -/
theorem distributedRoundProgram_crossQpuCbits_le (cursor : Nat) (mo : Fin cursor → Option Nat) :
    (distributedRoundProgram cursor).crossQpuCbits distributedQpus mo ≤ 2048 := by
  unfold distributedRoundProgram distributedRoundProgramRaw
  rw [DistributedStraight.crossQpuCbits_castFinish]
  have hba : bitcoinAReg.length = 256 := by simp [bitcoinAReg]
  have hbb : bitcoinBReg.length = 256 := by simp [bitcoinBReg]
  have hzip1 : (remoteAReg.zip bitcoinAReg).length = 256 := by simp [hba, remoteAReg_length]
  have hzip2 : (remoteBReg.zip bitcoinBReg).length = 256 := by simp [hbb, remoteBReg_length]
  have hzip3 : (bitcoinAReg.zip remoteAReg).length = 256 := by simp [hba, remoteAReg_length]
  have hzip4 : (bitcoinBReg.zip remoteBReg).length = 256 := by simp [hbb, remoteBReg_length]
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus mo _ _).trans ?_
  rw [distConstantGateProgram_crossQpuCbits, Nat.zero_add]
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  rw [distConstantGateProgram_crossQpuCbits, Nat.zero_add]
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  refine (Nat.add_le_add ((teleportRegStraight_crossQpuCbits_le _ _ _ _ _).trans (show _ ≤ 512 by rw [hzip1])) ?_).trans (show 512 + 1536 ≤ 2048 by decide)
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  refine (Nat.add_le_add ((teleportRegStraight_crossQpuCbits_le _ _ _ _ _).trans (show _ ≤ 512 by rw [hzip2])) ?_).trans (show 512 + 1024 ≤ 1536 by decide)
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  rw [distConstantGateProgram_crossQpuCbits, Nat.zero_add]
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  refine (Nat.add_le_add ((teleportRegStraight_crossQpuCbits_le _ _ _ _ _).trans (show _ ≤ 512 by rw [hzip3])) ?_).trans (show 512 + 512 ≤ 1024 by decide)
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  refine (Nat.add_le_add ((teleportRegStraight_crossQpuCbits_le _ _ _ _ _).trans (show _ ≤ 512 by rw [hzip4])) ?_).trans (show 512 + 0 ≤ 512 by decide)
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  rw [distConstantGateProgram_crossQpuCbits, Nat.zero_add]
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  rw [distConstantGateProgram_crossQpuCbits, Nat.zero_add]
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  rw [distObserveWires_crossQpuCbits, Nat.zero_add]
  refine (DistributedStraight.crossQpuCbits_append_le distributedQpus _ _ _).trans ?_
  rw [distObserveWires_crossQpuCbits, distResetWireProgram_crossQpuCbits]

/-- Exact realistic T-cost of `qftPhaseLayer` of length `m` starting at angle index `k`. -/
def qftLayerRealisticT : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, k => (14 + (if k ≤ 2 then 0 else if k = 3 then 1 else 3 * k)) + qftLayerRealisticT m (k + 1)

/-- Exact realistic T-cost of `qftCoreMSB` on `m` wires. -/
def qftCoreRealisticT : Nat → Nat
  | 0 => 0
  | m + 1 => qftLayerRealisticT m 2 + qftCoreRealisticT m

theorem realisticTCount_iqft (r : List Wire) (anc : Wire) :
    realisticTCount (iqft r anc) = qftCoreRealisticT r.length := by
  have hlayer : ∀ (target : Wire) (cs : List Wire) (k : Nat),
      realisticTCount (qftPhaseLayer target anc cs k) = qftLayerRealisticT cs.length k := by
    intro target cs
    induction cs with
    | nil => intro k; rfl
    | cons c cs ih =>
      intro k
      simp only [qftPhaseLayer, realisticTCount_append, cPhase, realisticTCount_cons,
        realisticTCount_nil, realisticTCost, ih, qftLayerRealisticT, List.length_cons]
      omega
  have hcore : ∀ (ws : List Wire), realisticTCount (qftCoreMSB anc ws) = qftCoreRealisticT ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [qftCoreMSB, realisticTCount_append, realisticTCount_cons, realisticTCount_nil,
        realisticTCost, Nat.zero_add, hlayer, ih, qftCoreRealisticT, List.length_cons]
  have hbr : ∀ (ws : List Wire), realisticTCount (bitReverse ws) = 0 := by
    intro ws
    unfold bitReverse
    have hgen : ∀ (ps : List (Wire × Wire)),
        realisticTCount (ps.flatMap fun p => swap p.1 p.2) = 0 := by
      intro ps
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons, realisticTCount_append, ih, Nat.add_zero]
        simp [swap, realisticTCount, realisticTCost]
    exact hgen _
  rw [iqft, realisticTCount_adjoint, qft, realisticTCount_append, qftCore, hcore,
    List.length_reverse, hbr, Nat.add_zero]

private theorem realisticTCount_eq_tCount_of_HPFree (c : Circuit) (h : Classical.HPFree c) :
    realisticTCount c = tCount c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    have hg : Classical.IsClassicalGate g := h g List.mem_cons_self
    have hgs : Classical.HPFree gs := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hcost : realisticTCost g = tCost g := by
      cases g <;> simp [Classical.IsClassicalGate, realisticTCost, tCost] at hg ⊢
    simp only [realisticTCount_cons, tCount_cons, hcost, ih hgs]

private theorem qftLayerRealisticT_ge4 (m k : Nat) (hk : 4 ≤ k) :
    2 * qftLayerRealisticT m k + 3 * m = m * (28 + 3 * (2 * k + m)) := by
  induction m generalizing k with
  | zero => simp [qftLayerRealisticT]
  | succ m ih =>
    have h1 : ¬ (k ≤ 2) := by omega
    have h2 : k ≠ 3 := by omega
    simp only [qftLayerRealisticT, h1, h2, ↓reduceIte]
    have hrec := ih (k + 1) (by omega)
    nlinarith

private theorem qftLayerRealisticT_two (n : Nat) :
    2 * qftLayerRealisticT (n + 2) 2 = 58 + n * (49 + 3 * n) := by
  have h4 := qftLayerRealisticT_ge4 n 4 (by omega)
  have hstep : qftLayerRealisticT (n + 2) 2 = 29 + qftLayerRealisticT n 4 := by
    simp [qftLayerRealisticT]; omega
  nlinarith

private theorem qftCoreRealisticT_closed (n : Nat) :
    12 * qftCoreRealisticT (n + 2) + 147 * n + 9 * n ^ 2 =
      168 + 351 * n + 147 * n ^ 2 + 6 * n ^ 3 := by
  induction n with
  | zero =>
    simp [qftCoreRealisticT, qftLayerRealisticT]
  | succ n ih =>
    have hstep : qftCoreRealisticT (n + 3) = qftLayerRealisticT (n + 2) 2 + qftCoreRealisticT (n + 2) := rfl
    have hlay := qftLayerRealisticT_two n
    nlinarith

theorem distributedRoundNative_realisticTCount_le (Q : Point) :
    (distributedRoundNative (readConstant naivePowerCoefficient Q)).realisticTCount ≤
      343001531660844 := by
  let read := readConstant naivePowerCoefficient Q
  have hseq : ∀ (a b : DistributedCircuit),
      (a.seq b).realisticTCount ≤ a.realisticTCount + b.realisticTCount := by
    intro a b
    induction a with
    | done => simp [DistributedCircuit.seq, DistributedCircuit.realisticTCount]
    | unitary gs next ih =>
      simp only [DistributedCircuit.seq, DistributedCircuit.realisticTCount]; omega
    | xMeasureReset _ _ _ ihf iht =>
      simp only [DistributedCircuit.seq, DistributedCircuit.realisticTCount]; omega
    | epr _ _ _ ih =>
      simp only [DistributedCircuit.seq, DistributedCircuit.realisticTCount]; exact ih
  have hgateNat : ∀ {m : Nat} (r : ConstantBit m → Bool) (gs : List (TemplateGate m)),
      (DistributedCircuit.ofAdaptive (gateNative r gs)).realisticTCount =
        realisticTCount (gs.flatMap (TemplateGate.instantiate r)) := by
    intro m r gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp only [gateNative, DistributedCircuit.ofAdaptive, DistributedCircuit.realisticTCount,
        List.flatMap_cons, realisticTCount_append, ih]
  have htel : ∀ (comm : Wire) (ps : List (Wire × Wire)),
      (teleportRegNative comm ps).realisticTCount = 0 := by
    intro comm ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨src, dst⟩
      simp only [teleportRegNative]
      have h1 := hseq (teleportStraightNative src comm dst) (teleportRegNative comm ps)
      have h0 : (teleportStraightNative src comm dst).realisticTCount = 0 := by
        simp [teleportStraightNative, DistributedCircuit.realisticTCount, realisticTCount, realisticTCost]
      omega
  have hobs : ∀ (ws : List Wire), (DistributedCircuit.ofAdaptive (zObserve ws)).realisticTCount = 0 := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp [zObserve, DistributedCircuit.ofAdaptive, DistributedCircuit.realisticTCount,
        realisticTCount, realisticTCost, ih]
  have hrst : ∀ (ws : List Wire), (DistributedCircuit.ofAdaptive (resetNative ws)).realisticTCount = 0 := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp [resetNative, DistributedCircuit.ofAdaptive, DistributedCircuit.realisticTCount, ih]
  have hhad : ∀ (ws : List Wire), realisticTCount (PhaseEstimation.hadamards ws) = 0 := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simpa [PhaseEstimation.hadamards, realisticTCount, realisticTCost] using ih
  have hor_hp : Classical.HPFree (oracleGates.flatMap (TemplateGate.instantiate read)) := by
    have hsm : ∀ (cs : List Wire) (ps : List Point),
        Classical.HPFree (scalarMulCore bitcoinPointReg bitcoinWorkStart cs ps) := by
      intro cs
      induction cs with
      | nil => intro ps; cases ps <;> simp [scalarMulCore, Classical.HPFree]
      | cons c cs ih =>
        intro ps
        cases ps with
        | nil => simp [scalarMulCore, Classical.HPFree]
        | cons P ps =>
          intro g hg
          simp only [scalarMulCore, List.mem_append] at hg
          rcases hg with h1 | h2
          · exact controlledPointAdd_HPFree c bitcoinPointReg bitcoinWorkStart P g h1
          · exact ih ps g h2
    dsimp only [read]
    rw [oracleGates, List.flatMap_append, scalarGates_source, scalarGates_source]
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hsm _ _ g h1
    · exact hsm _ _ g h2
  have hor_t : realisticTCount (oracleGates.flatMap (TemplateGate.instantiate read)) ≤
      343001513781248 := by
    rw [realisticTCount_eq_tCount_of_HPFree _ hor_hp]
    have hle : ∀ {m : Nat} (r : ConstantBit m → Bool) (gs : List (TemplateGate m)),
        tCount (gs.flatMap (TemplateGate.instantiate r)) ≤ templateT gs := by
      intro m r gs
      induction gs with
      | nil => exact le_rfl
      | cons g gs ih =>
        simp only [List.flatMap_cons, tCount_append]
        have h1 : tCount (g.instantiate r) ≤ tCost (slotGate g) := by
          cases g with
          | literal g => simp [TemplateGate.instantiate, slotGate]
          | whenBit ref val g =>
            simp only [TemplateGate.instantiate, slotGate]
            split <;> simp
        have h2 : templateT (g :: gs) = tCost (slotGate g) + templateT gs := rfl
        omega
    have hp : bitcoinPointReg.length = pointWidth := by simp [bitcoinPointReg, pointWidth]
    have hba : bitcoinAReg.length = 256 := by simp [bitcoinAReg]
    have hbb : bitcoinBReg.length = 256 := by simp [bitcoinBReg]
    refine (hle read oracleGates).trans ?_
    simp only [oracleGates, templateT_append, scalarGates_templateT _ _ hp, hba, hbb,
      gPowerRows, qPowerRows, List.length_ofFn]
    norm_num
  have hqft256 : qftCoreRealisticT 256 = 8939798 := by
    have h := qftCoreRealisticT_closed 254
    rw [show (254 : Nat) + 2 = 256 from rfl] at h
    omega
  have hiqftA : (DistributedCircuit.ofAdaptive (gateNative read remoteIqftAGates)).realisticTCount = 8939798 := by
    rw [hgateNat, remoteIqftAGates, literalGates_instantiate, realisticTCount_iqft,
      remoteAReg_length, hqft256]
  have hiqftB : (DistributedCircuit.ofAdaptive (gateNative read remoteIqftBGates)).realisticTCount = 8939798 := by
    rw [hgateNat, remoteIqftBGates, literalGates_instantiate, realisticTCount_iqft,
      remoteBReg_length, hqft256]
  have hha : (DistributedCircuit.ofAdaptive (gateNative read remoteHadamardAGates)).realisticTCount = 0 := by
    rw [hgateNat, remoteHadamardAGates, literalGates_instantiate, hhad]
  have hhb : (DistributedCircuit.ofAdaptive (gateNative read remoteHadamardBGates)).realisticTCount = 0 := by
    rw [hgateNat, remoteHadamardBGates, literalGates_instantiate, hhad]
  have hor' : (DistributedCircuit.ofAdaptive (gateNative read oracleGates)).realisticTCount ≤
      343001513781248 := by
    rw [hgateNat]; exact hor_t
  unfold distributedRoundNative
  change ((DistributedCircuit.ofAdaptive (gateNative read remoteHadamardAGates)).seq _).realisticTCount ≤ _
  refine (hseq _ _).trans ?_
  rw [hha, Nat.zero_add]
  refine (hseq _ _).trans ?_
  rw [hhb, Nat.zero_add]
  refine (hseq _ _).trans ?_
  rw [htel, Nat.zero_add]
  refine (hseq _ _).trans ?_
  rw [htel, Nat.zero_add]
  refine (hseq _ _).trans ?_
  refine (Nat.add_le_add hor' (show _ ≤ 17879596 by
    refine (hseq _ _).trans ?_
    rw [htel, Nat.zero_add]
    refine (hseq _ _).trans ?_
    rw [htel, Nat.zero_add]
    refine (hseq _ _).trans ?_
    rw [hiqftA]
    refine (Nat.add_le_add le_rfl (show _ ≤ 8939798 by
      refine (hseq _ _).trans ?_
      rw [hiqftB]
      refine (Nat.add_le_add le_rfl (show _ ≤ 0 by
        refine (hseq _ _).trans ?_
        rw [hobs, Nat.zero_add]
        refine (hseq _ _).trans ?_
        rw [hobs, hrst])).trans (by omega))).trans (by omega))).trans (by omega)

/-! ## Operational properties of one round -/

attribute [local irreducible] distributedRoundProgram distributedRoundProgramRaw

theorem distributedRoundNative_placed (read : ConstantBit 512 → Bool) :
    (distributedRoundNative read).Placed distributedQpus := by
  rw [← distributedRoundProgram_instantiate 0 read Fin.elim0]
  exact DistributedStraight.instantiate_placed (distributedRoundProgram 0)
    read Fin.elim0 (distributedRoundProgram_placed 0)

theorem distributedRoundNative_wires_subset (read : ConstantBit 512 → Bool) :
    (distributedRoundNative read).wires ⊆ allDistributedWires := by
  rw [← distributedQpus_flatten]
  exact (distributedRoundNative_placed read).wires_subset

theorem distributedRoundNative_total (read : ConstantBit 512 → Bool) :
    (distributedRoundNative read).run.bornMass (ket zeroBasisState) = 1 := by
  rw [DistributedCircuit.run_preservesBornMass _
    ((distributedRoundNative_placed read).wellFormed distributedQpus_nodup),
    normSq_ket]

private theorem gateNative_history_length {n : Nat} (read : ConstantBit n → Bool)
    (gs : List (TemplateGate n)) (b : InstrumentBranch)
    (hb : b ∈ (gateNative read gs).run) : b.history.length = 0 := by
  induction gs generalizing b with
  | nil =>
    simp [gateNative, AdaptiveCircuit.run] at hb
    subst hb
    rfl
  | cons g gs ih =>
    simp only [gateNative, AdaptiveCircuit.run, List.mem_map] at hb
    obtain ⟨next, hnext, rfl⟩ := hb
    exact ih next hnext

theorem distributedRoundNative_history_length (read : ConstantBit 512 → Bool)
    (b : InstrumentBranch) (hb : b ∈ (distributedRoundNative read).run) :
    b.history.length = 209700 := by
  have hseq : ∀ {I J : Instrument} {k l : Nat},
      (∀ x ∈ I, x.history.length = k) → (∀ y ∈ J, y.history.length = l) →
      ∀ z ∈ Instrument.seq I J, z.history.length = k + l := by
    intro I J k l hI hJ z hz
    obtain ⟨x, hx, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    simp [InstrumentBranch.seq, hI x hx, hJ y hy]
  have hba : bitcoinAReg.length = 256 := by simp [bitcoinAReg]
  have hbb : bitcoinBReg.length = 256 := by simp [bitcoinBReg]
  have hzip1 : (remoteAReg.zip bitcoinAReg).length = 256 := by simp [hba, remoteAReg_length]
  have hzip2 : (remoteBReg.zip bitcoinBReg).length = 256 := by simp [hbb, remoteBReg_length]
  have hzip3 : (bitcoinAReg.zip remoteAReg).length = 256 := by simp [hba, remoteAReg_length]
  have hzip4 : (bitcoinBReg.zip remoteBReg).length = 256 := by simp [hbb, remoteBReg_length]
  have hall : allDistributedWires.length = 207140 := by simp [allDistributedWires]
  unfold distributedRoundNative at hb
  simp only [DistributedCircuit.run_seq, DistributedCircuit.run_ofAdaptive] at hb
  have hlen :=
    hseq (fun x hx => gateNative_history_length read remoteHadamardAGates x hx)
    (hseq (fun x hx => gateNative_history_length read remoteHadamardBGates x hx)
    (hseq (fun x hx => teleportRegNative_history_length comm1 _ x hx)
    (hseq (fun x hx => teleportRegNative_history_length comm2 _ x hx)
    (hseq (fun x hx => gateNative_history_length read oracleGates x hx)
    (hseq (fun x hx => teleportRegNative_history_length comm0 _ x hx)
    (hseq (fun x hx => teleportRegNative_history_length comm0 _ x hx)
    (hseq (fun x hx => gateNative_history_length read remoteIqftAGates x hx)
    (hseq (fun x hx => gateNative_history_length read remoteIqftBGates x hx)
    (hseq (fun x hx => zObserve_history_length remoteAReg x hx)
    (hseq (fun x hx => zObserve_history_length remoteBReg x hx)
          (fun x hx => by rw [resetNative_run] at hx; exact resetAll_history_length _ x hx)))))))))))
    b hb
  rw [hzip1, hzip2, hzip3, hzip4, remoteAReg_length, remoteBReg_length, hall] at hlen
  omega

theorem distributedRoundNative_zero (read : ConstantBit 512 → Bool)
    (b : InstrumentBranch) (hb : b ∈ (distributedRoundNative read).run) :
    b.kraus (ket zeroBasisState) =
      (b.kraus (ket zeroBasisState)) zeroBasisState • ket zeroBasisState := by
  have hseq_last : ∀ (c : DistributedCircuit) (d : AdaptiveCircuit) (x : InstrumentBranch),
      x ∈ (c.seq (DistributedCircuit.ofAdaptive d)).run →
      ∃ before ∈ c.run, ∃ after ∈ d.run, x = before.seq after := by
    intro c d x hx
    rw [DistributedCircuit.run_seq, DistributedCircuit.run_ofAdaptive] at hx
    obtain ⟨before, hbefore, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨after, hafter, rfl⟩ := List.mem_map.mp hx
    exact ⟨before, hbefore, after, hafter, rfl⟩
  have hseq_assoc : ∀ (a b c : DistributedCircuit),
      ((a.seq b).seq c).run = (a.seq (b.seq c)).run := by
    intro a b c
    simp only [DistributedCircuit.run_seq, Instrument.seq, List.flatMap_assoc]
    apply List.flatMap_congr
    intro x _
    rw [List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro y _
    rw [List.map_map]
    apply List.map_congr_left
    intro z _
    simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]
  have hclean : SupportedOn (Clean allDistributedWires) (b.kraus (ket zeroBasisState)) := by
    have hsplit : ∀ (c : DistributedCircuit) (x : InstrumentBranch),
        x ∈ (c.seq (DistributedCircuit.ofAdaptive (resetNative allDistributedWires))).run →
        SupportedOn (Clean allDistributedWires) (x.kraus (ket zeroBasisState)) := by
      intro c x hx
      obtain ⟨before, _, after, hafter, rfl⟩ := hseq_last c _ x hx
      rw [resetNative_run] at hafter
      exact resetAll_clean allDistributedWires
        (distributedQpus_flatten ▸ distributedQpus_nodup) after hafter
        (before.kraus (ket zeroBasisState))
    have hrun_eq : (distributedRoundNative read).run =
        ((((((((((((DistributedCircuit.ofAdaptive (gateNative read remoteHadamardAGates)).seq
          (DistributedCircuit.ofAdaptive (gateNative read remoteHadamardBGates))).seq
          (teleportRegNative comm1 (remoteAReg.zip bitcoinAReg))).seq
          (teleportRegNative comm2 (remoteBReg.zip bitcoinBReg))).seq
          (DistributedCircuit.ofAdaptive (gateNative read oracleGates))).seq
          (teleportRegNative comm0 (bitcoinAReg.zip remoteAReg))).seq
          (teleportRegNative comm0 (bitcoinBReg.zip remoteBReg))).seq
          (DistributedCircuit.ofAdaptive (gateNative read remoteIqftAGates))).seq
          (DistributedCircuit.ofAdaptive (gateNative read remoteIqftBGates))).seq
          (DistributedCircuit.ofAdaptive (zObserve remoteAReg))).seq
          (DistributedCircuit.ofAdaptive (zObserve remoteBReg))).seq
          (DistributedCircuit.ofAdaptive (resetNative allDistributedWires))).run := by
      unfold distributedRoundNative
      simp only [hseq_assoc]
    rw [hrun_eq] at hb
    exact hsplit _ b hb
  have hs : SupportedOn (fun s => s = zeroBasisState) (b.kraus (ket zeroBasisState)) := by
    intro s hs
    funext w
    by_cases hw : w ∈ allDistributedWires
    · exact hclean s hs w hw
    · exact DistributedCircuit.branch_frame (distributedRoundNative read) w false
        (fun h => hw (distributedRoundNative_wires_subset read h)) b hb (ket zeroBasisState)
        (supportedOn_ket _ _ rfl) s hs
  ext s
  by_cases he : s = zeroBasisState
  · subst s; simp [ket]
  · have hz : (b.kraus (ket zeroBasisState)) s = 0 := by
      by_contra h
      exact he (hs s h)
    rw [hz]
    simp [ket_ne (Ne.symm he)]

/-! ## Semantic equivalence with single-QPU Shor -/

private theorem support_add' {V : BasisState → Prop} {ψ φ : State}
    (hψ : SupportedOn V ψ) (hφ : SupportedOn V φ) : SupportedOn V (ψ + φ) := by
  intro s hs
  by_cases h : ψ s = 0
  · exact hφ s (by simpa [h] using hs)
  · exact hψ s h

private theorem support_smul' {V : BasisState → Prop} {ψ : State} (c : ℂ)
    (hψ : SupportedOn V ψ) : SupportedOn V (c • ψ) := by
  intro s hs
  apply hψ s
  intro h
  exact hs (by simp [h])

private theorem support_linear' (V : BasisState → Prop) (L : State →ₗ[ℂ] State)
    (hL : ∀ s, V s → SupportedOn V (L (ket s))) (ψ : State)
    (hψ : SupportedOn V ψ) : SupportedOn V (L ψ) := by
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hvs : V s := hψ s (by simp [hz, hc])
    have hvψ : SupportedOn V ψ := by
      intro u hu
      apply hψ u
      by_cases he : u = s
      · subst u; exact (hu hz).elim
      · simpa [he] using hu
    have he : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [map_add, he, map_smul]
    exact support_add' (support_smul' c (hL s hvs)) (ih hvψ)

private theorem gate_preserves_wire (g : Gate) (w : Wire) (v : Bool) (hw : w ∉ gateWires g)
    (ψ : State) (hψ : SupportedOn (fun s => s w = v) ψ) :
    SupportedOn (fun s => s w = v) (applyGate g ψ) := by
  apply support_linear' _ _ ?_ ψ hψ
  intro s hs
  have hup (t : Wire) (h : w ≠ t) (b : Bool) :
      SupportedOn (fun s => s w = v) (ket (s[t ↦ b])) :=
    supportedOn_ket _ _ (by simpa [upd, h] using hs)
  rw [applyGate_ket]
  cases g with
  | X t => exact hup t (by simpa [gateWires] using hw) _
  | H t =>
    have h : w ≠ t := by simpa [gateWires] using hw
    exact support_add' (support_smul' _ (hup t h _)) (support_smul' _ (hup t h _))
  | CX c t => exact hup t (by simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw; exact hw.2) _
  | CCX a b t => exact hup t (by simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw; exact hw.2.2) _
  | P dir k t => exact support_smul' _ (supportedOn_ket _ _ hs)

private theorem circuit_preserves_wire (c : Circuit) (w : Wire) (v : Bool)
    (hw : w ∉ circuitWires c) (ψ : State) (hψ : SupportedOn (fun s => s w = v) ψ) :
    SupportedOn (fun s => s w = v) (Quantum.run c ψ) := by
  induction c generalizing ψ with
  | nil => exact hψ
  | cons g c ih =>
    have h : w ∉ gateWires g ∧ w ∉ circuitWires c := by
      simpa only [circuitWires, List.flatMap_cons, List.mem_append, not_or] using hw
    exact ih h.2 _ (gate_preserves_wire g w v h.1 ψ hψ)

private theorem run_cPhase_adjoint_ket (k : Nat) (c t anc : Wire) (s : BasisState)
    (hca : c ≠ anc) (hta : t ≠ anc) (hanc : s anc = false) :
    Quantum.run (Circuit.adjoint (cPhase k c t anc)) (ket s) =
      (if s c && s t then phaseCoeff .inverse k else 1) • ket s := by
  let bit : Bool := s c && s t
  let s₁ : BasisState := s[anc ↦ bit]
  have h1 : applyGate (.CCX c t anc) (ket s) = ket s₁ := by
    rw [applyGate_CCX_ket]
    have hx : Bool.xor (s anc) (s c && s t) = bit := by simp [hanc, bit]
    rw [hx]
  have hs₁anc : s₁ anc = bit := by simp [s₁]
  have hs₁c : s₁ c = s c := by simp [s₁, upd, hca]
  have hs₁t : s₁ t = s t := by simp [s₁, upd, hta]
  have h2 : applyGate (.P .inverse k anc) (ket s₁) =
      (if bit then phaseCoeff .inverse k else 1) • ket s₁ := by
    rw [applyGate_P_ket, hs₁anc]
  have hxor : Bool.xor (s₁ anc) (s₁ c && s₁ t) = false := by
    rw [hs₁anc, hs₁c, hs₁t]; simp [bit]
  have hrestore : s₁[anc ↦ false] = s := by
    funext i
    by_cases hi : i = anc
    · subst i; simp [s₁, hanc]
    · simp [s₁, upd, hi]
  have h3 : applyGate (.CCX c t anc) (ket s₁) = ket s := by
    rw [applyGate_CCX_ket, hxor, hrestore]
  simp only [cPhase, Circuit.adjoint, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, Gate.adjoint,
    PhaseDir.adjoint, Quantum.run_cons, Quantum.run_nil]
  rw [h1, h2, applyGate_smul, h3]

private theorem qftPhaseLayer_adjoint_preserves_ancilla (target anc : Wire) (cs : List Wire)
    (k : Nat) (ht : target ≠ anc) (hcs : anc ∉ cs) (ψ : State)
    (hψ : SupportedOn (fun s => s anc = false) ψ) :
    SupportedOn (fun s => s anc = false)
      (Quantum.run (Circuit.adjoint (qftPhaseLayer target anc cs k)) ψ) := by
  induction cs generalizing k ψ with
  | nil => simpa [qftPhaseLayer] using hψ
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at hcs
    rw [qftPhaseLayer, circuit_adjoint_append, Quantum.run_append]
    apply support_linear' _ _ ?_ _ (ih (k + 1) hcs.2 ψ hψ)
    intro s hs
    rw [run_cPhase_adjoint_ket k c target anc s (Ne.symm hcs.1) ht hs]
    exact support_smul' _ (supportedOn_ket _ _ hs)

private theorem qftCoreMSB_adjoint_preserves_ancilla (anc : Wire) (qs : List Wire)
    (hanc : anc ∉ qs) (ψ : State) (hψ : SupportedOn (fun s => s anc = false) ψ) :
    SupportedOn (fun s => s anc = false)
      (Quantum.run (Circuit.adjoint (qftCoreMSB anc qs)) ψ) := by
  induction qs generalizing ψ with
  | nil => simpa [qftCoreMSB] using hψ
  | cons target rest ih =>
    simp only [List.mem_cons, not_or] at hanc
    rw [qftCoreMSB, circuit_adjoint_append, circuit_adjoint_append, Quantum.run_append, Quantum.run_append]
    have h1 := ih hanc.2 ψ hψ
    have h2 := qftPhaseLayer_adjoint_preserves_ancilla target anc rest 2 (Ne.symm hanc.1) hanc.2 _ h1
    apply circuit_preserves_wire _ anc false _ _ h2
    simp [Circuit.adjoint, circuitWires, gateWires, hanc.1]

/-- Inverse QFT preserves a clean `|0⟩` ancilla on arbitrary input states. -/
theorem iqft_preserves_ancilla_false (r : List Wire) (anc : Wire) (hanc : anc ∉ r)
    (ψ : State) (hψ : SupportedOn (fun s => s anc = false) ψ) :
    SupportedOn (fun s => s anc = false) (Quantum.run (iqft r anc) ψ) := by
  rw [iqft, qft, circuit_adjoint_append, Quantum.run_append]
  have hbr : anc ∉ circuitWires (Circuit.adjoint (bitReverse r)) := by
    intro hmem
    have huses := (ModAddSupport.circuitUsesOnly_iff_support r (Circuit.adjoint (bitReverse r))).mp
      (by
        intro g hg
        simp only [Circuit.adjoint, List.mem_map, List.mem_reverse] at hg
        obtain ⟨a, ha, rfl⟩ := hg
        have ha' : a.UsesOnly r := by
          simp only [bitReverse, List.mem_flatMap] at ha
          obtain ⟨pair, hp, ha⟩ := ha
          have hpair := List.of_mem_zip (List.mem_of_mem_take hp)
          have h1 : pair.1 ∈ r := hpair.1
          have h2 : pair.2 ∈ r := by simpa using hpair.2
          simp only [swap, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl <;> simp [Gate.UsesOnly, h1, h2]
        cases a <;> simpa [Gate.UsesOnly] using ha')
      anc hmem
    exact hanc huses
  have h1 := circuit_preserves_wire _ anc false hbr ψ hψ
  exact qftCoreMSB_adjoint_preserves_ancilla anc r.reverse (by simpa using hanc) _ h1

private theorem relabelGate_adjoint (e : Wire ≃ Wire) (g : Gate) :
    Distributed.relabelGate e g.adjoint = (Distributed.relabelGate e g).adjoint := by
  cases g <;> rfl

private theorem relabelCircuit_append (e : Wire ≃ Wire) (c₁ c₂ : Circuit) :
    Distributed.relabelCircuit e (c₁ ++ c₂) =
      Distributed.relabelCircuit e c₁ ++ Distributed.relabelCircuit e c₂ := by
  simp [Distributed.relabelCircuit]

private theorem relabelCircuit_adjoint (e : Wire ≃ Wire) (c : Circuit) :
    Distributed.relabelCircuit e (Circuit.adjoint c) =
      Circuit.adjoint (Distributed.relabelCircuit e c) := by
  simp only [Distributed.relabelCircuit, Circuit.adjoint, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  exact relabelGate_adjoint e g

private theorem relabelCircuit_hadamards (e : Wire ≃ Wire) (ws : List Wire) :
    Distributed.relabelCircuit e (PhaseEstimation.hadamards ws) =
      PhaseEstimation.hadamards (ws.map e) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [PhaseEstimation.hadamards, List.map_cons, Distributed.relabelCircuit] at ih ⊢
    exact congrArg (Gate.H (e w) :: ·) ih

private theorem relabelCircuit_iqft (e : Wire ≃ Wire) (r : List Wire) (anc : Wire) :
    Distributed.relabelCircuit e (iqft r anc) = iqft (r.map e) (e anc) := by
  have hcPhase : ∀ k c t, Distributed.relabelCircuit e (cPhase k c t anc) =
      cPhase k (e c) (e t) (e anc) := fun _ _ _ => rfl
  have hlayer : ∀ target cs k,
      Distributed.relabelCircuit e (qftPhaseLayer target anc cs k) =
        qftPhaseLayer (e target) (e anc) (cs.map e) k := by
    intro target cs
    induction cs with
    | nil => intro k; rfl
    | cons c cs ih =>
      intro k
      simp only [qftPhaseLayer, relabelCircuit_append, hcPhase, ih, List.map_cons]
  have hcore : ∀ qs,
      Distributed.relabelCircuit e (qftCoreMSB anc qs) =
        qftCoreMSB (e anc) (qs.map e) := by
    intro qs
    induction qs with
    | nil => rfl
    | cons t rest ih =>
      simp only [qftCoreMSB, relabelCircuit_append, hlayer, ih, List.map_cons]
      rfl
  have hbr : Distributed.relabelCircuit e (bitReverse r) = bitReverse (r.map e) := by
    simp only [bitReverse, Distributed.relabelCircuit, List.map_flatMap, List.length_map]
    have hzip : ((r.map e).zip (r.map e).reverse) =
        (r.zip r.reverse).map (fun p => (e p.1, e p.2)) := by
      rw [← List.map_reverse]
      generalize r.reverse = r'
      induction r generalizing r' with
      | nil => cases r' <;> rfl
      | cons a as ih =>
        cases r' with
        | nil => rfl
        | cons b bs => simp [ih]
    rw [hzip, ← List.map_take, List.flatMap_map]
    rfl
  rw [iqft, relabelCircuit_adjoint, qft, relabelCircuit_append, qftCore, hcore,
    List.map_reverse, hbr]
  rfl

private theorem gateNative_run_eq {n : Nat} (read : ConstantBit n → Bool)
    (gs : List (TemplateGate n)) :
    (gateNative read gs).run =
      [{ history := [], kraus := Quantum.run (gs.flatMap (TemplateGate.instantiate read)) }] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [gateNative, AdaptiveCircuit.run, ih, List.map_cons, List.map_nil,
      List.flatMap_cons, run_append_map]
    rfl

private theorem zObserve_seq_append (xs ys : List Wire) :
    (zObserve xs).seq (zObserve ys) = zObserve (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [zObserve, AdaptiveCircuit.seq, List.cons_append, ih]

private theorem bornMass_seq_gateNative {n : Nat} (read : ConstantBit n → Bool)
    (gs : List (TemplateGate n)) (rest : DistributedCircuit)
    (p : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      (((DistributedCircuit.ofAdaptive (gateNative read gs)).seq rest).run.filter
        (fun b => p b.history)) ψ =
      Instrument.bornMass (rest.run.filter (fun b => p b.history))
        (Quantum.run (gs.flatMap (TemplateGate.instantiate read)) ψ) := by
  rw [DistributedCircuit.run_seq, DistributedCircuit.run_ofAdaptive, gateNative_run_eq]
  simp only [Instrument.seq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.filter_map, Instrument.bornMass, List.map_map, Function.comp_def,
    InstrumentBranch.seq, List.nil_append, LinearMap.comp_apply]

private theorem map_fst_zip_eq {α β : Type*} (xs : List α) (ys : List β)
    (h : xs.length = ys.length) : (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih ys h]

private theorem map_snd_zip_eq {α β : Type*} (xs : List α) (ys : List β)
    (h : xs.length = ys.length) : (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih ys h]

private theorem teleportRegNative_seq_bornMass_drop (comm : Wire) (pairs : List (Wire × Wire))
    (rest : DistributedCircuit) (k : Nat) (ev : List Bool → Bool)
    (hnd : (comm :: (pairs.map Prod.fst ++ pairs.map Prod.snd)).Nodup)
    (ψ : State)
    (hcomm : ∀ st, ψ st ≠ 0 → st comm = false)
    (hdst : ∀ p ∈ pairs, ∀ st, ψ st ≠ 0 → st p.2 = false) :
    Instrument.bornMass
      (((teleportRegNative comm pairs).seq rest).run.filter
        (fun b => ev (b.history.drop (2 * pairs.length + k)))) ψ =
      Instrument.bornMass (rest.run.filter (fun b => ev (b.history.drop k)))
        (Distributed.relabelState (swapPairsEquiv pairs) ψ) := by
  rw [DistributedCircuit.run_seq, teleportRegNative_run]
  exact teleportRegCircuit_run_seq_bornMass comm pairs hnd ψ hcomm hdst rest.run
    (fun b => ev (b.history.drop (2 * pairs.length + k)))
    (fun b => ev (b.history.drop k))
    (fun b1 hb1 b2 _ => by
      have hlen := teleportRegCircuit_history_length comm pairs b1 hb1
      simp only [InstrumentBranch.seq, List.drop_append, hlen, Nat.add_sub_cancel_left]
      have hsub : b1.history.length ≤ 2 * pairs.length + k := by omega
      simp [List.drop_eq_nil_of_le hsub])

private theorem relabelState_apply_eq (e : Wire ≃ Wire) (φ : State) (u : BasisState) :
    (Distributed.relabelState e φ) u = φ (Distributed.relabelBasis e.symm u) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single t d =>
    have ht : Finsupp.single t d = d • ket t := by ext v; simp [ket]
    rw [ht, map_smul, Distributed.relabelState_ket]
    by_cases htu : Distributed.relabelBasis e t = u
    · subst htu
      have hinv : Distributed.relabelBasis e.symm (Distributed.relabelBasis e t) = t := by
        funext w; simp [Distributed.relabelBasis]
      rw [hinv]; simp [ket]
    · have hinv : t ≠ Distributed.relabelBasis e.symm u := by
        intro h; apply htu; rw [h]; funext w; simp [Distributed.relabelBasis]
      simp [ket_ne htu, ket_ne hinv]

private theorem basisMass_relabelState (e : Wire ≃ Wire) (P : BasisState → Bool) (ψ : State) :
    basisMass P (Distributed.relabelState e ψ) =
      basisMass (fun s => P (Distributed.relabelBasis e s)) ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp [basisMass]
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hsingle : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    have hadd_bm : ∀ (Q : BasisState → Bool) (u : BasisState) (a : ℂ) (φ : State),
        φ u = 0 →
        basisMass Q (Finsupp.single u a + φ) =
          (if Q u then Complex.normSq a else 0) + basisMass Q φ := by
      intro Q u a φ hφ
      unfold basisMass Finsupp.sum
      by_cases ha : a = 0
      · subst ha; simp
      · have hsup : (Finsupp.single u a + φ).support = insert u φ.support := by
          ext x
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
          by_cases hxu : u = x
          · subst hxu; simp [hφ, ha]
          · simp [Ne.symm hxu]
        have hu : u ∉ φ.support := by simp [Finsupp.mem_support_iff, hφ]
        rw [hsup, Finset.sum_insert hu]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hφ, add_zero]
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        have hne : u ≠ x := fun h => hu (h ▸ hx)
        rw [Finsupp.single_eq_of_ne hne.symm, zero_add]
    have hrel_zero : (Distributed.relabelState e ψ) (Distributed.relabelBasis e s) = 0 := by
      rw [relabelState_apply_eq]
      have hinv : Distributed.relabelBasis e.symm (Distributed.relabelBasis e s) = s := by
        funext w; simp [Distributed.relabelBasis]
      rw [hinv, hz]
    rw [map_add, hsingle, map_smul, Distributed.relabelState_ket,
      show c • ket (Distributed.relabelBasis e s) = Finsupp.single (Distributed.relabelBasis e s) c by
        ext u; simp [ket],
      hadd_bm _ _ _ _ hrel_zero, ← hsingle, hadd_bm _ _ _ _ hz, ih]

private theorem swapPairsEquiv_fix (ps : List (Wire × Wire)) (w : Wire)
    (hw : ∀ p ∈ ps, w ≠ p.1 ∧ w ≠ p.2) : swapPairsEquiv ps w = w := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    have hq := hw q List.mem_cons_self
    simp only [swapPairsEquiv, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hq.1 hq.2]
    exact ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))

private theorem swapPairsEquiv_map_left (xs ys : List Wire)
    (hlen : xs.length = ys.length) (hnd : (xs ++ ys).Nodup) :
    xs.map (swapPairsEquiv (xs.zip ys)) = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hy_rest : ∀ p ∈ xs.zip ys, y ≠ p.1 ∧ y ≠ p.2 := by
        intro p hp
        have hmem := List.of_mem_zip hp
        have h2 := (List.nodup_cons.mp hnd).2
        have hnd2 := List.nodup_append.mp h2
        have hy_xs : y ∉ xs := fun h => hnd2.2.2 y h y List.mem_cons_self rfl
        have hy_ys : y ∉ ys := (List.nodup_cons.mp hnd2.2.1).1
        exact ⟨fun h => hy_xs (h ▸ hmem.1), fun h => hy_ys (h ▸ hmem.2)⟩
      have hnd_rest : (xs ++ ys).Nodup := by
        have h2 := (List.nodup_cons.mp hnd).2
        have hsub : (xs ++ ys).Sublist (xs ++ y :: ys) :=
          (List.Sublist.refl xs).append (List.sublist_cons_self y ys)
        exact h2.sublist hsub
      simp only [List.zip_cons_cons, List.map_cons, swapPairsEquiv, Equiv.trans_apply,
        Equiv.swap_apply_left, swapPairsEquiv_fix (xs.zip ys) y hy_rest]
      congr 1
      have hmap : xs.map (⇑((Equiv.swap x y).trans (swapPairsEquiv (xs.zip ys)))) =
          xs.map (swapPairsEquiv (xs.zip ys)) := by
        apply List.map_congr_left
        intro w hw
        have hwx : w ≠ x := fun h => (List.nodup_cons.mp hnd).1 (by simp [h ▸ hw])
        have hwy : w ≠ y := by
          have h2 := (List.nodup_cons.mp hnd).2
          exact fun h => (List.nodup_append.mp h2).2.2 w hw y List.mem_cons_self h
        simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hwx hwy]
      rw [hmap, ih ys hlen hnd_rest]

private theorem iqft_relabel_step (σ : Wire ≃ Wire) (r r' : List Wire)
    (anc anc' : Wire) (ψ : State)
    (hr : r.map σ = r')
    (hanc_not_r : anc ∉ r)
    (hanc'_not_r : anc' ∉ r)
    (hanc_ne_anc' : anc ≠ anc')
    (hanc_not_r' : anc ∉ r')
    (hanc'_not_r' : anc' ∉ r')
    (hfix_anc : σ anc = anc)
    (hfix_anc' : σ anc' = anc')
    (hψ_anc : ∀ s, ψ s ≠ 0 → s anc = false)
    (hψ_anc' : ∀ s, ψ s ≠ 0 → s anc' = false) :
    Quantum.run (iqft r' anc') (Distributed.relabelState σ ψ) =
      Distributed.relabelState σ (Quantum.run (iqft r anc) ψ) := by
  have hsymm_anc : σ.symm anc = anc := by
    apply σ.injective; rw [Equiv.apply_symm_apply, hfix_anc]
  have hsymm_anc' : σ.symm anc' = anc' := by
    apply σ.injective; rw [Equiv.apply_symm_apply, hfix_anc']
  let sw : Wire ≃ Wire := Equiv.swap anc anc'
  let e : Wire ≃ Wire := σ.trans sw
  have he_r : r.map e = r' := by
    have hcoe : (⇑e : Wire → Wire) = ⇑sw ∘ ⇑σ := Equiv.coe_trans σ sw
    rw [hcoe, ← List.map_map, hr]
    conv_rhs => rw [← List.map_id r']
    apply List.map_congr_left
    intro w hw
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hanc_not_r' (h ▸ hw)) (fun h => hanc'_not_r' (h ▸ hw))
  have he_anc : e anc = anc' :=
    (Equiv.trans_apply σ sw anc).trans (by rw [hfix_anc]; exact Equiv.swap_apply_left anc anc')
  have hswap_in : Distributed.relabelState sw (Distributed.relabelState σ ψ) =
      Distributed.relabelState σ ψ := by
    apply Distributed.relabelState_swap_eq_of_clean
    · exact Distributed.relabelState_clean σ anc ψ (by rw [hsymm_anc]; exact hψ_anc)
    · exact Distributed.relabelState_clean σ anc' ψ (by rw [hsymm_anc']; exact hψ_anc')
  have hmid_anc : ∀ s, Quantum.run (iqft r anc) ψ s ≠ 0 → s anc = false :=
    iqft_preserves_ancilla_false r anc hanc_not_r ψ hψ_anc
  have hmid_anc' : ∀ s, Quantum.run (iqft r anc) ψ s ≠ 0 → s anc' = false := by
    apply circuit_preserves_wire (iqft r anc) anc' false _ ψ hψ_anc'
    intro hm
    have hu := (ModAddSupport.circuitUsesOnly_iff_support _ _).mp (iqft_usesOnly r anc) anc' hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | hu
    · exact hanc'_not_r hu
    · exact hanc_ne_anc' hu.symm
  have hswap_out : Distributed.relabelState sw (Distributed.relabelState σ (Quantum.run (iqft r anc) ψ)) =
      Distributed.relabelState σ (Quantum.run (iqft r anc) ψ) := by
    apply Distributed.relabelState_swap_eq_of_clean
    · exact Distributed.relabelState_clean σ anc _ (by rw [hsymm_anc]; exact hmid_anc)
    · exact Distributed.relabelState_clean σ anc' _ (by rw [hsymm_anc']; exact hmid_anc')
  calc
    Quantum.run (iqft r' anc') (Distributed.relabelState σ ψ)
        = Quantum.run (iqft (r.map e) (e anc)) (Distributed.relabelState sw (Distributed.relabelState σ ψ)) := by
          rw [he_r, he_anc, hswap_in]
    _ = Quantum.run (Distributed.relabelCircuit e (iqft r anc)) (Distributed.relabelState e ψ) := by
          rw [relabelCircuit_iqft, Distributed.relabelState_comp]
    _ = Distributed.relabelState e (Quantum.run (iqft r anc) ψ) :=
          Distributed.run_relabelCircuit e (iqft r anc) ψ
    _ = Distributed.relabelState sw (Distributed.relabelState σ (Quantum.run (iqft r anc) ψ)) :=
          (Distributed.relabelState_comp sw σ _).symm
    _ = Distributed.relabelState σ (Quantum.run (iqft r anc) ψ) := hswap_out

private theorem iqft_relabel_pair (σ : Wire ≃ Wire) (rA rA' rB rB' : List Wire)
    (anc ancA' ancB' : Wire) (ψ : State)
    (hrA : rA.map σ = rA') (hrB : rB.map σ = rB')
    (hanc_not_rA : anc ∉ rA) (hancA'_not_rA : ancA' ∉ rA) (hancB'_not_rA : ancB' ∉ rA)
    (hanc_not_rB : anc ∉ rB) (hancB'_not_rB : ancB' ∉ rB)
    (hanc_ne_A' : anc ≠ ancA') (hanc_ne_B' : anc ≠ ancB')
    (hanc_not_rA' : anc ∉ rA') (hancA'_not_rA' : ancA' ∉ rA')
    (hanc_not_rB' : anc ∉ rB') (hancB'_not_rB' : ancB' ∉ rB')
    (hfix_anc : σ anc = anc) (hfix_A' : σ ancA' = ancA') (hfix_B' : σ ancB' = ancB')
    (hψ_anc : ∀ s, ψ s ≠ 0 → s anc = false)
    (hψ_A' : ∀ s, ψ s ≠ 0 → s ancA' = false)
    (hψ_B' : ∀ s, ψ s ≠ 0 → s ancB' = false) :
    Quantum.run (iqft rB' ancB') (Quantum.run (iqft rA' ancA') (Distributed.relabelState σ ψ)) =
      Distributed.relabelState σ (Quantum.run (iqft rB anc) (Quantum.run (iqft rA anc) ψ)) := by
  have hstepA := iqft_relabel_step σ rA rA' anc ancA' ψ hrA hanc_not_rA hancA'_not_rA
    hanc_ne_A' hanc_not_rA' hancA'_not_rA' hfix_anc hfix_A' hψ_anc hψ_A'
  have hmid_anc : ∀ s, Quantum.run (iqft rA anc) ψ s ≠ 0 → s anc = false :=
    iqft_preserves_ancilla_false rA anc hanc_not_rA ψ hψ_anc
  have hmid_B' : ∀ s, Quantum.run (iqft rA anc) ψ s ≠ 0 → s ancB' = false := by
    apply circuit_preserves_wire (iqft rA anc) ancB' false _ ψ hψ_B'
    intro hm
    have hu := (ModAddSupport.circuitUsesOnly_iff_support _ _).mp (iqft_usesOnly rA anc) ancB' hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | hu
    · exact hancB'_not_rA hu
    · exact hanc_ne_B' hu.symm
  have hstepB := iqft_relabel_step σ rB rB' anc ancB' (Quantum.run (iqft rA anc) ψ) hrB
    hanc_not_rB hancB'_not_rB hanc_ne_B' hanc_not_rB' hancB'_not_rB' hfix_anc hfix_B'
    hmid_anc hmid_B'
  rw [hstepA, hstepB]

private theorem orderFinding_apply (a b : List Wire) (anc : Wire)
    (oracle : State →ₗ[ℂ] State) (ψ : State) :
    Quantum.OrderFinding.orderFinding a b anc oracle ψ =
      Quantum.run (iqft b anc) (Quantum.run (iqft a anc)
        (oracle (Quantum.run (PhaseEstimation.hadamards (a ++ b)) ψ))) := rfl

private theorem ecdlpTrial_run_split (a b pt : List Wire) (ws anc : Wire) (Q : Point) (ψ4 : State)
    (hψ4 : Quantum.run (ecdlpOracle a b pt ws G Q)
      (Quantum.run (PhaseEstimation.hadamards (a ++ b)) (ket zeroBasisState)) = ψ4) :
    Quantum.run (ecdlpTrial a b pt ws anc Q) (ket zeroBasisState) =
      Quantum.run (iqft b anc) (Quantum.run (iqft a anc) ψ4) := by
  rw [ecdlpTrial_run, orderFinding_apply, hψ4]

private theorem distributedRoundNative_stage7_9 (Q : Point) (d : Nat)
    (read : ConstantBit 512 → Bool)
    (σ' : Wire ≃ Wire) (ψ4 : State)
    (hψ4_eq : Quantum.run (ecdlpOracle bitcoinAReg bitcoinBReg bitcoinPointReg bitcoinWorkStart G Q)
        (Quantum.run (PhaseEstimation.hadamards (bitcoinAReg ++ bitcoinBReg)) (ket zeroBasisState)) = ψ4)
    (hψ4_clean : ∀ w, (w = comm0 ∨ 206624 ≤ w) → ∀ s, ψ4 s ≠ 0 → s w = false)
    (hσ'_bA : bitcoinAReg.map σ' = remoteAReg)
    (hσ'_bB : bitcoinBReg.map σ' = remoteBReg)
    (hσ'_fix : ∀ w, (w = bitcoinQFTAncilla ∨ w = remoteQFTAncA ∨ w = remoteQFTAncB) → σ' w = w) :
    Instrument.bornMass
      ((((DistributedCircuit.ofAdaptive (zObserve remoteAReg)).seq
        ((DistributedCircuit.ofAdaptive (zObserve remoteBReg)).seq
          (DistributedCircuit.ofAdaptive (resetNative allDistributedWires)))).run).filter
        (fun b => naiveEvent d (b.history.take 512)))
      (Quantum.run (iqft remoteBReg remoteQFTAncB)
        (Quantum.run (iqft remoteAReg remoteQFTAncA)
          (Distributed.relabelState σ' ψ4))) =
    recordMass (naiveObserved Q).run (naiveEvent d) (ket zeroBasisState) := by
  have _ := read
  have hstate_eq :
      Quantum.run (iqft remoteBReg remoteQFTAncB)
        (Quantum.run (iqft remoteAReg remoteQFTAncA)
          (Distributed.relabelState σ' ψ4)) =
      Distributed.relabelState σ'
        (Quantum.run (iqft bitcoinBReg bitcoinQFTAncilla)
          (Quantum.run (iqft bitcoinAReg bitcoinQFTAncilla) ψ4)) :=
    iqft_relabel_pair σ' bitcoinAReg remoteAReg bitcoinBReg remoteBReg
      bitcoinQFTAncilla remoteQFTAncA remoteQFTAncB ψ4
      hσ'_bA hσ'_bB
      (fun h => absurd ((mem_bitcoinAReg _).mp h) (by decide))
      (fun h => absurd ((mem_bitcoinAReg _).mp h) (by decide))
      (fun h => absurd ((mem_bitcoinAReg _).mp h) (by decide))
      (fun h => absurd ((mem_bitcoinBReg _).mp h).2 (by decide))
      (fun h => absurd ((mem_bitcoinBReg _).mp h).2 (by decide))
      (by decide) (by decide)
      (fun h => absurd ((mem_remoteAReg _).mp h).1 (by decide))
      (fun h => absurd ((mem_remoteAReg _).mp h).2 (by decide))
      (fun h => absurd ((mem_remoteBReg _).mp h).1 (by decide))
      (fun h => absurd ((mem_remoteBReg _).mp h).2 (by decide))
      (hσ'_fix _ (Or.inl rfl))
      (hσ'_fix _ (Or.inr (Or.inl rfl)))
      (hσ'_fix _ (Or.inr (Or.inr rfl)))
      (hψ4_clean _ (Or.inl rfl))
      (hψ4_clean _ (Or.inr (by decide)))
      (hψ4_clean _ (Or.inr (by decide)))
  refine (congrArg (Instrument.bornMass _) hstate_eq).trans ?_
  have hobs_run :
      ((DistributedCircuit.ofAdaptive (zObserve remoteAReg)).seq
        ((DistributedCircuit.ofAdaptive (zObserve remoteBReg)).seq
          (DistributedCircuit.ofAdaptive (resetNative allDistributedWires)))).run =
      Instrument.seq (zObserve (remoteAReg ++ remoteBReg)).run
        (resetAll allDistributedWires).run := by
    rw [DistributedCircuit.run_seq, DistributedCircuit.run_seq,
      DistributedCircuit.run_ofAdaptive, DistributedCircuit.run_ofAdaptive,
      DistributedCircuit.run_ofAdaptive, resetNative_run]
    rw [← zObserve_seq_append, AdaptiveCircuit.run_seq]
    simp only [Instrument.seq, List.flatMap_assoc]
    apply List.flatMap_congr
    intro x _
    rw [List.map_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro y _
    rw [List.map_map]
    apply List.map_congr_left
    intro z _
    simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]
  rw [hobs_run]
  rw [instrumentFilter_seq_first _ _ (fun b => naiveEvent d b.history) _ (by
    intro b hb c _
    have hbl : b.history.length = 512 := by
      rw [zObserve_history_length _ b hb, List.length_append,
        remoteAReg_length, remoteBReg_length]
    simp [InstrumentBranch.seq, ← hbl])]
  rw [instrumentMass_seq_preserving _ _ _ (resetAll_mass _), ← recordMass_filter,
    recordMass_zObserve, basisMass_relabelState]
  have hmap_eq : ∀ s : BasisState,
      (remoteAReg ++ remoteBReg).map (Distributed.relabelBasis σ' s) =
        (bitcoinAReg ++ bitcoinBReg).map s := by
    intro s
    rw [← hσ'_bA, ← hσ'_bB, ← List.map_append, List.map_map]
    apply List.map_congr_left
    intro w _
    simp [Distributed.relabelBasis]
  simp_rw [hmap_eq]
  have htrial_eq : Quantum.run (bitcoinECDLPSubmission.program Q) (ket zeroBasisState) =
      Quantum.run (iqft bitcoinBReg bitcoinQFTAncilla)
        (Quantum.run (iqft bitcoinAReg bitcoinQFTAncilla) ψ4) := by
    rw [naive_program_value]
    exact ecdlpTrial_run_split bitcoinAReg bitcoinBReg bitcoinPointReg bitcoinWorkStart
      bitcoinQFTAncilla Q ψ4 hψ4_eq
  rw [← recordMass_zObserve, naiveObserved, observedTrial_recordMass, htrial_eq]

attribute [local irreducible] iqft ecdlpOracle swapPairsEquiv

/-- Exact Born-mass equivalence between 1 round of 3-QPU distributed Shor and
single-QPU `naiveObserved Q`. -/
theorem distributedRoundNative_eventMass (Q : Point) (d : Nat) (hQ : Q = d • G) :
    Instrument.bornMass
      ((distributedRoundNative (readConstant naivePowerCoefficient Q)).run.filter
        (fun b => naiveEvent d ((b.history.drop 2048).take 512)))
      (ket zeroBasisState) =
    recordMass (naiveObserved Q).run (naiveEvent d) (ket zeroBasisState) := by
  have ho : order • Q = 0 := by rw [hQ]; exact dlogPoint_order d
  have hba : bitcoinAReg.length = 256 := by simp [bitcoinAReg]
  have hbb : bitcoinBReg.length = 256 := by simp [bitcoinBReg]
  have hzip1 : (remoteAReg.zip bitcoinAReg).length = 256 := by simp [hba, remoteAReg_length]
  have hzip2 : (remoteBReg.zip bitcoinBReg).length = 256 := by simp [hbb, remoteBReg_length]
  have hzip3 : (bitcoinAReg.zip remoteAReg).length = 256 := by simp [hba, remoteAReg_length]
  have hzip4 : (bitcoinBReg.zip remoteBReg).length = 256 := by simp [hbb, remoteBReg_length]
  have hzero : ∀ e : Wire ≃ Wire, Distributed.relabelBasis e zeroBasisState = zeroBasisState :=
    fun _ => rfl
  let read := readConstant naivePowerCoefficient Q
  let σA := swapPairsEquiv (remoteAReg.zip bitcoinAReg)
  let σB := swapPairsEquiv (remoteBReg.zip bitcoinBReg)
  let σA' := swapPairsEquiv (bitcoinAReg.zip remoteAReg)
  let σB' := swapPairsEquiv (bitcoinBReg.zip remoteBReg)
  have hnodup_rA_bA : (remoteAReg ++ bitcoinAReg).Nodup := by
    rw [List.nodup_append]
    refine ⟨remoteAReg_nodup, List.nodup_range', ?_⟩
    intro w hw v hv rfl
    have h1 := (mem_remoteAReg w).mp hw
    have h2 := (mem_bitcoinAReg w).mp hv
    exact absurd h2 (Nat.not_lt.mpr (Nat.le_trans (by decide) h1.1))
  have hnodup_rB_bB : (remoteBReg ++ bitcoinBReg).Nodup := by
    rw [List.nodup_append]
    refine ⟨remoteBReg_nodup, List.nodup_range', ?_⟩
    intro w hw v hv rfl
    have h1 := (mem_remoteBReg w).mp hw
    have h2 := (mem_bitcoinBReg w).mp hv
    exact absurd h2.2 (Nat.not_lt.mpr (Nat.le_trans (by decide) h1.1))
  have hnodup_bA_rA : (bitcoinAReg ++ remoteAReg).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range', remoteAReg_nodup, ?_⟩
    intro w hw v hv rfl
    have h1 := (mem_bitcoinAReg w).mp hw
    have h2 := (mem_remoteAReg w).mp hv
    exact absurd h1 (Nat.not_lt.mpr (Nat.le_trans (by decide) h2.1))
  have hnodup_bB_rB : (bitcoinBReg ++ remoteBReg).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range', remoteBReg_nodup, ?_⟩
    intro w hw v hv rfl
    have h1 := (mem_bitcoinBReg w).mp hw
    have h2 := (mem_remoteBReg w).mp hv
    exact absurd h1.2 (Nat.not_lt.mpr (Nat.le_trans (by decide) h2.1))
  have hnd1 : (comm1 :: ((remoteAReg.zip bitcoinAReg).map Prod.fst ++
      (remoteAReg.zip bitcoinAReg).map Prod.snd)).Nodup := by
    rw [map_fst_zip_eq _ _ (by simp [hba, remoteAReg_length]),
      map_snd_zip_eq _ _ (by simp [hba, remoteAReg_length])]
    refine List.nodup_cons.mpr ⟨?_, hnodup_rA_bA⟩
    simp only [List.mem_append, mem_remoteAReg, mem_bitcoinAReg]
    rintro (⟨_, h⟩ | h)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hnd2 : (comm2 :: ((remoteBReg.zip bitcoinBReg).map Prod.fst ++
      (remoteBReg.zip bitcoinBReg).map Prod.snd)).Nodup := by
    rw [map_fst_zip_eq _ _ (by simp [hbb, remoteBReg_length]),
      map_snd_zip_eq _ _ (by simp [hbb, remoteBReg_length])]
    refine List.nodup_cons.mpr ⟨?_, hnodup_rB_bB⟩
    simp only [List.mem_append, mem_remoteBReg, mem_bitcoinBReg]
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hnd3 : (comm0 :: ((bitcoinAReg.zip remoteAReg).map Prod.fst ++
      (bitcoinAReg.zip remoteAReg).map Prod.snd)).Nodup := by
    rw [map_fst_zip_eq _ _ (by simp [hba, remoteAReg_length]),
      map_snd_zip_eq _ _ (by simp [hba, remoteAReg_length])]
    refine List.nodup_cons.mpr ⟨?_, hnodup_bA_rA⟩
    simp only [List.mem_append, mem_bitcoinAReg, mem_remoteAReg]
    rintro (h | ⟨h, _⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hnd4 : (comm0 :: ((bitcoinBReg.zip remoteBReg).map Prod.fst ++
      (bitcoinBReg.zip remoteBReg).map Prod.snd)).Nodup := by
    rw [map_fst_zip_eq _ _ (by simp [hbb, remoteBReg_length]),
      map_snd_zip_eq _ _ (by simp [hbb, remoteBReg_length])]
    refine List.nodup_cons.mpr ⟨?_, hnodup_bB_rB⟩
    simp only [List.mem_append, mem_bitcoinBReg, mem_remoteBReg]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  -- Stage 1: peel off remote Hadamards on QPU 1 and QPU 2.
  unfold distributedRoundNative
  rw [bornMass_seq_gateNative (p := fun bits => naiveEvent d ((bits.drop 2048).take 512)),
    bornMass_seq_gateNative (p := fun bits => naiveEvent d ((bits.drop 2048).take 512))]
  have hH_A : remoteHadamardAGates.flatMap (TemplateGate.instantiate read) =
      PhaseEstimation.hadamards remoteAReg := literalGates_instantiate _ _
  have hH_B : remoteHadamardBGates.flatMap (TemplateGate.instantiate read) =
      PhaseEstimation.hadamards remoteBReg := literalGates_instantiate _ _
  rw [hH_A, hH_B, ← Quantum.run_append]
  have hH_cat : PhaseEstimation.hadamards remoteAReg ++ PhaseEstimation.hadamards remoteBReg =
      PhaseEstimation.hadamards (remoteAReg ++ remoteBReg) := by
    simp [PhaseEstimation.hadamards, List.map_append]
  rw [hH_cat]
  set ψ1 : State := Quantum.run (PhaseEstimation.hadamards (remoteAReg ++ remoteBReg)) (ket zeroBasisState)
  have hψ1_clean : ∀ w, w ∉ remoteAReg ++ remoteBReg → ∀ s, ψ1 s ≠ 0 → s w = false := by
    intro w hw
    apply circuit_preserves_wire _ w false _ (ket zeroBasisState) (supportedOn_ket _ _ rfl)
    intro hmem
    exact hw ((ModAddSupport.circuitUsesOnly_iff_support _ _).mp (hadamards_usesOnly _) w hmem)
  -- Stage 2: teleport `remoteAReg → bitcoinAReg` using `comm1`.
  rw [show (2048 : Nat) = 2 * (remoteAReg.zip bitcoinAReg).length + 1536 by rw [hzip1]]
  rw [teleportRegNative_seq_bornMass_drop comm1 (remoteAReg.zip bitcoinAReg) _ 1536
    (fun bits => naiveEvent d (bits.take 512)) hnd1 ψ1
    (hψ1_clean comm1 (by simp [comm1]))
    (fun p hp => hψ1_clean p.2 (by
      have h2 := (mem_bitcoinAReg p.2).mp (List.of_mem_zip hp).2
      simp only [List.mem_append, mem_remoteAReg, mem_remoteBReg]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact absurd h2 (Nat.not_lt.mpr (Nat.le_trans (by decide) h1))
      · exact absurd h2 (Nat.not_lt.mpr (Nat.le_trans (by decide) h1))))]
  have hσA_rA : remoteAReg.map σA = bitcoinAReg :=
    swapPairsEquiv_map_left remoteAReg bitcoinAReg (by simp [hba, remoteAReg_length]) hnodup_rA_bA
  have hσA_rB : remoteBReg.map σA = remoteBReg := by
    conv_rhs => rw [← List.map_id remoteBReg]
    apply List.map_congr_left
    intro w hw
    apply swapPairsEquiv_fix
    intro p hp
    have hm := List.of_mem_zip hp
    have h1 := (mem_remoteBReg w).mp hw
    have h2 := (mem_remoteAReg p.1).mp hm.1
    have h3 := (mem_bitcoinAReg p.2).mp hm.2
    exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le h2.2 (Nat.le_trans (by decide) h1.1)),
      Nat.ne_of_gt (Nat.lt_of_lt_of_le h3 (Nat.le_trans (by decide) h1.1))⟩
  have hψ2 : Distributed.relabelState σA ψ1 =
      Quantum.run (PhaseEstimation.hadamards (bitcoinAReg ++ remoteBReg)) (ket zeroBasisState) := by
    dsimp only [ψ1]
    rw [← Distributed.run_relabelCircuit, relabelCircuit_hadamards, List.map_append,
      hσA_rA, hσA_rB, Distributed.relabelState_ket, hzero]
  rw [hψ2]
  set ψ2 : State := Quantum.run (PhaseEstimation.hadamards (bitcoinAReg ++ remoteBReg)) (ket zeroBasisState)
  have hψ2_clean : ∀ w, w ∉ bitcoinAReg ++ remoteBReg → ∀ s, ψ2 s ≠ 0 → s w = false := by
    intro w hw
    apply circuit_preserves_wire _ w false _ (ket zeroBasisState) (supportedOn_ket _ _ rfl)
    intro hmem
    exact hw ((ModAddSupport.circuitUsesOnly_iff_support _ _).mp (hadamards_usesOnly _) w hmem)
  -- Stage 3: teleport `remoteBReg → bitcoinBReg` using `comm2`.
  rw [show (1536 : Nat) = 2 * (remoteBReg.zip bitcoinBReg).length + 1024 by rw [hzip2]]
  rw [teleportRegNative_seq_bornMass_drop comm2 (remoteBReg.zip bitcoinBReg) _ 1024
    (fun bits => naiveEvent d (bits.take 512)) hnd2 ψ2
    (hψ2_clean comm2 (by simp [comm2]))
    (fun p hp => hψ2_clean p.2 (by
      have h2 := (mem_bitcoinBReg p.2).mp (List.of_mem_zip hp).2
      simp only [List.mem_append, mem_bitcoinAReg, mem_remoteBReg]
      rintro (h1 | ⟨h1, _⟩)
      · exact absurd h1 (Nat.not_lt.mpr h2.1)
      · exact absurd h2.2 (Nat.not_lt.mpr (Nat.le_trans (by decide) h1))))]
  have hσB_rB : remoteBReg.map σB = bitcoinBReg :=
    swapPairsEquiv_map_left remoteBReg bitcoinBReg (by simp [hbb, remoteBReg_length]) hnodup_rB_bB
  have hσB_bA : bitcoinAReg.map σB = bitcoinAReg := by
    conv_rhs => rw [← List.map_id bitcoinAReg]
    apply List.map_congr_left
    intro w hw
    apply swapPairsEquiv_fix
    intro p hp
    have hm := List.of_mem_zip hp
    have h1 := (mem_bitcoinAReg w).mp hw
    have h2 := (mem_remoteBReg p.1).mp hm.1
    have h3 := (mem_bitcoinBReg p.2).mp hm.2
    exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (Nat.le_trans (by decide) h2.1)),
      Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 h3.1)⟩
  have hψ3 : Distributed.relabelState σB ψ2 =
      Quantum.run (PhaseEstimation.hadamards (bitcoinAReg ++ bitcoinBReg)) (ket zeroBasisState) := by
    dsimp only [ψ2]
    rw [← Distributed.run_relabelCircuit, relabelCircuit_hadamards, List.map_append,
      hσB_bA, hσB_rB, Distributed.relabelState_ket, hzero]
  rw [hψ3]
  -- Stage 4: oracle on QPU 0.
  rw [bornMass_seq_gateNative (p := fun bits => naiveEvent d ((bits.drop 1024).take 512))]
  have hor_src : oracleGates.flatMap (TemplateGate.instantiate read) =
      ecdlpOracle bitcoinAReg bitcoinBReg bitcoinPointReg bitcoinWorkStart G Q := by
    simp only [oracleGates, List.flatMap_append, scalarGates_source, read,
      gPowerRows_source, qPowerRows_source Q ho, ecdlpOracle, scalarMul, scalarMulTable,
      hba, hbb]
  rw [hor_src]
  have hψ4_clean_raw : ∀ w, (w = comm0 ∨ 206624 ≤ w) →
      ∀ s, (Quantum.run (ecdlpOracle bitcoinAReg bitcoinBReg bitcoinPointReg bitcoinWorkStart G Q)
        (Quantum.run (PhaseEstimation.hadamards (bitcoinAReg ++ bitcoinBReg)) (ket zeroBasisState))) s ≠ 0 →
      s w = false := by
    intro w hw
    have hnotH : w ∉ circuitWires (PhaseEstimation.hadamards (bitcoinAReg ++ bitcoinBReg)) := by
      intro hm
      have hmem := (ModAddSupport.circuitUsesOnly_iff_support _ _).mp (hadamards_usesOnly _) w hm
      simp only [List.mem_append, mem_bitcoinAReg, mem_bitcoinBReg] at hmem
      rcases hw with rfl | hge
      · simp [comm0] at hmem
      · rcases hmem with hlt | ⟨_, hlt⟩
        · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans (by decide) hge))
        · exact absurd hlt (Nat.not_lt.mpr (Nat.le_trans (by decide) hge))
    have hnotO : w ∉ circuitWires (ecdlpOracle bitcoinAReg bitcoinBReg bitcoinPointReg bitcoinWorkStart G Q) := by
      intro hm
      have hmem := (ModAddSupport.circuitUsesOnly_iff_support _ _).mp (ecdlpOracle_usesOnly _ _ _ _ _ _) w hm
      rcases hw with rfl | hge
      · exact bitcoinWireLayout.2.2.2.2 hmem
      · have hlt : w < 206624 := by
          have hsub := bitcoinDeclaredWires_subset w (List.mem_append_left [bitcoinQFTAncilla] hmem)
          change w ∈ List.range bitcoinQubitCount at hsub
          simpa [bitcoinQubitCount] using hsub
        exact absurd hlt (Nat.not_lt.mpr hge)
    exact circuit_preserves_wire (ecdlpOracle bitcoinAReg bitcoinBReg bitcoinPointReg bitcoinWorkStart G Q)
      w false hnotO _
      (circuit_preserves_wire (PhaseEstimation.hadamards (bitcoinAReg ++ bitcoinBReg))
        w false hnotH (ket zeroBasisState) (supportedOn_ket _ _ rfl))
  generalize hψ4_eq :
    Quantum.run (ecdlpOracle bitcoinAReg bitcoinBReg bitcoinPointReg bitcoinWorkStart G Q)
      (Quantum.run (PhaseEstimation.hadamards (bitcoinAReg ++ bitcoinBReg)) (ket zeroBasisState)) = ψ4
  have hψ4_clean : ∀ w, (w = comm0 ∨ 206624 ≤ w) → ∀ s, ψ4 s ≠ 0 → s w = false := by
    rw [← hψ4_eq]; exact hψ4_clean_raw
  -- Stage 5: teleport `bitcoinAReg → remoteAReg` using `comm0`.
  rw [show (1024 : Nat) = 2 * (bitcoinAReg.zip remoteAReg).length + 512 by rw [hzip3]]
  rw [teleportRegNative_seq_bornMass_drop comm0 (bitcoinAReg.zip remoteAReg) _ 512
    (fun bits => naiveEvent d (bits.take 512)) hnd3 ψ4
    (hψ4_clean comm0 (Or.inl rfl))
    (fun p hp => hψ4_clean p.2 (Or.inr ((mem_remoteAReg p.2).mp (List.of_mem_zip hp).2).1))]
  -- Stage 6: teleport `bitcoinBReg → remoteBReg` using `comm0`.
  have hσA'_comm0 : σA'.symm comm0 = comm0 := by
    apply σA'.injective; simp only [Equiv.apply_symm_apply]
    symm
    apply swapPairsEquiv_fix; intro p hp
    have hm := List.of_mem_zip hp
    have h1 := (mem_bitcoinAReg p.1).mp hm.1
    have h2 := (mem_remoteAReg p.2).mp hm.2
    exact ⟨fun h => absurd (h ▸ h1) (by decide),
      fun h => absurd (h ▸ h2.1) (by decide)⟩
  rw [show (fun b : InstrumentBranch => naiveEvent d ((b.history.drop 512).take 512)) =
      (fun b : InstrumentBranch => naiveEvent d ((b.history.drop (2 * (bitcoinBReg.zip remoteBReg).length + 0)).take 512)) by
    funext b; simp [hzip4]]
  rw [teleportRegNative_seq_bornMass_drop comm0 (bitcoinBReg.zip remoteBReg) _ 0
    (fun bits => naiveEvent d (bits.take 512)) hnd4 (Distributed.relabelState σA' ψ4)
    (Distributed.relabelState_clean σA' comm0 ψ4 (by rw [hσA'_comm0]; exact hψ4_clean comm0 (Or.inl rfl)))
    (fun p hp => by
      have h2 := (mem_remoteBReg p.2).mp (List.of_mem_zip hp).2
      have hfix : σA'.symm p.2 = p.2 := by
        apply σA'.injective; simp only [Equiv.apply_symm_apply]
        symm
        apply swapPairsEquiv_fix; intro q hq
        have hq' := List.of_mem_zip hq
        have ha1 := (mem_bitcoinAReg q.1).mp hq'.1
        have ha2 := (mem_remoteAReg q.2).mp hq'.2
        exact ⟨fun h => absurd (h ▸ ha1) (Nat.not_lt.mpr (Nat.le_trans (by decide) h2.1)),
          fun h => absurd (h ▸ ha2.2) (Nat.not_lt.mpr (Nat.le_trans (by decide) h2.1))⟩
      exact Distributed.relabelState_clean σA' p.2 ψ4
        (by rw [hfix]; exact hψ4_clean p.2 (Or.inr (Nat.le_trans (by decide) h2.1))))]
  -- Stage 7: local inverse QFTs on QPU 1 and QPU 2.
  simp only [List.drop_zero]
  rw [bornMass_seq_gateNative (p := fun bits => naiveEvent d (bits.take 512)),
    bornMass_seq_gateNative (p := fun bits => naiveEvent d (bits.take 512))]
  have hqa_src : remoteIqftAGates.flatMap (TemplateGate.instantiate read) =
      iqft remoteAReg remoteQFTAncA := literalGates_instantiate _ _
  have hqb_src : remoteIqftBGates.flatMap (TemplateGate.instantiate read) =
      iqft remoteBReg remoteQFTAncB := literalGates_instantiate _ _
  rw [hqa_src, hqb_src]
  let σ' : Wire ≃ Wire := σA'.trans σB'
  have hcomp_rel : Distributed.relabelState σB' (Distributed.relabelState σA' ψ4) =
      Distributed.relabelState σ' ψ4 := Distributed.relabelState_comp σB' σA' ψ4
  have hσ'_bA : bitcoinAReg.map σ' = remoteAReg := by
    have h1 : bitcoinAReg.map σA' = remoteAReg :=
      swapPairsEquiv_map_left bitcoinAReg remoteAReg (by simp [hba, remoteAReg_length]) hnodup_bA_rA
    have h2 : remoteAReg.map σB' = remoteAReg := by
      conv_rhs => rw [← List.map_id remoteAReg]
      apply List.map_congr_left
      intro w hw
      apply swapPairsEquiv_fix
      intro p hp
      have hm := List.of_mem_zip hp
      have h1' := (mem_remoteAReg w).mp hw
      have h2' := (mem_bitcoinBReg p.1).mp hm.1
      have h3' := (mem_remoteBReg p.2).mp hm.2
      exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le h2'.2 (Nat.le_trans (by decide) h1'.1)),
        Nat.ne_of_lt (Nat.lt_of_lt_of_le h1'.2 (Nat.le_trans (by decide) h3'.1))⟩
    have hcoe : (⇑σ' : Wire → Wire) = ⇑σB' ∘ ⇑σA' := Equiv.coe_trans σA' σB'
    rw [hcoe, ← List.map_map, h1, h2]
  have hσ'_bB : bitcoinBReg.map σ' = remoteBReg := by
    have h1 : bitcoinBReg.map σA' = bitcoinBReg := by
      conv_rhs => rw [← List.map_id bitcoinBReg]
      apply List.map_congr_left
      intro w hw
      apply swapPairsEquiv_fix
      intro p hp
      have hm := List.of_mem_zip hp
      have h1' := (mem_bitcoinBReg w).mp hw
      have h2' := (mem_bitcoinAReg p.1).mp hm.1
      have h3' := (mem_remoteAReg p.2).mp hm.2
      exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le h2' h1'.1),
        Nat.ne_of_lt (Nat.lt_of_lt_of_le h1'.2 (Nat.le_trans (by decide) h3'.1))⟩
    have h2 : bitcoinBReg.map σB' = remoteBReg :=
      swapPairsEquiv_map_left bitcoinBReg remoteBReg (by simp [hbb, remoteBReg_length]) hnodup_bB_rB
    have hcoe : (⇑σ' : Wire → Wire) = ⇑σB' ∘ ⇑σA' := Equiv.coe_trans σA' σB'
    rw [hcoe, ← List.map_map, h1, h2]
  have hσ'_fix : ∀ w, (w = bitcoinQFTAncilla ∨ w = remoteQFTAncA ∨ w = remoteQFTAncB) → σ' w = w := by
    intro w hw
    have hfixA : σA' w = w := by
      apply swapPairsEquiv_fix
      intro p hp
      have hm := List.of_mem_zip hp
      have h1 := (mem_bitcoinAReg p.1).mp hm.1
      have h2 := (mem_remoteAReg p.2).mp hm.2
      rcases hw with rfl | rfl | rfl
      · exact ⟨Nat.ne_of_gt (Nat.lt_trans h1 (by decide)),
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) h2.1)⟩
      · exact ⟨Nat.ne_of_gt (Nat.lt_trans h1 (by decide)),
          Nat.ne_of_gt h2.2⟩
      · exact ⟨Nat.ne_of_gt (Nat.lt_trans h1 (by decide)),
          Nat.ne_of_gt (Nat.lt_trans h2.2 (by decide))⟩
    have hfixB : σB' w = w := by
      apply swapPairsEquiv_fix
      intro p hp
      have hm := List.of_mem_zip hp
      have h1 := (mem_bitcoinBReg p.1).mp hm.1
      have h2 := (mem_remoteBReg p.2).mp hm.2
      rcases hw with rfl | rfl | rfl
      · exact ⟨Nat.ne_of_gt (Nat.lt_trans h1.2 (by decide)),
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) h2.1)⟩
      · exact ⟨Nat.ne_of_gt (Nat.lt_trans h1.2 (by decide)),
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) h2.1)⟩
      · exact ⟨Nat.ne_of_gt (Nat.lt_trans h1.2 (by decide)),
          Nat.ne_of_gt h2.2⟩
    exact (Equiv.trans_apply σA' σB' w).trans (by rw [hfixA, hfixB])
  -- Lift both `iqft remoteAReg remoteQFTAncA` and `iqft remoteBReg remoteQFTAncB` through `σ'`.
  refine (congrArg (fun x => Instrument.bornMass
      ((((DistributedCircuit.ofAdaptive (zObserve remoteAReg)).seq
        ((DistributedCircuit.ofAdaptive (zObserve remoteBReg)).seq
          (DistributedCircuit.ofAdaptive (resetNative allDistributedWires)))).run).filter
        (fun b => naiveEvent d (b.history.take 512)))
      (Quantum.run (iqft remoteBReg remoteQFTAncB)
        (Quantum.run (iqft remoteAReg remoteQFTAncA) x))) hcomp_rel).trans ?_
  exact distributedRoundNative_stage7_9 Q d read σ' ψ4 hψ4_eq hψ4_clean hσ'_bA hσ'_bB hσ'_fix

end
end ShorECDLP.NaiveDistributed
