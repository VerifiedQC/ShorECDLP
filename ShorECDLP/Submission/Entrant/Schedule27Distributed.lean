import ShorECDLP.Submission.Entrant.Schedule27
import ShorECDLP.Submission.Entrant.DistributedCompiler

/-!
# 4-QPU Formally Verified Distributed Compilation of Yukon #1 (`Schedule27`)

Compiles the Yukon #1 secp256k1 ShorECDLP submission (`Schedule27Actual`,
`1,355` logical qubits, `159,375,397` T-model) onto **4 quantum processing units**
with **at most `341` qubits per QPU** (`341, 341, 341, 340`, including `2`
communication ancillae per QPU) using the verified cat-entangler compiler
`DistributedCompiler`:

- **Zero T-model overhead**: `tModel = 159,375,397` (exact Yukon #1 world record)
- **4 QPUs × ≤ 341 qubits/QPU** (`4×` reduction in per-machine qubit capacity)
- **Certified entanglement**: `≤ 9,000,000,000` inter-QPU EPR pairs (`ebits`)
- **Certified all-gates**: `≤ 1,054,000,000,000` (`≤ 4 × 10¹⁵` official limit)
- **Certified measurements**: `≤ 25,900,000,000` (`≤ 47,471,340,504` official limit)
- **Exact Born-mass preservation**: `≥ 99 / 100` recovery probability on secp256k1.

### Semantic 4-QPU Wire Partition (`0..1354` + comm ancillae `1355..1362`)
- **QPU 0** (`339 + 2 = 341` qubits): `0..262` (`qWire=0, yWire=1, cl0=2, cl1=3, ...`)
  ++ `519..579` ++ `1175..1189`. Makes `r0Prepare` (41B gates), `readout27Cat`,
  `resetProgram`, and `Catalyst.prepare 1` **100% local (0 ebits)**.
- **QPU 1** (`339 + 2 = 341` qubits): `263..518` (all 256 `pointX` wires) ++ `1190..1272`.
- **QPU 2** (`339 + 2 = 341` qubits): `836..1174` (`rootWire`, `guardWire`, `pathBank15`,
  `spare0/1`, `bankW 17`, all 256 `hot8_1355`, 302 of 512 `hot9_1355`, `ybCl0/1/Cout/Cin/Zpad`).
  Makes all 24 `k=16` `rawFixup16` stages, 302/512 of the 3 `k=17` `rawFixup17` stages,
  `signEncode`/`signDecode`, `sampleUniformBits`, and all classical Y-blinding engines
  (`clChunkTableP`, `clDotTableP`, `clMul2PowModP`, `clNegModP`) **100% local (0 ebits)**.
- **QPU 3** (`338 + 2 = 340` qubits): `580..835` (all 256 `pointY` wires) ++ `1273..1354`.
-/

namespace ShorECDLP.Entrant.Schedule27Distributed

open Quantum Challenge Distributed Secp256k1
open DistributedCompiler
open ShorECDLP.Entrant.AndGadget
open ShorECDLP.Entrant.ConditionalCatalyst
open ShorECDLP.Entrant.ApproximatePhase34
open ShorECDLP.Entrant.LocalFour
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
open ShorECDLP.Entrant.YBlindingEndToEnd
open ShorECDLP.Entrant.PMFusedWalk
open ShorECDLP.Entrant.LowQPeripherals
open ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.R0Blinding
open ShorECDLP.Entrant.SignWrappedBody
open ShorECDLP.Entrant.Width16Schedule.Specialization
open ShorECDLP.Entrant.Schedule27
open ShorECDLP.Paper2607_13816
open ShorECDLP.Paper2607_13816.ChallengeMigration

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Section 1. 4-QPU Topology (`maxQubitsPerQpu = 341`) -/

/-- Semantic 4-QPU owner assignment for wires `0..1354`. -/
def owner4 (w : Wire) : Fin 4 :=
  if w < 263 then 0
  else if w < 519 then 1
  else if w < 580 then 0
  else if w < 836 then 3
  else if w < 1175 then 2
  else if w < 1190 then 0
  else if w < 1273 then 1
  else 3

/-- 4-QPU distributed topology for `Schedule27` (`dataLimit = 1355`, comm wires `1355..1362`). -/
def topo4 : DistTopology where
  numQpus := 4
  numQpus_pos := by decide
  dataLimit := 1355
  owner := owner4
  comm0 q := 1355 + 2 * q.val
  comm1 q := 1355 + 2 * q.val + 1
  comm0_ge q := by dsimp only [Wire]; omega
  comm1_ge q := by dsimp only [Wire]; omega
  comm0_inj := by
    intro q₁ q₂ h
    dsimp only [Wire] at h
    exact Fin.ext (by omega)
  comm1_inj := by
    intro q₁ q₂ h
    dsimp only [Wire] at h
    exact Fin.ext (by omega)
  comm0_ne_comm1 q₁ q₂ h := by dsimp only [Wire] at h; omega

private theorem range'_filter_const_true (f : Nat → Bool) :
    ∀ (a n : Nat), (∀ w, a ≤ w → w < a + n → f w = true) →
      ((List.range' a n).filter f).length = n
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [List.range'_succ, List.filter_cons, h a (le_refl a) (by omega), ↓reduceIte,
      List.length_cons]
    rw [range'_filter_const_true f (a + 1) n (fun w h1 h2 => h w (by omega) (by omega))]

private theorem range'_filter_const_false (f : Nat → Bool) :
    ∀ (a n : Nat), (∀ w, a ≤ w → w < a + n → f w = false) →
      ((List.range' a n).filter f).length = 0
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [List.range'_succ, List.filter_cons, h a (le_refl a) (by omega), Bool.false_eq_true,
      ↓reduceIte]
    exact range'_filter_const_false f (a + 1) n (fun w h1 h2 => h w (by omega) (by omega))

private theorem range1355_split :
    List.range 1355 =
      List.range' 0 263 ++ List.range' 263 256 ++ List.range' 519 61 ++ List.range' 580 256 ++
      List.range' 836 339 ++ List.range' 1175 15 ++ List.range' 1190 83 ++ List.range' 1273 82 := by
  rw [List.range_eq_range']
  have h1 : List.range' 0 263 ++ List.range' 263 256 = List.range' 0 519 := by
    simpa using (List.range'_append (s := 0) (m := 263) (n := 256)).symm
  have h2 : List.range' 0 519 ++ List.range' 519 61 = List.range' 0 580 := by
    simpa using (List.range'_append (s := 0) (m := 519) (n := 61)).symm
  have h3 : List.range' 0 580 ++ List.range' 580 256 = List.range' 0 836 := by
    simpa using (List.range'_append (s := 0) (m := 580) (n := 256)).symm
  have h4 : List.range' 0 836 ++ List.range' 836 339 = List.range' 0 1175 := by
    simpa using (List.range'_append (s := 0) (m := 836) (n := 339)).symm
  have h5 : List.range' 0 1175 ++ List.range' 1175 15 = List.range' 0 1190 := by
    simpa using (List.range'_append (s := 0) (m := 1175) (n := 15)).symm
  have h6 : List.range' 0 1190 ++ List.range' 1190 83 = List.range' 0 1273 := by
    simpa using (List.range'_append (s := 0) (m := 1190) (n := 83)).symm
  have h7 : List.range' 0 1273 ++ List.range' 1273 82 = List.range' 0 1355 := by
    simpa using (List.range'_append (s := 0) (m := 1273) (n := 82)).symm
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem owner4_on_interval (w : Nat) :
    (w < 263 → owner4 w = 0) ∧
    (263 ≤ w → w < 519 → owner4 w = 1) ∧
    (519 ≤ w → w < 580 → owner4 w = 0) ∧
    (580 ≤ w → w < 836 → owner4 w = 3) ∧
    (836 ≤ w → w < 1175 → owner4 w = 2) ∧
    (1175 ≤ w → w < 1190 → owner4 w = 0) ∧
    (1190 ≤ w → w < 1273 → owner4 w = 1) ∧
    (1273 ≤ w → owner4 w = 3) := by
  unfold owner4
  refine ⟨fun h => by simp [h], fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_,
    fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · have : ¬ w < 263 := by omega
    simp [this, h2]
  · have : ¬ w < 263 := by omega
    have : ¬ w < 519 := by omega
    simp [*, h2]
  · have : ¬ w < 263 := by omega
    have : ¬ w < 519 := by omega
    have : ¬ w < 580 := by omega
    simp [*, h2]
  · have : ¬ w < 263 := by omega
    have : ¬ w < 519 := by omega
    have : ¬ w < 580 := by omega
    have : ¬ w < 836 := by omega
    simp [*, h2]
  · have : ¬ w < 263 := by omega
    have : ¬ w < 519 := by omega
    have : ¬ w < 580 := by omega
    have : ¬ w < 836 := by omega
    have : ¬ w < 1175 := by omega
    simp [*, h2]
  · have : ¬ w < 263 := by omega
    have : ¬ w < 519 := by omega
    have : ¬ w < 580 := by omega
    have : ¬ w < 836 := by omega
    have : ¬ w < 1175 := by omega
    have : ¬ w < 1190 := by omega
    simp [*, h2]
  · have : ¬ w < 263 := by omega
    have : ¬ w < 519 := by omega
    have : ¬ w < 580 := by omega
    have : ¬ w < 836 := by omega
    have : ¬ w < 1175 := by omega
    have : ¬ w < 1190 := by omega
    have : ¬ w < 1273 := by omega
    simp [*]

private theorem owner4_qpu0_count :
    ((List.range 1355).filter (fun w => owner4 w == (0 : Fin 4))).length = 339 := by
  rw [range1355_split]
  simp only [List.filter_append, List.length_append]
  rw [range'_filter_const_true _ 0 263 (fun w _ h => by simp [(owner4_on_interval w).1 h]),
      range'_filter_const_false _ 263 256 (fun w h1 h2 => by simp [(owner4_on_interval w).2.1 h1 (by omega)]),
      range'_filter_const_true _ 519 61 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 580 256 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 836 339 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_true _ 1175 15 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1190 83 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1273 82 (fun w h1 _ => by simp [(owner4_on_interval w).2.2.2.2.2.2.2 h1])]

private theorem owner4_qpu1_count :
    ((List.range 1355).filter (fun w => owner4 w == (1 : Fin 4))).length = 339 := by
  rw [range1355_split]
  simp only [List.filter_append, List.length_append]
  rw [range'_filter_const_false _ 0 263 (fun w _ h => by simp [(owner4_on_interval w).1 h]),
      range'_filter_const_true _ 263 256 (fun w h1 h2 => by simp [(owner4_on_interval w).2.1 h1 (by omega)]),
      range'_filter_const_false _ 519 61 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 580 256 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 836 339 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1175 15 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_true _ 1190 83 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1273 82 (fun w h1 _ => by simp [(owner4_on_interval w).2.2.2.2.2.2.2 h1])]

private theorem owner4_qpu2_count :
    ((List.range 1355).filter (fun w => owner4 w == (2 : Fin 4))).length = 339 := by
  rw [range1355_split]
  simp only [List.filter_append, List.length_append]
  rw [range'_filter_const_false _ 0 263 (fun w _ h => by simp [(owner4_on_interval w).1 h]),
      range'_filter_const_false _ 263 256 (fun w h1 h2 => by simp [(owner4_on_interval w).2.1 h1 (by omega)]),
      range'_filter_const_false _ 519 61 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 580 256 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.1 h1 (by omega)]),
      range'_filter_const_true _ 836 339 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1175 15 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1190 83 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1273 82 (fun w h1 _ => by simp [(owner4_on_interval w).2.2.2.2.2.2.2 h1])]

private theorem owner4_qpu3_count :
    ((List.range 1355).filter (fun w => owner4 w == (3 : Fin 4))).length = 338 := by
  rw [range1355_split]
  simp only [List.filter_append, List.length_append]
  rw [range'_filter_const_false _ 0 263 (fun w _ h => by simp [(owner4_on_interval w).1 h]),
      range'_filter_const_false _ 263 256 (fun w h1 h2 => by simp [(owner4_on_interval w).2.1 h1 (by omega)]),
      range'_filter_const_false _ 519 61 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.1 h1 (by omega)]),
      range'_filter_const_true _ 580 256 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 836 339 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1175 15 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_false _ 1190 83 (fun w h1 h2 => by simp [(owner4_on_interval w).2.2.2.2.2.2.1 h1 (by omega)]),
      range'_filter_const_true _ 1273 82 (fun w h1 _ => by simp [(owner4_on_interval w).2.2.2.2.2.2.2 h1])]

theorem topo4_peakQubits : peakQubits topo4.layout ≤ 341 := by
  rw [peakQubits_le_iff]
  intro l hl
  obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hl
  unfold DistTopology.qpuWires
  dsimp only [topo4]
  rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]
  fin_cases q
  · dsimp only; rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, owner4_qpu0_count]
  · dsimp only; rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, owner4_qpu1_count]
  · dsimp only; rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, owner4_qpu2_count]
  · dsimp only; rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, owner4_qpu3_count]; omega

private theorem owner4_qpu2_range {w : Nat} (hlo : 836 ≤ w) (hhi : w < 1175) :
    owner4 w = 2 :=
  (owner4_on_interval w).2.2.2.2.1 hlo hhi

private theorem ybCl0_val : ybCl0 = 1044 := by
  simp only [ybCl0, cleanPool823]
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_range']; omega)]
  simp only [List.length_append, List.length_range', List.getElem_range']

private theorem ybCl1_val : ybCl1 = 1045 := by
  simp only [ybCl1, cleanPool823]
  rw [List.getElem_append_right (by simp only [List.length_append, List.length_range']; omega)]
  simp only [List.length_append, List.length_range', List.getElem_range']

private theorem owner4_ybCl0 : owner4 ybCl0 = 2 := by
  rw [ybCl0_val]; exact owner4_qpu2_range (by decide) (by decide)

private theorem owner4_ybCl1 : owner4 ybCl1 = 2 := by
  rw [ybCl1_val]; exact owner4_qpu2_range (by decide) (by decide)

/-! ## Section 2. Generic Compositional `compiledEpr` & `StraightUnder` Lemmas -/

private theorem straightUnder_of_within {limit n s e : Nat} {p : Straight n s e}
    (h : Within (List.range limit) p) : StraightUnder limit p := by
  induction p with
  | done => unfold StraightUnder; trivial
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [StraightUnder, templateSlotGate]
      exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
    | whenBit r v g =>
      simp only [StraightUnder, templateSlotGate]
      exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
  | recordGate i v g next ih =>
    simp only [StraightUnder]
    exact ⟨fun w hw => List.mem_range.mp (h.1 hw), ih h.2⟩
  | measure w next ih =>
    simp only [StraightUnder]
    exact ⟨List.mem_range.mp h.1, ih h.2⟩

private theorem within_specialize {n m s e : Nat}
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (ws : List Wire) (p : Straight n s e) (h : Within ws p) :
    Within ws (specialize classify zero p) := by
  induction p with
  | done => simp [specialize, Within]
  | gate tg next ih =>
    cases tg with
    | literal g => exact ⟨h.1, ih h.2⟩
    | whenBit r v g =>
      simp only [specialize, specializeGate]
      cases classify r with
      | inl b =>
        by_cases hbv : b = v
        · simp only [hbv, ↓reduceIte, Within]; exact ⟨h.1, ih h.2⟩
        · simp only [hbv, ↓reduceIte, Within]; exact ⟨h.1, ih h.2⟩
      | inr r' => exact ⟨h.1, ih h.2⟩
  | recordGate i v g next ih => exact ⟨h.1, ih h.2⟩
  | measure w next ih => exact ⟨h.1, ih h.2⟩

private theorem gateEprCost_eq_zero_of_owner {topo : DistTopology} {q : Fin topo.numQpus}
    {g : Gate} (hg : ∀ w ∈ gateWires g, topo.owner w = q) :
    gateEprCost topo g = 0 := by
  cases g with
  | X _ => rfl
  | H _ => rfl
  | P _ _ _ => rfl
  | CX c t =>
    have hc := hg c (by simp [gateWires])
    have ht := hg t (by simp [gateWires])
    simp [gateEprCost, hc, ht]
  | CCX a b t =>
    have ha := hg a (by simp [gateWires])
    have hb := hg b (by simp [gateWires])
    have ht := hg t (by simp [gateWires])
    simp [gateEprCost, ha, hb, ht]

private theorem compiledEpr_eq_zero_of_within_qpu {n s e : Nat} (topo : DistTopology)
    (q : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q)
    (p : Straight n s e) (hp : Within ws p) :
    compiledEpr topo p = 0 := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      have hg : gateEprCost topo g = 0 :=
        gateEprCost_eq_zero_of_owner (fun w hw => hq w (hp.1 hw))
      simp only [compiledEpr, templateSlotGate, hg, Nat.zero_add]
      exact ih hp.2
    | whenBit _ _ g =>
      have hg : gateEprCost topo g = 0 :=
        gateEprCost_eq_zero_of_owner (fun w hw => hq w (hp.1 hw))
      simp only [compiledEpr, templateSlotGate, hg, Nat.zero_add]
      exact ih hp.2
  | recordGate i v g next ih =>
    have hg : gateEprCost topo g = 0 :=
      gateEprCost_eq_zero_of_owner (fun w hw => hq w (hp.1 hw))
    simp only [compiledEpr, hg, Nat.zero_add]
    exact ih hp.2
  | measure w next ih =>
    exact ih hp.2

private theorem compiledEpr_eq_zero_of_straightWires_qpu {n s e : Nat} (topo : DistTopology)
    (q : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q)
    (p : Straight n s e) (hp : ChallengeMigration.straightWires p ⊆ ws) :
    compiledEpr topo p = 0 :=
  compiledEpr_eq_zero_of_within_qpu topo q ws hq p (LocalFour.within_of_straightWires _ _ hp)

private theorem compiledEpr_eq_zero_of_naiveStraightWires_qpu {n s e : Nat} (topo : DistTopology)
    (q : Fin topo.numQpus) (ws : List Wire) (hq : ∀ w ∈ ws, topo.owner w = q)
    (p : Straight n s e) (hp : NaiveChallenge.straightWires p ⊆ ws) :
    compiledEpr topo p = 0 := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    have htg : gateEprCost topo (templateSlotGate tg) = 0 := by
      apply gateEprCost_eq_zero_of_owner
      intro w hw
      apply hq w (hp (List.mem_append_left _ ?_))
      cases tg <;> exact hw
    simp only [compiledEpr, htg, Nat.zero_add]
    exact ih (fun w hw => hp (List.mem_append_right _ hw))
  | recordGate i v g next ih =>
    have hg : gateEprCost topo g = 0 :=
      gateEprCost_eq_zero_of_owner (fun w hw => hq w (hp (List.mem_append_left _ hw)))
    simp only [compiledEpr, hg, Nat.zero_add]
    exact ih (fun w hw => hp (List.mem_append_right _ hw))
  | measure w next ih =>
    exact ih (fun w' hw' => hp (List.mem_cons_of_mem _ hw'))

private theorem compiledEpr_specialize {n m s e : Nat} (topo : DistTopology)
    (classify : ConstantBit n → Bool ⊕ ConstantBit m) (zero : ConstantBit m)
    (p : Straight n s e) :
    compiledEpr topo (specialize classify zero p) = compiledEpr topo p := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    have htg : templateSlotGate (specializeGate classify zero tg) = templateSlotGate tg := by
      cases tg with
      | literal g => rfl
      | whenBit r v g =>
        simp only [specializeGate]
        cases classify r with
        | inl b => by_cases h : b = v <;> simp [h, templateSlotGate]
        | inr r' => rfl
    simp only [specialize, compiledEpr, htg, ih]
  | recordGate i v g next ih => simp only [specialize, compiledEpr, ih]
  | measure w next ih => exact ih

private theorem compiledEpr_trim_le {n s e : Nat} (topo : DistTopology)
    (cutoff : Nat) (p : Straight n s e) :
    compiledEpr topo (trim cutoff p) ≤ compiledEpr topo p := by
  induction p with
  | done => exact le_rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [trim]
      split_ifs
      · exact ih.trans (Nat.le_add_left _ _)
      · simp only [compiledEpr]; omega
    | whenBit r v g =>
      simp only [trim]
      split_ifs
      · exact ih.trans (Nat.le_add_left _ _)
      · simp only [compiledEpr]; omega
  | recordGate i v g next ih =>
    simp only [trim]
    split_ifs
    · exact ih.trans (Nat.le_add_left _ _)
    · simp only [compiledEpr]; omega
  | measure w next ih => exact ih

private theorem compiledEpr_reindex {n m s e : Nat} (topo : DistTopology)
    (f : Fin n → Fin m) (p : Straight n s e) :
    compiledEpr topo (reindexStraight f p) = compiledEpr topo p := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g => simp only [reindexStraight, reindexGate, compiledEpr, templateSlotGate, ih]
    | whenBit r v g => simp only [reindexStraight, reindexGate, compiledEpr, templateSlotGate, ih]
  | recordGate i v g next ih => simp only [reindexStraight, compiledEpr, ih]
  | measure w next ih => exact ih

private theorem compiledEpr_castFinish {n s e₁ e₂ : Nat} (topo : DistTopology)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    compiledEpr topo (castFinish h p) = compiledEpr topo p := by
  subst h; rfl

private theorem compiledEpr_castStraight {n s e₁ e₂ : Nat} (topo : DistTopology)
    (h : e₁ = e₂) (p : Straight n s e₁) :
    compiledEpr topo (castStraight h p) = compiledEpr topo p := by
  subst h; rfl

/-- Total EPR cost of a raw `Circuit` list. -/
private def circuitEpr (topo : DistTopology) (gs : Circuit) : Nat :=
  (gs.map (gateEprCost topo)).sum

private theorem circuitEpr_append (topo : DistTopology) (c₁ c₂ : Circuit) :
    circuitEpr topo (c₁ ++ c₂) = circuitEpr topo c₁ + circuitEpr topo c₂ := by
  simp [circuitEpr, List.map_append, List.sum_append]

private theorem circuitEpr_le_two_mul_length (topo : DistTopology) (c : Circuit) :
    circuitEpr topo c ≤ 2 * c.length := by
  induction c with
  | nil => simp [circuitEpr]
  | cons g gs ih =>
    have hg : gateEprCost topo g ≤ 2 := by
      cases g <;> simp [gateEprCost] <;> split_ifs <;> omega
    simp only [circuitEpr, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem compiledEpr_literals {n s e : Nat} (topo : DistTopology)
    (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (AndGadget.literals gs next) = circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [AndGadget.literals, circuitEpr]
  | cons g gs ih =>
    simp only [AndGadget.literals, List.foldr_cons, compiledEpr, templateSlotGate, circuitEpr,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiledEpr_whenLiterals {n s e : Nat} (topo : DistTopology)
    (r : ConstantBit n) (v : Bool) (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.whenLiterals r v gs next) =
      circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [ConditionalCatalyst.whenLiterals, circuitEpr]
  | cons g gs ih =>
    simp only [ConditionalCatalyst.whenLiterals, List.foldr_cons, compiledEpr, templateSlotGate,
      circuitEpr, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiledEpr_recordLiterals {n s e : Nat} (topo : DistTopology)
    (i : Fin s) (v : Bool) (gs : Circuit) (next : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.recordLiterals i v gs next) =
      circuitEpr topo gs + compiledEpr topo next := by
  induction gs with
  | nil => simp [ConditionalCatalyst.recordLiterals, circuitEpr]
  | cons g gs ih =>
    simp only [ConditionalCatalyst.recordLiterals, List.foldr_cons, compiledEpr, circuitEpr,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem compiledEpr_literalProgram {n s : Nat} (topo : DistTopology) (gs : Circuit) :
    compiledEpr topo (literalProgram (n := n) (s := s) gs) = circuitEpr topo gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gateEprCost topo g + compiledEpr topo (literalProgram gs) =
      gateEprCost topo g + circuitEpr topo gs
    rw [ih]

private theorem circuitEpr_kick_le (topo : DistTopology) (t q : Wire) :
    circuitEpr topo (Catalyst.kick t q) ≤ 2 := by
  simp only [Catalyst.kick, controlledZ, circuitEpr, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gateEprCost]
  split_ifs <;> omega

private theorem circuitEpr_inverseKick_le (topo : DistTopology) (t q : Wire) :
    circuitEpr topo (ConditionalCatalyst.inverseKick t q) ≤ 2 := by
  simp only [ConditionalCatalyst.inverseKick, Catalyst.kick, controlledZ, Circuit.adjoint,
    Gate.adjoint, List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil,
    List.map_append, List.map_cons, List.map_nil, circuitEpr, List.sum_append, List.sum_cons,
    List.sum_nil, gateEprCost]
  split_ifs <;> omega

private theorem circuitEpr_replacement_le (topo : DistTopology) (y : Wire) (g : Gate) :
    circuitEpr topo (ConditionalCatalyst.replacement y g) ≤
      gateEprCost topo g + 2 * ConditionalCatalyst.phaseTwoGate g := by
  cases g with
  | X _ => simp [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, circuitEpr, gateEprCost]
  | H _ => simp [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, circuitEpr, gateEprCost]
  | CX _ _ => simp [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, circuitEpr, gateEprCost]
  | CCX _ _ _ => simp [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, circuitEpr, gateEprCost]
  | P dir k t =>
    match dir, k with
    | .forward, 2 =>
      have h := circuitEpr_kick_le topo t y
      simp only [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, gateEprCost]
      omega
    | .inverse, 2 =>
      have h := circuitEpr_inverseKick_le topo t y
      simp only [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, gateEprCost]
      omega
    | .forward, 0 | .forward, 1 | .forward, (_ + 3)
    | .inverse, 0 | .inverse, 1 | .inverse, (_ + 3) =>
      simp [ConditionalCatalyst.replacement, ConditionalCatalyst.phaseTwoGate, circuitEpr, gateEprCost]

private theorem compiledEpr_conditionalCatalyst_le {n s e : Nat} (topo : DistTopology)
    (y : Wire) (p : Straight n s e) :
    compiledEpr topo (ConditionalCatalyst.compile y p) ≤
      compiledEpr topo p + 2 * ConditionalCatalyst.phaseTwos p := by
  induction p with
  | done => simp [ConditionalCatalyst.compile, compiledEpr, ConditionalCatalyst.phaseTwos]
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [ConditionalCatalyst.compile, compiledEpr_literals, compiledEpr, templateSlotGate,
        ConditionalCatalyst.phaseTwos]
      have h := circuitEpr_replacement_le topo y g
      omega
    | whenBit r v g =>
      simp only [ConditionalCatalyst.compile, compiledEpr_whenLiterals, compiledEpr, templateSlotGate,
        ConditionalCatalyst.phaseTwos]
      have h := circuitEpr_replacement_le topo y g
      omega
  | recordGate i v g next ih =>
    simp only [ConditionalCatalyst.compile, compiledEpr_recordLiterals, compiledEpr,
      ConditionalCatalyst.phaseTwos]
    have h := circuitEpr_replacement_le topo y g
    omega
  | measure w next ih =>
    simpa only [ConditionalCatalyst.compile, compiledEpr, ConditionalCatalyst.phaseTwos] using ih

private theorem gateEprCost_cx_le (topo : DistTopology) (c t : Wire) :
    gateEprCost topo (.CX c t) ≤ 1 := by
  simp only [gateEprCost]; split_ifs <;> omega

private theorem circuitEpr_andCompute_le (topo : DistTopology) (a b q : Wire) :
    circuitEpr topo (AndGadget.andCompute a b q) ≤ 8 := by
  simp only [AndGadget.andCompute, AndGadget.parityPhase, AndGadget.xorPhase,
    List.cons_append, List.nil_append, circuitEpr, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  have h0 : ∀ w, gateEprCost topo (.H w) = 0 := fun _ => rfl
  have h1 : ∀ d k w, gateEprCost topo (.P d k w) = 0 := fun _ _ _ => rfl
  have ha := gateEprCost_cx_le topo a q
  have hb := gateEprCost_cx_le topo b q
  simp only [h0, h1]
  omega

private theorem compiledEpr_toffoliPrefix_le {n s e : Nat} (topo : DistTopology)
    (a b t q : Wire) (next : Straight n (s + 1) e) :
    compiledEpr topo (AndGadget.toffoliPrefix a b t q next) ≤ 10 + compiledEpr topo next := by
  unfold AndGadget.toffoliPrefix
  rw [compiledEpr_literals, circuitEpr_append]
  have h1 := circuitEpr_andCompute_le topo a b q
  have h2 : circuitEpr topo ([.CX q t]) ≤ 1 := by
    simp only [circuitEpr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gateEprCost]
    split_ifs <;> omega
  have h3 : gateEprCost topo (.CX a b) ≤ 1 := by
    simp only [gateEprCost]; split_ifs <;> omega
  have hH : gateEprCost topo (.H b) = 0 := rfl
  simp only [compiledEpr, hH]
  omega

private theorem compiledEpr_andGadget_lower_le {n oldStart oldFinish : Nat} (topo : DistTopology)
    (q : Wire) (p : Straight n oldStart oldFinish) :
    ∀ (start : Nat) (recs : Fin oldStart → Fin start),
      compiledEpr topo (AndGadget.lower q p start recs).program ≤
        compiledEpr topo p + 10 * AndGadget.added p := by
  induction p with
  | done => intro _ _; simp [AndGadget.lower, compiledEpr, AndGadget.added]
  | gate tg next ih =>
    intro start recs
    cases tg with
    | literal g =>
      cases g with
      | CCX a b t =>
        simp only [AndGadget.lower, compiledEpr, templateSlotGate, AndGadget.added]
        have h1 := compiledEpr_toffoliPrefix_le topo a b t q
          (AndGadget.lower q next (start + 1) (fun i => (recs i).castSucc)).program
        have h2 := ih (start + 1) (fun i => (recs i).castSucc)
        omega
      | X _ | H _ | P _ _ _ | CX _ _ =>
        simp only [AndGadget.lower, compiledEpr, templateSlotGate, AndGadget.added]
        have h2 := ih start recs
        omega
    | whenBit r v g =>
      simp only [AndGadget.lower, compiledEpr, templateSlotGate, AndGadget.added]
      have h2 := ih start recs
      omega
  | recordGate i v g next ih =>
    intro start recs
    simp only [AndGadget.lower, compiledEpr, AndGadget.added]
    have h2 := ih start recs
    omega
  | measure w next ih =>
    intro start recs
    simp only [AndGadget.lower, compiledEpr, AndGadget.added]
    exact ih (start + 1) (Fin.lastCases (Fin.last start) (fun i => (recs i).castSucc))

private theorem phaseTwos_literals {n s e : Nat} (gs : Circuit) (next : Straight n s e) :
    ConditionalCatalyst.phaseTwos (AndGadget.literals gs next) =
      (gs.map ConditionalCatalyst.phaseTwoGate).sum + ConditionalCatalyst.phaseTwos next := by
  induction gs with
  | nil => simp [AndGadget.literals]
  | cons g gs ih =>
    simp only [AndGadget.literals, List.foldr_cons, ConditionalCatalyst.phaseTwos,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem phaseTwos_toffoliPrefix {n s e : Nat}
    (a b t q : Wire) (next : Straight n (s + 1) e) :
    ConditionalCatalyst.phaseTwos (AndGadget.toffoliPrefix a b t q next) =
      1 + ConditionalCatalyst.phaseTwos next := by
  unfold AndGadget.toffoliPrefix
  rw [phaseTwos_literals]
  simp only [AndGadget.andCompute, AndGadget.parityPhase, AndGadget.xorPhase,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ConditionalCatalyst.phaseTwoGate, ConditionalCatalyst.phaseTwos]
  omega

private theorem phaseTwos_andGadget_lower {n oldStart oldFinish : Nat}
    (q : Wire) (p : Straight n oldStart oldFinish) :
    ∀ (start : Nat) (recs : Fin oldStart → Fin start),
      ConditionalCatalyst.phaseTwos (AndGadget.lower q p start recs).program =
        ConditionalCatalyst.phaseTwos p + AndGadget.added p := by
  induction p with
  | done => intro _ _; rfl
  | gate tg next ih =>
    intro start recs
    cases tg with
    | literal g =>
      cases g with
      | CCX a b t =>
        simp only [AndGadget.lower, phaseTwos_toffoliPrefix, ConditionalCatalyst.phaseTwos,
          ConditionalCatalyst.phaseTwoGate, AndGadget.added]
        rw [ih (start + 1) (fun i => (recs i).castSucc)]
        omega
      | X _ | H _ | P _ _ _ | CX _ _ =>
        simp only [AndGadget.lower, ConditionalCatalyst.phaseTwos, AndGadget.added]
        rw [ih start recs]; omega
    | whenBit r v g =>
      simp only [AndGadget.lower, ConditionalCatalyst.phaseTwos, AndGadget.added]
      rw [ih start recs]; omega
  | recordGate i v g next ih =>
    intro start recs
    simp only [AndGadget.lower, ConditionalCatalyst.phaseTwos, AndGadget.added]
    rw [ih start recs]; omega
  | measure w next ih =>
    intro start recs
    simp only [AndGadget.lower, ConditionalCatalyst.phaseTwos, AndGadget.added]
    exact ih (start + 1) (Fin.lastCases (Fin.last start) (fun i => (recs i).castSucc))

private theorem compiledEpr_compileLower_le {n oldStart oldFinish : Nat} (topo : DistTopology)
    (q y : Wire) (p : Straight n oldStart oldFinish) (start : Nat)
    (recs : Fin oldStart → Fin start) :
    compiledEpr topo (compileLower q y p start recs).program ≤
      compiledEpr topo p + 12 * AndGadget.added p + 2 * ConditionalCatalyst.phaseTwos p := by
  unfold compileLower
  dsimp only
  have h1 := compiledEpr_conditionalCatalyst_le topo y (AndGadget.lower q p start recs).program
  have h2 := compiledEpr_andGadget_lower_le topo q p start recs
  have h3 := phaseTwos_andGadget_lower q p start recs
  omega

private theorem phaseTwos_eq_zero_of_residue_zero {n s e : Nat}
    (p : Straight n s e) (h : AndGadget.residue p = 0) :
    ConditionalCatalyst.phaseTwos p = 0 := by
  induction p with
  | done => rfl
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at h
      have hg : ConditionalCatalyst.phaseTwoGate g = 0 := by
        cases g with
        | P dir k t => simp [primitivePhaseCost] at h
        | _ => rfl
      simp only [ConditionalCatalyst.phaseTwos, hg, Nat.zero_add]
      exact ih h.2
    | whenBit r v g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at h
      have hg : ConditionalCatalyst.phaseTwoGate g = 0 := by
        cases g with
        | P dir k t => simp [tCost] at h
        | _ => rfl
      simp only [ConditionalCatalyst.phaseTwos, hg, Nat.zero_add]
      exact ih h.2
  | recordGate i v g next ih =>
    simp only [AndGadget.residue, Nat.add_eq_zero_iff] at h
    have hg : ConditionalCatalyst.phaseTwoGate g = 0 := by
      cases g with
      | P dir k t => simp [tCost] at h
      | _ => rfl
    simp only [ConditionalCatalyst.phaseTwos, hg, Nat.zero_add]
    exact ih h.2
  | measure w next ih => exact ih h

private theorem compiledEpr_le_slots_add_added_of_residue_zero {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (h : AndGadget.residue p = 0) :
    compiledEpr topo p ≤ p.gateSlots + AndGadget.added p := by
  induction p with
  | done => simp [compiledEpr, Straight.gateSlots, AndGadget.added]
  | gate tg next ih =>
    cases tg with
    | literal g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at h
      have ih' := ih h.2
      cases g with
      | CCX a b t =>
        have hg : gateEprCost topo (.CCX a b t) ≤ 2 := by
          simp only [gateEprCost]; split_ifs <;> omega
        simp only [compiledEpr, templateSlotGate, Straight.gateSlots, AndGadget.added]
        omega
      | CX c t =>
        have hg : gateEprCost topo (.CX c t) ≤ 1 := by
          simp only [gateEprCost]; split_ifs <;> omega
        simp only [compiledEpr, templateSlotGate, Straight.gateSlots, AndGadget.added]
        omega
      | X _ | H _ | P _ _ _ =>
        simp only [compiledEpr, templateSlotGate, gateEprCost, Straight.gateSlots, AndGadget.added]
        omega
    | whenBit r v g =>
      simp only [AndGadget.residue, Nat.add_eq_zero_iff] at h
      have ih' := ih h.2
      have hg : gateEprCost topo g ≤ 1 := by
        cases g with
        | CCX _ _ _ => simp [tCost] at h
        | CX _ _ => simp only [gateEprCost]; split_ifs <;> omega
        | _ => simp [gateEprCost]
      simp only [compiledEpr, templateSlotGate, Straight.gateSlots, AndGadget.added]
      omega
  | recordGate i v g next ih =>
    simp only [AndGadget.residue, Nat.add_eq_zero_iff] at h
    have ih' := ih h.2
    have hg : gateEprCost topo g ≤ 1 := by
      cases g with
      | CCX _ _ _ => simp [tCost] at h
      | CX _ _ => simp only [gateEprCost]; split_ifs <;> omega
      | _ => simp [gateEprCost]
    simp only [compiledEpr, Straight.gateSlots, AndGadget.added]
    omega
  | measure w next ih => exact ih h

private theorem compiledEpr_compileLower_of_residue_zero {n oldStart oldFinish : Nat}
    (topo : DistTopology) (q y : Wire) (p : Straight n oldStart oldFinish)
    (hres : AndGadget.residue p = 0) (start : Nat) (recs : Fin oldStart → Fin start) :
    compiledEpr topo (compileLower q y p start recs).program ≤
      p.gateSlots + 13 * AndGadget.added p := by
  have h1 := compiledEpr_compileLower_le topo q y p start recs
  have h2 := phaseTwos_eq_zero_of_residue_zero p hres
  have h3 := compiledEpr_le_slots_add_added_of_residue_zero topo p hres
  omega

private theorem compiledEpr_compileProgFixed_le {n : Nat} (topo : DistTopology)
    (P : ECDSAAdd.Program) (s : Nat) :
    compiledEpr topo (compileProgFixed (n := n) P s) ≤
      3 * ECDSAAdd.Challenge.gateSlots P + 13 * ECDSAAdd.toffoliCount P := by
  unfold compileProgFixed
  rw [compiledEpr_castStraight]
  unfold CatProg.compileProg
  dsimp only
  let Pn := ECDSAAdd.Baselines.normalizeProgram P
  let raw := Bridge.translate (WEX.literalT (n := n) Pn) 0
  have hres : AndGadget.residue raw = 0 := WEXCredit.literal_residue Pn 0
  have h1 := compiledEpr_compileLower_of_residue_zero topo qWire yWire raw hres s Fin.elim0
  have hsl : raw.gateSlots ≤ 3 * ECDSAAdd.Challenge.gateSlots P := by
    change (CatProg.noT (n := n) (start := 0) P).prog.gateSlots ≤ _
    exact CatProg.noT_slots P
  have hadd : AndGadget.added raw = ECDSAAdd.toffoliCount Pn := by
    have he := WEXCredit.exact_t raw hres (fun _ => false) Fin.elim0
    have ht : (raw.instantiate (fun _ => false) Fin.elim0).tCount = 7 * ECDSAAdd.toffoliCount Pn :=
      WEX.literal_program_tCount Pn 0 (fun _ => false) Fin.elim0
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  have hnorm : ECDSAAdd.toffoliCount Pn ≤ ECDSAAdd.toffoliCount P :=
    ECDSAAdd.Baselines.normalize_toffoli P
  dsimp only [raw, Pn] at h1 hsl hadd hnorm
  omega

private theorem compiledEpr_xMeasureReg {n : Nat} (topo : DistTopology) (ws : List Wire) :
    ∀ s, compiledEpr topo (xMeasureReg (n := n) ws s) = 0 := by
  induction ws with
  | nil => intro _; rfl
  | cons w ws ih =>
    intro s
    simp only [xMeasureReg, compiledEpr_castStraight, compiledEpr]
    exact ih (s + 1)

private theorem compiledEpr_clLoadWord {n s : Nat} (topo : DistTopology)
    (ws : List Wire) (v : ClVec ws.length s) :
    compiledEpr topo (clLoadWord (n := n) ws v) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [clLoadWord, compiledEpr, gateEprCost, Nat.zero_add]
    exact ih _

private theorem compiledEpr_sampleUniformBits {n : Nat} (topo : DistTopology)
    (w : Wire) (m : Nat) :
    ∀ s, compiledEpr topo (sampleUniformBits (n := n) w m s) = 0 := by
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro s
    simp only [sampleUniformBits, compiledEpr_castFinish, compiledEpr, templateSlotGate,
      gateEprCost, Nat.zero_add]
    exact ih (s + 1)

private theorem compiledEpr_resetProgram (n start : Nat) (topo : DistTopology) (ws : List Wire) :
    compiledEpr topo (resetProgram n start ws) = 0 := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
    simp only [resetProgram, compiledEpr_castFinish, compiledEpr]
    exact ih (start + 1)

private theorem compiledEpr_prepareOuterBank {n s e : Nat} (topo : DistTopology)
    (ws : List Wire) (next : Straight n s e) :
    compiledEpr topo (prepareOuterBank ws next) = compiledEpr topo next := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [prepareOuterBank, List.foldr_cons, compiledEpr, templateSlotGate, gateEprCost,
      Nat.zero_add]
    exact ih

private theorem compiledEpr_feedbackProgram {n s e : Nat} (topo : DistTopology)
    (dir : PhaseDir) (w : Wire) (indices : List (Fin s)) (k : Nat) (next : Straight n s e) :
    compiledEpr topo (feedbackProgram dir w indices k next) = compiledEpr topo next := by
  induction indices generalizing k with
  | nil => rfl
  | cons i is ih =>
    simp only [feedbackProgram, compiledEpr, gateEprCost, Nat.zero_add]
    exact ih (k + 1)

private theorem phaseTwos_feedbackProgram_le {n s e : Nat}
    (dir : PhaseDir) (w : Wire) (indices : List (Fin s)) (k : Nat) (next : Straight n s e) :
    ConditionalCatalyst.phaseTwos (feedbackProgram dir w indices k next) ≤
      (if k ≤ 2 then 1 else 0) + ConditionalCatalyst.phaseTwos next := by
  induction indices generalizing k with
  | nil => simp [feedbackProgram]
  | cons i is ih =>
    simp only [feedbackProgram, ConditionalCatalyst.phaseTwos]
    have hrec := ih (k + 1)
    match k with
    | 0 | 1 =>
      simp only [ConditionalCatalyst.phaseTwoGate] at hrec ⊢
      split_ifs at hrec ⊢ <;> omega
    | 2 =>
      simp only [ConditionalCatalyst.phaseTwoGate] at hrec ⊢
      split_ifs at hrec ⊢ <;> omega
    | k' + 3 =>
      simp only [ConditionalCatalyst.phaseTwoGate] at hrec ⊢
      split_ifs at hrec ⊢ <;> omega

private theorem compiledEpr_fourierProgram_compiled (n : Nat) (topo : DistTopology)
    (y : Wire) (dir : PhaseDir) (ws : List Wire) :
    ∀ (start : Nat) (prior : List (Fin start)),
      compiledEpr topo (ConditionalCatalyst.compile y (fourierProgram n dir ws start prior)) ≤
        2 * ws.length := by
  have h1 : ∀ (ws : List Wire) (start : Nat) (prior : List (Fin start)),
      compiledEpr topo (fourierProgram n dir ws start prior) = 0 := by
    intro ws
    induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih =>
      intro start prior
      simp only [fourierProgram, compiledEpr_castFinish, compiledEpr_feedbackProgram, compiledEpr]
      exact ih _ _
  have h2 : ∀ (ws : List Wire) (start : Nat) (prior : List (Fin start)),
      ConditionalCatalyst.phaseTwos (fourierProgram n dir ws start prior) ≤ ws.length := by
    intro ws
    induction ws with
    | nil => intro _ _; simp [fourierProgram, ConditionalCatalyst.phaseTwos]
    | cons w ws ih =>
      intro start prior
      have hcf : ∀ {e₁ e₂} (heq : e₁ = e₂) (p : Straight n start e₁),
          ConditionalCatalyst.phaseTwos (castFinish heq p) = ConditionalCatalyst.phaseTwos p := by
        rintro _ _ rfl _; rfl
      simp only [fourierProgram, hcf, List.length_cons]
      have hf := phaseTwos_feedbackProgram_le dir w prior 2
        (.measure w (fourierProgram n dir ws (start + 1) (Fin.last start :: prior.map Fin.castSucc)))
      simp only [ConditionalCatalyst.phaseTwos, le_refl, ↓reduceIte] at hf
      have hih := ih (start + 1) (Fin.last start :: prior.map Fin.castSucc)
      omega
  intro start prior
  have hc := compiledEpr_conditionalCatalyst_le topo y (fourierProgram n dir ws start prior)
  have hz := h1 ws start prior
  have hp := h2 ws start prior
  omega

/-! ## Section 3. Component Entanglement Bounds for `Schedule27` under `topo4` -/

attribute [local irreducible]
  Single.axis Single.fixedEntry CatAxis.axisCat
  Readout5.suffix5 Readout6.suffix6 resetProgram
  ConditionalCatalyst.compile AndGadget.lower AndGadget.added AndGadget.residue compileLower
  r0Prepare r0Compute r0TotalLen r0ComputeLen
  signedBodyCore1355 signedBodyDet1355 bodyDet1355 bodyCoreLen bodyDetLen sampleUniformBits
  loadRSubClear256 loadRSubLen ss2Compiled ss3Compiled compileProgFixed compileProgLen
  rawFixup16 compiledFixup16 rawFixup17 compiledFixup17 tree8_16 tree9_17 fixupBackend
  yBlindDivPre yBlindMulPost yBlindOneChunk yBlindChunksLoop yBlindExactRSub yBlindAddConst
  clQromLoad clQromClear winAddProg clChunkTableP clMul2PowModP clNegModP clDotTableP
  pmDivPhys pmMulPhys lowQSquare lowQXRSub lowQYRSub lowQCondNegY
  rawEntry27Cat fullProgram27Cat program27Cat readout27Cat entryTrim18 specializeEntry27
  leftHeadCatWin27 rightHeadCatWin27 bodyCatWin27
  Schedule27Actual.entry Schedule27Actual.layout
  DistributedCompiler.compileEntry DistributedCompiler.remapLayout

private theorem compiledEpr_r0Prepare {n : Nat} (start : Nat) :
    compiledEpr topo4 (r0Prepare (n := n) 2 3 pointX pointY pointX_len pointY_len start) = 0 := by
  unfold r0Prepare
  rw [compiledEpr_castStraight, compiledEpr_append, compiledEpr_append, compiledEpr_append]
  rw [compiledEpr_sampleUniformBits, compiledEpr_clLoadWord, compiledEpr_clLoadWord]
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) 2 3 (by decide) (start + 256)
    (slotVec 256 start 0 1 (start + 256) (fun i => by omega))).exists_eval
  have hcomp : compiledEpr topo4 (r0Compute (n := n) 2 3 (start + 256)
      (slotVec 256 start 0 1 (start + 256) (fun i => by omega))) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo4 (0 : Fin 4) ([2, 3])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> decide)
      _ hsd.wires
  omega

private theorem compiledEpr_readout27Cat :
    compiledEpr topo4 readout27Cat = 0 := by
  have hw : Within ([0, 1]) readout27Cat := by
    apply within_of_instantiate readout27Cat ([0, 1])
    intro read h
    unfold readout27Cat readoutL27 readoutR27
    rw [castFinish_instantiate]
    apply outer_append_support _ _ read h ([0, 1])
    · rw [castFinish_instantiate]; exact Readout5.suffix5_support _ _ _ _ read h
    · intro h1; rw [castFinish_instantiate]; exact Readout6.suffix6_support _ _ _ _ read h1
  exact compiledEpr_eq_zero_of_within_qpu topo4 (0 : Fin 4) ([0, 1])
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide)
    readout27Cat hw

private theorem compiledEpr_ss2Compiled_le {k : Nat} (hk : k = 16 ∨ k = 17)
    (field : PointField) (s : Nat) :
    compiledEpr topo4 (ss2Compiled hk field s) ≤ if k = 16 then 13400000 else 26800000 := by
  unfold ss2Compiled
  rw [compiledEpr_castStraight]
  have hg := ss2Lo_geo hk field
  have hres := (ss2Lo k field).loadProg_residue 0
  have h1 := compiledEpr_compileLower_of_residue_zero topo4 qWire yWire
    ((ss2Lo k field).loadProg 0) hres s Fin.elim0
  have hsl := (ss2Lo k field).loadProg_slots hg 0
  have hl1 : (ss2Lo k field).selBits.length = k - 2 := by
    rcases hk with rfl | rfl <;> simp [ss2Lo, bitsW_len]
  have hl2 : (ss2Lo k field).ports.length = 196 := by
    simp [ss2Lo, fieldPorts_length, cWordLo_len]
  have hadd : AndGadget.added ((ss2Lo k field).loadProg 0) = 2 ^ (k - 2) - 1 + 3 * 196 := by
    have he := WEXCredit.exact_t _ hres (fun _ => false) Fin.elim0
    have ht := (ss2Lo k field).loadProg_tCount (fun _ => false) hg 0 Fin.elim0
    rw [hl1, hl2] at ht
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  rw [hl1, hl2] at hsl
  rw [hadd] at h1
  rcases hk with rfl | rfl <;> (norm_num at hsl h1 ⊢; omega)

private theorem compiledEpr_ss3Compiled_le {k : Nat} (hk : k = 16 ∨ k = 17)
    (field : PointField) (s : Nat) :
    compiledEpr topo4 (ss3Compiled hk field s) ≤ if k = 16 then 4200000 else 8400000 := by
  unfold ss3Compiled
  rw [compiledEpr_castStraight]
  have hg := ss3Hi_geo hk field
  have hres := (ss3Hi k field).loadProg_residue 0
  have h1 := compiledEpr_compileLower_of_residue_zero topo4 qWire yWire
    ((ss3Hi k field).loadProg 0) hres s Fin.elim0
  have hsl := (ss3Hi k field).loadProg_slots hg 0
  have hl1 : (ss3Hi k field).selBits.length = k - 3 := by
    rcases hk with rfl | rfl <;> simp [ss3Hi, bitsW_len]
  have hl2 : (ss3Hi k field).ports.length = 60 := by
    simp [ss3Hi, fieldPorts_length, cWordHi_len]
  have hadd : AndGadget.added ((ss3Hi k field).loadProg 0) = 2 ^ (k - 3) - 1 + 7 * 60 := by
    have he := WEXCredit.exact_t _ hres (fun _ => false) Fin.elim0
    have ht := (ss3Hi k field).loadProg_tCount (fun _ => false) hg 0 Fin.elim0
    rw [hl1, hl2] at ht
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  rw [hl1, hl2] at hsl
  rw [hadd] at h1
  rcases hk with rfl | rfl <;> (norm_num at hsl h1 ⊢; omega)

private theorem compiledEpr_loadRSubClear256_le {k : Nat} (hk : k = 16 ∨ k = 17)
    (field : PointField) (rsubProg : ECDSAAdd.Program)
    (hr : rsubProg = lowQXRSub ∨ rsubProg = lowQYRSub) (s : Nat) :
    compiledEpr topo4 (loadRSubClear256 hk field rsubProg s) ≤
      if k = 16 then 17700000 else 35300000 := by
  unfold loadRSubClear256
  rw [compiledEpr_castStraight, compiledEpr_append, compiledEpr_append, compiledEpr_append,
    compiledEpr_append, compiledEpr_append, compiledEpr_append, compiledEpr_append]
  rw [compiledEpr_castStraight, compiledEpr_castStraight, compiledEpr_castStraight,
    compiledEpr_xMeasureReg, compiledEpr_xMeasureReg, compiledEpr_xMeasureReg]
  have hss2 := compiledEpr_ss2Compiled_le hk field s
  have hss3 := compiledEpr_ss3Compiled_le hk field (s + ss2Fin k + 588)
  have hcp := compiledEpr_compileProgFixed_le (n := 2 ^ k) topo4 rsubProg
    (s + ss2Fin k + 588 + ss3Fin k + 420)
  have hr_b : 3 * ECDSAAdd.Challenge.gateSlots rsubProg + 13 * ECDSAAdd.toffoliCount rsubProg ≤ 61000 := by
    rcases hr with rfl | rfl
    · have h1 := lowQXRSub_slots; have h2 := lowQXRSub_counts.1; omega
    · have h1 := lowQYRSub_slots; have h2 := lowQYRSub_counts.1; omega
  have htog : ∀ s', compiledEpr topo4
      (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X rootWire))
        (.gate (.literal (.X guardWire)) .done)) = 0 := fun _ => rfl
  rw [htog, htog]
  rcases hk with rfl | rfl
  · simp only [↓reduceIte] at hss2 hss3 ⊢; omega
  · simp only [show (17 : Nat) ≠ 16 by decide, ↓reduceIte] at hss2 hss3 ⊢; omega

private theorem compiledEpr_yBlindExactRSub_le {n s : Nat} (kVec : ClVec 256 s) :
    compiledEpr topo4 (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
      ybTmp_len kVec) ≤ 520000 := by
  have h1 := compiledEpr_le_two_mul_gateSlots topo4
    (yBlindExactRSub (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec)
  have h2 := yBlindExactRSub_slots (n := n) qWire yWire ybTmp pointY ybCarry ybCout ybCin ybZpad
    ybTmp_len pointY_len ybCarry_len kVec
  exact h1.trans (by omega)

private theorem compiledEpr_yBlindAddConst_le {n s : Nat} (kVec : ClVec ybTmp.length s) :
    compiledEpr topo4 (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec) ≤ 160000 := by
  have h1 := compiledEpr_le_two_mul_gateSlots topo4
    (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad kVec)
  have h2 := yBlindAddConst_slots (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
    ybCout ybCin ybZpad kVec (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len
  have h2' : (yBlindAddConst (n := n) qWire yWire ybFK ybFW ybTmp pointY ybCarry
      ybCout ybCin ybZpad kVec).gateSlots ≤ 80000 :=
    h2.trans (by dsimp only [ybFK, ybFW]; omega)
  omega

private theorem compiledEpr_clQromClear_le {n s : Nat} (a : Wire) (rest : List Wire)
    (hr : rest.length ≤ 5)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec ybTmp.length s) :
    compiledEpr topo4 (clQromClear (n := n) qWire yWire ybCl0 ybCl1 a rest
      (ybCarry.take rest.length) ybTmp tbl) ≤ 14000 := by
  unfold clQromClear
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_xMeasureReg]
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) (s + ybTmp.length)
    (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec ybTmp.length s 0 1 (s + ybTmp.length) (fun i => by omega))).exists_eval
  have hdot : compiledEpr topo4 (clDotTableP (n := n) ybCl0 ybCl1 (2 ^ (rest.length + 1))
      (s + ybTmp.length) (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec ybTmp.length s 0 1 (s + ybTmp.length) (fun i => by omega))) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo4 (2 : Fin 4) ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact owner4_ybCl0
        · exact owner4_ybCl1)
      _ hsd.wires
  have hlen : (ybCarry.take rest.length).length = rest.length := by
    rw [List.length_take, ybCarry_len]; omega
  have h3 := compiledEpr_le_two_mul_gateSlots topo4
    (unaryIterRoot (n := n) qWire yWire
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ (rest.length + 1))
            (s + ybTmp.length) idx hidx)) ctrl
        else .done)
      a rest (ybCarry.take rest.length)
      (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1)) le_rfl)
  have h3s := unaryIterRoot_slots (n := n) qWire yWire
    (fun cur hle ctrl idx =>
      if hidx : idx < 2 ^ (rest.length + 1) then
        clZGate (Fin.castLE hle (clDotTableSlot ybTmp.length (2 ^ (rest.length + 1))
          (s + ybTmp.length) idx hidx)) ctrl
      else .done)
    3 (fun cur hle ctrl idx => by
      dsimp only
      split_ifs
      · simp [clZGate, Straight.gateSlots]
      · simp [Straight.gateSlots])
    a rest (ybCarry.take rest.length) hlen
    (s + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1)) le_rfl
  have hpow : 2 ^ (rest.length + 1) ≤ 64 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show rest.length + 1 ≤ 6 by omega)).trans (by decide)
  omega

private theorem compiledEpr_yBlindOneChunk_le {n s : Nat} (a : Wire) (rest : List Wire)
    (hr : rest.length ≤ 5) (base : ClVec 256 s) :
    compiledEpr topo4 (yBlindOneChunk (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW a rest
      ybTmp pointY ybCarry ybCout ybCin ybZpad base) ≤ 220000 := by
  unfold yBlindOneChunk
  rw [compiledEpr_castStraight, compiledEpr_append, compiledEpr_append, compiledEpr_append,
    compiledEpr_append]
  have hcl_qpu : ∀ w ∈ ([ybCl0, ybCl1] : List Wire), topo4.owner w = (2 : Fin 4) := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact owner4_ybCl0
    · exact owner4_ybCl1
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (2 ^ (rest.length + 1)) s base).exists_eval
  have hp1 : compiledEpr topo4 (clChunkTableP (n := n) ybCl0 ybCl1 (2 ^ (rest.length + 1)) s base) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo4 (2 : Fin 4) ([ybCl0, ybCl1]) hcl_qpu _ hsd1.wires
  have hlen : (ybCarry.take rest.length).length = rest.length := by
    rw [List.length_take, ybCarry_len]; omega
  have hp2_epr := compiledEpr_le_two_mul_gateSlots topo4
    (clQromLoad (n := n) qWire yWire a rest (ybCarry.take rest.length) ybTmp
      (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))
  have hp2_sl := clQromLoad_slots (n := n) qWire yWire a rest (ybCarry.take rest.length) ybTmp hlen
    (fun v hv i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)
  have htmp_eq : ybTmp.length = 256 := ybTmp_len
  have hp3_epr := compiledEpr_le_two_mul_gateSlots topo4
    (winAddProg (n := n) (s := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1))
      qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad)
  have hp3_sl : (winAddProg (n := n)
      (s := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1))
      qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad).gateSlots ≤ 80000 :=
    (winAddProg_slots (n := n)
      (s := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1))
      qWire yWire ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len).trans
      (by dsimp only [ybFK, ybFW]; omega)
  let s3 := s + 256 + 3589 * 2 ^ (rest.length + 1) + 4 * (2 ^ rest.length - 1) +
    winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  have hp4 := compiledEpr_clQromClear_le (n := n) (s := s3) a rest hr
    (fun v hv => castVec (show s + 256 + 3589 * 2 ^ (rest.length + 1) ≤ s3 by omega)
      (fun i => clChunkTableEntry (2 ^ (rest.length + 1)) s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))
  let s4 := s3 + ybTmp.length + 2 ^ (rest.length + 1) * (2 * ybTmp.length + 1) + 4 * (2 ^ rest.length - 1)
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1
    (rest.length + 1) s4 (castVec (show s ≤ s4 by omega) base)).exists_eval
  have hp5 : compiledEpr topo4 (clMul2PowModP (n := n) ybCl0 ybCl1 (rest.length + 1) s4
      (castVec (show s ≤ s4 by omega) base)) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo4 (2 : Fin 4) ([ybCl0, ybCl1]) hcl_qpu _ hsd5.wires
  have hpow : 2 ^ (rest.length + 1) ≤ 64 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show rest.length + 1 ≤ 6 by omega)).trans (by decide)
  have hmul_tmp : 2 ^ (rest.length + 1) * ybTmp.length ≤ 64 * 256 := by
    rw [htmp_eq]; exact Nat.mul_le_mul_right 256 hpow
  dsimp only [s3, s4] at hp4 hp5 ⊢
  omega

private theorem compiledEpr_yBlindChunksLoop_le {n : Nat}
    (chunks : List (Wire × List Wire)) (hch : ∀ ch ∈ chunks, ch.2.length ≤ 5) :
    ∀ (s : Nat) (base : ClVec 256 s),
      compiledEpr topo4 (yBlindChunksLoop (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW
        ybTmp pointY ybCarry ybCout ybCin ybZpad chunks s base) ≤ 220000 * chunks.length := by
  induction chunks with
  | nil => intro _ _; simp [yBlindChunksLoop, compiledEpr_castStraight, compiledEpr]
  | cons ch cs ih =>
    intro s base
    rcases ch with ⟨a, rest⟩
    simp only [yBlindChunksLoop, compiledEpr_castStraight, compiledEpr_append, List.length_cons]
    have h1 := compiledEpr_yBlindOneChunk_le (n := n) a rest (hch (a, rest) List.mem_cons_self) base
    have h2 := ih (fun c hc => hch c (List.mem_cons_of_mem _ hc))
      (s + chunkStepLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length)
      (yBlindOneChunkBaseOut ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad rest.length s base)
    omega

private theorem compiledEpr_yBlindDivPre_le {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    compiledEpr topo4 (yBlindDivPre (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) ≤ 10400000 := by
  unfold yBlindDivPre
  rw [compiledEpr_castStraight, compiledEpr_append, compiledEpr_append, compiledEpr_append]
  have h1 := compiledEpr_yBlindExactRSub_le (n := n) k0Vec
  have hmem : ∀ ch ∈ split6_4 pointX, ch.2.length ≤ 5 := fun ch hch => by
    have := (split6_4_chunk_props pointX ch hch).1; omega
  have hlen : (split6_4 pointX).length ≤ 44 := by decide
  let s1 := s + exactRSubMeas ybTmp pointY ybCarry ybCout ybCin ybZpad
  have h2 := (compiledEpr_yBlindChunksLoop_le (n := n) (split6_4 pointX) hmem s1
    (castVec (by omega) kVec)).trans (Nat.mul_le_mul_left 220000 hlen)
  let s2 := s1 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  obtain ⟨_, hsd3, _, _⟩ := (clNegModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1 s2
    (castVec (by omega) k0Vec)).exists_eval
  have h3 : compiledEpr topo4 (clNegModP (n := n) ybCl0 ybCl1 s2 (castVec (by omega) k0Vec)) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo4 (2 : Fin 4) ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact owner4_ybCl0
        · exact owner4_ybCl1)
      _ hsd3.wires
  have h4 := compiledEpr_yBlindAddConst_le (n := n) (vec256ToTmp ybTmp_len (clNegModPOut s2))
  dsimp only [s1, s2] at h2 h3 h4
  omega

private theorem compiledEpr_yBlindMulPost_le {n s : Nat} (kVec k0Vec : ClVec 256 s) :
    compiledEpr topo4 (yBlindMulPost (n := n) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX
      ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len kVec k0Vec) ≤ 10400000 := by
  unfold yBlindMulPost
  rw [compiledEpr_castStraight, compiledEpr_append, compiledEpr_append, compiledEpr_append]
  have h1 := compiledEpr_yBlindAddConst_le (n := n) (vec256ToTmp ybTmp_len k0Vec)
  let s1 := s + winAddMeas ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  obtain ⟨_, hsd2, _, _⟩ := (clNegModP_spec (n := n) ybCl0 ybCl1 ybCl0_ne_ybCl1 s1
    (castVec (by omega) kVec)).exists_eval
  have h2 : compiledEpr topo4 (clNegModP (n := n) ybCl0 ybCl1 s1 (castVec (by omega) kVec)) = 0 :=
    compiledEpr_eq_zero_of_straightWires_qpu topo4 (2 : Fin 4) ([ybCl0, ybCl1])
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact owner4_ybCl0
        · exact owner4_ybCl1)
      _ hsd2.wires
  have hmem : ∀ ch ∈ split6_4 pointX, ch.2.length ≤ 5 := fun ch hch => by
    have := (split6_4_chunk_props pointX ch hch).1; omega
  have hlen : (split6_4 pointX).length ≤ 44 := by decide
  let s2 := s1 + 3330
  have h3 := (compiledEpr_yBlindChunksLoop_le (n := n) (split6_4 pointX) hmem s2
    (clNegModPOut s1)).trans (Nat.mul_le_mul_left 220000 hlen)
  let s3 := s2 + chunksTotalLen ybFK ybFW ybTmp pointY ybCarry ybCout ybCin ybZpad (split6_4 pointX)
  have h4 := compiledEpr_yBlindExactRSub_le (n := n) (castVec (show s ≤ s3 by omega) k0Vec)
  dsimp only [s1, s2, s3] at h2 h3 h4
  omega

/-- All wires of `rawFixup16` lie in `836..1174` (QPU 2), so `rawFixup16` has `0` ebits
    and `compiledFixup16` has `≤ 12 * 502 = 6,024` ebits! -/
private theorem compiledEpr_compiledFixup16_le (data : List (MeasuredClear.ClearPort (2 ^ 16)))
    (cur : Nat) (rs : List (Fin cur)) :
    compiledEpr topo4 (compiledFixup16 data cur rs).prog ≤ 7000 := by
  unfold compiledFixup16
  dsimp only [CatProg.append, CatProg.lit]
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_literalProgram, compiledEpr_literalProgram]
  have hx0 : circuitEpr topo4 ([.X rootWire]) = 0 := rfl
  rw [hx0]
  have hwithin : NaiveChallenge.straightWires (rawFixup16 data cur rs) ⊆ List.range' 836 339 := by
    let S := List.range' 836 339
    have hmS (w : Nat) (hlo : 836 ≤ w) (hhi : w < 1175) : w ∈ S :=
      List.mem_range'_1.mpr ⟨hlo, by omega⟩
    unfold rawFixup16
    refine MeasuredClear.fixupProgram_within8 data rs low8_1355 hot8_1355 tree8_16 rootWire
      fixScratch_1355 fixPaths8_1355 S
      (hmS rootWire (by decide) (by decide))
      (hmS fixScratch_1355 (by decide) (by decide))
      (fun i => hmS _ (by dsimp only [low8_1355, Wire]; omega) (by have := i.isLt; dsimp only [low8_1355, Wire]; omega))
      (fun i => hmS _ (by dsimp only [hot8_1355, Wire]; omega) (by have := i.isLt; dsimp only [hot8_1355, Wire]; omega))
      (fun w hw => by
        unfold tree8_16 at hw
        have h1 : w ∈ high8_16 := (tableAddressTree_mem_index high8_16 0 1 w).mp hw
        simp only [high8_16, List.mem_range'_1] at h1
        exact hmS w (by omega) (by omega))
      (fun w hw => by
        simp only [fixPaths8_1355, List.mem_range'_1] at hw
        exact hmS w (by omega) (by omega))
  have hraw0 : compiledEpr topo4 (rawFixup16 data cur rs) = 0 :=
    compiledEpr_eq_zero_of_naiveStraightWires_qpu topo4 (2 : Fin 4) (List.range' 836 339)
      (fun w hw => by
        have h := List.mem_range'_1.mp hw
        exact owner4_qpu2_range h.1 (by omega))
      _ hwithin
  have hres : AndGadget.residue (rawFixup16 data cur rs) = 0 := by
    unfold rawFixup16
    exact MeasuredClear.fixupProgram_residue8 data rs low8_1355 hot8_1355 tree8_16 rootWire
      fixScratch_1355 fixPaths8_1355
  have hadd : AndGadget.added (rawFixup16 data cur rs) = 502 := by
    unfold rawFixup16
    have hres' := MeasuredClear.fixupProgram_residue8 data rs low8_1355 hot8_1355 tree8_16 rootWire
      fixScratch_1355 fixPaths8_1355
    have he := WEXCredit.exact_t _ hres' (fun _ => false) (fun _ => false)
    have hlay : tree8_16.Layout rootWire fixPaths8_1355 := by
      unfold tree8_16; exact tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
    have hnodes : tree8_16.internalNodes = 255 := by
      have h := tableAddressTree_nodes high8_16 0 1
      have hl : high8_16.length = 8 := by decide
      rw [hl] at h; unfold tree8_16; omega
    have ht := MeasuredClear.fixupProgram_tCount8 data rs low8_1355 hot8_1355 tree8_16 rootWire
      fixScratch_1355 fixPaths8_1355 hlay (fun _ => false) (fun _ => false)
    rw [hnodes] at ht
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  have hcl := compiledEpr_compileLower_le topo4 qWire yWire (rawFixup16 data cur rs) cur id
  have hp2 := phaseTwos_eq_zero_of_residue_zero (rawFixup16 data cur rs) hres
  rw [hraw0, hadd, hp2] at hcl
  omega

private theorem topo4_owner (w : Wire) : topo4.owner w = owner4 w := rfl

/-- Exact entanglement cost of `recordLeaf` when `control` and `scratch` are both on QPU 2:
    `0` for ports whose target is on QPU 2, `2` for remote targets. -/
private theorem compiledEpr_recordLeaf_qpu2 {n base : Nat}
    (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (row control start : Nat) (hb : base ≤ start)
    (hctrl : owner4 control = 2) (hscr : owner4 scratch = 2) :
    compiledEpr topo4 (MeasuredClear.recordLeaf ports scratch row control start hb) =
      (ports.map fun p => if owner4 p.target = 2 then 0 else 2).sum := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
    simp only [MeasuredClear.recordLeaf, compiledEpr_append, List.map_cons, List.sum_cons, ih]
    congr 1
    simp only [MeasuredClear.mixedCX, compiledEpr, templateSlotGate, gateEprCost, topo4_owner,
      hctrl, hscr, ↓reduceIte, Nat.zero_add, Nat.add_zero]
    by_cases ht : owner4 p.target = 2
    · simp [ht]
    · have hne : (2 : Fin 4) ≠ owner4 p.target := fun h => ht h.symm
      simp [ht, hne]

private theorem compiledEpr_recordLookup_qpu2 {n base : Nat}
    (ports : List (MeasuredClear.RecordPort n base)) (scratch : Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hl : tree.Layout root paths)
    (hscr : owner4 scratch = 2) (hroot : owner4 root = 2)
    (hpaths : ∀ w ∈ paths, owner4 w = 2)
    (hidx : ∀ w ∈ tree.indexWires, owner4 w = 2) :
    ∀ (start : Nat) (hb : base ≤ start),
      compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch
        (MeasuredClear.recordUnaryOps tree root paths) start hb) =
      tree.leaves * (ports.map fun p => if owner4 p.target = 2 then 0 else 2).sum := by
  have happ : ∀ (ops₁ ops₂ : List MeasuredClear.RecordLookupOp) (start : Nat) (hb : base ≤ start),
      compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch (ops₁ ++ ops₂) start hb) =
        compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch ops₁ start hb) +
        compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch ops₂
          (start + MeasuredClear.recordMeasurements ops₁) (hb.trans (Nat.le_add_right _ _))) := by
    intro ops₁
    induction ops₁ with
    | nil =>
      intro ops₂ start hb
      simp [MeasuredClear.recordLookupProgram, MeasuredClear.recordMeasurements, compiledEpr]
    | cons op ops₁ ih =>
      intro ops₂ start hb
      cases op with
      | gates gs =>
        simp only [List.cons_append, MeasuredClear.recordLookupProgram,
          MeasuredClear.recordMeasurements, compiledEpr_append]
        rw [ih ops₂ start hb]; omega
      | leaf row control =>
        simp only [List.cons_append, MeasuredClear.recordLookupProgram,
          MeasuredClear.recordMeasurements, compiledEpr_append]
        rw [ih ops₂ start hb]; omega
      | erase a b t =>
        simp only [List.cons_append, MeasuredClear.recordLookupProgram,
          MeasuredClear.recordMeasurements, compiledEpr_castFinish, compiledEpr_append]
        have hstep := ih ops₂ (start + 1) (hb.trans (Nat.le_succ start))
        have hEq : start + 1 + MeasuredClear.recordMeasurements ops₁ =
            start + (1 + MeasuredClear.recordMeasurements ops₁) := by omega
        have hcast_rl : ∀ {s₁ s₂ : Nat} (hs : s₁ = s₂) (hb₁ : base ≤ s₁) (hb₂ : base ≤ s₂),
            compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch ops₂ s₁ hb₁) =
            compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch ops₂ s₂ hb₂) := by
          rintro _ _ rfl _ _; rfl
        rw [hstep, hcast_rl hEq _ (hb.trans (Nat.le_add_right _ _))]
        omega
  induction hl with
  | leaf row root paths hn =>
    intro start hb
    simp only [MeasuredClear.recordUnaryOps, MeasuredClear.recordLookupProgram,
      compiledEpr_append, compiledEpr, Nat.add_zero, UnaryActionTree.leaves, Nat.one_mul]
    exact compiledEpr_recordLeaf_qpu2 ports scratch row root start hb hroot hscr
  | node bit root path zero one rest _ _ _ ihz iho =>
    intro start hb
    have hbit : owner4 bit = 2 := hidx bit (by simp [UnaryActionTree.indexWires])
    have hpath : owner4 path = 2 := hpaths path List.mem_cons_self
    have hrest : ∀ w ∈ rest, owner4 w = 2 := fun w hw => hpaths w (List.mem_cons_of_mem _ hw)
    have hidxZ : ∀ w ∈ zero.indexWires, owner4 w = 2 := fun w hw =>
      hidx w (by simp [UnaryActionTree.indexWires, hw])
    have hidxO : ∀ w ∈ one.indexWires, owner4 w = 2 := fun w hw =>
      hidx w (by simp [UnaryActionTree.indexWires, hw])
    simp only [MeasuredClear.recordUnaryOps, UnaryActionTree.leaves]
    rw [happ, happ, happ, happ]
    have hcz : compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch
        ([.gates (computeZeroAnd root bit path)]) start hb) = 0 := by
      simp only [MeasuredClear.recordLookupProgram, compiledEpr_append, compiledEpr, Nat.add_zero,
        compiledEpr_literalProgram, computeZeroAnd, circuitEpr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, gateEprCost, topo4_owner, hroot, hbit, hpath, ↓reduceIte]
    have hcx : ∀ s' hb', compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch
        ([.gates ([.CX root path])]) s' hb') = 0 := fun _ _ => by
      simp only [MeasuredClear.recordLookupProgram, compiledEpr_append, compiledEpr, Nat.add_zero,
        compiledEpr_literalProgram, circuitEpr, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, gateEprCost, topo4_owner, hroot, hpath, ↓reduceIte]
    have hend : ∀ s' hb', compiledEpr topo4 (MeasuredClear.recordLookupProgram ports scratch
        ([.gates ([.CX root path]), .gates ([.X bit]), .erase root bit path, .gates ([.X bit])]) s' hb') = 0 := by
      intro s' hb'
      simp only [MeasuredClear.recordLookupProgram, compiledEpr_append, compiledEpr_castFinish,
        compiledEpr_literalProgram, compiledEpr, circuitEpr, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, gateEprCost, topo4_owner, hroot, hbit, hpath, ↓reduceIte,
        Nat.add_zero, Nat.zero_add]
      simp only [andEraseProgram, recordGates, controlledZ, compiledEpr, templateSlotGate,
        gateEprCost, topo4_owner, hroot, hbit, hpath, ↓reduceIte]
    rw [hcz, hcx, hend, ihz hpath hrest hidxZ, iho hpath hrest hidxO]
    ring

private theorem range'_map_sum_const (f : Nat → Nat) (c : Nat) :
    ∀ (a n : Nat), (∀ w, a ≤ w → w < a + n → f w = c) →
      ((List.range' a n).map f).sum = n * c
  | _, 0, _ => by simp
  | a, n + 1, h => by
    simp only [List.range'_succ, List.map_cons, List.sum_cons, h a (le_refl a) (by omega)]
    rw [range'_map_sum_const f c (a + 1) n (fun w h1 h2 => h w (by omega) (by omega))]
    ring

private theorem hot9_remote_sum :
    (List.ofFn (fun i : Fin 512 => if owner4 (hot9_1355 i) = 2 then 0 else 2)).sum = 420 := by
  let g : Nat → Nat := fun i =>
    if owner4 (if i < 482 then 873 + i else 519 + (i - 482)) = 2 then 0 else 2
  have hlist : List.ofFn (fun i : Fin 512 => if owner4 (hot9_1355 i) = 2 then 0 else 2) =
      (List.range 512).map g := by
    apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range])
    intro i hi _
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, hot9_1355, g]
  rw [hlist, List.range_eq_range']
  have hsplit : List.range' 0 512 =
      List.range' 0 302 ++ List.range' 302 180 ++ List.range' 482 30 := by
    have h1 : List.range' 0 302 ++ List.range' 302 180 = List.range' 0 482 := by
      simpa using (List.range'_append (s := 0) (m := 302) (n := 180)).symm
    have h2 : List.range' 0 482 ++ List.range' 482 30 = List.range' 0 512 := by
      simpa using (List.range'_append (s := 0) (m := 482) (n := 30)).symm
    rw [h1, h2]
  rw [hsplit, List.map_append, List.map_append, List.sum_append, List.sum_append]
  rw [range'_map_sum_const g 0 0 302 (fun w _ h => by
        have hlt : w < 482 := by omega
        have ho := (owner4_on_interval (873 + w)).2.2.2.2.1 (by omega) (by omega)
        simp [g, hlt, ho]),
      range'_map_sum_const g 2 302 180 (fun w h1 h2 => by
        have hlt : w < 482 := by omega
        have hne : owner4 (873 + w) ≠ 2 := by
          by_cases hA : 873 + w < 1190
          · rw [(owner4_on_interval (873 + w)).2.2.2.2.2.1 (by omega) hA]; decide
          · by_cases hB : 873 + w < 1273
            · rw [(owner4_on_interval (873 + w)).2.2.2.2.2.2.1 (by omega) hB]; decide
            · rw [(owner4_on_interval (873 + w)).2.2.2.2.2.2.2 (by omega)]; decide
        simp [g, hlt, hne]),
      range'_map_sum_const g 2 482 30 (fun w h1 h2 => by
        have hnlt : ¬ w < 482 := by omega
        have ho := (owner4_on_interval (519 + (w - 482))).2.2.1 (by omega) (by omega)
        simp [g, hnlt, ho])]

/-- For the 3 `k = 17` windows, `302/512` of `hot9_1355` sit on QPU 2 (`0` ebits),
    so `compiledFixup17` uses at most `680,000,000` ebits (`2.04B` across all 3 windows). -/
private theorem compiledEpr_compiledFixup17_le (data : List (MeasuredClear.ClearPort (2 ^ 17)))
    (hlen : data.length ≤ 6320) (cur : Nat) (rs : List (Fin cur)) :
    compiledEpr topo4 (compiledFixup17 data cur rs).prog ≤ 680000000 := by
  unfold compiledFixup17
  dsimp only [CatProg.append, CatProg.lit]
  rw [compiledEpr_append, compiledEpr_append, compiledEpr_literalProgram, compiledEpr_literalProgram]
  have hx0 : circuitEpr topo4 ([.X rootWire]) = 0 := rfl
  rw [hx0]
  have hres : AndGadget.residue (rawFixup17 data cur rs) = 0 := by
    unfold rawFixup17
    exact MeasuredClear.fixupProgram_residue9 data rs low9_1355 hot9_1355 tree9_17 rootWire
      fixScratch_1355 fixPaths9_1355
  have hlay : tree9_17.Layout rootWire fixPaths9_1355 := by
    unfold tree9_17; exact tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
  have hnodes : tree9_17.internalNodes = 255 := by
    have h := tableAddressTree_nodes high9_17 0 1
    have hl : high9_17.length = 8 := by decide
    rw [hl] at h; unfold tree9_17; omega
  have hleaves : tree9_17.leaves = 256 := by
    unfold tree9_17
    simpa [high9_17] using MeasuredClear.addressTree_leaves high9_17 0 1
  have hadd : AndGadget.added (rawFixup17 data cur rs) = 757 := by
    unfold rawFixup17
    have hres' := MeasuredClear.fixupProgram_residue9 data rs low9_1355 hot9_1355 tree9_17 rootWire
      fixScratch_1355 fixPaths9_1355
    have he := WEXCredit.exact_t _ hres' (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.fixupProgram_tCount9 data rs low9_1355 hot9_1355 tree9_17 rootWire
      fixScratch_1355 fixPaths9_1355 hlay (fun _ => false) (fun _ => false)
    rw [hnodes] at ht
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  have hcl := compiledEpr_compileLower_le topo4 qWire yWire (rawFixup17 data cur rs) cur id
  have hp2 := phaseTwos_eq_zero_of_residue_zero (rawFixup17 data cur rs) hres
  have hraw : compiledEpr topo4 (rawFixup17 data cur rs) ≤ 679600000 := by
    unfold rawFixup17 MeasuredClear.fixupProgram9
    rw [compiledEpr_append, compiledEpr_append, compiledEpr_append, compiledEpr_append,
      compiledEpr_castFinish, compiledEpr_append]
    rw [compiledEpr_literalProgram, compiledEpr_literalProgram, compiledEpr_literalProgram,
      compiledEpr_literalProgram]
    have hprep : circuitEpr topo4 (MeasuredClear.hotPrepare9 low9_1355 hot9_1355) ≤ 4000 := by
      have h1 := circuitEpr_le_two_mul_length topo4 (MeasuredClear.hotPrepare9 low9_1355 hot9_1355)
      have h2 := MeasuredClear.hotPrepare_length9 low9_1355 hot9_1355
      omega
    have hh1 : circuitEpr topo4 ((MeasuredClear.hotBank9 hot9_1355).map Gate.H) = 0 := by
      induction (MeasuredClear.hotBank9 hot9_1355) with
      | nil => rfl
      | cons w ws ih => simp [circuitEpr, gateEprCost] at ih ⊢; exact ih
    have hh2 : circuitEpr topo4 (Circuit.adjoint ((MeasuredClear.hotBank9 hot9_1355).map Gate.H)) = 0 := by
      have hgen : ∀ (c : Circuit), (∀ g ∈ c, gateEprCost topo4 g = 0) → circuitEpr topo4 c = 0 := by
        intro c
        induction c with
        | nil => intro _; rfl
        | cons g gs ih =>
          intro hall
          simp only [circuitEpr, List.map_cons, List.sum_cons, hall g List.mem_cons_self, Nat.zero_add]
          exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      apply hgen
      intro g hg
      simp only [Circuit.adjoint, List.mem_map, List.mem_reverse] at hg
      obtain ⟨g', ⟨w, _, rfl⟩, rfl⟩ := hg
      rfl
    have hx : circuitEpr topo4 ([.X (hot9_1355 0)]) = 0 := rfl
    have herase : compiledEpr topo4 (MeasuredClear.eraseNetwork (2 ^ 17)
        (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))) ≤ 12000 := by
      have h1 := compiledEpr_le_two_mul_gateSlots topo4 (MeasuredClear.eraseNetwork (2 ^ 17)
        (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355)))
      have h2 := MeasuredClear.eraseNetwork_slots (2 ^ 17) (MeasuredClear.hotNetwork9 low9_1355 hot9_1355)
        (cur + MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355))
      have h3 := MeasuredClear.hotNetwork_length9 low9_1355 hot9_1355
      omega
    have hlook := compiledEpr_recordLookup_qpu2
      (MeasuredClear.phasePorts9 hot9_1355 (data.zip rs)) fixScratch_1355
      tree9_17 rootWire fixPaths9_1355 hlay
      (by decide) (by decide)
      (fun w hw => by
        simp only [fixPaths9_1355, List.mem_range'_1] at hw
        exact owner4_qpu2_range (by omega) (by omega))
      (fun w hw => by
        unfold tree9_17 at hw
        have h1 := (tableAddressTree_mem_index high9_17 0 1 w).mp hw
        simp only [high9_17, List.mem_range'_1] at h1
        exact owner4_qpu2_range (by omega) (by omega))
      cur (Nat.le_refl cur)
    have hports_sum : ((MeasuredClear.phasePorts9 hot9_1355 (data.zip rs)).map
        fun p => if owner4 p.target = 2 then 0 else 2).sum = (data.zip rs).length * 420 := by
      unfold MeasuredClear.phasePorts9
      induction (data.zip rs) with
      | nil => rfl
      | cons item rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons]
        have hitem : ((List.ofFn fun i : Fin 512 =>
            (⟨fun h => item.1.ref (512 * h + i.val), item.1.value, item.2, hot9_1355 i⟩ :
              MeasuredClear.RecordPort (2 ^ 17) cur)).map
            fun p => if owner4 p.target = 2 then 0 else 2).sum = 420 := by
          rw [List.map_ofFn]
          exact hot9_remote_sum
        rw [hitem]; ring
    have hzip : (data.zip rs).length ≤ 6320 := by
      rw [List.length_zip]; omega
    rw [hlook, hleaves, hports_sum, hh1, hh2, hx]
    omega
  rw [hadd, hp2] at hcl
  omega

private theorem compiledEpr_append_le {n s m e : Nat}
    {p : Straight n s m} {q : Straight n m e} {a b : Nat}
    (hp : compiledEpr topo4 p ≤ a) (hq : compiledEpr topo4 q ≤ b) :
    compiledEpr topo4 (p.append q) ≤ a + b := by
  rw [compiledEpr_append]; exact Nat.add_le_add hp hq

private theorem compiledEpr_fixupBackend_le (k : Nat) (hk : k = 16 ∨ k = 17)
    (s : Nat) (refs : List (Fin s)) :
    compiledEpr topo4 ((fixupBackend k hk).prog s refs).prog ≤
      if k = 16 then 7000 else 680000000 := by
  rcases hk with rfl | rfl
  · have hp : (fixupBackend 16 (.inl rfl)).prog s refs = compiledFixup16 (allClearPorts 16) s refs := by
      unfold fixupBackend; rfl
    rw [hp]; exact compiledEpr_compiledFixup16_le (allClearPorts 16) s refs
  · have hp : (fixupBackend 17 (.inr rfl)).prog s refs = compiledFixup17 (allClearPorts 17) s refs := by
      unfold fixupBackend; rfl
    rw [hp]; exact compiledEpr_compiledFixup17_le (allClearPorts 17) (by rw [allClearPorts_len]) s refs

private theorem compiledEpr_bodyDet1355_le (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k01 k2 k02 : ClVec 256 s0) :
    compiledEpr topo4 (bodyDet1355 k hk s0 k1 k01 k2 k02) ≤
      if k = 16 then 243000000 else 1012000000 := by
  have h1b : ∀ s, compiledEpr topo4 (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s) ≤ 80000 :=
    fun s => (compiledEpr_compileProgFixed_le (n := 2 ^ k) topo4 (lowQCondNegY (signW k)) s).trans (by
      have ha := lowQCondNegY_slots (signW k); have hb := (lowQCondNegY_counts (signW k)).1; omega)
  have h5b : ∀ s, compiledEpr topo4 (compileProgFixed (n := 2 ^ k) pmDivPhys s) ≤ 57100000 :=
    fun s => (compiledEpr_compileProgFixed_le (n := 2 ^ k) topo4 pmDivPhys s).trans (by
      have ha := pmDivMulPhys_slots.1; have hb := pmDivMulPhys_counts.1; omega)
  have h7b : ∀ s, compiledEpr topo4 (compileProgFixed (n := 2 ^ k) lowQSquare s) ≤ 17800000 :=
    fun s => (compiledEpr_compileProgFixed_le (n := 2 ^ k) topo4 lowQSquare s).trans (by
      have ha := lowQSquare_slots; have hb := lowQSquare_counts.1; omega)
  have h10b : ∀ s, compiledEpr topo4 (compileProgFixed (n := 2 ^ k) pmMulPhys s) ≤ 57100000 :=
    fun s => (compiledEpr_compileProgFixed_le (n := 2 ^ k) topo4 pmMulPhys s).trans (by
      have ha := pmDivMulPhys_slots.2; have hb := pmDivMulPhys_counts.2.2.1; omega)
  have hp15 : ∀ s, compiledEpr topo4
      (((Straight.gate (n := 2 ^ k) (start := s) (.literal (.X (signW k))) .done).append
        (compileProgFixed (lowQCondNegY (signW k)) s)).append
        (.gate (.literal (.X (signW k))) .done)) ≤ 80000 := fun s => by
    rw [compiledEpr_append, compiledEpr_append]
    have hx : ∀ s', compiledEpr topo4
        (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done) = 0 := fun _ => rfl
    rw [hx, hx, Nat.zero_add, Nat.add_zero]
    exact h1b s
  unfold bodyDet1355
  rw [compiledEpr_castStraight]
  refine (compiledEpr_append_le
    (compiledEpr_append_le
      (compiledEpr_append_le
        (compiledEpr_append_le
          (compiledEpr_append_le
            (compiledEpr_append_le
              (compiledEpr_append_le
                (compiledEpr_append_le
                  (compiledEpr_append_le
                    (compiledEpr_append_le
                      (compiledEpr_append_le
                        (compiledEpr_append_le
                          (compiledEpr_append_le
                            (compiledEpr_append_le
                              (h1b _)
                              (compiledEpr_loadRSubClear256_le hk .x lowQXRSub (.inl rfl) _))
                            (compiledEpr_loadRSubClear256_le hk .y lowQYRSub (.inr rfl) _))
                          (compiledEpr_yBlindDivPre_le (n := 2 ^ k) _ _))
                        (h5b _))
                      (compiledEpr_yBlindExactRSub_le (n := 2 ^ k) _))
                    (h7b _))
                  (compiledEpr_loadRSubClear256_le hk .tripleX lowQXRSub (.inl rfl) _))
                (compiledEpr_yBlindExactRSub_le (n := 2 ^ k) _))
              (h10b _))
            (compiledEpr_yBlindMulPost_le (n := 2 ^ k) _ _))
          (compiledEpr_loadRSubClear256_le hk .x lowQXRSub (.inl rfl) _))
        (compiledEpr_loadRSubClear256_le hk .y lowQYRSub (.inr rfl) _))
      ((compiledEpr_castStraight ..).le.trans (compiledEpr_fixupBackend_le k hk _ _)))
    (hp15 _)).trans ?_
  rcases hk with rfl | rfl <;> decide

private theorem circuitEpr_eq_zero_of_wires_qpu (q : Fin 4) (S : List Wire)
    (hS : ∀ w ∈ S, owner4 w = q) (c : Circuit) (hc : circuitWires c ⊆ S) :
    circuitEpr topo4 c = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    simp only [circuitEpr, List.map_cons, List.sum_cons]
    have hg : gateEprCost topo4 g = 0 :=
      gateEprCost_eq_zero_of_owner (topo := topo4) (q := q) (fun w hw => by
        rw [topo4_owner]
        exact hS w (hc (List.mem_flatMap.mpr ⟨g, List.mem_cons_self, hw⟩)))
    rw [hg, Nat.zero_add]
    exact ih (fun w hw => hc (by
      rcases List.mem_flatMap.mp hw with ⟨g', hg', hw'⟩
      exact List.mem_flatMap.mpr ⟨g', List.mem_cons_of_mem _ hg', hw'⟩))

private theorem compiledEpr_signedBodyCore1355_le (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    compiledEpr topo4 (signedBodyCore1355 k hk start) ≤
      if k = 16 then 243000000 else 1012000000 := by
  unfold signedBodyCore1355 signedBodyDet1355
  rw [compiledEpr_castFinish, compiledEpr_append, compiledEpr_append, compiledEpr_append,
    compiledEpr_sampleUniformBits]
  have hbank : ∀ w ∈ bankW k, owner4 w = (2 : Fin 4) := fun w hw => by
    rw [bankW, List.mem_range'_1] at hw
    rcases hk with rfl | rfl <;> exact owner4_qpu2_range (by omega) (by omega)
  have hE : compiledEpr topo4 (literalProgram (n := 2 ^ k) (s := start + 1024) (signEncode k)) = 0 := by
    rw [compiledEpr_literalProgram]
    exact circuitEpr_eq_zero_of_wires_qpu (2 : Fin 4) (bankW k) hbank (signEncode k) (signEncode_wires k)
  have hD : compiledEpr topo4 (literalProgram (n := 2 ^ k)
      (s := start + 1024 + bodyDetLen k hk) (signDecode k)) = 0 := by
    rw [compiledEpr_literalProgram]
    exact circuitEpr_eq_zero_of_wires_qpu (2 : Fin 4) (bankW k) hbank (signDecode k) (signDecode_wires k)
  have hb := compiledEpr_bodyDet1355_le k hk (start + 1024)
    (slotVec 256 start 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 256) 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 512) 0 1 (start + 1024) (fun i => by omega))
    (slotVec 256 (start + 768) 0 1 (start + 1024) (fun i => by omega))
  rw [hE, hD]
  omega

private theorem compiledEpr_bodyCatWin27_le (d : Digit27) (start : Nat) :
    compiledEpr topo4 ((bodyCatWin27 d).program start) ≤
      if d.k = 16 then 243000000 else 1012000000 := by
  unfold bodyCatWin27
  dsimp only
  rw [compiledEpr_castFinish, compiledEpr_reindex]
  exact compiledEpr_signedBodyCore1355_le d.k d.hk start

private theorem compiledEpr_axisCat_le {n : Nat} (y : Wire) (ws : List (Single.Window n))
    (bounds : List Nat)
    (hrel : List.Forall₂ (fun w b => ∀ start, compiledEpr topo4 (w.program start) ≤ b) ws bounds) :
    ∀ (start : Nat) (prior : List (Fin start)),
      compiledEpr topo4 (CatAxis.axisCat y ws start prior) ≤
        bounds.sum + 2 * (ws.map (fun w => w.wires.length)).sum := by
  induction hrel with
  | nil => intro _ _; simp [CatAxis.axisCat, compiledEpr]
  | @cons w b ws bs hhd _ ih =>
    intro start prior
    unfold CatAxis.axisCat
    rw [compiledEpr_castFinish, compiledEpr_append, compiledEpr_prepareOuterBank, compiledEpr_append,
      compiledEpr_castFinish]
    simp only [List.sum_cons, List.map_cons]
    have hw := hhd start
    have hf := compiledEpr_fourierProgram_compiled n topo4 y .inverse w.wires (start + w.count)
      (bankPrior w.count prior)
    have hrest := ih (start + w.count + w.wires.length)
      (Single.nextPrior w.count w.wires.length prior)
    omega

private theorem compiledEpr_leftHeadCatWin27_le (s : Nat) :
    compiledEpr topo4 (leftHeadCatWin27.program s) ≤ 243000500 := by
  unfold leftHeadCatWin27 bodyCatWin27; dsimp only
  rw [compiledEpr_append, compiledEpr_castFinish, compiledEpr_reindex]
  have h1 := compiledEpr_conditionalCatalyst_le topo4 1
    (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
  have h2 := compiledEpr_le_two_mul_gateSlots topo4
    (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
  have h3 := ConditionalCatalyst.phaseTwos_le_slots
    (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
  have h4 : (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)).gateSlots = 100 := by
    rw [ChallengeMigration.literalProgram_slots, SineCircuit.sineFromPlus_length top10Bank top10Bank_length]
  have hb := compiledEpr_signedBodyCore1355_le leftHeadDigit27.k leftHeadDigit27.hk s
  have hdk : leftHeadDigit27.k = 16 := rfl
  rw [if_pos hdk] at hb
  omega

private theorem compiledEpr_rightHeadCatWin27_le (s : Nat) :
    compiledEpr topo4 (rightHeadCatWin27.program s) ≤ 243000500 := by
  unfold rightHeadCatWin27 bodyCatWin27; dsimp only
  rw [compiledEpr_append, compiledEpr_castFinish, compiledEpr_reindex]
  have h1 := compiledEpr_conditionalCatalyst_le topo4 1
    (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
  have h2 := compiledEpr_le_two_mul_gateSlots topo4
    (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
  have h3 := ConditionalCatalyst.phaseTwos_le_slots
    (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank))
  have h4 : (literalProgram (n := 1966080) (s := s) (SineCircuit.sineFromPlus top10Bank)).gateSlots = 100 := by
    rw [ChallengeMigration.literalProgram_slots, SineCircuit.sineFromPlus_length top10Bank top10Bank_length]
  have hb := compiledEpr_signedBodyCore1355_le rightHeadDigit27.k rightHeadDigit27.hk s
  have hdk : rightHeadDigit27.k = 16 := rfl
  rw [if_pos hdk] at hb
  omega

private def leftBounds27 : List Nat :=
  243000500 :: (List.replicate 13 243000000 ++ [1012000000])

private def rightBounds27 : List Nat :=
  243000500 :: (List.replicate 9 243000000 ++ List.replicate 2 1012000000)

private theorem leftWins27Cat_epr_rel :
    List.Forall₂ (fun w b => ∀ s, compiledEpr topo4 (w.program s) ≤ b)
      leftWins27Cat leftBounds27 := by
  refine .cons compiledEpr_leftHeadCatWin27_le ?_
  have hmap : List.replicate 13 243000000 ++ [1012000000] =
      leftTailDigits27.map (fun d => if d.k = 16 then 243000000 else 1012000000) := by
    simp [leftTailDigits27, List.ofFn_succ, List.replicate, Digit27.k]
  change List.Forall₂ _ (leftTailDigits27.map bodyCatWin27) (List.replicate 13 243000000 ++ [1012000000])
  rw [hmap]
  induction leftTailDigits27 with
  | nil => exact .nil
  | cons d ds ih => exact .cons (compiledEpr_bodyCatWin27_le d) ih

private theorem rightWins27Cat_epr_rel :
    List.Forall₂ (fun w b => ∀ s, compiledEpr topo4 (w.program s) ≤ b)
      rightWins27Cat rightBounds27 := by
  refine .cons compiledEpr_rightHeadCatWin27_le ?_
  have hmap : List.replicate 9 243000000 ++ List.replicate 2 1012000000 =
      rightTailDigits27.map (fun d => if d.k = 16 then 243000000 else 1012000000) := by
    simp [rightTailDigits27, List.ofFn_succ, List.replicate, Digit27.k]
  change List.Forall₂ _ (rightTailDigits27.map bodyCatWin27)
    (List.replicate 9 243000000 ++ List.replicate 2 1012000000)
  rw [hmap]
  induction rightTailDigits27 with
  | nil => exact .nil
  | cons d ds ih => exact .cons (compiledEpr_bodyCatWin27_le d) ih

private theorem compiledEpr_leftWins27Cat_le (start : Nat) (prior : List (Fin start)) :
    compiledEpr topo4 (CatAxis.axisCat 1 leftWins27Cat start prior) ≤ 4414002000 := by
  have h1 := compiledEpr_axisCat_le 1 leftWins27Cat leftBounds27 leftWins27Cat_epr_rel start prior
  have hsum : leftBounds27.sum = 4414000500 := by decide
  have hw : (leftWins27Cat.map (fun w => w.wires.length)).sum = 256 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) leftWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, leftMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.sum_cons, List.sum_nil]
    omega
  rw [hsum, hw] at h1
  exact h1.trans (by decide)

private theorem compiledEpr_rightWins27Cat_le (start : Nat) (prior : List (Fin start)) :
    compiledEpr topo4 (CatAxis.axisCat 1 rightWins27Cat start prior) ≤ 4454002000 := by
  have h1 := compiledEpr_axisCat_le 1 rightWins27Cat rightBounds27 rightWins27Cat_epr_rel start prior
  have hsum : rightBounds27.sum = 4454000500 := by decide
  have hw : (rightWins27Cat.map (fun w => w.wires.length)).sum = 206 := by
    have h := congrArg (fun l => (l.map Prod.snd).sum) rightWins27Cat_meta
    simp only [List.map_map, Function.comp_def] at h
    rw [h, rightMeta27Cat]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  rw [hsum, hw] at h1
  exact h1.trans (by decide)

private theorem compiledEpr_fullProgram27Cat_le :
    compiledEpr topo4 fullProgram27Cat ≤ 9000000000 := by
  unfold fullProgram27Cat program27Cat
  rw [compiledEpr_append, compiledEpr_literals, compiledEpr_castFinish,
    compiledEpr_append, compiledEpr_append, compiledEpr_append]
  have hprep : circuitEpr topo4 (Catalyst.prepare 1) = 0 := by decide
  rw [hprep, compiledEpr_r0Prepare, compiledEpr_resetProgram, compiledEpr_readout27Cat]
  have hL := compiledEpr_leftWins27Cat_le (0 + r0TotalLen) List.nil
  have hR := compiledEpr_rightWins27Cat_le (0 + r0TotalLen + Single.axisCount leftWins27Cat) List.nil
  omega

private theorem compiledEpr_entry27_le :
    compiledEpr topo4 Schedule27Actual.entry.program ≤ 9000000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram
  dsimp only
  rw [compiledEpr_reindex, compiledEpr_specialize, compiledEpr_reindex]
  unfold entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  refine (compiledEpr_trim_le topo4 21 _).trans ?_
  rw [compiledEpr_reindex]
  exact compiledEpr_fullProgram27Cat_le

private theorem entry27_straightUnder :
    StraightUnder 1355 Schedule27Actual.entry.program := by
  apply straightUnder_of_within
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram
  dsimp only
  apply Width16Actual.within_reindex
  apply within_specialize
  apply Width16Actual.within_reindex
  unfold entryTrim18
  dsimp only
  exact Trim18.trim18_within rawEntry27Cat.program (List.range 1355) source27Cat_within

private theorem entry27_gateSlots_le :
    Schedule27Actual.entry.program.gateSlots ≤ 1000000000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry specializeProgram27
    Width16Schedule.canonicalProgram
  dsimp only
  rw [reindexStraight_gateSlots, specialize_slots, reindexStraight_gateSlots]
  unfold entryTrim18 rawEntry27Cat Single.fixedEntry
  dsimp only
  refine (Trim18.trim18_slots _).trans ?_
  rw [reindexStraight_gateSlots]
  exact full27Cat_slots

private theorem entry27_finalCursor_le :
    Schedule27Actual.entry.finalCursor ≤ 7900000000 := by
  unfold Schedule27Actual.entry specializeEntry27 Single.fixedEntry entryTrim18
  dsimp only
  exact source27Cat_cursor_le

/-! ## Section 4. Final 4-QPU Distributed Entry, Layout, Bounds, and Certificate -/

section FinalCert

/-- The 4-QPU distributed secp256k1 Shor submission (`341` qubits/QPU, `159,375,397` T-model). -/
def entry : DistributedEntry :=
  compileEntry topo4 Schedule27Actual.entry

/-- Remapped classical post-processing layout preserving all 14 trial positions. -/
def layout : DecodeLayout :=
  remapLayout topo4 Schedule27Actual.entry Schedule27Actual.layout

/-- Certified distributed resource bounds:
- `tModel = 159,375,397` (exact Yukon #1 world record, 0 T-overhead)
- `allGates = 1,054,000,000,000`
- `entanglement = 9,000,000,000` inter-QPU EPR pairs
- `numQpus = 4`
- `maxQubitsPerQpu = 341` (`341, 341, 341, 340`)
- `measurements = 25,900,000,000` (`≤ 47,471,340,504` official limit) -/
def bounds : DistributedBounds :=
  ⟨159375397, 1054000000000, 9000000000, 4, 341, 25900000000⟩

/-- End-to-end formally verified distributed certificate for 4-QPU `Schedule27` on secp256k1. -/
theorem certificate :
    DistributedCertificate officialDistributedLimits layout entry bounds := by
  exact compileEntry_certificate topo4
    Schedule27Actual.entry Schedule27Actual.layout Schedule27Actual.bounds
    Schedule27Actual.certificate
    entry27_straightUnder
    341 9000000000 1054000000000 25900000000
    topo4_peakQubits
    compiledEpr_entry27_le
    (by have := entry27_gateSlots_le; omega)
    (by have := entry27_finalCursor_le; omega)
    (by decide)
    (by decide)
    (by decide)
    (by decide)

end FinalCert

end
end ShorECDLP.Entrant.Schedule27Distributed
