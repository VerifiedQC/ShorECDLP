import ShorECDLP.Challenge.Distributed

/-!
# Verified Multi-QPU Distributed Compiler (Cat-Entangler / Non-Local Control)

Compiles any single-QPU `Straight n s e` program whose wires lie below
`topo.dataLimit` into a placed `DistributedStraight` program over an arbitrary
multi-QPU topology `topo : DistTopology` with two dedicated communication
ancillae per QPU (`comm0 q`, `comm1 q`).

- Single-qubit gates (`X`, `H`, `P`) and multi-qubit gates whose wires lie on
  a single QPU are emitted locally with zero entanglement and zero overhead.
- Cross-QPU `CX c t` gates are compiled via a 1-ebit cat-entangler
  (EPR pair + local `CX`/`H` + Z-measure + local `X` + local `CX` + X-measure +
  Clifford `H; X; H` phase correction): **1 ebit, 2 measurements, 6 extra
  Clifford gates, 0 T-gates**.
- Cross-QPU `CCX a b t` gates are compiled via 1 cat-entangler (if one control
  is remote) or 2 nested cat-entanglers using `comm0` and `comm1` (if both
  controls are remote): **1–2 ebits, 2–4 measurements, 6–12 extra Clifford
  gates, 0 T-gates**.

The compiler preserves the exact Born-mass distribution of every history
predicate (projected onto original measurement slots), remaps any
`DecodeLayout` automatically without changing its candidate count, and adds
zero T-model cost.
-/

namespace ShorECDLP.Entrant.DistributedCompiler

open Quantum Challenge Distributed Secp256k1

noncomputable section

/-! ## 1. Multi-QPU Topology -/

/-- A multi-QPU wire partition for data wires `< dataLimit`, augmented with two
fresh communication ancilla wires (`comm0 q`, `comm1 q`) per QPU. -/
structure DistTopology where
  numQpus : Nat
  numQpus_pos : 0 < numQpus
  owner : Wire → Fin numQpus
  dataLimit : Nat
  comm0 : Fin numQpus → Wire
  comm1 : Fin numQpus → Wire
  comm0_ge : ∀ q, dataLimit ≤ comm0 q
  comm1_ge : ∀ q, dataLimit ≤ comm1 q
  comm0_ne_comm1 : ∀ q₁ q₂, comm0 q₁ ≠ comm1 q₂
  comm0_inj : Function.Injective comm0
  comm1_inj : Function.Injective comm1

/-- Physical wires hosted on QPU `q`: its owned data wires plus `[comm0 q, comm1 q]`. -/
def DistTopology.qpuWires (topo : DistTopology) (q : Fin topo.numQpus) : List Wire :=
  (List.range topo.dataLimit).filter (fun w => topo.owner w == q) ++ [topo.comm0 q, topo.comm1 q]

/-- The full `QpuLayout` induced by `topo`. -/
def DistTopology.layout (topo : DistTopology) : QpuLayout :=
  List.ofFn topo.qpuWires

theorem DistTopology.layout_length (topo : DistTopology) :
    topo.layout.length = topo.numQpus := by
  simp [DistTopology.layout]

theorem DistTopology.layout_ne_nil (topo : DistTopology) :
    topo.layout ≠ [] := by
  intro h
  have hl := congrArg List.length h
  rw [topo.layout_length, List.length_nil] at hl
  have := topo.numQpus_pos
  omega

theorem DistTopology.layout_getElem (topo : DistTopology) (i : Fin topo.layout.length) :
    topo.layout[i] = topo.qpuWires ⟨i.val, by simpa [topo.layout_length] using i.isLt⟩ := by
  change (List.ofFn topo.qpuWires)[i.val] = _
  exact List.getElem_ofFn _

theorem DistTopology.mem_qpuWires_data (topo : DistTopology) {w : Wire} (hw : w < topo.dataLimit) :
    w ∈ topo.qpuWires (topo.owner w) := by
  apply List.mem_append_left
  simp [List.mem_filter, List.mem_range, hw]

theorem DistTopology.mem_qpuWires_comm0 (topo : DistTopology) (q : Fin topo.numQpus) :
    topo.comm0 q ∈ topo.qpuWires q := by
  simp [DistTopology.qpuWires]

theorem DistTopology.mem_qpuWires_comm1 (topo : DistTopology) (q : Fin topo.numQpus) :
    topo.comm1 q ∈ topo.qpuWires q := by
  simp [DistTopology.qpuWires]

theorem DistTopology.mem_layout_qpuWires (topo : DistTopology) (q : Fin topo.numQpus) :
    topo.qpuWires q ∈ topo.layout := by
  rw [DistTopology.layout, List.mem_ofFn]
  exact ⟨q, rfl⟩

theorem DistTopology.mem_layout_flatten_of_mem_qpu (topo : DistTopology)
    (q : Fin topo.numQpus) {w : Wire} (hw : w ∈ topo.qpuWires q) :
    w ∈ topo.layout.flatten :=
  List.mem_flatten.mpr ⟨topo.qpuWires q, topo.mem_layout_qpuWires q, hw⟩

theorem DistTopology.qpuWires_nodup (topo : DistTopology) (q : Fin topo.numQpus) :
    (topo.qpuWires q).Nodup := by
  unfold DistTopology.qpuWires
  rw [List.nodup_append]
  refine ⟨List.Nodup.filter _ List.nodup_range, ?_, ?_⟩
  · simp [topo.comm0_ne_comm1 q q]
  · intro a ha b hb hab
    subst hab
    simp only [List.mem_filter, List.mem_range] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · have := topo.comm0_ge q; omega
    · have := topo.comm1_ge q; omega

theorem DistTopology.qpuWires_disjoint (topo : DistTopology)
    {q₁ q₂ : Fin topo.numQpus} (hne : q₁ ≠ q₂) {w : Wire}
    (h1 : w ∈ topo.qpuWires q₁) (h2 : w ∈ topo.qpuWires q₂) : False := by
  simp only [DistTopology.qpuWires, List.mem_append, List.mem_filter, List.mem_range,
    beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with ⟨hlt1, ho1⟩ | rfl | rfl
  · rcases h2 with ⟨_, ho2⟩ | h | h
    · exact hne (ho1.symm.trans ho2)
    · have := topo.comm0_ge q₂; subst h; omega
    · have := topo.comm1_ge q₂; subst h; omega
  · rcases h2 with ⟨hlt2, _⟩ | h | h
    · have := topo.comm0_ge q₁; omega
    · exact hne (topo.comm0_inj h)
    · exact topo.comm0_ne_comm1 q₁ q₂ h
  · rcases h2 with ⟨hlt2, _⟩ | h | h
    · have := topo.comm1_ge q₁; omega
    · exact topo.comm0_ne_comm1 q₂ q₁ h.symm
    · exact hne (topo.comm1_inj h)

private theorem nodup_flatten_of_pairwise_disjoint {α : Type*} :
    ∀ (ls : List (List α)),
      (∀ i : Fin ls.length, ls[i].Nodup) →
      (∀ i j : Fin ls.length, i ≠ j → ∀ a ∈ ls[i], a ∉ ls[j]) →
      ls.flatten.Nodup
  | [], _, _ => List.nodup_nil
  | hd :: tl, hnd, hdisj => by
    simp only [List.flatten_cons, List.nodup_append]
    refine ⟨hnd ⟨0, Nat.zero_lt_succ _⟩, ?_, ?_⟩
    · apply nodup_flatten_of_pairwise_disjoint tl
      · intro i; exact hnd i.succ
      · intro i j hij a ha hb
        exact hdisj i.succ j.succ (fun h => hij (Fin.succ_injective _ h)) a ha hb
    · intro a ha b hb hab
      subst hab
      obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp hb
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
      exact hdisj ⟨0, Nat.zero_lt_succ _⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩
        (by intro h; simp [Fin.ext_iff] at h) a ha hal

theorem DistTopology.layout_nodup (topo : DistTopology) :
    topo.layout.flatten.Nodup := by
  apply nodup_flatten_of_pairwise_disjoint topo.layout
  · intro i
    rw [topo.layout_getElem i]
    exact topo.qpuWires_nodup _
  · intro i j hij a ha hb
    rw [topo.layout_getElem i] at ha
    rw [topo.layout_getElem j] at hb
    have hne : (⟨i.val, by simpa [topo.layout_length] using i.isLt⟩ : Fin topo.numQpus) ≠
        ⟨j.val, by simpa [topo.layout_length] using j.isLt⟩ := by
      intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
    exact topo.qpuWires_disjoint hne ha hb

theorem DistTopology.wireOwner?_of_mem (topo : DistTopology) (q : Fin topo.numQpus)
    {w : Wire} (hw : w ∈ topo.qpuWires q) :
    wireOwner? topo.layout w = some q.val := by
  unfold wireOwner?
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by rw [topo.layout_length]; exact q.isLt, ?_, ?_⟩
  · have hget : topo.layout[q.val]'(by rw [topo.layout_length]; exact q.isLt) = topo.qpuWires q := by
      simpa using topo.layout_getElem ⟨q.val, by rw [topo.layout_length]; exact q.isLt⟩
    rw [hget]
    exact List.contains_iff_mem.mpr hw
  · intro j hj
    have hjlt : j < topo.numQpus := Nat.lt_trans hj q.isLt
    have hget : topo.layout[j]'(by rw [topo.layout_length]; exact hjlt) = topo.qpuWires ⟨j, hjlt⟩ := by
      simpa using topo.layout_getElem ⟨j, by rw [topo.layout_length]; exact hjlt⟩
    rw [hget]
    cases hc : (topo.qpuWires ⟨j, hjlt⟩).contains w with
    | false => exact Bool.false_ne_true
    | true =>
      have hw' : w ∈ topo.qpuWires ⟨j, hjlt⟩ := List.contains_iff_mem.mp hc
      have hne : (⟨j, hjlt⟩ : Fin topo.numQpus) ≠ q := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      exact (topo.qpuWires_disjoint hne hw' hw).elim

theorem DistTopology.wireOwner?_data (topo : DistTopology) {w : Wire}
    (hw : w < topo.dataLimit) :
    wireOwner? topo.layout w = some (topo.owner w).val :=
  topo.wireOwner?_of_mem (topo.owner w) (topo.mem_qpuWires_data hw)

theorem DistTopology.wireOwner?_comm0 (topo : DistTopology) (q : Fin topo.numQpus) :
    wireOwner? topo.layout (topo.comm0 q) = some q.val :=
  topo.wireOwner?_of_mem q (topo.mem_qpuWires_comm0 q)

theorem DistTopology.wireOwner?_comm1 (topo : DistTopology) (q : Fin topo.numQpus) :
    wireOwner? topo.layout (topo.comm1 q) = some q.val :=
  topo.wireOwner?_of_mem q (topo.mem_qpuWires_comm1 q)

theorem DistTopology.gateOwner?_of_mem_qpuWires (topo : DistTopology) (q : Fin topo.numQpus)
    (g : Gate) (hg : ∀ w ∈ gateWires g, w ∈ topo.qpuWires q) :
    gateOwner? topo.layout g = some q.val := by
  cases g with
  | X t => exact topo.wireOwner?_of_mem q (hg t (by simp [gateWires]))
  | H t => exact topo.wireOwner?_of_mem q (hg t (by simp [gateWires]))
  | P _ _ t => exact topo.wireOwner?_of_mem q (hg t (by simp [gateWires]))
  | CX c t => exact topo.wireOwner?_of_mem q (hg c (by simp [gateWires]))
  | CCX a b t => exact topo.wireOwner?_of_mem q (hg a (by simp [gateWires]))

/-- Dedicated per-QPU communication ports `[comm0 q, comm1 q]` (`2` ports per QPU). -/
def DistTopology.commPorts (topo : DistTopology) : QpuLayout :=
  List.ofFn fun q : Fin topo.numQpus => [topo.comm0 q, topo.comm1 q]

theorem DistTopology.commPorts_length (topo : DistTopology) :
    topo.commPorts.length = topo.numQpus := by
  simp [DistTopology.commPorts]

theorem DistTopology.commPorts_peak_le (topo : DistTopology) :
    peakQubits topo.commPorts ≤ 2 := by
  rw [peakQubits_le_iff]
  intro ws hws
  simp only [DistTopology.commPorts, List.mem_ofFn] at hws
  obtain ⟨q, rfl⟩ := hws
  simp

theorem DistTopology.layout_all_nonempty (topo : DistTopology) :
    ∀ ws ∈ topo.layout, ws ≠ [] := by
  intro ws hws
  simp only [DistTopology.layout, List.mem_ofFn] at hws
  obtain ⟨q, rfl⟩ := hws
  intro h
  have := topo.mem_qpuWires_comm0 q
  rw [h] at this
  exact List.not_mem_nil this

theorem DistTopology.commPorts_subset (topo : DistTopology) :
    ∀ i : Fin topo.layout.length,
      topo.commPorts[i.val]'(by rw [topo.commPorts_length, ← topo.layout_length]; exact i.isLt) ⊆
        topo.layout[i] := by
  intro i w hw
  rw [topo.layout_getElem i]
  have hget : topo.commPorts[i.val]'(by rw [topo.commPorts_length, ← topo.layout_length]; exact i.isLt) =
      [topo.comm0 ⟨i.val, by simpa [topo.layout_length] using i.isLt⟩,
       topo.comm1 ⟨i.val, by simpa [topo.layout_length] using i.isLt⟩] := by
    simp [DistTopology.commPorts]
  rw [hget] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact topo.mem_qpuWires_comm0 _
  · exact topo.mem_qpuWires_comm1 _

theorem DistTopology.mem_commPorts_of_ge (topo : DistTopology) (i : Fin topo.layout.length)
    {w : Wire} (hw : w ∈ topo.layout[i]) (hge : topo.dataLimit ≤ w) :
    w ∈ topo.commPorts[i.val]'(by rw [topo.commPorts_length, ← topo.layout_length]; exact i.isLt) := by
  rw [topo.layout_getElem i] at hw
  simp only [DistTopology.qpuWires, List.mem_append, List.mem_filter, List.mem_range] at hw
  have hget : topo.commPorts[i.val]'(by rw [topo.commPorts_length, ← topo.layout_length]; exact i.isLt) =
      [topo.comm0 ⟨i.val, by simpa [topo.layout_length] using i.isLt⟩,
       topo.comm1 ⟨i.val, by simpa [topo.layout_length] using i.isLt⟩] := by
    simp [DistTopology.commPorts]
  rw [hget]
  rcases hw with ⟨hlt, _⟩ | hcomm
  · omega
  · exact hcomm

theorem DistTopology.layout_totalQubits (topo : DistTopology) :
    totalQubits topo.layout = topo.dataLimit + 2 * topo.numQpus := by
  unfold totalQubits DistTopology.layout
  rw [List.length_flatten, List.map_ofFn]
  have hsum_add : ∀ {k : Nat} (f g : Fin k → Nat),
      (List.ofFn (fun i => f i + g i)).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
    intro k f g
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.ofFn_succ, List.sum_cons, ih]
      omega
  have hsum_const : ∀ (k c : Nat), (List.ofFn (fun _ : Fin k => c)).sum = c * k := by
    intro k c
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.ofFn_succ, List.sum_cons, ih]
      rw [Nat.mul_succ, Nat.add_comm]
  have hsum_part : ∀ {k : Nat} (f : Wire → Fin k) (l : List Wire),
      (List.ofFn (fun q : Fin k => (l.filter (fun w => f w == q)).length)).sum = l.length := by
    intro k f l
    induction l with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      have h0 := hsum_const k 0
      rw [Nat.zero_mul] at h0
      exact h0
    | cons x xs ih =>
      have hind : ∀ (q : Fin k),
          ((x :: xs).filter (fun w => f w == q)).length =
            (if f x = q then 1 else 0) + (xs.filter (fun w => f w == q)).length := by
        intro q
        simp only [List.filter_cons]
        by_cases h : f x = q
        · simp [h, Nat.add_comm]
        · simp [h]
      have heq : (fun q : Fin k => ((x :: xs).filter (fun w => f w == q)).length) =
          (fun q : Fin k => (if f x = q then 1 else 0) + (xs.filter (fun w => f w == q)).length) :=
        funext hind
      rw [heq, hsum_add, ih]
      have h1 : ∀ {m : Nat} (t : Fin m),
          (List.ofFn (fun q : Fin m => if t = q then (1 : Nat) else 0)).sum = 1 := by
        intro m
        induction m with
        | zero => intro t; exact Fin.elim0 t
        | succ m ihm =>
          intro t
          refine Fin.cases ?_ ?_ t
          · simp only [List.ofFn_succ, List.sum_cons, ↓reduceIte]
            have h0 : (fun q : Fin m => if (0 : Fin (m + 1)) = q.succ then (1 : Nat) else 0) =
                (fun _ => 0) := by
              funext q; exact if_neg (Fin.succ_ne_zero q).symm
            rw [h0, hsum_const, Nat.zero_mul, Nat.add_zero]
          · intro t'
            simp only [List.ofFn_succ, List.sum_cons, Fin.succ_ne_zero, ↓reduceIte, Nat.zero_add]
            have hs : (fun q : Fin m => if t'.succ = q.succ then (1 : Nat) else 0) =
                (fun q : Fin m => if t' = q then (1 : Nat) else 0) := by
              funext q; simp [Fin.succ_inj]
            rw [hs, ihm t']
      rw [h1 (f x), List.length_cons, Nat.add_comm]
  have hq : (Function.comp List.length topo.qpuWires) =
      (fun q : Fin topo.numQpus => ((List.range topo.dataLimit).filter (fun w => topo.owner w == q)).length + 2) := by
    funext q
    simp [DistTopology.qpuWires]
  rw [hq, hsum_add, hsum_part topo.owner (List.range topo.dataLimit), hsum_const, List.length_range]

/-! ## 2. Wire-range predicate and EPR cost per gate -/

/-- Every wire appearing in `p` lies strictly below `limit`. -/
def StraightUnder (limit : Nat) : ∀ {n s e : Nat}, Straight n s e → Prop
  | _, _, _, .done => True
  | _, _, _, .gate g next =>
      (∀ w ∈ gateWires (templateSlotGate g), w < limit) ∧ StraightUnder limit next
  | _, _, _, .recordGate _ _ g next =>
      (∀ w ∈ gateWires g, w < limit) ∧ StraightUnder limit next
  | _, _, _, .measure w next =>
      w < limit ∧ StraightUnder limit next

theorem StraightUnder.append {limit n a b c : Nat}
    {p : Straight n a b} {q : Straight n b c}
    (hp : StraightUnder limit p) (hq : StraightUnder limit q) :
    StraightUnder limit (p.append q) := by
  induction p with
  | done => exact hq
  | gate _ _ ih =>
    simp only [Straight.append, StraightUnder] at hp ⊢
    exact ⟨hp.1, ih hp.2 hq⟩
  | recordGate _ _ _ _ ih =>
    simp only [Straight.append, StraightUnder] at hp ⊢
    exact ⟨hp.1, ih hp.2 hq⟩
  | measure _ _ ih =>
    simp only [Straight.append, StraightUnder] at hp ⊢
    exact ⟨hp.1, ih hp.2 hq⟩

/-- Number of inter-QPU EPR pairs needed to execute a single primitive gate
under `topo` via cat-entangling remote controls. -/
def gateEprCost (topo : DistTopology) : Gate → Nat
  | .X _ => 0
  | .H _ => 0
  | .P _ _ _ => 0
  | .CX c t => if topo.owner c = topo.owner t then 0 else 1
  | .CCX a b t =>
      (if topo.owner a = topo.owner t then 0 else 1) +
      (if topo.owner b = topo.owner t then 0 else 1)

/-- Extra measurements emitted for a single gate: exactly `2` per ebit. -/
def gateExtraMeas (topo : DistTopology) (g : Gate) : Nat :=
  2 * gateEprCost topo g

/-- Total inter-QPU EPR pairs emitted when compiling `p` under `topo`. -/
def compiledEpr {n s e : Nat} (topo : DistTopology) : Straight n s e → Nat
  | .done => 0
  | .gate g next => gateEprCost topo (templateSlotGate g) + compiledEpr topo next
  | .recordGate _ _ g next => gateEprCost topo g + compiledEpr topo next
  | .measure _ next => compiledEpr topo next

/-- Total measurements emitted when compiling `p` under `topo`. -/
def compiledMeas {n s e : Nat} (topo : DistTopology) : Straight n s e → Nat
  | .done => 0
  | .gate g next => gateExtraMeas topo (templateSlotGate g) + compiledMeas topo next
  | .recordGate _ _ g next => gateExtraMeas topo g + compiledMeas topo next
  | .measure _ next => 1 + compiledMeas topo next

theorem compiledMeas_eq {n s e : Nat} (topo : DistTopology) (p : Straight n s e) :
    compiledMeas topo p = (e - s) + 2 * compiledEpr topo p := by
  induction p with
  | done => simp [compiledMeas, compiledEpr]
  | gate g p ih =>
    simp only [compiledMeas, compiledEpr, gateExtraMeas, ih]
    omega
  | recordGate i v g p ih =>
    simp only [compiledMeas, compiledEpr, gateExtraMeas, ih]
    omega
  | measure w p ih =>
    have hm := p.cursor_mono
    simp only [compiledMeas, compiledEpr, ih]
    omega

theorem compiledEpr_append {n a b c : Nat} (topo : DistTopology)
    (p : Straight n a b) (q : Straight n b c) :
    compiledEpr topo (p.append q) = compiledEpr topo p + compiledEpr topo q := by
  induction p with
  | done => simp [Straight.append, compiledEpr]
  | gate g p ih => simp [Straight.append, compiledEpr, ih, Nat.add_assoc]
  | recordGate i v g p ih => simp [Straight.append, compiledEpr, ih, Nat.add_assoc]
  | measure w p ih => exact ih q

theorem compiledEpr_le_two_mul_gateSlots {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) :
    compiledEpr topo p ≤ 2 * p.gateSlots := by
  induction p with
  | done => simp [compiledEpr, Straight.gateSlots]
  | gate g p ih =>
    have hg : gateEprCost topo (templateSlotGate g) ≤ 2 := by
      cases templateSlotGate g <;> simp [gateEprCost] <;> split_ifs <;> omega
    simp only [compiledEpr, Straight.gateSlots]
    omega
  | recordGate i v g p ih =>
    have hg : gateEprCost topo g ≤ 2 := by
      cases g <;> simp [gateEprCost] <;> split_ifs <;> omega
    simp only [compiledEpr, Straight.gateSlots]
    omega
  | measure w p ih => exact ih

/-- If every wire touched by `p` belongs to a single QPU `q`, then compiling `p`
consumes zero entanglement. -/
def StraightOnQpu (topo : DistTopology) (q : Fin topo.numQpus) :
    ∀ {n s e : Nat}, Straight n s e → Prop
  | _, _, _, .done => True
  | _, _, _, .gate g next =>
      (∀ w ∈ gateWires (templateSlotGate g), topo.owner w = q) ∧ StraightOnQpu topo q next
  | _, _, _, .recordGate _ _ g next =>
      (∀ w ∈ gateWires g, topo.owner w = q) ∧ StraightOnQpu topo q next
  | _, _, _, .measure _ next => StraightOnQpu topo q next

theorem gateEprCost_eq_zero_of_same_qpu (topo : DistTopology) (q : Fin topo.numQpus)
    (g : Gate) (hg : ∀ w ∈ gateWires g, topo.owner w = q) :
    gateEprCost topo g = 0 := by
  cases g with
  | X _ => rfl
  | H _ => rfl
  | P _ _ _ => rfl
  | CX c t =>
    have hc : topo.owner c = q := hg c (by simp [gateWires])
    have ht : topo.owner t = q := hg t (by simp [gateWires])
    simp [gateEprCost, hc, ht]
  | CCX a b t =>
    have ha : topo.owner a = q := hg a (by simp [gateWires])
    have hb : topo.owner b = q := hg b (by simp [gateWires])
    have ht : topo.owner t = q := hg t (by simp [gateWires])
    simp [gateEprCost, ha, hb, ht]

theorem compiledEpr_eq_zero_of_onQpu {n s e : Nat} (topo : DistTopology)
    (q : Fin topo.numQpus) (p : Straight n s e) (h : StraightOnQpu topo q p) :
    compiledEpr topo p = 0 := by
  induction p with
  | done => rfl
  | gate g p ih =>
    simp only [StraightOnQpu] at h
    simp only [compiledEpr, gateEprCost_eq_zero_of_same_qpu topo q _ h.1, ih h.2]
  | recordGate i v g p ih =>
    simp only [StraightOnQpu] at h
    simp only [compiledEpr, gateEprCost_eq_zero_of_same_qpu topo q _ h.1, ih h.2]
  | measure w p ih =>
    simp only [StraightOnQpu] at h
    exact ih h

/-! ## 3. Uniform Slot Operation & Cat-Entangler Compiler -/

/-- Helper to cast the starting cursor of a `DistributedStraight` cleanly. -/
def castStart {n s₁ s₂ e : Nat} (h : s₁ = s₂)
    (p : DistributedStraight n s₁ e) : DistributedStraight n s₂ e :=
  h ▸ p

@[simp]
theorem castStart_gateSlots {n s₁ s₂ e : Nat} (h : s₁ = s₂)
    (p : DistributedStraight n s₁ e) :
    (castStart h p).gateSlots = p.gateSlots := by
  subst h; rfl

@[simp]
theorem castStart_eprSlots {n s₁ s₂ e : Nat} (h : s₁ = s₂)
    (p : DistributedStraight n s₁ e) :
    (castStart h p).eprSlots = p.eprSlots := by
  subst h; rfl

@[simp]
theorem castStart_placed {n s₁ s₂ e : Nat} {qpus : QpuLayout} (h : s₁ = s₂)
    (p : DistributedStraight n s₁ e) :
    (castStart h p).Placed qpus ↔ p.Placed qpus := by
  subst h; rfl

theorem castStart_instantiate {n s₁ s₂ e : Nat} (h : s₁ = s₂)
    (p : DistributedStraight n s₁ e) (read : ConstantBit n → Bool) (hist : Fin s₂ → Bool) :
    (castStart h p).instantiate read hist =
      p.instantiate read (fun i => hist ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Either a constant-table template gate or a classical record-controlled gate. -/
inductive SlotOp (n cur : Nat) where
  | template (tg : TemplateGate n)
  | record (idx : Fin cur) (val : Bool) (g : Gate)

def SlotOp.rawGate {n cur : Nat} : SlotOp n cur → Gate
  | .template tg => templateSlotGate tg
  | .record _ _ g => g

def SlotOp.mapGate {n cur : Nat} (f : Gate → Gate) : SlotOp n cur → SlotOp n cur
  | .template (.literal g) => .template (.literal (f g))
  | .template (.whenBit r v g) => .template (.whenBit r v (f g))
  | .record i v g => .record i v (f g)

def SlotOp.shift {n cur cur' : Nat} (h : cur ≤ cur') : SlotOp n cur → SlotOp n cur'
  | .template tg => .template tg
  | .record i v g => .record ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ v g

def SlotOp.emit {n cur e : Nat} :
    SlotOp n cur → DistributedStraight n cur e → DistributedStraight n cur e
  | .template tg, next => .gate tg next
  | .record i v g, next => .recordGate i v g next

def SlotOp.active {n cur : Nat} (read : ConstantBit n → Bool) (h : Fin cur → Bool) :
    SlotOp n cur → Bool
  | .template (.literal _) => true
  | .template (.whenBit r v _) => decide (read r = v)
  | .record i v _ => decide (h i = v)

@[simp]
theorem SlotOp.rawGate_mapGate {n cur : Nat} (f : Gate → Gate) (op : SlotOp n cur) :
    (op.mapGate f).rawGate = f op.rawGate := by
  cases op with
  | template tg => cases tg <;> rfl
  | record _ _ _ => rfl

@[simp]
theorem SlotOp.rawGate_shift {n cur cur' : Nat} (h : cur ≤ cur') (op : SlotOp n cur) :
    (op.shift h).rawGate = op.rawGate := by
  cases op <;> rfl

@[simp]
theorem SlotOp.active_mapGate {n cur : Nat} (f : Gate → Gate) (op : SlotOp n cur)
    (read : ConstantBit n → Bool) (h : Fin cur → Bool) :
    (op.mapGate f).active read h = op.active read h := by
  cases op with
  | template tg => cases tg <;> rfl
  | record _ _ _ => rfl

theorem SlotOp.emit_instantiate {n cur e : Nat} (op : SlotOp n cur)
    (next : DistributedStraight n cur e) (read : ConstantBit n → Bool) (h : Fin cur → Bool) :
    (op.emit next).instantiate read h =
      .unitary (if op.active read h then [op.rawGate] else []) (next.instantiate read h) := by
  cases op with
  | template tg =>
    cases tg with
    | literal g => rfl
    | whenBit r v g =>
      simp only [SlotOp.emit, DistributedStraight.instantiate, TemplateGate.instantiate,
        SlotOp.active, SlotOp.rawGate, templateSlotGate, decide_eq_true_eq]
  | record i v g =>
    simp only [SlotOp.emit, DistributedStraight.instantiate, SlotOp.active, SlotOp.rawGate,
      decide_eq_true_eq]

theorem SlotOp.emit_placed {n cur e : Nat} {qpus : QpuLayout} (op : SlotOp n cur)
    (next : DistributedStraight n cur e)
    (hwf : op.rawGate.WellFormed)
    (hq : ∃ ws ∈ qpus, ∀ w ∈ gateWires op.rawGate, w ∈ ws)
    (hnext : next.Placed qpus) :
    (op.emit next).Placed qpus := by
  cases op with
  | template tg =>
    cases tg with
    | literal g => exact ⟨hwf, hq, hnext⟩
    | whenBit r v g => exact ⟨hwf, hq, hnext⟩
  | record i v g => exact ⟨hwf, hq, hnext⟩

theorem SlotOp.emit_gateSlots {n cur e : Nat} (op : SlotOp n cur)
    (next : DistributedStraight n cur e) :
    (op.emit next).gateSlots = 1 + next.gateSlots := by
  cases op <;> rfl

theorem SlotOp.emit_eprSlots {n cur e : Nat} (op : SlotOp n cur)
    (next : DistributedStraight n cur e) :
    (op.emit next).eprSlots = next.eprSlots := by
  cases op <;> rfl

theorem SlotOp.emit_tCount {n cur e : Nat} (op : SlotOp n cur)
    (next : DistributedStraight n cur e) (read : ConstantBit n → Bool) (h : Fin cur → Bool) :
    ((op.emit next).instantiate read h).tCount =
      (if op.active read h then tCost op.rawGate else 0) + (next.instantiate read h).tCount := by
  rw [op.emit_instantiate]
  simp only [DistributedCircuit.tCount]
  cases op.active read h <;> simp

/-- Shift a `Fin s → Fin cur` index map by `k` trailing slots. -/
def shiftIdxMap {s cur : Nat} (k : Nat) (idxMap : Fin s → Fin cur) : Fin s → Fin (cur + k) :=
  fun i => ⟨(idxMap i).val, Nat.lt_of_lt_of_le (idxMap i).isLt (Nat.le_add_right cur k)⟩

/-- Extend a `Fin s → Fin cur` index map across a measurement at `cur`. -/
def extendIdxMap {s cur : Nat} (idxMap : Fin s → Fin cur) : Fin (s + 1) → Fin (cur + 1) :=
  Fin.lastCases (Fin.last cur) (fun i => Fin.castSucc (idxMap i))

/-- Single-control 1-ebit cat-entangler wrapping a local operation `innerOp` at
cursor `cur + 1`. Emits 1 EPR pair, 2 measurements, and 7 gate slots total
(6 Clifford wrapper gates + 1 inner gate slot). -/
def catWrap1 {n cur e : Nat} (a₁ a₂ c : Wire)
    (innerOp : SlotOp n (cur + 1))
    (next : DistributedStraight n (cur + 2) e) :
    DistributedStraight n cur e :=
  .epr a₁ a₂
    (.gate (.literal (.CX c a₁))
      (.gate (.literal (.H a₁))
        (.measure a₁
          (.recordGate (Fin.last cur) true (.X a₂)
            (innerOp.emit
              (.measure a₂
                (.gate (.literal (.H c))
                  (.recordGate (Fin.last (cur + 1)) true (.X c)
                    (.gate (.literal (.H c))
                      next)))))))))

/-- Two-control 2-ebit nested cat-entangler wrapping a local `CCX` operation
`innerOp` at cursor `cur + 2`. Emits 2 EPR pairs, 4 measurements, and 13 gate
slots total (12 Clifford wrapper gates + 1 inner `CCX` slot). -/
def catWrap2 {n cur e : Nat} (a₁ a₂ c₁ b₁ b₂ c₂ : Wire)
    (innerOp : SlotOp n (cur + 2))
    (next : DistributedStraight n (cur + 4) e) :
    DistributedStraight n cur e :=
  .epr a₁ a₂
    (.gate (.literal (.CX c₁ a₁))
      (.gate (.literal (.H a₁))
        (.measure a₁
          (.recordGate (Fin.last cur) true (.X a₂)
            (.epr b₁ b₂
              (.gate (.literal (.CX c₂ b₁))
                (.gate (.literal (.H b₁))
                  (.measure b₁
                    (.recordGate (Fin.last (cur + 1)) true (.X b₂)
                      (innerOp.emit
                        (.measure b₂
                          (.gate (.literal (.H c₂))
                            (.recordGate (Fin.last (cur + 2)) true (.X c₂)
                              (.gate (.literal (.H c₂))
                                (.measure a₂
                                  (.gate (.literal (.H c₁))
                                    (.recordGate (Fin.last (cur + 3)) true (.X c₁)
                                      (.gate (.literal (.H c₁))
                                        next))))))))))))))))))

/-- Compile one `SlotOp` onto `topo`, inserting 0, 1, or 2 cat-entanglers
depending on whether its control wires lie on the target's QPU. -/
def compileSlot {n cur e : Nat} (topo : DistTopology) (op : SlotOp n cur)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e) :
    DistributedStraight n cur e :=
  match hg : op.rawGate with
  | .X _ =>
      op.emit (castStart (by simp [gateExtraMeas, gateEprCost, hg]) next)
  | .H _ =>
      op.emit (castStart (by simp [gateExtraMeas, gateEprCost, hg]) next)
  | .P _ _ _ =>
      op.emit (castStart (by simp [gateExtraMeas, gateEprCost, hg]) next)
  | .CX c t =>
      if hct : topo.owner c = topo.owner t then
        op.emit (castStart (by simp [gateExtraMeas, gateEprCost, hg, hct]) next)
      else
        let a₁ := topo.comm0 (topo.owner c)
        let a₂ := topo.comm0 (topo.owner t)
        catWrap1 a₁ a₂ c
          ((op.shift (Nat.le_succ cur)).mapGate (fun _ => .CX a₂ t))
          (castStart (by simp [gateExtraMeas, gateEprCost, hg, hct]) next)
  | .CCX a b t =>
      if hat : topo.owner a = topo.owner t then
        if hbt : topo.owner b = topo.owner t then
          op.emit (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt]) next)
        else
          let b₁ := topo.comm0 (topo.owner b)
          let b₂ := topo.comm0 (topo.owner t)
          catWrap1 b₁ b₂ b
            ((op.shift (Nat.le_succ cur)).mapGate (fun _ => .CCX a b₂ t))
            (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt]) next)
      else
        if hbt : topo.owner b = topo.owner t then
          let a₁ := topo.comm0 (topo.owner a)
          let a₂ := topo.comm0 (topo.owner t)
          catWrap1 a₁ a₂ a
            ((op.shift (Nat.le_succ cur)).mapGate (fun _ => .CCX a₂ b t))
            (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt]) next)
        else
          let a₁ := topo.comm0 (topo.owner a)
          let a₂ := topo.comm0 (topo.owner t)
          let b₁ := topo.comm1 (topo.owner b)
          let b₂ := topo.comm1 (topo.owner t)
          catWrap2 a₁ a₂ a b₁ b₂ b
            ((op.shift (by omega : cur ≤ cur + 2)).mapGate (fun _ => .CCX a₂ b₂ t))
            (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt]) next)

/-- Compile a full straight-line program `p : Straight n s e` into a placed
`DistributedStraight` program over `topo`. -/
def compileStraight {n s e : Nat} (topo : DistTopology) :
    (p : Straight n s e) → (cur : Nat) → (Fin s → Fin cur) →
      DistributedStraight n cur (cur + compiledMeas topo p)
  | .done, _, _ => .done
  | .gate tg next, cur, idxMap =>
      let op : SlotOp n cur := .template tg
      let rest := compileStraight topo next (cur + gateExtraMeas topo op.rawGate)
        (shiftIdxMap (gateExtraMeas topo op.rawGate) idxMap)
      compileSlot topo op (rest.castFinish (by simp [compiledMeas, op, SlotOp.rawGate, Nat.add_assoc]))
  | .recordGate i v g next, cur, idxMap =>
      let op : SlotOp n cur := .record (idxMap i) v g
      let rest := compileStraight topo next (cur + gateExtraMeas topo op.rawGate)
        (shiftIdxMap (gateExtraMeas topo op.rawGate) idxMap)
      compileSlot topo op (rest.castFinish (by simp [compiledMeas, op, SlotOp.rawGate, Nat.add_assoc]))
  | .measure w next, cur, idxMap =>
      let rest := compileStraight topo next (cur + 1) (extendIdxMap idxMap)
      .measure w (rest.castFinish (by simp [compiledMeas, Nat.add_assoc]))

/-- Exact map sending each original measurement index `i : Fin e` to its
position in the compiled distributed program's measurement record. -/
def compiledIdxMap {n s e : Nat} (topo : DistTopology) :
    (p : Straight n s e) → (cur : Nat) → (Fin s → Fin cur) →
      Fin e → Fin (cur + compiledMeas topo p)
  | .done, _, idxMap => idxMap
  | .gate tg next, cur, idxMap =>
      let k := gateExtraMeas topo (templateSlotGate tg)
      fun i =>
        Fin.cast (by simp [compiledMeas, k, Nat.add_assoc])
          (compiledIdxMap topo next (cur + k) (shiftIdxMap k idxMap) i)
  | .recordGate _ _ g next, cur, idxMap =>
      let k := gateExtraMeas topo g
      fun i =>
        Fin.cast (by simp [compiledMeas, k, Nat.add_assoc])
          (compiledIdxMap topo next (cur + k) (shiftIdxMap k idxMap) i)
  | .measure _ next, cur, idxMap =>
      fun i =>
        Fin.cast (by simp [compiledMeas, Nat.add_assoc])
          (compiledIdxMap topo next (cur + 1) (extendIdxMap idxMap) i)

/-- Project a compiled suffix history back to the original program's suffix
history by dropping the cat-entangler measurement bits. -/
def projectHistory {n s e : Nat} (topo : DistTopology) :
    Straight n s e → List Bool → List Bool
  | .done, _ => []
  | .gate tg next, h => projectHistory topo next (h.drop (gateExtraMeas topo (templateSlotGate tg)))
  | .recordGate _ _ g next, h => projectHistory topo next (h.drop (gateExtraMeas topo g))
  | .measure _ next, h =>
      match h with
      | b :: rest => b :: projectHistory topo next rest
      | [] => []

/-- Compile a `StraightEntry` into a `DistributedEntry` on `topo`. -/
def compileEntry (topo : DistTopology) (e : StraightEntry) : DistributedEntry where
  qpus := topo.layout
  topology := .allToAll
  commPorts := topo.commPorts
  coefficients := e.coefficients
  finalCursor := compiledMeas topo e.program
  program := (compileStraight topo e.program 0 Fin.elim0).castFinish (Nat.zero_add _)

/-- Remap a `DecodeLayout` to read from the compiled measurement record. -/
def remapLayout (topo : DistTopology) (e : StraightEntry) (layout : DecodeLayout) : DecodeLayout :=
  let remap : Nat → Nat := fun i =>
    if hi : i < e.finalCursor then
      (compiledIdxMap topo e.program 0 Fin.elim0 ⟨i, hi⟩).val
    else
      compiledMeas topo e.program
  { kind := layout.kind
    params := layout.params
    trials := layout.trials.map fun t =>
      { left := t.left.map remap
        right := t.right.map remap }
    trials_le := by simpa using layout.trials_le }

/-! ## 4. Static Resource & Placement Theorems -/

private theorem catWrap1_gateSlots {n cur e : Nat} (a₁ a₂ c : Wire)
    (innerOp : SlotOp n (cur + 1)) (next : DistributedStraight n (cur + 2) e) :
    (catWrap1 a₁ a₂ c innerOp next).gateSlots = 7 + next.gateSlots := by
  simp only [catWrap1, DistributedStraight.gateSlots, SlotOp.emit_gateSlots]
  omega

private theorem catWrap2_gateSlots {n cur e : Nat} (a₁ a₂ c₁ b₁ b₂ c₂ : Wire)
    (innerOp : SlotOp n (cur + 2)) (next : DistributedStraight n (cur + 4) e) :
    (catWrap2 a₁ a₂ c₁ b₁ b₂ c₂ innerOp next).gateSlots = 13 + next.gateSlots := by
  simp only [catWrap2, DistributedStraight.gateSlots, SlotOp.emit_gateSlots]
  omega

private theorem catWrap1_eprSlots {n cur e : Nat} (a₁ a₂ c : Wire)
    (innerOp : SlotOp n (cur + 1)) (next : DistributedStraight n (cur + 2) e) :
    (catWrap1 a₁ a₂ c innerOp next).eprSlots = 1 + next.eprSlots := by
  simp only [catWrap1, DistributedStraight.eprSlots, SlotOp.emit_eprSlots]

private theorem catWrap2_eprSlots {n cur e : Nat} (a₁ a₂ c₁ b₁ b₂ c₂ : Wire)
    (innerOp : SlotOp n (cur + 2)) (next : DistributedStraight n (cur + 4) e) :
    (catWrap2 a₁ a₂ c₁ b₁ b₂ c₂ innerOp next).eprSlots = 2 + next.eprSlots := by
  simp only [catWrap2, DistributedStraight.eprSlots, SlotOp.emit_eprSlots]
  omega

theorem compileSlot_gateSlots {n cur e : Nat} (topo : DistTopology)
    (op : SlotOp n cur)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e) :
    (compileSlot topo op next).gateSlots =
      1 + 6 * gateEprCost topo op.rawGate + next.gateSlots := by
  unfold compileSlot
  split
  · rename_i _ hg; simp [SlotOp.emit_gateSlots, gateEprCost, hg]
  · rename_i _ hg; simp [SlotOp.emit_gateSlots, gateEprCost, hg]
  · rename_i _ _ _ hg; simp [SlotOp.emit_gateSlots, gateEprCost, hg]
  · rename_i c t hg
    split_ifs with hct
    · simp [SlotOp.emit_gateSlots, gateEprCost, hg, hct]
    · simp [catWrap1_gateSlots, gateEprCost, hg, hct]
  · rename_i a b t hg
    split_ifs with hat hbt1 hbt2
    · simp [SlotOp.emit_gateSlots, gateEprCost, hg, hat, hbt1]
    · simp [catWrap1_gateSlots, gateEprCost, hg, hat, hbt1]
    · simp [catWrap1_gateSlots, gateEprCost, hg, hat, hbt2]
    · simp [catWrap2_gateSlots, gateEprCost, hg, hat, hbt2]

theorem compileSlot_eprSlots {n cur e : Nat} (topo : DistTopology)
    (op : SlotOp n cur)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e) :
    (compileSlot topo op next).eprSlots =
      gateEprCost topo op.rawGate + next.eprSlots := by
  unfold compileSlot
  split
  · rename_i _ hg; simp [SlotOp.emit_eprSlots, gateEprCost, hg]
  · rename_i _ hg; simp [SlotOp.emit_eprSlots, gateEprCost, hg]
  · rename_i _ _ _ hg; simp [SlotOp.emit_eprSlots, gateEprCost, hg]
  · rename_i c t hg
    split_ifs with hct
    · simp [SlotOp.emit_eprSlots, gateEprCost, hg, hct]
    · simp [catWrap1_eprSlots, gateEprCost, hg, hct]
  · rename_i a b t hg
    split_ifs with hat hbt1 hbt2
    · simp [SlotOp.emit_eprSlots, gateEprCost, hg, hat, hbt1]
    · simp [catWrap1_eprSlots, gateEprCost, hg, hat, hbt1]
    · simp [catWrap1_eprSlots, gateEprCost, hg, hat, hbt2]
    · simp [catWrap2_eprSlots, gateEprCost, hg, hat, hbt2]

theorem compileStraight_gateSlots {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur) :
    (compileStraight topo p cur idxMap).gateSlots = p.gateSlots + 6 * compiledEpr topo p := by
  induction p generalizing cur with
  | done => simp [compileStraight, DistributedStraight.gateSlots, Straight.gateSlots, compiledEpr]
  | gate tg next ih =>
    simp only [compileStraight, compileSlot_gateSlots, DistributedStraight.gateSlots_castFinish,
      ih, Straight.gateSlots, compiledEpr, SlotOp.rawGate]
    omega
  | recordGate i v g next ih =>
    simp only [compileStraight, compileSlot_gateSlots, DistributedStraight.gateSlots_castFinish,
      ih, Straight.gateSlots, compiledEpr, SlotOp.rawGate]
    omega
  | measure w next ih =>
    simp only [compileStraight, DistributedStraight.gateSlots,
      DistributedStraight.gateSlots_castFinish, ih, Straight.gateSlots, compiledEpr]

theorem compileStraight_eprSlots {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur) :
    (compileStraight topo p cur idxMap).eprSlots = compiledEpr topo p := by
  induction p generalizing cur with
  | done => simp [compileStraight, DistributedStraight.eprSlots, compiledEpr]
  | gate tg next ih =>
    simp only [compileStraight, compileSlot_eprSlots, DistributedStraight.eprSlots_castFinish,
      ih, compiledEpr, SlotOp.rawGate]
  | recordGate i v g next ih =>
    simp only [compileStraight, compileSlot_eprSlots, DistributedStraight.eprSlots_castFinish,
      ih, compiledEpr, SlotOp.rawGate]
  | measure w next ih =>
    simp only [compileStraight, DistributedStraight.eprSlots,
      DistributedStraight.eprSlots_castFinish, ih, compiledEpr]

/-! ### Placement Proof -/

theorem placed_epr_pair (topo : DistTopology)
    {q₁ q₂ : Fin topo.numQpus} (hne : q₁ ≠ q₂)
    {a₁ a₂ : Wire} (ha₁ : a₁ ∈ topo.qpuWires q₁) (ha₂ : a₂ ∈ topo.qpuWires q₂) :
    ∃ i j : Fin topo.layout.length, i ≠ j ∧ a₁ ∈ topo.layout[i] ∧ a₂ ∈ topo.layout[j] := by
  let i : Fin topo.layout.length := ⟨q₁.val, by rw [topo.layout_length]; exact q₁.isLt⟩
  let j : Fin topo.layout.length := ⟨q₂.val, by rw [topo.layout_length]; exact q₂.isLt⟩
  refine ⟨i, j, ?_, ?_, ?_⟩
  · intro h; apply hne; exact Fin.ext (by simpa [i, j] using congrArg Fin.val h)
  · rw [topo.layout_getElem i]; exact ha₁
  · rw [topo.layout_getElem j]; exact ha₂

private theorem catWrap1_placed {n cur e : Nat} (topo : DistTopology)
    {q₁ q₂ : Fin topo.numQpus} (hne : q₁ ≠ q₂)
    {a₁ a₂ c : Wire}
    (ha₁ : a₁ ∈ topo.qpuWires q₁) (ha₂ : a₂ ∈ topo.qpuWires q₂)
    (hc : c < topo.dataLimit) (hco : topo.owner c = q₁)
    (hca₁ : c ≠ a₁)
    (innerOp : SlotOp n (cur + 1))
    (hinnerWf : innerOp.rawGate.WellFormed)
    (hinnerQ : ∀ w ∈ gateWires innerOp.rawGate, w ∈ topo.qpuWires q₂)
    (next : DistributedStraight n (cur + 2) e) (hnext : next.Placed topo.layout) :
    (catWrap1 a₁ a₂ c innerOp next).Placed topo.layout := by
  have hc_mem : c ∈ topo.qpuWires q₁ := hco ▸ topo.mem_qpuWires_data hc
  have hq1_mem : topo.qpuWires q₁ ∈ topo.layout := topo.mem_layout_qpuWires q₁
  have hq2_mem : topo.qpuWires q₂ ∈ topo.layout := topo.mem_layout_qpuWires q₂
  have h1c : ∀ w ∈ gateWires (.H c), w ∈ topo.qpuWires q₁ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hc_mem
  have h1cx : ∀ w ∈ gateWires (.X c), w ∈ topo.qpuWires q₁ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hc_mem
  have h1a1 : ∀ w ∈ gateWires (.H a₁), w ∈ topo.qpuWires q₁ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact ha₁
  have h2a2 : ∀ w ∈ gateWires (.X a₂), w ∈ topo.qpuWires q₂ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact ha₂
  have hcx : ∀ w ∈ gateWires (.CX c a₁), w ∈ topo.qpuWires q₁ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  refine ⟨placed_epr_pair topo hne ha₁ ha₂,
    hca₁, ⟨topo.qpuWires q₁, hq1_mem, hcx⟩,
    trivial, ⟨topo.qpuWires q₁, hq1_mem, h1a1⟩,
    topo.mem_layout_flatten_of_mem_qpu q₁ ha₁,
    trivial, ⟨topo.qpuWires q₂, hq2_mem, h2a2⟩, ?_⟩
  apply innerOp.emit_placed _ hinnerWf ⟨topo.qpuWires q₂, hq2_mem, hinnerQ⟩
  exact ⟨topo.mem_layout_flatten_of_mem_qpu q₂ ha₂,
    trivial, ⟨topo.qpuWires q₁, hq1_mem, h1c⟩,
    trivial, ⟨topo.qpuWires q₁, hq1_mem, h1cx⟩,
    trivial, ⟨topo.qpuWires q₁, hq1_mem, h1c⟩,
    hnext⟩

private theorem catWrap2_placed {n cur e : Nat} (topo : DistTopology)
    {q₁ q₂ qt : Fin topo.numQpus} (hne₁ : q₁ ≠ qt) (hne₂ : q₂ ≠ qt)
    {a₁ a₂ c₁ b₁ b₂ c₂ : Wire}
    (ha₁ : a₁ ∈ topo.qpuWires q₁) (ha₂ : a₂ ∈ topo.qpuWires qt)
    (hb₁ : b₁ ∈ topo.qpuWires q₂) (hb₂ : b₂ ∈ topo.qpuWires qt)
    (hc₁ : c₁ < topo.dataLimit) (hc₁o : topo.owner c₁ = q₁) (hc₁a : c₁ ≠ a₁)
    (hc₂ : c₂ < topo.dataLimit) (hc₂o : topo.owner c₂ = q₂) (hc₂b : c₂ ≠ b₁)
    (innerOp : SlotOp n (cur + 2))
    (hinnerWf : innerOp.rawGate.WellFormed)
    (hinnerQ : ∀ w ∈ gateWires innerOp.rawGate, w ∈ topo.qpuWires qt)
    (next : DistributedStraight n (cur + 4) e) (hnext : next.Placed topo.layout) :
    (catWrap2 a₁ a₂ c₁ b₁ b₂ c₂ innerOp next).Placed topo.layout := by
  have hc₁_mem : c₁ ∈ topo.qpuWires q₁ := hc₁o ▸ topo.mem_qpuWires_data hc₁
  have hc₂_mem : c₂ ∈ topo.qpuWires q₂ := hc₂o ▸ topo.mem_qpuWires_data hc₂
  have hq1_mem : topo.qpuWires q₁ ∈ topo.layout := topo.mem_layout_qpuWires q₁
  have hq2_mem : topo.qpuWires q₂ ∈ topo.layout := topo.mem_layout_qpuWires q₂
  have hqt_mem : topo.qpuWires qt ∈ topo.layout := topo.mem_layout_qpuWires qt
  have h1c1 : ∀ w ∈ gateWires (.H c₁), w ∈ topo.qpuWires q₁ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hc₁_mem
  have h1x1 : ∀ w ∈ gateWires (.X c₁), w ∈ topo.qpuWires q₁ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hc₁_mem
  have h2c2 : ∀ w ∈ gateWires (.H c₂), w ∈ topo.qpuWires q₂ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hc₂_mem
  have h2x2 : ∀ w ∈ gateWires (.X c₂), w ∈ topo.qpuWires q₂ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hc₂_mem
  have h1a1 : ∀ w ∈ gateWires (.H a₁), w ∈ topo.qpuWires q₁ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact ha₁
  have h2b1 : ∀ w ∈ gateWires (.H b₁), w ∈ topo.qpuWires q₂ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hb₁
  have hta2 : ∀ w ∈ gateWires (.X a₂), w ∈ topo.qpuWires qt := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact ha₂
  have htb2 : ∀ w ∈ gateWires (.X b₂), w ∈ topo.qpuWires qt := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact hb₂
  have hcx1 : ∀ w ∈ gateWires (.CX c₁ a₁), w ∈ topo.qpuWires q₁ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcx2 : ∀ w ∈ gateWires (.CX c₂ b₁), w ∈ topo.qpuWires q₂ := fun w hw => by
    simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  refine ⟨placed_epr_pair topo hne₁ ha₁ ha₂,
    hc₁a, ⟨topo.qpuWires q₁, hq1_mem, hcx1⟩,
    trivial, ⟨topo.qpuWires q₁, hq1_mem, h1a1⟩,
    topo.mem_layout_flatten_of_mem_qpu q₁ ha₁,
    trivial, ⟨topo.qpuWires qt, hqt_mem, hta2⟩,
    placed_epr_pair topo hne₂ hb₁ hb₂,
    hc₂b, ⟨topo.qpuWires q₂, hq2_mem, hcx2⟩,
    trivial, ⟨topo.qpuWires q₂, hq2_mem, h2b1⟩,
    topo.mem_layout_flatten_of_mem_qpu q₂ hb₁,
    trivial, ⟨topo.qpuWires qt, hqt_mem, htb2⟩, ?_⟩
  apply innerOp.emit_placed _ hinnerWf ⟨topo.qpuWires qt, hqt_mem, hinnerQ⟩
  exact ⟨topo.mem_layout_flatten_of_mem_qpu qt hb₂,
    trivial, ⟨topo.qpuWires q₂, hq2_mem, h2c2⟩,
    trivial, ⟨topo.qpuWires q₂, hq2_mem, h2x2⟩,
    trivial, ⟨topo.qpuWires q₂, hq2_mem, h2c2⟩,
    topo.mem_layout_flatten_of_mem_qpu qt ha₂,
    trivial, ⟨topo.qpuWires q₁, hq1_mem, h1c1⟩,
    trivial, ⟨topo.qpuWires q₁, hq1_mem, h1x1⟩,
    trivial, ⟨topo.qpuWires q₁, hq1_mem, h1c1⟩,
    hnext⟩

theorem compileSlot_placed {n cur e : Nat} (topo : DistTopology)
    (op : SlotOp n cur)
    (hwf : op.rawGate.WellFormed)
    (hw : ∀ w ∈ gateWires op.rawGate, w < topo.dataLimit)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e)
    (hnext : next.Placed topo.layout) :
    (compileSlot topo op next).Placed topo.layout := by
  unfold compileSlot
  split
  · rename_i t hg
    have ht : t < topo.dataLimit := hw t (by simp [hg, gateWires])
    apply op.emit_placed _ hwf
      ⟨topo.qpuWires (topo.owner t), topo.mem_layout_qpuWires _, fun w hwg => by
        simp only [hg, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
        subst hwg; exact topo.mem_qpuWires_data ht⟩
    rw [castStart_placed]; exact hnext
  · rename_i t hg
    have ht : t < topo.dataLimit := hw t (by simp [hg, gateWires])
    apply op.emit_placed _ hwf
      ⟨topo.qpuWires (topo.owner t), topo.mem_layout_qpuWires _, fun w hwg => by
        simp only [hg, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
        subst hwg; exact topo.mem_qpuWires_data ht⟩
    rw [castStart_placed]; exact hnext
  · rename_i dir k t hg
    have ht : t < topo.dataLimit := hw t (by simp [hg, gateWires])
    apply op.emit_placed _ hwf
      ⟨topo.qpuWires (topo.owner t), topo.mem_layout_qpuWires _, fun w hwg => by
        simp only [hg, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
        subst hwg; exact topo.mem_qpuWires_data ht⟩
    rw [castStart_placed]; exact hnext
  · rename_i c t hg
    have hc : c < topo.dataLimit := hw c (by simp [hg, gateWires])
    have ht : t < topo.dataLimit := hw t (by simp [hg, gateWires])
    split_ifs with hct
    · apply op.emit_placed _ hwf
        ⟨topo.qpuWires (topo.owner t), topo.mem_layout_qpuWires _, fun w hwg => by
          simp only [hg, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
          rcases hwg with rfl | rfl
          · exact hct ▸ topo.mem_qpuWires_data hc
          · exact topo.mem_qpuWires_data ht⟩
      rw [castStart_placed]; exact hnext
    · have hgc : topo.dataLimit ≤ topo.comm0 (topo.owner c) := topo.comm0_ge _
      have hgt : topo.dataLimit ≤ topo.comm0 (topo.owner t) := topo.comm0_ge _
      have hca : c ≠ topo.comm0 (topo.owner c) := Nat.ne_of_lt (Nat.lt_of_lt_of_le hc hgc)
      have hat_ne : topo.comm0 (topo.owner t) ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hgt)
      apply catWrap1_placed topo hct
        (topo.mem_qpuWires_comm0 _) (topo.mem_qpuWires_comm0 _)
        hc rfl hca
        _ (by simp only [SlotOp.rawGate_mapGate, Gate.WellFormed]; exact hat_ne)
        (fun w hwg => by
          simp only [SlotOp.rawGate_mapGate, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
          rcases hwg with rfl | rfl
          · exact topo.mem_qpuWires_comm0 _
          · exact topo.mem_qpuWires_data ht)
        _ (by rw [castStart_placed]; exact hnext)
  · rename_i a b t hg
    have ha : a < topo.dataLimit := hw a (by simp [hg, gateWires])
    have hb : b < topo.dataLimit := hw b (by simp [hg, gateWires])
    have ht : t < topo.dataLimit := hw t (by simp [hg, gateWires])
    have hwf' : a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [hg, Gate.WellFormed] using hwf
    split_ifs with hat hbt1 hbt2
    · apply op.emit_placed _ hwf
        ⟨topo.qpuWires (topo.owner t), topo.mem_layout_qpuWires _, fun w hwg => by
          simp only [hg, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
          rcases hwg with rfl | rfl | rfl
          · exact hat ▸ topo.mem_qpuWires_data ha
          · exact hbt1 ▸ topo.mem_qpuWires_data hb
          · exact topo.mem_qpuWires_data ht⟩
      rw [castStart_placed]; exact hnext
    · have hgb : topo.dataLimit ≤ topo.comm0 (topo.owner b) := topo.comm0_ge _
      have hgt : topo.dataLimit ≤ topo.comm0 (topo.owner t) := topo.comm0_ge _
      have hbb : b ≠ topo.comm0 (topo.owner b) := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hgb)
      have hab2 : a ≠ topo.comm0 (topo.owner t) := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hgt)
      have hbt2_ne : topo.comm0 (topo.owner t) ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hgt)
      apply catWrap1_placed topo hbt1
        (topo.mem_qpuWires_comm0 _) (topo.mem_qpuWires_comm0 _)
        hb rfl hbb
        _ (by simp only [SlotOp.rawGate_mapGate, Gate.WellFormed]; exact ⟨hab2, hwf'.2.1, hbt2_ne⟩)
        (fun w hwg => by
          simp only [SlotOp.rawGate_mapGate, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
          rcases hwg with rfl | rfl | rfl
          · exact hat ▸ topo.mem_qpuWires_data ha
          · exact topo.mem_qpuWires_comm0 _
          · exact topo.mem_qpuWires_data ht)
        _ (by rw [castStart_placed]; exact hnext)
    · have hga : topo.dataLimit ≤ topo.comm0 (topo.owner a) := topo.comm0_ge _
      have hgt : topo.dataLimit ≤ topo.comm0 (topo.owner t) := topo.comm0_ge _
      have haa : a ≠ topo.comm0 (topo.owner a) := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hga)
      have ha2b : topo.comm0 (topo.owner t) ≠ b := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb hgt)
      have ha2t : topo.comm0 (topo.owner t) ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hgt)
      apply catWrap1_placed topo hat
        (topo.mem_qpuWires_comm0 _) (topo.mem_qpuWires_comm0 _)
        ha rfl haa
        _ (by simp only [SlotOp.rawGate_mapGate, Gate.WellFormed]; exact ⟨ha2b, ha2t, hwf'.2.2⟩)
        (fun w hwg => by
          simp only [SlotOp.rawGate_mapGate, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
          rcases hwg with rfl | rfl | rfl
          · exact topo.mem_qpuWires_comm0 _
          · exact hbt2 ▸ topo.mem_qpuWires_data hb
          · exact topo.mem_qpuWires_data ht)
        _ (by rw [castStart_placed]; exact hnext)
    · have hga : topo.dataLimit ≤ topo.comm0 (topo.owner a) := topo.comm0_ge _
      have hgb : topo.dataLimit ≤ topo.comm1 (topo.owner b) := topo.comm1_ge _
      have h0 : topo.dataLimit ≤ topo.comm0 (topo.owner t) := topo.comm0_ge _
      have h1 : topo.dataLimit ≤ topo.comm1 (topo.owner t) := topo.comm1_ge _
      have haa : a ≠ topo.comm0 (topo.owner a) := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hga)
      have hbb : b ≠ topo.comm1 (topo.owner b) := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hgb)
      have h0t : topo.comm0 (topo.owner t) ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht h0)
      have h1t : topo.comm1 (topo.owner t) ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht h1)
      apply catWrap2_placed topo hat hbt2
        (topo.mem_qpuWires_comm0 _) (topo.mem_qpuWires_comm0 _)
        (topo.mem_qpuWires_comm1 _) (topo.mem_qpuWires_comm1 _)
        ha rfl haa hb rfl hbb
        _ (by
            simp only [SlotOp.rawGate_mapGate, Gate.WellFormed]
            exact ⟨topo.comm0_ne_comm1 _ _, h0t, h1t⟩)
        (fun w hwg => by
          simp only [SlotOp.rawGate_mapGate, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
          rcases hwg with rfl | rfl | rfl
          · exact topo.mem_qpuWires_comm0 _
          · exact topo.mem_qpuWires_comm1 _
          · exact topo.mem_qpuWires_data ht)
        _ (by rw [castStart_placed]; exact hnext)

theorem compileStraight_placed {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur)
    (hwf : p.WellFormed) (hw : StraightUnder topo.dataLimit p) :
    (compileStraight topo p cur idxMap).Placed topo.layout := by
  induction p generalizing cur with
  | done => trivial
  | gate tg next ih =>
    simp only [Straight.WellFormed] at hwf
    simp only [StraightUnder] at hw
    have hwf_raw : (templateSlotGate tg).WellFormed := by
      cases tg <;> exact hwf.1
    apply compileSlot_placed topo (.template tg) hwf_raw hw.1
    rw [DistributedStraight.placed_castFinish]
    exact ih _ _ hwf.2 hw.2
  | recordGate i v g next ih =>
    simp only [Straight.WellFormed] at hwf
    simp only [StraightUnder] at hw
    apply compileSlot_placed topo (.record (idxMap i) v g) hwf.1 hw.1
    rw [DistributedStraight.placed_castFinish]
    exact ih _ _ hwf.2 hw.2
  | measure w next ih =>
    simp only [Straight.WellFormed] at hwf
    simp only [StraightUnder] at hw
    refine ⟨topo.mem_layout_flatten_of_mem_qpu (topo.owner w) (topo.mem_qpuWires_data hw.1), ?_⟩
    rw [DistributedStraight.placed_castFinish]
    exact ih _ _ hwf hw.2

/-! ### Zero T-gate Overhead Proof -/

private theorem SlotOp.active_shift_lastCases {n cur : Nat} (op : SlotOp n cur)
    (read : ConstantBit n → Bool) (h : Fin cur → Bool) (b : Bool) :
    (op.shift (Nat.le_succ cur)).active read (Fin.lastCases b h) = op.active read h := by
  cases op with
  | template tg => cases tg <;> rfl
  | record i v g =>
    simp only [SlotOp.shift, SlotOp.active]
    have hcast : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ cur)⟩ : Fin (cur + 1)) = Fin.castSucc i := rfl
    simp [hcast]

private theorem SlotOp.active_shift_lastCases2 {n cur : Nat} (op : SlotOp n cur)
    (read : ConstantBit n → Bool) (h : Fin cur → Bool) (b1 b2 : Bool) :
    (op.shift (by omega : cur ≤ cur + 2)).active read (Fin.lastCases b2 (Fin.lastCases b1 h)) =
      op.active read h := by
  cases op with
  | template tg => cases tg <;> rfl
  | record i v g =>
    simp only [SlotOp.shift, SlotOp.active]
    have hcast : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ : Fin (cur + 2)) =
        Fin.castSucc (Fin.castSucc i) := rfl
    simp [hcast]

private theorem lastCases2_apply_lt {cur : Nat} (h : Fin cur → Bool) (b1 b2 : Bool)
    (j : Fin cur) :
    Fin.lastCases b2 (Fin.lastCases b1 h) ⟨j.val, by omega⟩ = h j := by
  have hcast : (⟨j.val, by omega⟩ : Fin (cur + 2)) = Fin.castSucc (Fin.castSucc j) := rfl
  rw [hcast, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

private theorem lastCases4_apply_lt {cur : Nat} (h : Fin cur → Bool) (b1 b2 b3 b4 : Bool)
    (j : Fin cur) :
    Fin.lastCases b4 (Fin.lastCases b3 (Fin.lastCases b2 (Fin.lastCases b1 h))) ⟨j.val, by omega⟩ = h j := by
  have hcast : (⟨j.val, by omega⟩ : Fin (cur + 4)) =
      Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc j))) := rfl
  rw [hcast, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

theorem tCount_ds_epr {n s e : Nat} (a b : Wire) (next : DistributedStraight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((DistributedStraight.epr a b next).instantiate read h).tCount =
      (next.instantiate read h).tCount := rfl

theorem tCount_ds_gate_lit_zero {n s e : Nat} (g : Gate) (hg : tCost g = 0)
    (next : DistributedStraight n s e) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((DistributedStraight.gate (.literal g) next).instantiate read h).tCount =
      (next.instantiate read h).tCount := by
  simp [DistributedStraight.instantiate, DistributedCircuit.tCount, TemplateGate.instantiate, hg]

theorem tCount_ds_recordGate_zero {n s e : Nat} (i : Fin s) (v : Bool) (g : Gate)
    (hg : tCost g = 0) (next : DistributedStraight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((DistributedStraight.recordGate i v g next).instantiate read h).tCount =
      (next.instantiate read h).tCount := by
  simp only [DistributedStraight.instantiate, DistributedCircuit.tCount]
  split_ifs <;> simp [hg]

theorem tCount_ds_measure {n s e : Nat} (w : Wire)
    (next : DistributedStraight n (s + 1) e) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((DistributedStraight.measure w next).instantiate read h).tCount =
      max (next.instantiate read (Fin.lastCases false h)).tCount
          (next.instantiate read (Fin.lastCases true h)).tCount := rfl

private theorem catWrap1_tCount_le {n cur e : Nat} (a₁ a₂ c : Wire)
    (innerOp : SlotOp n (cur + 1)) (next : DistributedStraight n (cur + 2) e)
    (read : ConstantBit n → Bool) (h : Fin cur → Bool)
    (B_inner B_next : Nat)
    (hinner : ∀ b1 : Bool,
      (if innerOp.active read (Fin.lastCases b1 h) then tCost innerOp.rawGate else 0) ≤ B_inner)
    (hnext : ∀ b1 b2 : Bool,
      (next.instantiate read (Fin.lastCases b2 (Fin.lastCases b1 h))).tCount ≤ B_next) :
    ((catWrap1 a₁ a₂ c innerOp next).instantiate read h).tCount ≤ B_inner + B_next := by
  unfold catWrap1
  rw [tCount_ds_epr, tCount_ds_gate_lit_zero _ rfl, tCount_ds_gate_lit_zero _ rfl, tCount_ds_measure]
  apply max_le
  · rw [tCount_ds_recordGate_zero _ _ _ rfl, SlotOp.emit_tCount]
    apply Nat.add_le_add (hinner false)
    rw [tCount_ds_measure]
    apply max_le <;> (rw [tCount_ds_gate_lit_zero _ rfl, tCount_ds_recordGate_zero _ _ _ rfl, tCount_ds_gate_lit_zero _ rfl]; exact hnext false _)
  · rw [tCount_ds_recordGate_zero _ _ _ rfl, SlotOp.emit_tCount]
    apply Nat.add_le_add (hinner true)
    rw [tCount_ds_measure]
    apply max_le <;> (rw [tCount_ds_gate_lit_zero _ rfl, tCount_ds_recordGate_zero _ _ _ rfl, tCount_ds_gate_lit_zero _ rfl]; exact hnext true _)

private theorem catWrap2_tCount_le {n cur e : Nat} (a₁ a₂ c₁ b₁ b₂ c₂ : Wire)
    (innerOp : SlotOp n (cur + 2)) (next : DistributedStraight n (cur + 4) e)
    (read : ConstantBit n → Bool) (h : Fin cur → Bool)
    (B_inner B_next : Nat)
    (hinner : ∀ b1 b2 : Bool,
      (if innerOp.active read (Fin.lastCases b2 (Fin.lastCases b1 h)) then tCost innerOp.rawGate else 0) ≤ B_inner)
    (hnext : ∀ b1 b2 b3 b4 : Bool,
      (next.instantiate read (Fin.lastCases b4 (Fin.lastCases b3 (Fin.lastCases b2 (Fin.lastCases b1 h))))).tCount ≤ B_next) :
    ((catWrap2 a₁ a₂ c₁ b₁ b₂ c₂ innerOp next).instantiate read h).tCount ≤ B_inner + B_next := by
  unfold catWrap2
  rw [tCount_ds_epr, tCount_ds_gate_lit_zero _ rfl, tCount_ds_gate_lit_zero _ rfl, tCount_ds_measure]
  apply max_le <;> (
    rw [tCount_ds_recordGate_zero _ _ _ rfl, tCount_ds_epr,
        tCount_ds_gate_lit_zero _ rfl, tCount_ds_gate_lit_zero _ rfl, tCount_ds_measure]
    apply max_le <;> (
      rw [tCount_ds_recordGate_zero _ _ _ rfl, SlotOp.emit_tCount]
      apply Nat.add_le_add (hinner _ _)
      rw [tCount_ds_measure]
      apply max_le <;> (
        rw [tCount_ds_gate_lit_zero _ rfl, tCount_ds_recordGate_zero _ _ _ rfl,
            tCount_ds_gate_lit_zero _ rfl, tCount_ds_measure]
        apply max_le <;> (
          rw [tCount_ds_gate_lit_zero _ rfl, tCount_ds_recordGate_zero _ _ _ rfl,
              tCount_ds_gate_lit_zero _ rfl]
          exact hnext _ _ _ _))))

theorem compileSlot_tCount_le {n cur e : Nat} (topo : DistTopology)
    (op : SlotOp n cur)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e)
    (read : ConstantBit n → Bool) (hComp : Fin cur → Bool)
    (B_next : Nat)
    (hnext : ∀ h2 : Fin (cur + gateExtraMeas topo op.rawGate) → Bool,
      (∀ j : Fin cur, h2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = hComp j) →
      (next.instantiate read h2).tCount ≤ B_next) :
    ((compileSlot topo op next).instantiate read hComp).tCount ≤
      (if op.active read hComp then tCost op.rawGate else 0) + B_next := by
  unfold compileSlot
  split
  · rename_i _ hg
    rw [SlotOp.emit_tCount]; apply Nat.add_le_add_left
    rw [castStart_instantiate]; exact hnext _ (fun _ => rfl)
  · rename_i _ hg
    rw [SlotOp.emit_tCount]; apply Nat.add_le_add_left
    rw [castStart_instantiate]; exact hnext _ (fun _ => rfl)
  · rename_i _ _ _ hg
    rw [SlotOp.emit_tCount]; apply Nat.add_le_add_left
    rw [castStart_instantiate]; exact hnext _ (fun _ => rfl)
  · rename_i c t hg
    by_cases hct : topo.owner c = topo.owner t
    · simp only [hct, dite_true]
      rw [SlotOp.emit_tCount]; apply Nat.add_le_add_left
      rw [castStart_instantiate]; exact hnext _ (fun _ => rfl)
    · simp only [hct, dite_false]
      apply catWrap1_tCount_le _ _ _ _ _ read hComp _ B_next
      · intro b1
        rw [SlotOp.active_mapGate, SlotOp.active_shift_lastCases, SlotOp.rawGate_mapGate, hg]
        exact le_rfl
      · intro b1 b2
        rw [castStart_instantiate]
        exact hnext _ (fun j => lastCases2_apply_lt hComp b1 b2 j)
  · rename_i a b t hg
    by_cases hat : topo.owner a = topo.owner t
    · by_cases hbt : topo.owner b = topo.owner t
      · simp only [hat, hbt, dite_true]
        rw [SlotOp.emit_tCount]; apply Nat.add_le_add_left
        rw [castStart_instantiate]; exact hnext _ (fun _ => rfl)
      · simp only [hat, hbt, dite_true, dite_false]
        apply catWrap1_tCount_le _ _ _ _ _ read hComp _ B_next
        · intro b1
          rw [SlotOp.active_mapGate, SlotOp.active_shift_lastCases, SlotOp.rawGate_mapGate, hg]
          exact le_rfl
        · intro b1 b2
          rw [castStart_instantiate]
          exact hnext _ (fun j => lastCases2_apply_lt hComp b1 b2 j)
    · by_cases hbt : topo.owner b = topo.owner t
      · simp only [hat, hbt, dite_true, dite_false]
        apply catWrap1_tCount_le _ _ _ _ _ read hComp _ B_next
        · intro b1
          rw [SlotOp.active_mapGate, SlotOp.active_shift_lastCases, SlotOp.rawGate_mapGate, hg]
          exact le_rfl
        · intro b1 b2
          rw [castStart_instantiate]
          exact hnext _ (fun j => lastCases2_apply_lt hComp b1 b2 j)
      · simp only [hat, hbt, dite_false]
        apply catWrap2_tCount_le _ _ _ _ _ _ _ _ read hComp _ B_next
        · intro b1 b2
          rw [SlotOp.active_mapGate, SlotOp.active_shift_lastCases2, SlotOp.rawGate_mapGate, hg]
          exact le_rfl
        · intro b1 b2 b3 b4
          rw [castStart_instantiate]
          exact hnext _ (fun j => lastCases4_apply_lt hComp b1 b2 b3 b4 j)

theorem compileStraight_tCount_le {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur)
    (read : ConstantBit n → Bool)
    (hOrig : Fin s → Bool) (hComp : Fin cur → Bool)
    (hagree : ∀ i : Fin s, hComp (idxMap i) = hOrig i) :
    ((compileStraight topo p cur idxMap).instantiate read hComp).tCount ≤
      (p.instantiate read hOrig).tCount := by
  induction p generalizing cur with
  | done => exact Nat.le_refl 0
  | gate tg next ih =>
    let op : SlotOp n cur := .template tg
    have hactive_t : (if op.active read hComp then tCost op.rawGate else 0) =
        ShorECDLP.tCount (tg.instantiate read) := by
      cases tg with
      | literal g => simp [op, SlotOp.active, SlotOp.rawGate, templateSlotGate, TemplateGate.instantiate]
      | whenBit r v g =>
        simp only [op, SlotOp.active, SlotOp.rawGate, templateSlotGate, TemplateGate.instantiate,
          decide_eq_true_eq]
        split_ifs <;> simp
    change ((compileSlot topo op _).instantiate read hComp).tCount ≤
      ShorECDLP.tCount (tg.instantiate read) + (next.instantiate read hOrig).tCount
    rw [← hactive_t]
    apply compileSlot_tCount_le topo op _ read hComp
    intro h2 h2ext
    rw [DistributedStraight.instantiate_castFinish]
    exact ih _ _ hOrig h2 (fun i => by rw [shiftIdxMap, h2ext (idxMap i), hagree i])
  | recordGate i v g next ih =>
    let op : SlotOp n cur := .record (idxMap i) v g
    have hactive_t : (if op.active read hComp then tCost op.rawGate else 0) =
        ShorECDLP.tCount (if hOrig i = v then [g] else []) := by
      simp only [op, SlotOp.active, SlotOp.rawGate, hagree i, decide_eq_true_eq]
      split_ifs <;> simp
    change ((compileSlot topo op _).instantiate read hComp).tCount ≤
      ShorECDLP.tCount (if hOrig i = v then [g] else []) + (next.instantiate read hOrig).tCount
    rw [← hactive_t]
    apply compileSlot_tCount_le topo op _ read hComp
    intro h2 h2ext
    rw [DistributedStraight.instantiate_castFinish]
    exact ih _ _ hOrig h2 (fun j => by rw [shiftIdxMap, h2ext (idxMap j), hagree j])
  | measure w next ih =>
    simp only [compileStraight, DistributedStraight.instantiate, DistributedCircuit.tCount,
      Straight.instantiate, AdaptiveCircuit.tCount, DistributedStraight.instantiate_castFinish]
    apply max_le
    · apply le_trans (ih _ _ (Fin.lastCases false hOrig) (Fin.lastCases false hComp) (fun j => by
        cases j using Fin.lastCases with
        | last => simp [extendIdxMap]
        | cast j' => simp [extendIdxMap, hagree j']))
      exact Nat.le_max_left _ _
    · apply le_trans (ih _ _ (Fin.lastCases true hOrig) (Fin.lastCases true hComp) (fun j => by
        cases j using Fin.lastCases with
        | last => simp [extendIdxMap]
        | cast j' => simp [extendIdxMap, hagree j']))
      exact Nat.le_max_right _ _

/-! ## 5. Exact Cat-Entangler Semantics & Born-Mass Preservation -/

/-- State whose communication ancilla wires (`≥ topo.dataLimit`) are all clean `|0⟩`. -/
def CleanComm (topo : DistTopology) (ψ : State) : Prop :=
  ∀ s, ψ s ≠ 0 → ∀ w, topo.dataLimit ≤ w → s w = false

theorem cleanComm_ket {topo : DistTopology} {s : BasisState}
    (hs : ∀ w, topo.dataLimit ≤ w → s w = false) : CleanComm topo (ket s) := by
  intro u hu w hw
  have hsu : s = u := by by_contra hne; exact hu (ket_ne hne)
  subst hsu; exact hs w hw

theorem cleanComm_applyGate {topo : DistTopology} (g : Gate)
    (hg : ∀ w ∈ gateWires g, w < topo.dataLimit) (ψ : State) (hψ : CleanComm topo ψ) :
    CleanComm topo (applyGate g ψ) := by
  intro s hs w hw
  have hnot : w ∉ gateWires g := fun hm => Nat.not_lt_of_ge hw (hg w hm)
  have hframe : ∀ u, applyGate g ψ u ≠ 0 → u w = false := by
    have h1 := DistributedCircuit.branch_frame (.unitary [g] .done) w false
      (by simp [DistributedCircuit.wires, circuitWires, hnot])
      { history := [], kraus := LinearMap.id.comp (Quantum.run [g]) }
      (by simp [DistributedCircuit.run]) ψ (fun u hu => hψ u hu w hw)
    simpa [Quantum.run] using h1
  exact hframe s hs

theorem cleanComm_xReset {topo : DistTopology} (t : Wire) (ht : t < topo.dataLimit)
    (out : Bool) (ψ : State) (hψ : CleanComm topo ψ) :
    CleanComm topo (xResetKraus t out ψ) := by
  intro s hs w hw
  have hne : w ≠ t := Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hw)
  have h1 := DistributedCircuit.branch_frame (.xMeasureReset t .done .done) w false
    (by simp [DistributedCircuit.wires, hne])
    (if out then { history := [true], kraus := LinearMap.id.comp (xResetKraus t true) }
     else { history := [false], kraus := LinearMap.id.comp (xResetKraus t false) })
    (by cases out <;> simp [DistributedCircuit.run]) ψ (fun u hu => hψ u hu w hw)
  cases out <;> exact h1 s (by simpa using hs)

theorem clean_wire_of_cleanComm {topo : DistTopology} {ψ : State}
    (hψ : CleanComm topo ψ) {w : Wire} (hw : topo.dataLimit ≤ w) :
    ∀ s, ψ s ≠ 0 → s w = false :=
  fun s hs => hψ s hs w hw

theorem invSqrt2_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul]
  have h : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h]; norm_num

private theorem normSq_smul_complex (c : ℂ) (ψ : State) :
    normSq (c • ψ) = Complex.normSq c * normSq ψ := by
  unfold normSq
  rw [inner_smul_smul, ← Complex.normSq_eq_conj_mul_self]
  simp

private theorem bornMass_cons (b : InstrumentBranch) (bs : Instrument) (ψ : State) :
    Instrument.bornMass (b :: bs) ψ = normSq (b.kraus ψ) + Instrument.bornMass bs ψ := rfl

theorem bornMass_smul (I : Instrument) (c : ℂ) (ψ : State) :
    Instrument.bornMass I (c • ψ) = Complex.normSq c * Instrument.bornMass I ψ := by
  induction I with
  | nil => simp [Instrument.bornMass]
  | cons b bs ih =>
    rw [bornMass_cons, bornMass_cons, map_smul, normSq_smul_complex, ih]
    ring

private theorem bornMass_zero (I : Instrument) :
    Instrument.bornMass I 0 = 0 := by
  have h := bornMass_smul I 0 0
  simpa using h

private theorem bornMass_filter_append (I₁ I₂ : Instrument) (p : InstrumentBranch → Bool) (ψ : State) :
    Instrument.bornMass ((I₁ ++ I₂).filter p) ψ =
      Instrument.bornMass (I₁.filter p) ψ + Instrument.bornMass (I₂.filter p) ψ := by
  simp [List.filter_append, Instrument.bornMass]

theorem bornMass_filter_map_comp (I : Instrument) (before : State →ₗ[ℂ] State)
    (p : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      ((I.map fun b => ({ history := b.history, kraus := b.kraus.comp before } : InstrumentBranch)).filter
        (fun b => p b.history)) ψ =
      Instrument.bornMass (I.filter (fun b => p b.history)) (before ψ) := by
  induction I with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hp : p b.history
    · simp only [Bool.false_eq_true, if_false]; exact ih
    · simp only [if_true]; rw [bornMass_cons, bornMass_cons, ih]; rfl

theorem bornMass_filter_map_cons (I : Instrument) (bit : Bool) (before : State →ₗ[ℂ] State)
    (p : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      ((I.map fun b => ({ history := bit :: b.history, kraus := b.kraus.comp before } : InstrumentBranch)).filter
        (fun b => p b.history)) ψ =
      Instrument.bornMass (I.filter (fun b => p (bit :: b.history))) (before ψ) := by
  induction I with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hp : p (bit :: b.history)
    · simp only [Bool.false_eq_true, if_false]; exact ih
    · simp only [if_true]; rw [bornMass_cons, bornMass_cons, ih]; rfl

theorem linearMap_eq_on_clean {V : BasisState → Prop}
    (L₁ L₂ : State →ₗ[ℂ] State)
    (hket : ∀ s, V s → L₁ (ket s) = L₂ (ket s))
    (ψ : State) (hψ : ∀ s, ψ s ≠ 0 → V s) :
    L₁ ψ = L₂ ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add s c ψ hs hc ih =>
    have hz : ψ s = 0 := by simpa using hs
    have hvs : V s := hψ s (by simp [hz, hc])
    have hvψ : ∀ u, ψ u ≠ 0 → V u := by
      intro u hu
      apply hψ u
      by_cases he : u = s
      · subst u; exact (hu hz).elim
      · simpa [Ne.symm he] using hu
    have he : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [map_add, map_add, he, map_smul, map_smul, hket s hvs, ih hvψ]

theorem upd_self_eq (s : BasisState) (w : Wire) (b : Bool) (h : s w = b) :
    s[w ↦ b] = s := by
  funext i; by_cases hi : i = w
  · subst i; simp [h]
  · simp [upd, hi]

theorem upd_comm' (s : BasisState) {w₁ w₂ : Wire} (hne : w₁ ≠ w₂) (b₁ b₂ : Bool) :
    s[w₁ ↦ b₁][w₂ ↦ b₂] = s[w₂ ↦ b₂][w₁ ↦ b₁] := by
  funext i; by_cases h1 : i = w₁
  · subst h1; simp [upd, hne]
  · by_cases h2 : i = w₂
    · subst h2; simp [upd, h1]
    · simp [upd, h1, h2]

theorem upd_twice' (s : BasisState) (w : Wire) (b₁ b₂ : Bool) :
    s[w ↦ b₁][w ↦ b₂] = s[w ↦ b₂] := by
  funext i; by_cases hi : i = w
  · subst hi; simp
  · simp [upd, hi]

/-- Kraus operator for the cat-entangler preparation step (`epr a₁ a₂` clean branch,
`CX c a₁; H a₁`, `xReset a₁ m₁`, conditional `X a₂` on `m₁`). -/
def catEntangleKraus (a₁ a₂ c : Wire) (m₁ : Bool) : State →ₗ[ℂ] State :=
  (Quantum.run (if m₁ then [.X a₂] else [])).comp
    ((xResetKraus a₁ m₁).comp
      ((Quantum.run [.CX c a₁, .H a₁]).comp (eprKraus a₁ a₂ false false)))

/-- On a basis ket clean on `a₁, a₂`, `catEntangleKraus` copies `s c` onto `a₂`
with amplitude `1/√2` and leaves `a₁` clean `false`. -/
theorem catEntangleKraus_ket (a₁ a₂ c : Wire) (m₁ : Bool)
    (ha₁₂ : a₁ ≠ a₂) (hca₁ : c ≠ a₁) (hca₂ : c ≠ a₂)
    (s : BasisState) (hs₁ : s a₁ = false) (hs₂ : s a₂ = false) :
    catEntangleKraus a₁ a₂ c m₁ (ket s) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (s[a₂ ↦ s c]) := by
  unfold catEntangleKraus
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have hclean₁ : ∀ u, ket s u ≠ 0 → u a₁ = false := fun u hu => by
    have : s = u := by by_contra hne; exact hu (ket_ne hne)
    subst this; exact hs₁
  have hclean₂ : ∀ u, ket s u ≠ 0 → u a₂ = false := fun u hu => by
    have : s = u := by by_contra hne; exact hu (ket_ne hne)
    subst this; exact hs₂
  rw [eprKraus_ff_of_clean a₁ a₂ (ket s) hclean₁ hclean₂]
  have hpair : ∀ (g₁ g₂ : Gate) (φ : State), Quantum.run [g₁, g₂] φ = applyGate g₂ (applyGate g₁ φ) := by
    intro g₁ g₂ φ; rw [Quantum.run, Quantum.run, Quantum.run, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [hpair, hpair]
  rw [xResetKraus_apply_H]
  rw [applyGate_H_ket]
  have hs₁_f : s[a₁ ↦ false] = s := upd_self_eq s a₁ false hs₁
  rw [hs₁, if_neg Bool.false_ne_true, hs₁_f, map_add, map_smul, map_smul]
  rw [applyGate_CX_ket, applyGate_CX_ket]
  have ha1_t : (s[a₁ ↦ true]) a₁ = true := by simp
  have ha2_f : (s[a₁ ↦ true]) a₂ = false := by simp [upd, Ne.symm ha₁₂, hs₂]
  simp only [hs₁, hs₂, Bool.xor_false, Bool.false_xor, upd_self_eq s a₂ false hs₂, ha1_t, ha2_f, mul_one]
  rw [map_add, map_smul, map_smul]
  rw [applyGate_CX_ket, applyGate_CX_ket]
  have hsc1 : (s[a₁ ↦ true][a₂ ↦ true]) c = s c := by simp [upd, hca₁, hca₂]
  have hsa1 : (s[a₁ ↦ true][a₂ ↦ true]) a₁ = true := by simp [upd, ha₁₂]
  rw [hsc1, hsa1, Bool.true_xor, hs₁, Bool.false_xor]
  rw [upd_comm' (s[a₁ ↦ true]) ha₁₂.symm true (!(s c)), upd_twice']
  rw [map_add, map_smul, map_smul, zResetKraus_ket, zResetKraus_ket]
  simp only [show (s[a₁ ↦ s c]) a₁ = s c by simp,
    show (s[a₁ ↦ !(s c)][a₂ ↦ true]) a₁ = !(s c) by simp [upd, ha₁₂]]
  rw [upd_twice', upd_comm' (s[a₁ ↦ !(s c)]) ha₁₂.symm true false, upd_twice', hs₁_f]
  have hs₂_f : s[a₂ ↦ false] = s := upd_self_eq s a₂ false hs₂
  have hXt : applyGate (.X a₂) (ket (s[a₂ ↦ true])) = ket s := by
    rw [applyGate_X_ket]; simp only [upd, ↓reduceIte, Bool.not_true, upd_twice', hs₂_f]
  have hXf : applyGate (.X a₂) (ket s) = ket (s[a₂ ↦ true]) := by
    rw [applyGate_X_ket]; simp only [hs₂, Bool.not_false]
  have hrun_nil : ∀ φ : State, Quantum.run ([] : Circuit) φ = φ := fun _ => rfl
  have hrun_X : ∀ φ : State, Quantum.run [.X a₂] φ = applyGate (.X a₂) φ := fun _ => rfl
  cases m₁ with
  | false =>
    cases hsc : s c with
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
        smul_zero, add_zero, hrun_nil, hs₂_f]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
        smul_zero, zero_add, hrun_nil]
  | true =>
    cases hsc : s c with
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, if_true, if_false,
        smul_zero, zero_add, hs₂_f]
      rw [hrun_X, map_smul, hXt]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_true, if_false,
        smul_zero, add_zero]
      rw [hrun_X, map_smul, hXf]

/-- Kraus operator for the cat-entangler disentangling step (`xReset a₂ m₂`,
followed by `H c; (if m₂ then X c else []); H c`). -/
def catDisentangleKraus (a₂ c : Wire) (m₂ : Bool) : State →ₗ[ℂ] State :=
  (Quantum.run ([.H c] ++ (if m₂ then [.X c] else []) ++ [.H c])).comp
    (xResetKraus a₂ m₂)

/-- On `ket (s[a₂ ↦ s c])`, `catDisentangleKraus` disentangles `a₂` back to `false`
and cancels the measurement sign, yielding `(1/√2) • ket s`. -/
theorem catDisentangleKraus_ket (a₂ c : Wire) (m₂ : Bool)
    (s : BasisState) (hs₂ : s a₂ = false) :
    catDisentangleKraus a₂ c m₂ (ket (s[a₂ ↦ s c])) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket s := by
  unfold catDisentangleKraus
  rw [LinearMap.comp_apply, xResetKraus_ket]
  have h1 : (s[a₂ ↦ s c]) a₂ = s c := by simp
  have h2 : s[a₂ ↦ s c][a₂ ↦ false] = s := by rw [upd_twice', upd_self_eq s a₂ false hs₂]
  rw [h1, h2, map_smul]
  have hHXH : Quantum.run ([.H c] ++ (if m₂ then [.X c] else []) ++ [.H c]) (ket s) =
      (if m₂ && s c then (-1 : ℂ) else 1) • ket s := by
    cases m₂ with
    | false =>
      simp only [Bool.false_eq_true, if_false, List.append_nil, List.cons_append, List.nil_append,
        Bool.false_and, one_smul]
      change applyGate (.H c) (applyGate (.H c) (ket s)) = ket s
      exact applyGate_adjoint_applyGate (.H c) trivial (ket s)
    | true =>
      simp only [if_true, List.cons_append, List.nil_append, Bool.true_and]
      change applyGate (.H c) (applyGate (.X c) (applyGate (.H c) (ket s))) =
        (if s c then (-1 : ℂ) else 1) • ket s
      rw [applyGate_H_ket, map_add, map_smul, map_smul, applyGate_X_ket, applyGate_X_ket]
      simp only [upd, ↓reduceIte, upd_twice', Bool.not_false, Bool.not_true]
      rw [map_add, map_smul, map_smul, applyGate_H_ket, applyGate_H_ket]
      simp only [upd, ↓reduceIte, upd_twice', Bool.false_eq_true]
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by rw [sq, invSqrt2_mul_self]
      cases hsc : s c with
      | false =>
        have hsf : s[c ↦ false] = s := upd_self_eq s c false hsc
        simp only [Bool.false_eq_true, if_false, one_smul, smul_add, smul_smul, hsf]
        rw [invSqrt2_mul_self]
        ext u; simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := invSqrt2_mul_self
        linear_combination (ket s u) * hsq
      | true =>
        have hst : s[c ↦ true] = s := upd_self_eq s c true hsc
        simp only [if_true, neg_smul, one_smul, smul_add, smul_smul, hst]
        rw [invSqrt2_mul_self]
        ext u; simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
        linear_combination (-ket (s[c ↦ false]) u - 2 * ket s u) * hsq
  rw [hHXH, smul_smul, xResetCoeff]
  cases m₂ <;> cases s c <;> simp

/-- Full 1-ebit cat-entangler Kraus map for branch `(m₁, m₂)`. -/
private def catWrap1Kraus (a₁ a₂ c : Wire) (gs : Circuit) (m₁ m₂ : Bool) : State →ₗ[ℂ] State :=
  (catDisentangleKraus a₂ c m₂).comp ((Quantum.run gs).comp (catEntangleKraus a₁ a₂ c m₁))

private theorem catWrap1Kraus_eq_half {topo : DistTopology}
    (a₁ a₂ c : Wire) (ha₁₂ : a₁ ≠ a₂) (hca₁ : c ≠ a₁) (hca₂ : c ≠ a₂)
    (ha₁ : topo.dataLimit ≤ a₁) (ha₂ : topo.dataLimit ≤ a₂)
    (gsInner gsOrig : Circuit)
    (hspec : ∀ s : BasisState, (∀ w, topo.dataLimit ≤ w → s w = false) →
      ∃ s' : BasisState,
        Quantum.run gsOrig (ket s) = ket s' ∧
        Quantum.run gsInner (ket (s[a₂ ↦ s c])) = ket (s'[a₂ ↦ s' c]) ∧
        s' a₂ = false)
    (m₁ m₂ : Bool) (ψ : State) (hψ : CleanComm topo ψ) :
    catWrap1Kraus a₁ a₂ c gsInner m₁ m₂ ψ = ((1 / 2 : ℂ)) • Quantum.run gsOrig ψ := by
  have hlin : catWrap1Kraus a₁ a₂ c gsInner m₁ m₂ ψ =
      (((1 / 2 : ℂ)) • Quantum.run gsOrig) ψ := by
    apply linearMap_eq_on_clean (V := fun s => ∀ w, topo.dataLimit ≤ w → s w = false) _ _ _ ψ hψ
    intro s hs
    obtain ⟨s', hOrig, hInner, hs'₂⟩ := hspec s hs
    unfold catWrap1Kraus
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [catEntangleKraus_ket a₁ a₂ c m₁ ha₁₂ hca₁ hca₂ s (hs a₁ ha₁) (hs a₂ ha₂)]
    rw [map_smul, hInner, map_smul, catDisentangleKraus_ket a₂ c m₂ s' hs'₂]
    rw [smul_smul, invSqrt2_mul_self, hOrig]
  simpa using hlin

/-- Full 2-ebit nested cat-entangler Kraus map for branch `(m₁, m₂, m₃, m₄)`. -/
private def catWrap2Kraus (a₁ a₂ c₁ b₁ b₂ c₂ : Wire) (gs : Circuit)
    (m₁ m₂ m₃ m₄ : Bool) : State →ₗ[ℂ] State :=
  (catDisentangleKraus a₂ c₁ m₄).comp
    ((catDisentangleKraus b₂ c₂ m₃).comp
      ((Quantum.run gs).comp
        ((catEntangleKraus b₁ b₂ c₂ m₂).comp (catEntangleKraus a₁ a₂ c₁ m₁))))

private theorem catWrap2Kraus_eq_quarter {topo : DistTopology}
    (a₁ a₂ c₁ b₁ b₂ c₂ : Wire)
    (ha₁₂ : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (ha₂b₁ : a₂ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂)
    (hc₁a₁ : c₁ ≠ a₁) (hc₁a₂ : c₁ ≠ a₂) (hc₂a₂ : c₂ ≠ a₂) (hc₂b₁ : c₂ ≠ b₁) (hc₂b₂ : c₂ ≠ b₂)
    (ha₁ : topo.dataLimit ≤ a₁) (ha₂ : topo.dataLimit ≤ a₂)
    (hb₁ : topo.dataLimit ≤ b₁) (hb₂ : topo.dataLimit ≤ b₂)
    (gsInner gsOrig : Circuit)
    (hspec : ∀ s : BasisState, (∀ w, topo.dataLimit ≤ w → s w = false) →
      ∃ s' : BasisState,
        Quantum.run gsOrig (ket s) = ket s' ∧
        Quantum.run gsInner (ket (s[a₂ ↦ s c₁][b₂ ↦ s c₂])) = ket (s'[a₂ ↦ s' c₁][b₂ ↦ s' c₂]) ∧
        s' a₂ = false ∧ s' b₂ = false)
    (m₁ m₂ m₃ m₄ : Bool) (ψ : State) (hψ : CleanComm topo ψ) :
    catWrap2Kraus a₁ a₂ c₁ b₁ b₂ c₂ gsInner m₁ m₂ m₃ m₄ ψ =
      ((1 / 4 : ℂ)) • Quantum.run gsOrig ψ := by
  have hlin : catWrap2Kraus a₁ a₂ c₁ b₁ b₂ c₂ gsInner m₁ m₂ m₃ m₄ ψ =
      (((1 / 4 : ℂ)) • Quantum.run gsOrig) ψ := by
    apply linearMap_eq_on_clean (V := fun s => ∀ w, topo.dataLimit ≤ w → s w = false) _ _ _ ψ hψ
    intro s hs
    obtain ⟨s', hOrig, hInner, hs'a₂, hs'b₂⟩ := hspec s hs
    unfold catWrap2Kraus
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.smul_apply]
    rw [catEntangleKraus_ket a₁ a₂ c₁ m₁ ha₁₂ hc₁a₁ hc₁a₂ s (hs a₁ ha₁) (hs a₂ ha₂)]
    rw [map_smul]
    have hsb₁ : (s[a₂ ↦ s c₁]) b₁ = false := by simp [upd, ha₂b₁.symm, hs b₁ hb₁]
    have hsb₂ : (s[a₂ ↦ s c₁]) b₂ = false := by simp [upd, ha₂b₂.symm, hs b₂ hb₂]
    have hsc₂ : (s[a₂ ↦ s c₁]) c₂ = s c₂ := by simp [upd, hc₂a₂]
    rw [catEntangleKraus_ket b₁ b₂ c₂ m₂ hb₁₂ hc₂b₁ hc₂b₂ (s[a₂ ↦ s c₁]) hsb₁ hsb₂]
    rw [hsc₂, map_smul, map_smul, map_smul, map_smul, hInner]
    have hs'b₂' : (s'[a₂ ↦ s' c₁]) b₂ = false := by simp [upd, ha₂b₂.symm, hs'b₂]
    have hs'c₂' : (s'[a₂ ↦ s' c₁]) c₂ = s' c₂ := by simp [upd, hc₂a₂]
    rw [← hs'c₂', map_smul, map_smul, catDisentangleKraus_ket b₂ c₂ m₃ (s'[a₂ ↦ s' c₁]) hs'b₂']
    rw [map_smul, catDisentangleKraus_ket a₂ c₁ m₄ s' hs'a₂]
    rw [smul_smul, smul_smul, smul_smul, invSqrt2_mul_self, mul_assoc, invSqrt2_mul_self, hOrig]
    have hq : ((1 / 2 : ℂ) * (1 / 2 : ℂ)) = (1 / 4 : ℂ) := by norm_num
    rw [hq]
  simpa using hlin

theorem bornMass_ds_epr_clean {n s e : Nat} (a b : Wire)
    (next : DistributedStraight n s e) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p : List Bool → Bool) (ψ : State)
    (ha : ∀ u, ψ u ≠ 0 → u a = false) (hb : ∀ u, ψ u ≠ 0 → u b = false) :
    Instrument.bornMass
      (((DistributedStraight.epr a b next).instantiate read h).run.filter (fun br => p br.history)) ψ =
    Instrument.bornMass
      ((next.instantiate read h).run.filter (fun br => p br.history)) (eprKraus a b false false ψ) := by
  change Instrument.bornMass
    ((((next.instantiate read h).run.map fun br => ({ history := br.history, kraus := br.kraus.comp (eprKraus a b false false) } : InstrumentBranch)) ++
      ((next.instantiate read h).run.map fun br => ({ history := br.history, kraus := br.kraus.comp (eprKraus a b false true) } : InstrumentBranch)) ++
      ((next.instantiate read h).run.map fun br => ({ history := br.history, kraus := br.kraus.comp (eprKraus a b true false) } : InstrumentBranch)) ++
      ((next.instantiate read h).run.map fun br => ({ history := br.history, kraus := br.kraus.comp (eprKraus a b true true) } : InstrumentBranch))).filter
      (fun br => p br.history)) ψ = _
  rw [bornMass_filter_append, bornMass_filter_append, bornMass_filter_append]
  rw [bornMass_filter_map_comp, bornMass_filter_map_comp,
      bornMass_filter_map_comp, bornMass_filter_map_comp]
  rw [eprKraus_ft_of_clean a b ψ ha hb, eprKraus_tf_of_clean a b ψ ha,
      eprKraus_tt_of_clean a b ψ ha]
  rw [bornMass_zero, add_zero, add_zero, add_zero]

theorem bornMass_ds_gate_lit {n s e : Nat} (g : Gate)
    (next : DistributedStraight n s e) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      (((DistributedStraight.gate (.literal g) next).instantiate read h).run.filter (fun br => p br.history)) ψ =
    Instrument.bornMass
      ((next.instantiate read h).run.filter (fun br => p br.history)) (Quantum.run [g] ψ) := by
  change Instrument.bornMass
    (((next.instantiate read h).run.map fun br =>
      { history := br.history, kraus := br.kraus.comp (Quantum.run [g]) }).filter (fun br => p br.history)) ψ = _
  exact bornMass_filter_map_comp _ _ _ _

theorem bornMass_ds_recordGate {n s e : Nat} (i : Fin s) (v : Bool) (g : Gate)
    (next : DistributedStraight n s e) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      (((DistributedStraight.recordGate i v g next).instantiate read h).run.filter (fun br => p br.history)) ψ =
    Instrument.bornMass
      ((next.instantiate read h).run.filter (fun br => p br.history))
      (Quantum.run (if h i = v then [g] else []) ψ) := by
  change Instrument.bornMass
    (((next.instantiate read h).run.map fun br =>
      { history := br.history, kraus := br.kraus.comp (Quantum.run (if h i = v then [g] else [])) }).filter
      (fun br => p br.history)) ψ = _
  exact bornMass_filter_map_comp _ _ _ _

theorem bornMass_ds_slotOp {n s e : Nat} (op : SlotOp n s)
    (next : DistributedStraight n s e) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      (((op.emit next).instantiate read h).run.filter (fun br => p br.history)) ψ =
    Instrument.bornMass
      ((next.instantiate read h).run.filter (fun br => p br.history))
      (Quantum.run (if op.active read h then [op.rawGate] else []) ψ) := by
  rw [op.emit_instantiate]
  exact bornMass_filter_map_comp _ _ _ _

theorem bornMass_ds_measure {n s e : Nat} (w : Wire)
    (next : DistributedStraight n (s + 1) e) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p : List Bool → Bool) (ψ : State) :
    Instrument.bornMass
      (((DistributedStraight.measure w next).instantiate read h).run.filter (fun br => p br.history)) ψ =
    Instrument.bornMass
      ((next.instantiate read (Fin.lastCases false h)).run.filter (fun br => p (false :: br.history)))
      (xResetKraus w false ψ) +
    Instrument.bornMass
      ((next.instantiate read (Fin.lastCases true h)).run.filter (fun br => p (true :: br.history)))
      (xResetKraus w true ψ) := by
  change Instrument.bornMass
    ((((next.instantiate read (Fin.lastCases false h)).run.map fun br =>
        ({ history := false :: br.history, kraus := br.kraus.comp (xResetKraus w false) } : InstrumentBranch)) ++
      ((next.instantiate read (Fin.lastCases true h)).run.map fun br =>
        ({ history := true :: br.history, kraus := br.kraus.comp (xResetKraus w true) } : InstrumentBranch))).filter
      (fun br => p br.history)) ψ = _
  rw [bornMass_filter_append, bornMass_filter_map_cons, bornMass_filter_map_cons]

private theorem catWrap1_bornMass {n cur e : Nat} {topo : DistTopology}
    (a₁ a₂ c : Wire) (ha₁₂ : a₁ ≠ a₂) (hca₁ : c ≠ a₁) (hca₂ : c ≠ a₂)
    (ha₁ : topo.dataLimit ≤ a₁) (ha₂ : topo.dataLimit ≤ a₂)
    (innerOp : SlotOp n (cur + 1)) (next : DistributedStraight n (cur + 2) e)
    (read : ConstantBit n → Bool) (hComp : Fin cur → Bool)
    (gsOrig : Circuit) (activeVal : Bool)
    (hact : ∀ b1 : Bool, innerOp.active read (Fin.lastCases b1 hComp) = activeVal)
    (hspec : ∀ s : BasisState, (∀ w, topo.dataLimit ≤ w → s w = false) →
      ∃ s' : BasisState,
        Quantum.run gsOrig (ket s) = ket s' ∧
        Quantum.run (if activeVal then [innerOp.rawGate] else []) (ket (s[a₂ ↦ s c])) =
          ket (s'[a₂ ↦ s' c]) ∧
        s' a₂ = false)
    (ψ : State) (hψ : CleanComm topo ψ)
    (P : List Bool → Bool) (M : ℝ)
    (hnext : ∀ b1 b2 : Bool,
      Instrument.bornMass
        (((next.instantiate read (Fin.lastCases b2 (Fin.lastCases b1 hComp))).run).filter
          (fun b => P b.history)) (Quantum.run gsOrig ψ) = M) :
    Instrument.bornMass
      (((catWrap1 a₁ a₂ c innerOp next).instantiate read hComp).run.filter
        (fun b => P (b.history.drop 2))) ψ = M := by
  unfold catWrap1
  rw [bornMass_ds_epr_clean a₁ a₂ _ read hComp (fun h => P (h.drop 2)) ψ
      (clean_wire_of_cleanComm hψ ha₁) (clean_wire_of_cleanComm hψ ha₂)]
  rw [bornMass_ds_gate_lit (p := fun h => P (h.drop 2)),
      bornMass_ds_gate_lit (p := fun h => P (h.drop 2)),
      bornMass_ds_measure (p := fun h => P (h.drop 2))]
  have hbranch (b1 : Bool) :
      Instrument.bornMass
        (((DistributedStraight.recordGate (Fin.last cur) true (.X a₂)
            (innerOp.emit (.measure a₂ (.gate (.literal (.H c))
              (.recordGate (Fin.last (cur + 1)) true (.X c)
                (.gate (.literal (.H c)) next)))))).instantiate read
          (Fin.lastCases b1 hComp)).run.filter (fun br => P ((b1 :: br.history).drop 2)))
        (xResetKraus a₁ b1 (Quantum.run [.H a₁] (Quantum.run [.CX c a₁] (eprKraus a₁ a₂ false false ψ)))) =
      (1 / 2 : ℝ) * M := by
    rw [bornMass_ds_recordGate (p := fun h => P ((b1 :: h).drop 2)),
        bornMass_ds_slotOp (p := fun h => P ((b1 :: h).drop 2)),
        bornMass_ds_measure (p := fun h => P ((b1 :: h).drop 2))]
    have hsub (b2 : Bool) :
        Instrument.bornMass
          (((DistributedStraight.gate (.literal (.H c))
              (.recordGate (Fin.last (cur + 1)) true (.X c)
                (.gate (.literal (.H c)) next))).instantiate read
            (Fin.lastCases b2 (Fin.lastCases b1 hComp))).run.filter
            (fun br => P ((b1 :: b2 :: br.history).drop 2)))
          (xResetKraus a₂ b2
            (Quantum.run (if innerOp.active read (Fin.lastCases b1 hComp) then [innerOp.rawGate] else [])
              (Quantum.run (if Fin.lastCases b1 hComp (Fin.last cur) = true then [.X a₂] else [])
                (xResetKraus a₁ b1 (Quantum.run [.H a₁] (Quantum.run [.CX c a₁] (eprKraus a₁ a₂ false false ψ))))))) =
        (1 / 4 : ℝ) * M := by
      rw [bornMass_ds_gate_lit (p := fun h => P ((b1 :: b2 :: h).drop 2)),
          bornMass_ds_recordGate (p := fun h => P ((b1 :: b2 :: h).drop 2)),
          bornMass_ds_gate_lit (p := fun h => P ((b1 :: b2 :: h).drop 2))]
      simp only [hact b1, Fin.lastCases_last, List.drop_succ_cons, List.drop_zero]
      have hstate :
          Quantum.run [.H c]
            (Quantum.run (if b2 = true then [.X c] else [])
              (Quantum.run [.H c]
                (xResetKraus a₂ b2
                  (Quantum.run (if activeVal then [innerOp.rawGate] else [])
                    (Quantum.run (if b1 = true then [.X a₂] else [])
                      (xResetKraus a₁ b1
                        (Quantum.run [.H a₁] (Quantum.run [.CX c a₁] (eprKraus a₁ a₂ false false ψ))))))))) =
          catWrap1Kraus a₁ a₂ c (if activeVal then [innerOp.rawGate] else []) b1 b2 ψ := by
        cases b1 <;> cases b2 <;> rfl
      rw [hstate, catWrap1Kraus_eq_half a₁ a₂ c ha₁₂ hca₁ hca₂ ha₁ ha₂ _ gsOrig hspec b1 b2 ψ hψ]
      rw [bornMass_smul, hnext b1 b2]
      have hnorm : Complex.normSq (1 / 2 : ℂ) = (1 / 4 : ℝ) := by norm_num [Complex.normSq]
      rw [hnorm]
    rw [hsub false, hsub true]; ring
  rw [hbranch false, hbranch true]; ring

private theorem catWrap2_bornMass {n cur e : Nat} {topo : DistTopology}
    (a₁ a₂ c₁ b₁ b₂ c₂ : Wire)
    (ha₁₂ : a₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂) (ha₂b₁ : a₂ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂)
    (hc₁a₁ : c₁ ≠ a₁) (hc₁a₂ : c₁ ≠ a₂) (hc₂a₂ : c₂ ≠ a₂) (hc₂b₁ : c₂ ≠ b₁) (hc₂b₂ : c₂ ≠ b₂)
    (ha₁ : topo.dataLimit ≤ a₁) (ha₂ : topo.dataLimit ≤ a₂)
    (hb₁ : topo.dataLimit ≤ b₁) (hb₂ : topo.dataLimit ≤ b₂)
    (innerOp : SlotOp n (cur + 2)) (next : DistributedStraight n (cur + 4) e)
    (read : ConstantBit n → Bool) (hComp : Fin cur → Bool)
    (gsOrig : Circuit) (activeVal : Bool)
    (hact : ∀ m₁ m₂ : Bool, innerOp.active read (Fin.lastCases m₂ (Fin.lastCases m₁ hComp)) = activeVal)
    (hspec : ∀ s : BasisState, (∀ w, topo.dataLimit ≤ w → s w = false) →
      ∃ s' : BasisState,
        Quantum.run gsOrig (ket s) = ket s' ∧
        Quantum.run (if activeVal then [innerOp.rawGate] else []) (ket (s[a₂ ↦ s c₁][b₂ ↦ s c₂])) =
          ket (s'[a₂ ↦ s' c₁][b₂ ↦ s' c₂]) ∧
        s' a₂ = false ∧ s' b₂ = false)
    (ψ : State) (hψ : CleanComm topo ψ)
    (P : List Bool → Bool) (M : ℝ)
    (hnext : ∀ m₁ m₂ m₃ m₄ : Bool,
      Instrument.bornMass
        (((next.instantiate read
            (Fin.lastCases m₄ (Fin.lastCases m₃ (Fin.lastCases m₂ (Fin.lastCases m₁ hComp))))).run).filter
          (fun b => P b.history)) (Quantum.run gsOrig ψ) = M) :
    Instrument.bornMass
      (((catWrap2 a₁ a₂ c₁ b₁ b₂ c₂ innerOp next).instantiate read hComp).run.filter
        (fun b => P (b.history.drop 4))) ψ = M := by
  unfold catWrap2
  rw [bornMass_ds_epr_clean a₁ a₂ _ read hComp (fun h => P (h.drop 4)) ψ
      (clean_wire_of_cleanComm hψ ha₁) (clean_wire_of_cleanComm hψ ha₂)]
  rw [bornMass_ds_gate_lit (p := fun h => P (h.drop 4)),
      bornMass_ds_gate_lit (p := fun h => P (h.drop 4)),
      bornMass_ds_measure (p := fun h => P (h.drop 4))]
  have hstep1 (m₁ : Bool) :
      Instrument.bornMass
        (((DistributedStraight.recordGate (Fin.last cur) true (.X a₂)
            (.epr b₁ b₂ (.gate (.literal (.CX c₂ b₁)) (.gate (.literal (.H b₁)) (.measure b₁
              (.recordGate (Fin.last (cur + 1)) true (.X b₂)
                (innerOp.emit (.measure b₂ (.gate (.literal (.H c₂))
                  (.recordGate (Fin.last (cur + 2)) true (.X c₂)
                    (.gate (.literal (.H c₂))
                      (.measure a₂ (.gate (.literal (.H c₁))
                        (.recordGate (Fin.last (cur + 3)) true (.X c₁)
                          (.gate (.literal (.H c₁)) next))))))))))))))).instantiate read
          (Fin.lastCases m₁ hComp)).run.filter (fun br => P ((m₁ :: br.history).drop 4)))
        (xResetKraus a₁ m₁ (Quantum.run [.H a₁] (Quantum.run [.CX c₁ a₁] (eprKraus a₁ a₂ false false ψ)))) =
      (1 / 2 : ℝ) * M := by
    rw [bornMass_ds_recordGate (p := fun h => P ((m₁ :: h).drop 4))]
    simp only [Fin.lastCases_last]
    let ψ₁ : State := catEntangleKraus a₁ a₂ c₁ m₁ ψ
    have hψ₁_eq :
        Quantum.run (if m₁ = true then [.X a₂] else [])
          (xResetKraus a₁ m₁ (Quantum.run [.H a₁] (Quantum.run [.CX c₁ a₁] (eprKraus a₁ a₂ false false ψ)))) = ψ₁ := by
      cases m₁ <;> rfl
    rw [hψ₁_eq]
    have hψ₁_clean (w : Wire) (hw : topo.dataLimit ≤ w) (hwa : w ≠ a₂) :
        ∀ u, ψ₁ u ≠ 0 → u w = false := by
      have hket : ∀ s, (∀ v, topo.dataLimit ≤ v → s v = false) →
          ∀ u, catEntangleKraus a₁ a₂ c₁ m₁ (ket s) u ≠ 0 → u w = false := by
        intro s hs u hu
        rw [catEntangleKraus_ket a₁ a₂ c₁ m₁ ha₁₂ hc₁a₁ hc₁a₂ s (hs a₁ ha₁) (hs a₂ ha₂)] at hu
        have hne : ket (s[a₂ ↦ s c₁]) u ≠ 0 := fun hz => hu (by simp [hz])
        have heq : s[a₂ ↦ s c₁] = u := by by_contra h; exact hne (ket_ne h)
        subst heq; simp [upd, hwa, hs w hw]
      classical
      revert hψ
      clear hnext hψ₁_eq
      intro hψ
      induction ψ using Finsupp.induction with
      | zero => intro u hu; simp [ψ₁] at hu
      | single_add s k φ hs hk ih =>
        have hz : φ s = 0 := by simpa using hs
        have hvs : ∀ v, topo.dataLimit ≤ v → s v = false := hψ s (by simp [hz, hk])
        have hvφ : CleanComm topo φ := fun u hu => hψ u (by
          by_cases he : u = s
          · subst u; exact (hu hz).elim
          · simpa [Ne.symm he] using hu)
        have he : Finsupp.single s k = k • ket s := by ext u; simp [ket]
        intro u hu
        simp only [ψ₁, map_add, he, map_smul, Finsupp.add_apply, Finsupp.smul_apply] at hu
        by_cases h0 : (catEntangleKraus a₁ a₂ c₁ m₁ φ) u = 0
        · apply hket s hvs u
          intro h1; exact hu (by simp [h0, h1])
        · exact ih hvφ u h0
    rw [bornMass_ds_epr_clean b₁ b₂ _ read _ (fun h => P ((m₁ :: h).drop 4)) ψ₁
        (hψ₁_clean b₁ hb₁ ha₂b₁.symm) (hψ₁_clean b₂ hb₂ ha₂b₂.symm)]
    rw [bornMass_ds_gate_lit (p := fun h => P ((m₁ :: h).drop 4)),
        bornMass_ds_gate_lit (p := fun h => P ((m₁ :: h).drop 4)),
        bornMass_ds_measure (p := fun h => P ((m₁ :: h).drop 4))]
    have hstep2 (m₂ : Bool) :
        Instrument.bornMass
          (((DistributedStraight.recordGate (Fin.last (cur + 1)) true (.X b₂)
              (innerOp.emit (.measure b₂ (.gate (.literal (.H c₂))
                (.recordGate (Fin.last (cur + 2)) true (.X c₂)
                  (.gate (.literal (.H c₂))
                    (.measure a₂ (.gate (.literal (.H c₁))
                      (.recordGate (Fin.last (cur + 3)) true (.X c₁)
                        (.gate (.literal (.H c₁)) next)))))))))).instantiate read
            (Fin.lastCases m₂ (Fin.lastCases m₁ hComp))).run.filter
            (fun br => P ((m₁ :: m₂ :: br.history).drop 4)))
          (xResetKraus b₁ m₂ (Quantum.run [.H b₁] (Quantum.run [.CX c₂ b₁] (eprKraus b₁ b₂ false false ψ₁)))) =
        (1 / 4 : ℝ) * M := by
      rw [bornMass_ds_recordGate (p := fun h => P ((m₁ :: m₂ :: h).drop 4)),
          bornMass_ds_slotOp (p := fun h => P ((m₁ :: m₂ :: h).drop 4)),
          bornMass_ds_measure (p := fun h => P ((m₁ :: m₂ :: h).drop 4))]
      have hstep3 (m₃ : Bool) :
          Instrument.bornMass
            (((DistributedStraight.gate (.literal (.H c₂))
                (.recordGate (Fin.last (cur + 2)) true (.X c₂)
                  (.gate (.literal (.H c₂))
                    (.measure a₂ (.gate (.literal (.H c₁))
                      (.recordGate (Fin.last (cur + 3)) true (.X c₁)
                        (.gate (.literal (.H c₁)) next))))))).instantiate read
              (Fin.lastCases m₃ (Fin.lastCases m₂ (Fin.lastCases m₁ hComp)))).run.filter
              (fun br => P ((m₁ :: m₂ :: m₃ :: br.history).drop 4)))
            (xResetKraus b₂ m₃
              (Quantum.run (if innerOp.active read (Fin.lastCases m₂ (Fin.lastCases m₁ hComp)) then [innerOp.rawGate] else [])
                (Quantum.run (if Fin.lastCases m₂ (Fin.lastCases m₁ hComp) (Fin.last (cur + 1)) = true then [.X b₂] else [])
                  (xResetKraus b₁ m₂ (Quantum.run [.H b₁] (Quantum.run [.CX c₂ b₁]
                    (eprKraus b₁ b₂ false false ψ₁))))))) =
          (1 / 8 : ℝ) * M := by
        rw [bornMass_ds_gate_lit (p := fun h => P ((m₁ :: m₂ :: m₃ :: h).drop 4)),
            bornMass_ds_recordGate (p := fun h => P ((m₁ :: m₂ :: m₃ :: h).drop 4)),
            bornMass_ds_gate_lit (p := fun h => P ((m₁ :: m₂ :: m₃ :: h).drop 4)),
            bornMass_ds_measure (p := fun h => P ((m₁ :: m₂ :: m₃ :: h).drop 4))]
        have hstep4 (m₄ : Bool) :
            Instrument.bornMass
              (((DistributedStraight.gate (.literal (.H c₁))
                  (.recordGate (Fin.last (cur + 3)) true (.X c₁)
                    (.gate (.literal (.H c₁)) next))).instantiate read
                (Fin.lastCases m₄ (Fin.lastCases m₃ (Fin.lastCases m₂ (Fin.lastCases m₁ hComp))))).run.filter
                (fun br => P ((m₁ :: m₂ :: m₃ :: m₄ :: br.history).drop 4)))
              (xResetKraus a₂ m₄
                (Quantum.run [.H c₂]
                  (Quantum.run (if Fin.lastCases m₃ (Fin.lastCases m₂ (Fin.lastCases m₁ hComp)) (Fin.last (cur + 2)) = true then [.X c₂] else [])
                    (Quantum.run [.H c₂]
                      (xResetKraus b₂ m₃
                        (Quantum.run (if innerOp.active read (Fin.lastCases m₂ (Fin.lastCases m₁ hComp)) then [innerOp.rawGate] else [])
                          (Quantum.run (if Fin.lastCases m₂ (Fin.lastCases m₁ hComp) (Fin.last (cur + 1)) = true then [.X b₂] else [])
                            (xResetKraus b₁ m₂ (Quantum.run [.H b₁] (Quantum.run [.CX c₂ b₁]
                              (eprKraus b₁ b₂ false false ψ₁))))))))))) =
            (1 / 16 : ℝ) * M := by
          rw [bornMass_ds_gate_lit (p := fun h => P ((m₁ :: m₂ :: m₃ :: m₄ :: h).drop 4)),
              bornMass_ds_recordGate (p := fun h => P ((m₁ :: m₂ :: m₃ :: m₄ :: h).drop 4)),
              bornMass_ds_gate_lit (p := fun h => P ((m₁ :: m₂ :: m₃ :: m₄ :: h).drop 4))]
          simp only [hact m₁ m₂, Fin.lastCases_last, List.drop_succ_cons, List.drop_zero]
          have hstate :
              Quantum.run [.H c₁]
                (Quantum.run (if m₄ = true then [.X c₁] else [])
                  (Quantum.run [.H c₁]
                    (xResetKraus a₂ m₄
                      (Quantum.run [.H c₂]
                        (Quantum.run (if m₃ = true then [.X c₂] else [])
                          (Quantum.run [.H c₂]
                            (xResetKraus b₂ m₃
                              (Quantum.run (if activeVal then [innerOp.rawGate] else [])
                                (Quantum.run (if m₂ = true then [.X b₂] else [])
                                  (xResetKraus b₁ m₂ (Quantum.run [.H b₁] (Quantum.run [.CX c₂ b₁]
                                    (eprKraus b₁ b₂ false false ψ₁))))))))))))) =
              catWrap2Kraus a₁ a₂ c₁ b₁ b₂ c₂ (if activeVal then [innerOp.rawGate] else []) m₁ m₂ m₃ m₄ ψ := by
            unfold catWrap2Kraus catDisentangleKraus catEntangleKraus
            dsimp only [ψ₁]
            rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
            have hrun_pair : ∀ (g₁ g₂ : Gate) (φ : State),
                Quantum.run [g₁, g₂] φ = Quantum.run [g₂] (Quantum.run [g₁] φ) := fun _ _ _ => rfl
            have hrun_hxh : ∀ (w : Wire) (b : Bool) (φ : State),
                Quantum.run ([.H w] ++ (if b = true then [.X w] else []) ++ [.H w]) φ =
                Quantum.run [.H w] (Quantum.run (if b = true then [.X w] else []) (Quantum.run [.H w] φ)) := by
              intro w b φ; cases b <;> rfl
            rw [hrun_hxh, hrun_hxh, hrun_pair, hrun_pair, hψ₁_eq]
          rw [hstate, catWrap2Kraus_eq_quarter a₁ a₂ c₁ b₁ b₂ c₂ ha₁₂ hb₁₂ ha₂b₁ ha₂b₂
            hc₁a₁ hc₁a₂ hc₂a₂ hc₂b₁ hc₂b₂ ha₁ ha₂ hb₁ hb₂ _ gsOrig hspec m₁ m₂ m₃ m₄ ψ hψ]
          rw [bornMass_smul, hnext m₁ m₂ m₃ m₄]
          have hnorm : Complex.normSq (1 / 4 : ℂ) = (1 / 16 : ℝ) := by norm_num [Complex.normSq]
          rw [hnorm]
        rw [hstep4 false, hstep4 true]; ring
      rw [hstep3 false, hstep3 true]; ring
    rw [hstep2 false, hstep2 true]; ring
  rw [hstep1 false, hstep1 true]; ring

/-! ### Main Inductive Simulation Theorem -/

theorem compileSlot_bornMass {n cur e : Nat} (topo : DistTopology)
    (op : SlotOp n cur)
    (hwf : op.rawGate.WellFormed)
    (hw : ∀ w ∈ gateWires op.rawGate, w < topo.dataLimit)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e)
    (read : ConstantBit n → Bool) (hComp : Fin cur → Bool)
    (ψ : State) (hψ : CleanComm topo ψ)
    (P : List Bool → Bool) (M : ℝ)
    (hnext : ∀ h2 : Fin (cur + gateExtraMeas topo op.rawGate) → Bool,
      (∀ j : Fin cur, h2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = hComp j) →
      Instrument.bornMass ((next.instantiate read h2).run.filter (fun b => P b.history))
        (Quantum.run (if op.active read hComp then [op.rawGate] else []) ψ) = M) :
    Instrument.bornMass
      (((compileSlot topo op next).instantiate read hComp).run.filter
        (fun b => P (b.history.drop (gateExtraMeas topo op.rawGate)))) ψ = M := by
  let gsOrig : Circuit := if op.active read hComp then [op.rawGate] else []
  unfold compileSlot
  split
  · rename_i t hg
    have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg]
    simp only [h0, List.drop_zero, SlotOp.emit_instantiate, DistributedCircuit.run, castStart_instantiate]
    rw [bornMass_filter_map_comp]
    exact hnext _ (fun _ => rfl)
  · rename_i t hg
    have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg]
    simp only [h0, List.drop_zero, SlotOp.emit_instantiate, DistributedCircuit.run, castStart_instantiate]
    rw [bornMass_filter_map_comp]
    exact hnext _ (fun _ => rfl)
  · rename_i dir k t hg
    have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg]
    simp only [h0, List.drop_zero, SlotOp.emit_instantiate, DistributedCircuit.run, castStart_instantiate]
    rw [bornMass_filter_map_comp]
    exact hnext _ (fun _ => rfl)
  · rename_i c t hg
    have hc : c < topo.dataLimit := hw c (by simp [hg, gateWires])
    have ht : t < topo.dataLimit := hw t (by simp [hg, gateWires])
    have hct_ne : c ≠ t := by simpa [hg, Gate.WellFormed] using hwf
    split_ifs with hct
    · have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg, hct]
      simp only [h0, List.drop_zero, SlotOp.emit_instantiate, DistributedCircuit.run, castStart_instantiate]
      rw [bornMass_filter_map_comp]
      exact hnext _ (fun _ => rfl)
    · have h2 : gateExtraMeas topo op.rawGate = 2 := by simp [gateExtraMeas, gateEprCost, hg, hct]
      have hdrop : (fun b : InstrumentBranch => P (b.history.drop (gateExtraMeas topo op.rawGate))) =
          (fun b => P (b.history.drop 2)) := by rw [h2]
      rw [hdrop]
      let a₁ := topo.comm0 (topo.owner c)
      let a₂ := topo.comm0 (topo.owner t)
      have ha₁ : topo.dataLimit ≤ a₁ := topo.comm0_ge _
      have ha₂ : topo.dataLimit ≤ a₂ := topo.comm0_ge _
      have ha₁₂ : a₁ ≠ a₂ := fun h => hct (topo.comm0_inj h)
      have hca₁ : c ≠ a₁ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hc ha₁)
      have hca₂ : c ≠ a₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hc ha₂)
      have hta₂ : t ≠ a₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ht ha₂)
      apply catWrap1_bornMass (topo := topo) a₁ a₂ c ha₁₂ hca₁ hca₂ ha₁ ha₂ _ _ read hComp
        gsOrig (op.active read hComp)
        (fun b1 => by rw [SlotOp.active_mapGate, SlotOp.active_shift_lastCases])
        (fun s hs => by
          cases hact : op.active read hComp with
          | false =>
            refine ⟨s, by simp [gsOrig, hact, Quantum.run], by simp [Quantum.run], hs a₂ ha₂⟩
          | true =>
            refine ⟨s[t ↦ xor (s t) (s c)], ?_, ?_, ?_⟩
            · rw [show gsOrig = [.CX c t] by simp [gsOrig, hact, hg]]
              exact applyGate_CX_ket c t s
            · rw [SlotOp.rawGate_mapGate]
              change applyGate (.CX a₂ t) (ket (s[a₂ ↦ s c])) = _
              rw [applyGate_CX_ket]
              have h1 : (s[a₂ ↦ s c]) a₂ = s c := by simp
              have h2' : (s[a₂ ↦ s c]) t = s t := by simp [upd, hta₂]
              have h3 : (s[t ↦ xor (s t) (s c)]) c = s c := by simp [upd, hct_ne]
              rw [h1, h2', h3, upd_comm' s hta₂.symm]
            · simp [upd, hta₂.symm, hs a₂ ha₂])
        ψ hψ P M
        (fun b1 b2 => by
          rw [castStart_instantiate]
          exact hnext _ (fun j => lastCases2_apply_lt hComp b1 b2 j))
  · rename_i a b t hg
    have ha : a < topo.dataLimit := hw a (by simp [hg, gateWires])
    have hb : b < topo.dataLimit := hw b (by simp [hg, gateWires])
    have ht : t < topo.dataLimit := hw t (by simp [hg, gateWires])
    have hwf' : a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [hg, Gate.WellFormed] using hwf
    split_ifs with hat hbt1 hbt2
    · have h0 : gateExtraMeas topo op.rawGate = 0 := by
        simp [gateExtraMeas, gateEprCost, hg, hat, hbt1]
      simp only [h0, List.drop_zero, SlotOp.emit_instantiate, DistributedCircuit.run, castStart_instantiate]
      rw [bornMass_filter_map_comp]
      exact hnext _ (fun _ => rfl)
    · have h2 : gateExtraMeas topo op.rawGate = 2 := by
        simp [gateExtraMeas, gateEprCost, hg, hat, hbt1]
      have hdrop : (fun b : InstrumentBranch => P (b.history.drop (gateExtraMeas topo op.rawGate))) =
          (fun b => P (b.history.drop 2)) := by rw [h2]
      rw [hdrop]
      let b₁ := topo.comm0 (topo.owner b)
      let b₂ := topo.comm0 (topo.owner t)
      have hb₁ : topo.dataLimit ≤ b₁ := topo.comm0_ge _
      have hb₂ : topo.dataLimit ≤ b₂ := topo.comm0_ge _
      have hb₁₂ : b₁ ≠ b₂ := fun h => hbt1 (topo.comm0_inj h)
      have hbb₁ : b ≠ b₁ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hb₁)
      have hbb₂ : b ≠ b₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hb₂)
      have hab₂ : a ≠ b₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha hb₂)
      have htb₂ : t ≠ b₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ht hb₂)
      apply catWrap1_bornMass (topo := topo) b₁ b₂ b hb₁₂ hbb₁ hbb₂ hb₁ hb₂ _ _ read hComp
        gsOrig (op.active read hComp)
        (fun b1 => by rw [SlotOp.active_mapGate, SlotOp.active_shift_lastCases])
        (fun s hs => by
          cases hact : op.active read hComp with
          | false =>
            refine ⟨s, by simp [gsOrig, hact, Quantum.run], by simp [Quantum.run], hs b₂ hb₂⟩
          | true =>
            refine ⟨s[t ↦ xor (s t) (s a && s b)], ?_, ?_, ?_⟩
            · rw [show gsOrig = [.CCX a b t] by simp [gsOrig, hact, hg]]
              exact applyGate_CCX_ket a b t s
            · rw [SlotOp.rawGate_mapGate]
              change applyGate (.CCX a b₂ t) (ket (s[b₂ ↦ s b])) = _
              rw [applyGate_CCX_ket]
              have h1 : (s[b₂ ↦ s b]) a = s a := by simp [upd, hab₂]
              have h2' : (s[b₂ ↦ s b]) b₂ = s b := by simp
              have h3 : (s[b₂ ↦ s b]) t = s t := by simp [upd, htb₂]
              have h4 : (s[t ↦ xor (s t) (s a && s b)]) b = s b := by simp [upd, hwf'.2.2]
              rw [h1, h2', h3, h4, upd_comm' s htb₂.symm]
            · simp [upd, htb₂.symm, hs b₂ hb₂])
        ψ hψ P M
        (fun b1 b2 => by
          rw [castStart_instantiate]
          exact hnext _ (fun j => lastCases2_apply_lt hComp b1 b2 j))
    · have h2 : gateExtraMeas topo op.rawGate = 2 := by
        simp [gateExtraMeas, gateEprCost, hg, hat, hbt2]
      have hdrop : (fun b : InstrumentBranch => P (b.history.drop (gateExtraMeas topo op.rawGate))) =
          (fun b => P (b.history.drop 2)) := by rw [h2]
      rw [hdrop]
      let a₁ := topo.comm0 (topo.owner a)
      let a₂ := topo.comm0 (topo.owner t)
      have ha₁ : topo.dataLimit ≤ a₁ := topo.comm0_ge _
      have ha₂ : topo.dataLimit ≤ a₂ := topo.comm0_ge _
      have ha₁₂ : a₁ ≠ a₂ := fun h => hat (topo.comm0_inj h)
      have haa₁ : a ≠ a₁ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha ha₁)
      have haa₂ : a ≠ a₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha ha₂)
      have hba₂ : b ≠ a₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb ha₂)
      have hta₂ : t ≠ a₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ht ha₂)
      apply catWrap1_bornMass (topo := topo) a₁ a₂ a ha₁₂ haa₁ haa₂ ha₁ ha₂ _ _ read hComp
        gsOrig (op.active read hComp)
        (fun b1 => by rw [SlotOp.active_mapGate, SlotOp.active_shift_lastCases])
        (fun s hs => by
          cases hact : op.active read hComp with
          | false =>
            refine ⟨s, by simp [gsOrig, hact, Quantum.run], by simp [Quantum.run], hs a₂ ha₂⟩
          | true =>
            refine ⟨s[t ↦ xor (s t) (s a && s b)], ?_, ?_, ?_⟩
            · rw [show gsOrig = [.CCX a b t] by simp [gsOrig, hact, hg]]
              exact applyGate_CCX_ket a b t s
            · rw [SlotOp.rawGate_mapGate]
              change applyGate (.CCX a₂ b t) (ket (s[a₂ ↦ s a])) = _
              rw [applyGate_CCX_ket]
              have h1 : (s[a₂ ↦ s a]) a₂ = s a := by simp
              have h2' : (s[a₂ ↦ s a]) b = s b := by simp [upd, hba₂]
              have h3 : (s[a₂ ↦ s a]) t = s t := by simp [upd, hta₂]
              have h4 : (s[t ↦ xor (s t) (s a && s b)]) a = s a := by simp [upd, hwf'.2.1]
              rw [h1, h2', h3, h4, upd_comm' s hta₂.symm]
            · simp [upd, hta₂.symm, hs a₂ ha₂])
        ψ hψ P M
        (fun b1 b2 => by
          rw [castStart_instantiate]
          exact hnext _ (fun j => lastCases2_apply_lt hComp b1 b2 j))
    · have h4 : gateExtraMeas topo op.rawGate = 4 := by
        simp [gateExtraMeas, gateEprCost, hg, hat, hbt2]
      have hdrop : (fun b : InstrumentBranch => P (b.history.drop (gateExtraMeas topo op.rawGate))) =
          (fun b => P (b.history.drop 4)) := by rw [h4]
      rw [hdrop]
      let a₁ := topo.comm0 (topo.owner a)
      let a₂ := topo.comm0 (topo.owner t)
      let b₁ := topo.comm1 (topo.owner b)
      let b₂ := topo.comm1 (topo.owner t)
      have ha₁ : topo.dataLimit ≤ a₁ := topo.comm0_ge _
      have ha₂ : topo.dataLimit ≤ a₂ := topo.comm0_ge _
      have hb₁ : topo.dataLimit ≤ b₁ := topo.comm1_ge _
      have hb₂ : topo.dataLimit ≤ b₂ := topo.comm1_ge _
      have ha₁₂ : a₁ ≠ a₂ := fun h => hat (topo.comm0_inj h)
      have hb₁₂ : b₁ ≠ b₂ := fun h => hbt2 (topo.comm1_inj h)
      have ha₂b₁ : a₂ ≠ b₁ := topo.comm0_ne_comm1 _ _
      have ha₂b₂ : a₂ ≠ b₂ := topo.comm0_ne_comm1 _ _
      have haa₁ : a ≠ a₁ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha ha₁)
      have haa₂ : a ≠ a₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ha ha₂)
      have hba₂ : b ≠ a₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb ha₂)
      have hbb₁ : b ≠ b₁ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hb₁)
      have hbb₂ : b ≠ b₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le hb hb₂)
      have hta₂ : t ≠ a₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ht ha₂)
      have htb₂ : t ≠ b₂ := Nat.ne_of_lt (Nat.lt_of_lt_of_le ht hb₂)
      apply catWrap2_bornMass (topo := topo) a₁ a₂ a b₁ b₂ b
        ha₁₂ hb₁₂ ha₂b₁ ha₂b₂ haa₁ haa₂ hba₂ hbb₁ hbb₂ ha₁ ha₂ hb₁ hb₂
        _ _ read hComp gsOrig (op.active read hComp)
        (fun m₁ m₂ => by rw [SlotOp.active_mapGate, SlotOp.active_shift_lastCases2])
        (fun s hs => by
          cases hact : op.active read hComp with
          | false =>
            refine ⟨s, by simp [gsOrig, hact, Quantum.run], by simp [Quantum.run],
              hs a₂ ha₂, hs b₂ hb₂⟩
          | true =>
            refine ⟨s[t ↦ xor (s t) (s a && s b)], ?_, ?_, ?_, ?_⟩
            · rw [show gsOrig = [.CCX a b t] by simp [gsOrig, hact, hg]]
              exact applyGate_CCX_ket a b t s
            · rw [SlotOp.rawGate_mapGate]
              change applyGate (.CCX a₂ b₂ t) (ket (s[a₂ ↦ s a][b₂ ↦ s b])) = _
              rw [applyGate_CCX_ket]
              have h1 : (s[a₂ ↦ s a][b₂ ↦ s b]) a₂ = s a := by simp [upd, ha₂b₂]
              have h2' : (s[a₂ ↦ s a][b₂ ↦ s b]) b₂ = s b := by simp
              have h3 : (s[a₂ ↦ s a][b₂ ↦ s b]) t = s t := by simp [upd, hta₂, htb₂]
              have h4' : (s[t ↦ xor (s t) (s a && s b)]) a = s a := by simp [upd, hwf'.2.1]
              have h5' : (s[t ↦ xor (s t) (s a && s b)]) b = s b := by simp [upd, hwf'.2.2]
              rw [h1, h2', h3, h4', h5', upd_comm' (s[a₂ ↦ s a]) htb₂.symm, upd_comm' s hta₂.symm]
            · simp [upd, hta₂.symm, hs a₂ ha₂]
            · simp [upd, htb₂.symm, hs b₂ hb₂])
        ψ hψ P M
        (fun m₁ m₂ m₃ m₄ => by
          rw [castStart_instantiate]
          exact hnext _ (fun j => lastCases4_apply_lt hComp m₁ m₂ m₃ m₄ j))

theorem compileStraight_bornMass {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur)
    (hwf : p.WellFormed) (hw : StraightUnder topo.dataLimit p)
    (read : ConstantBit n → Bool)
    (hOrig : Fin s → Bool) (hComp : Fin cur → Bool)
    (hagree : ∀ i : Fin s, hComp (idxMap i) = hOrig i)
    (ψ : State) (hclean : CleanComm topo ψ)
    (P : List Bool → Bool) :
    Instrument.bornMass
      (((compileStraight topo p cur idxMap).instantiate read hComp).run.filter
        (fun b => P (projectHistory topo p b.history))) ψ =
    Instrument.bornMass
      ((p.instantiate read hOrig).run.filter (fun b => P b.history)) ψ := by
  induction p generalizing cur ψ P with
  | done =>
    simp [compileStraight, DistributedStraight.instantiate, DistributedCircuit.run,
      Straight.instantiate, AdaptiveCircuit.run, projectHistory, List.filter]
  | gate tg next ih =>
    simp only [Straight.WellFormed] at hwf
    simp only [StraightUnder] at hw
    let op : SlotOp n cur := .template tg
    have hwf_raw : op.rawGate.WellFormed := by cases tg <;> exact hwf.1
    have hgs_eq : (if op.active read hComp then [op.rawGate] else []) = tg.instantiate read := by
      cases tg with
      | literal g => rfl
      | whenBit r v g =>
        simp [op, SlotOp.active, SlotOp.rawGate, templateSlotGate, TemplateGate.instantiate]
    have hclean' : CleanComm topo (Quantum.run (tg.instantiate read) ψ) := by
      rw [← hgs_eq]
      cases op.active read hComp
      · simpa [Quantum.run] using hclean
      · simpa [Quantum.run] using cleanComm_applyGate op.rawGate hw.1 ψ hclean
    change Instrument.bornMass
      (((compileSlot topo op _).instantiate read hComp).run.filter
        (fun b => P (projectHistory topo next (b.history.drop (gateExtraMeas topo op.rawGate))))) ψ =
      Instrument.bornMass
        (((next.instantiate read hOrig).run.map fun b =>
          ({ history := b.history, kraus := b.kraus.comp (Quantum.run (tg.instantiate read)) } :
            InstrumentBranch)).filter (fun b => P b.history)) ψ
    rw [bornMass_filter_map_comp]
    apply compileSlot_bornMass topo op hwf_raw hw.1 _ read hComp ψ hclean
      (fun h => P (projectHistory topo next h))
    intro h2 h2ext
    rw [DistributedStraight.instantiate_castFinish, hgs_eq]
    exact ih _ (shiftIdxMap _ idxMap) hwf.2 hw.2 hOrig h2
      (fun i => by rw [shiftIdxMap, h2ext (idxMap i), hagree i]) _ hclean' P
  | recordGate i v g next ih =>
    simp only [Straight.WellFormed] at hwf
    simp only [StraightUnder] at hw
    let op : SlotOp n cur := .record (idxMap i) v g
    have hgs_eq : (if op.active read hComp then [op.rawGate] else []) =
        (if hOrig i = v then [g] else []) := by
      simp [op, SlotOp.active, SlotOp.rawGate, hagree i]
    have hclean' : CleanComm topo (Quantum.run (if hOrig i = v then [g] else []) ψ) := by
      split_ifs
      · simpa [Quantum.run] using cleanComm_applyGate g hw.1 ψ hclean
      · simpa [Quantum.run] using hclean
    change Instrument.bornMass
      (((compileSlot topo op _).instantiate read hComp).run.filter
        (fun b => P (projectHistory topo next (b.history.drop (gateExtraMeas topo op.rawGate))))) ψ =
      Instrument.bornMass
        (((next.instantiate read hOrig).run.map fun b =>
          ({ history := b.history, kraus := b.kraus.comp (Quantum.run (if hOrig i = v then [g] else [])) } :
            InstrumentBranch)).filter (fun b => P b.history)) ψ
    rw [bornMass_filter_map_comp]
    apply compileSlot_bornMass topo op hwf.1 hw.1 _ read hComp ψ hclean
      (fun h => P (projectHistory topo next h))
    intro h2 h2ext
    rw [DistributedStraight.instantiate_castFinish, hgs_eq]
    exact ih _ (shiftIdxMap _ idxMap) hwf.2 hw.2 hOrig h2
      (fun j => by rw [shiftIdxMap, h2ext (idxMap j), hagree j]) _ hclean' P
  | measure w next ih =>
    simp only [Straight.WellFormed] at hwf
    simp only [StraightUnder] at hw
    simp only [compileStraight, DistributedStraight.instantiate, DistributedCircuit.run,
      Straight.instantiate, DistributedStraight.instantiate_castFinish]
    have hrun_meas :
        (AdaptiveCircuit.xMeasureReset w
          (next.instantiate read (Fin.lastCases false hOrig))
          (next.instantiate read (Fin.lastCases true hOrig))).run =
        ((next.instantiate read (Fin.lastCases false hOrig)).run.map fun b =>
          ({ history := false :: b.history, kraus := b.kraus.comp (xResetKraus w false) } : InstrumentBranch)) ++
        ((next.instantiate read (Fin.lastCases true hOrig)).run.map fun b =>
          ({ history := true :: b.history, kraus := b.kraus.comp (xResetKraus w true) } : InstrumentBranch)) := rfl
    rw [hrun_meas, bornMass_filter_append, bornMass_filter_append]
    rw [bornMass_filter_map_cons (p := fun h => P (projectHistory topo (.measure w next) h)),
        bornMass_filter_map_cons (p := fun h => P (projectHistory topo (.measure w next) h)),
        bornMass_filter_map_cons (p := P),
        bornMass_filter_map_cons (p := P)]
    simp only [projectHistory]
    have hF := ih (cur + 1) (extendIdxMap idxMap) hwf hw.2 (Fin.lastCases false hOrig) (Fin.lastCases false hComp)
      (fun j => by
        cases j using Fin.lastCases with
        | last => simp [extendIdxMap]
        | cast j' => simp [extendIdxMap, hagree j'])
      (xResetKraus w false ψ) (cleanComm_xReset w hw.1 false ψ hclean) (fun h => P (false :: h))
    have hT := ih (cur + 1) (extendIdxMap idxMap) hwf hw.2 (Fin.lastCases true hOrig) (Fin.lastCases true hComp)
      (fun j => by
        cases j using Fin.lastCases with
        | last => simp [extendIdxMap]
        | cast j' => simp [extendIdxMap, hagree j'])
      (xResetKraus w true ψ) (cleanComm_xReset w hw.1 true ψ hclean) (fun h => P (true :: h))
    rw [hF, hT]

/-! ## 6. History Projection, Index Remapping & End-to-End `DistributedCertificate` -/

theorem distributedStraight_history_length {n s e : Nat}
    (p : DistributedStraight n s e) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (b : InstrumentBranch) (hb : b ∈ (p.instantiate read h).run) :
    b.history.length = e - s := by
  induction p generalizing b with
  | done =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.run, List.mem_singleton] at hb
    subst b; simp
  | gate _ next ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.run, List.mem_map] at hb
    obtain ⟨br, hbr, rfl⟩ := hb
    exact ih h br hbr
  | recordGate _ _ _ next ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.run, List.mem_map] at hb
    obtain ⟨br, hbr, rfl⟩ := hb
    exact ih h br hbr
  | measure w next ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.run, List.mem_append,
      List.mem_map] at hb
    have hm := next.cursor_mono
    rcases hb with ⟨br, hbr, rfl⟩ | ⟨br, hbr, rfl⟩
    · have hl := ih _ br hbr; simp only [List.length_cons]; omega
    · have hl := ih _ br hbr; simp only [List.length_cons]; omega
  | epr _ _ next ih =>
    simp only [DistributedStraight.instantiate, DistributedCircuit.run, List.mem_append,
      List.mem_map] at hb
    rcases hb with (((⟨br, hbr, rfl⟩ | ⟨br, hbr, rfl⟩) | ⟨br, hbr, rfl⟩) | ⟨br, hbr, rfl⟩) <;>
      exact ih h br hbr

theorem projectHistory_length {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (h : List Bool) (hl : h.length = compiledMeas topo p) :
    (projectHistory topo p h).length = e - s := by
  induction p generalizing h with
  | done => simp [projectHistory]
  | gate tg next ih =>
    simp only [projectHistory]
    apply ih
    simp only [compiledMeas] at hl
    rw [List.length_drop, hl]; omega
  | recordGate _ _ g next ih =>
    simp only [projectHistory]
    apply ih
    simp only [compiledMeas] at hl
    rw [List.length_drop, hl]; omega
  | measure w next ih =>
    cases h with
    | nil => simp [compiledMeas] at hl; omega
    | cons b rest =>
      have hm := next.cursor_mono
      simp only [compiledMeas, List.length_cons] at hl
      simp only [projectHistory, List.length_cons]
      have hrest := ih rest (by omega)
      omega

theorem projectHistory_getElem_eq {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur)
    (prefOrig prefComp compSuff : List Bool)
    (hlenO : prefOrig.length = s) (hlenC : prefComp.length = cur)
    (hlenS : compSuff.length = compiledMeas topo p)
    (hpref : ∀ i : Fin s, prefComp[(idxMap i).val]? = prefOrig[i.val]?) :
    ∀ i : Fin e,
      (prefComp ++ compSuff)[(compiledIdxMap topo p cur idxMap i).val]? =
      (prefOrig ++ projectHistory topo p compSuff)[i.val]? := by
  induction p generalizing cur prefOrig prefComp compSuff with
  | done =>
    intro i
    simp only [compiledIdxMap, projectHistory, List.append_nil]
    have hcomp_nil : compSuff = [] := List.eq_nil_of_length_eq_zero hlenS
    rw [hcomp_nil, List.append_nil]
    exact hpref i
  | gate tg next ih =>
    intro i
    let k := gateExtraMeas topo (templateSlotGate tg)
    have hsplit : compSuff = compSuff.take k ++ compSuff.drop k := (List.take_append_drop k compSuff).symm
    have htake : (compSuff.take k).length = k := by
      rw [List.length_take]; simp only [compiledMeas] at hlenS; omega
    have hdrop : (compSuff.drop k).length = compiledMeas topo next := by
      rw [List.length_drop]; simp only [compiledMeas] at hlenS; omega
    have hstep := ih (cur + k) (shiftIdxMap k idxMap) prefOrig (prefComp ++ compSuff.take k) (compSuff.drop k)
      hlenO (by rw [List.length_append, hlenC, htake]) hdrop
      (fun j => by
        rw [List.getElem?_append_left (by simp [shiftIdxMap, hlenC])]
        exact hpref j) i
    simp only [compiledIdxMap, Fin.val_cast, projectHistory]
    rw [List.append_assoc, ← hsplit] at hstep
    exact hstep
  | recordGate _ _ g next ih =>
    intro i
    let k := gateExtraMeas topo g
    have hsplit : compSuff = compSuff.take k ++ compSuff.drop k := (List.take_append_drop k compSuff).symm
    have htake : (compSuff.take k).length = k := by
      rw [List.length_take]; simp only [compiledMeas] at hlenS; omega
    have hdrop : (compSuff.drop k).length = compiledMeas topo next := by
      rw [List.length_drop]; simp only [compiledMeas] at hlenS; omega
    have hstep := ih (cur + k) (shiftIdxMap k idxMap) prefOrig (prefComp ++ compSuff.take k) (compSuff.drop k)
      hlenO (by rw [List.length_append, hlenC, htake]) hdrop
      (fun j => by
        rw [List.getElem?_append_left (by simp [shiftIdxMap, hlenC])]
        exact hpref j) i
    simp only [compiledIdxMap, Fin.val_cast, projectHistory]
    rw [List.append_assoc, ← hsplit] at hstep
    exact hstep
  | measure w next ih =>
    intro i
    cases compSuff with
    | nil => simp [compiledMeas] at hlenS; omega
    | cons b rest =>
      simp only [compiledMeas, List.length_cons] at hlenS
      have hstep := ih (cur + 1) (extendIdxMap idxMap) (prefOrig ++ [b]) (prefComp ++ [b]) rest
        (by rw [List.length_append, hlenO]; rfl)
        (by rw [List.length_append, hlenC]; rfl)
        (by omega)
        (fun j => by
          cases j using Fin.lastCases with
          | last =>
            simp only [extendIdxMap, Fin.lastCases_last, Fin.val_last]
            rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
            simp [hlenC, hlenO]
          | cast j' =>
            simp only [extendIdxMap, Fin.lastCases_castSucc, Fin.val_castSucc]
            rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
            exact hpref j') i
      simp only [compiledIdxMap, Fin.val_cast, projectHistory]
      simpa only [List.append_assoc, List.singleton_append] using hstep

theorem readWord_map_eq (h₁ h₂ : List Bool) (f : Nat → Nat)
    (hf : ∀ i : Nat, h₁[f i]? = h₂[i]?) (ws : List Nat) :
    readWord h₁ (ws.map f) = readWord h₂ ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, readWord, hf w, ih]

private theorem verifiedCandidate_remapLayout (topo : DistTopology) (e : StraightEntry)
    (layout : DecodeLayout) (Q : Point) (compH : List Bool)
    (hlen : compH.length = compiledMeas topo e.program) :
    verifiedCandidate (remapLayout topo e layout) Q compH =
      verifiedCandidate layout Q (projectHistory topo e.program compH) := by
  let remap : Nat → Nat := fun i =>
    if hi : i < e.finalCursor then
      (compiledIdxMap topo e.program 0 Fin.elim0 ⟨i, hi⟩).val
    else
      compiledMeas topo e.program
  have hget : ∀ i : Nat, compH[remap i]? = (projectHistory topo e.program compH)[i]? := by
    intro i
    by_cases hi : i < e.finalCursor
    · simp only [remap, dif_pos hi]
      have h := projectHistory_getElem_eq topo e.program 0 (Fin.elim0 : Fin 0 → Fin 0)
        ([] : List Bool) ([] : List Bool) compH rfl rfl hlen
        (fun j => Fin.elim0 j) ⟨i, hi⟩
      simpa using h
    · simp only [remap, dif_neg hi]
      have h1 : compH[compiledMeas topo e.program]? = none :=
        List.getElem?_eq_none (by omega)
      have hlen_p : (projectHistory topo e.program compH).length = e.finalCursor := by
        simpa using projectHistory_length topo e.program compH hlen
      have h2 : (projectHistory topo e.program compH)[i]? = none :=
        List.getElem?_eq_none (by omega)
      rw [h1, h2]
  have hcand : candidates (remapLayout topo e layout) compH =
      candidates layout (projectHistory topo e.program compH) := by
    unfold candidates remapLayout
    simp only [List.flatMap_map]
    congr 1
    funext t
    have hL : readWord compH (t.left.map remap).toList =
        readWord (projectHistory topo e.program compH) t.left.toList := by
      have hm : (t.left.map remap).toList = t.left.toList.map remap := by
        simp [Vector.toList_map]
      rw [hm]
      exact readWord_map_eq compH (projectHistory topo e.program compH) remap hget t.left.toList
    have hR : readWord compH (t.right.map remap).toList =
        readWord (projectHistory topo e.program compH) t.right.toList := by
      have hm : (t.right.map remap).toList = t.right.toList.map remap := by
        simp [Vector.toList_map]
      rw [hm]
      exact readWord_map_eq compH (projectHistory topo e.program compH) remap hget t.right.toList
    dsimp only [remap] at hL hR
    cases hk : layout.kind <;> simp [decodeTrial, trialCandidates, hL, hR]
  unfold verifiedCandidate
  rw [hcand]

theorem bornMass_filter_congr (I : Instrument) (p q : InstrumentBranch → Bool) (ψ : State)
    (h : ∀ b ∈ I, p b = q b) :
    Instrument.bornMass (I.filter p) ψ = Instrument.bornMass (I.filter q) ψ := by
  induction I with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.filter_cons, h b List.mem_cons_self]
    cases q b
    · simp only [Bool.false_eq_true, if_false]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    · simp only [if_true]
      rw [bornMass_cons, bornMass_cons]
      congr 1
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Every `.epr a b` in `p` uses endpoints `≥ limit` (dedicated communication ports). -/
@[simp] def EprUsesCommOnly (limit : Nat) {n s e : Nat} : DistributedStraight n s e → Prop
  | .done => True
  | .gate _ next => EprUsesCommOnly limit next
  | .recordGate _ _ _ next => EprUsesCommOnly limit next
  | .measure _ next => EprUsesCommOnly limit next
  | .epr a b next => limit ≤ a ∧ limit ≤ b ∧ EprUsesCommOnly limit next

theorem eprUsesCommOnly_castStart {limit n s₁ s₂ e : Nat} (h : s₁ = s₂)
    (p : DistributedStraight n s₁ e) :
    EprUsesCommOnly limit (castStart h p) ↔ EprUsesCommOnly limit p := by
  subst h; rfl

theorem eprUsesCommOnly_castFinish {limit n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : DistributedStraight n s e₁) :
    EprUsesCommOnly limit (p.castFinish h) ↔ EprUsesCommOnly limit p := by
  subst h; rfl

theorem SlotOp.emit_eprUsesCommOnly {limit n cur e : Nat} (op : SlotOp n cur)
    (next : DistributedStraight n cur e) (h : EprUsesCommOnly limit next) :
    EprUsesCommOnly limit (op.emit next) := by
  cases op <;> simpa [SlotOp.emit] using h

theorem networkPlaced_allToAll_of_placed (topo : DistTopology) {n s e : Nat}
    (p : DistributedStraight n s e) (hp : p.Placed topo.layout)
    (hc : EprUsesCommOnly topo.dataLimit p) :
    p.NetworkPlaced topo.layout .allToAll topo.commPorts := by
  induction p with
  | done => trivial
  | gate _ _ ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 hc⟩
  | recordGate _ _ _ _ ih => exact ⟨hp.1, hp.2.1, ih hp.2.2 hc⟩
  | measure _ _ ih => exact ⟨hp.1, ih hp.2 hc⟩
  | epr a b next ih =>
      simp only [EprUsesCommOnly] at hc
      obtain ⟨⟨i, j, hij, ha, hb⟩, hnext⟩ := hp
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hadj : InterconnectTopology.allToAll.adjacent topo.layout.length i.val j.val = true := by
        simp [InterconnectTopology.adjacent, hne]
      have hi : i.val < topo.commPorts.length := by
        rw [topo.commPorts_length, ← topo.layout_length]; exact i.isLt
      have hj : j.val < topo.commPorts.length := by
        rw [topo.commPorts_length, ← topo.layout_length]; exact j.isLt
      exact ⟨⟨i, j, hadj, hi, hj,
        topo.mem_commPorts_of_ge i ha hc.1, topo.mem_commPorts_of_ge j hb hc.2.1⟩,
        ih hnext hc.2.2⟩

theorem compileSlot_eprUsesCommOnly {n cur e : Nat} (topo : DistTopology)
    (op : SlotOp n cur)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e)
    (hnext : EprUsesCommOnly topo.dataLimit next) :
    EprUsesCommOnly topo.dataLimit (compileSlot topo op next) := by
  unfold compileSlot
  split
  · exact op.emit_eprUsesCommOnly _ ((eprUsesCommOnly_castStart _ _).mpr hnext)
  · exact op.emit_eprUsesCommOnly _ ((eprUsesCommOnly_castStart _ _).mpr hnext)
  · exact op.emit_eprUsesCommOnly _ ((eprUsesCommOnly_castStart _ _).mpr hnext)
  · rename_i c t hg
    by_cases hct : topo.owner c = topo.owner t
    · simp only [hct, dite_true]
      exact op.emit_eprUsesCommOnly _ ((eprUsesCommOnly_castStart _ _).mpr hnext)
    · simp only [hct, dite_false, catWrap1, EprUsesCommOnly]
      refine ⟨topo.comm0_ge _, topo.comm0_ge _, ?_⟩
      exact SlotOp.emit_eprUsesCommOnly _ _ (by simp only [EprUsesCommOnly]; exact (eprUsesCommOnly_castStart _ _).mpr hnext)
  · rename_i a b t hg
    by_cases hat : topo.owner a = topo.owner t
    · by_cases hbt : topo.owner b = topo.owner t
      · simp only [hat, hbt, dite_true]
        exact op.emit_eprUsesCommOnly _ ((eprUsesCommOnly_castStart _ _).mpr hnext)
      · simp only [hat, hbt, dite_true, dite_false, catWrap1, EprUsesCommOnly]
        refine ⟨topo.comm0_ge _, topo.comm0_ge _, ?_⟩
        exact SlotOp.emit_eprUsesCommOnly _ _ (by simp only [EprUsesCommOnly]; exact (eprUsesCommOnly_castStart _ _).mpr hnext)
    · by_cases hbt : topo.owner b = topo.owner t
      · simp only [hat, hbt, dite_true, dite_false, catWrap1, EprUsesCommOnly]
        refine ⟨topo.comm0_ge _, topo.comm0_ge _, ?_⟩
        exact SlotOp.emit_eprUsesCommOnly _ _ (by simp only [EprUsesCommOnly]; exact (eprUsesCommOnly_castStart _ _).mpr hnext)
      · simp only [hat, hbt, dite_false, catWrap2, EprUsesCommOnly]
        refine ⟨topo.comm0_ge _, topo.comm0_ge _, topo.comm1_ge _, topo.comm1_ge _, ?_⟩
        exact SlotOp.emit_eprUsesCommOnly _ _ (by simp only [EprUsesCommOnly]; exact (eprUsesCommOnly_castStart _ _).mpr hnext)

theorem compileStraight_eprUsesCommOnly {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur) :
    EprUsesCommOnly topo.dataLimit (compileStraight topo p cur idxMap) := by
  induction p generalizing cur with
  | done => simp [compileStraight]
  | gate tg next ih =>
      simp only [compileStraight]
      exact compileSlot_eprUsesCommOnly topo _ _ ((eprUsesCommOnly_castFinish _ _).mpr (ih _ _))
  | recordGate _ _ _ next ih =>
      simp only [compileStraight]
      exact compileSlot_eprUsesCommOnly topo _ _ ((eprUsesCommOnly_castFinish _ _).mpr (ih _ _))
  | measure _ next ih =>
      simp only [compileStraight, EprUsesCommOnly]
      exact (eprUsesCommOnly_castFinish _ _).mpr (ih _ _)

/-- Every `.P _ k _` gate in `p` has angle index `k ≤ K`. -/
@[simp] def StraightPhaseLe (K : Nat) {n s e : Nat} : Straight n s e → Prop
  | .done => True
  | .gate tg next =>
      (∀ d k t, templateSlotGate tg = .P d k t → k ≤ K) ∧ StraightPhaseLe K next
  | .recordGate _ _ g next =>
      (∀ d k t, g = .P d k t → k ≤ K) ∧ StraightPhaseLe K next
  | .measure _ next => StraightPhaseLe K next

/-- Number of non-Clifford small-angle phase gate slots (`P _ k _` with `k ≥ 4`) in `p`. -/
@[simp] def StraightPhase4Slots {n s e : Nat} : Straight n s e → Nat
  | .done => 0
  | .gate tg next =>
      (match templateSlotGate tg with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) +
        StraightPhase4Slots next
  | .recordGate _ _ g next =>
      (match g with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) +
        StraightPhase4Slots next
  | .measure _ next => StraightPhase4Slots next

/-- Every `.P _ k _` gate in `p` has angle index `k ≤ K`. -/
@[simp] def DistPhaseLe (K : Nat) {n s e : Nat} : DistributedStraight n s e → Prop
  | .done => True
  | .gate tg next =>
      (∀ d k t, templateSlotGate tg = .P d k t → k ≤ K) ∧ DistPhaseLe K next
  | .recordGate _ _ g next =>
      (∀ d k t, g = .P d k t → k ≤ K) ∧ DistPhaseLe K next
  | .measure _ next => DistPhaseLe K next
  | .epr _ _ next => DistPhaseLe K next

/-- Number of non-Clifford small-angle phase gate slots (`P _ k _` with `k ≥ 4`) in `p`. -/
@[simp] def DistPhase4Slots {n s e : Nat} : DistributedStraight n s e → Nat
  | .done => 0
  | .gate tg next =>
      (match templateSlotGate tg with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) +
        DistPhase4Slots next
  | .recordGate _ _ g next =>
      (match g with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) +
        DistPhase4Slots next
  | .measure _ next => DistPhase4Slots next
  | .epr _ _ next => DistPhase4Slots next

theorem distPhaseLe_castStart {K n s₁ s₂ e : Nat} (h : s₁ = s₂)
    (p : DistributedStraight n s₁ e) : DistPhaseLe K (castStart h p) ↔ DistPhaseLe K p := by
  subst h; rfl

theorem distPhaseLe_castFinish {K n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : DistributedStraight n s e₁) : DistPhaseLe K (p.castFinish h) ↔ DistPhaseLe K p := by
  subst h; rfl

theorem distPhase4Slots_castStart {n s₁ s₂ e : Nat} (h : s₁ = s₂)
    (p : DistributedStraight n s₁ e) : DistPhase4Slots (castStart h p) = DistPhase4Slots p := by
  subst h; rfl

theorem distPhase4Slots_castFinish {n s e₁ e₂ : Nat} (h : e₁ = e₂)
    (p : DistributedStraight n s e₁) : DistPhase4Slots (p.castFinish h) = DistPhase4Slots p := by
  subst h; rfl

/-- Universal realistic-T bound: if every phase gate in `p` has `k ≤ K`, then on every
instantiation, `realisticTCount ≤ tCount + 3 * K * DistPhase4Slots p`. -/
theorem realisticTCount_le_tCount_add_phase4 {n s e : Nat} (K : Nat)
    (p : DistributedStraight n s e) (hK : DistPhaseLe K p)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    (p.instantiate read h).realisticTCount ≤
      (p.instantiate read h).tCount + 3 * K * DistPhase4Slots p := by
  induction p with
  | done => simp [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
      DistributedCircuit.tCount, DistPhase4Slots]
  | gate tg next ih =>
      simp only [DistPhaseLe] at hK
      simp only [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
        DistributedCircuit.tCount, DistPhase4Slots]
      have hrec := ih hK.2 h
      have hgate : ShorECDLP.realisticTCount (tg.instantiate read) ≤
          ShorECDLP.tCount (tg.instantiate read) +
          3 * K * (match templateSlotGate tg with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) := by
        cases tg with
        | literal g =>
            simp only [TemplateGate.instantiate, templateSlotGate, realisticTCount_cons,
              realisticTCount_nil, tCount_cons, tCount_nil, Nat.add_zero]
            have h1 := realisticTCost_le_tCost_add_phase g K hK.1
            cases g with
            | P d k t =>
                simp only at h1 ⊢
                split_ifs at h1 ⊢ <;> omega
            | _ => simp only at h1 ⊢; omega
        | whenBit r v g =>
            simp only [TemplateGate.instantiate, templateSlotGate]
            by_cases hr : read r = v
            · simp only [if_pos hr, realisticTCount_cons, realisticTCount_nil,
                tCount_cons, tCount_nil, Nat.add_zero]
              have h1 := realisticTCost_le_tCost_add_phase g K hK.1
              cases g with
              | P d k t => simp only at h1 ⊢; split_ifs at h1 ⊢ <;> omega
              | _ => simp only at h1 ⊢; omega
            · simp only [if_neg hr, realisticTCount_nil, tCount_nil]; omega
      rw [Nat.mul_add]; omega
  | recordGate i v g next ih =>
      simp only [DistPhaseLe] at hK
      simp only [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
        DistributedCircuit.tCount, DistPhase4Slots]
      have hrec := ih hK.2 h
      have hgate : ShorECDLP.realisticTCount (if h i = v then [g] else []) ≤
          ShorECDLP.tCount (if h i = v then [g] else []) +
          3 * K * (let g' := g; match g' with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) := by
        by_cases hc : h i = v
        · simp only [if_pos hc, realisticTCount_cons, realisticTCount_nil,
            tCount_cons, tCount_nil, Nat.add_zero]
          have h1 := realisticTCost_le_tCost_add_phase g K hK.1
          cases g with
          | P d k t => simp only at h1 ⊢; split_ifs at h1 ⊢ <;> omega
          | _ => simp only at h1 ⊢; omega
        · simp only [if_neg hc, realisticTCount_nil, tCount_nil]; omega
      dsimp only at hgate
      rw [Nat.mul_add]; omega
  | measure w next ih =>
      simp only [DistPhaseLe] at hK
      simp only [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
        DistributedCircuit.tCount, DistPhase4Slots]
      have h0 := ih hK (Fin.lastCases false h)
      have h1 := ih hK (Fin.lastCases true h)
      omega
  | epr a b next ih =>
      simp only [DistPhaseLe] at hK
      simp only [DistributedStraight.instantiate, DistributedCircuit.realisticTCount,
        DistributedCircuit.tCount, DistPhase4Slots]
      exact ih hK h

theorem SlotOp.emit_phase {K n cur e : Nat} (op : SlotOp n cur)
    (next : DistributedStraight n cur e)
    (hop : ∀ d k t, op.rawGate = .P d k t → k ≤ K) (hnext : DistPhaseLe K next) :
    DistPhaseLe K (op.emit next) ∧
    DistPhase4Slots (op.emit next) =
      (match op.rawGate with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) +
        DistPhase4Slots next := by
  cases op with
  | template tg =>
      simp only [SlotOp.emit, SlotOp.rawGate, DistPhaseLe, DistPhase4Slots] at hop ⊢
      exact ⟨⟨hop, hnext⟩, trivial⟩
  | record i v g =>
      simp only [SlotOp.emit, SlotOp.rawGate, DistPhaseLe, DistPhase4Slots] at hop ⊢
      exact ⟨⟨hop, hnext⟩, trivial⟩

theorem compileSlot_phase {K n cur e : Nat} (topo : DistTopology)
    (op : SlotOp n cur)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e)
    (hop : ∀ d k t, op.rawGate = .P d k t → k ≤ K) (hnext : DistPhaseLe K next) :
    DistPhaseLe K (compileSlot topo op next) ∧
    DistPhase4Slots (compileSlot topo op next) =
      (match op.rawGate with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) +
        DistPhase4Slots next := by
  have hcw1 : ∀ (a₁ a₂ c : Wire) (iop : SlotOp n (cur + 1)) (nxt : DistributedStraight n (cur + 2) e),
      (∀ d k t, iop.rawGate = .P d k t → k ≤ K) → DistPhaseLe K nxt →
      DistPhaseLe K (catWrap1 a₁ a₂ c iop nxt) ∧
      DistPhase4Slots (catWrap1 a₁ a₂ c iop nxt) =
        (match iop.rawGate with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) + DistPhase4Slots nxt := by
    intro a₁ a₂ c iop nxt hiop hnxt
    have h1 := iop.emit_phase
      (.measure a₂ (.gate (.literal (.H c)) (.recordGate (Fin.last (cur + 1)) true (.X c) (.gate (.literal (.H c)) nxt))))
      hiop (by simp only [DistPhaseLe, templateSlotGate]; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), hnxt⟩)
    refine ⟨by simp only [catWrap1, DistPhaseLe, templateSlotGate]; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), h1.1⟩, ?_⟩
    simp only [catWrap1, DistPhase4Slots, templateSlotGate, h1.2]; omega
  have hcw2 : ∀ (a₁ a₂ c₁ b₁ b₂ c₂ : Wire) (iop : SlotOp n (cur + 2)) (nxt : DistributedStraight n (cur + 4) e),
      (∀ d k t, iop.rawGate = .P d k t → k ≤ K) → DistPhaseLe K nxt →
      DistPhaseLe K (catWrap2 a₁ a₂ c₁ b₁ b₂ c₂ iop nxt) ∧
      DistPhase4Slots (catWrap2 a₁ a₂ c₁ b₁ b₂ c₂ iop nxt) =
        (match iop.rawGate with | .P _ k _ => if 4 ≤ k then 1 else 0 | _ => 0) + DistPhase4Slots nxt := by
    intro a₁ a₂ c₁ b₁ b₂ c₂ iop nxt hiop hnxt
    have h1 := iop.emit_phase
      (.measure b₂ (.gate (.literal (.H c₂)) (.recordGate (Fin.last (cur + 2)) true (.X c₂)
        (.gate (.literal (.H c₂)) (.measure a₂ (.gate (.literal (.H c₁))
          (.recordGate (Fin.last (cur + 3)) true (.X c₁) (.gate (.literal (.H c₁)) nxt))))))))
      hiop
      (by simp only [DistPhaseLe, templateSlotGate]; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
        fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), hnxt⟩)
    refine ⟨by simp only [catWrap2, DistPhaseLe, templateSlotGate]; exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), h1.1⟩, ?_⟩
    simp only [catWrap2, DistPhase4Slots, templateSlotGate, h1.2]; omega
  unfold compileSlot
  split
  · rename_i _ hg
    have h1 := op.emit_phase (castStart (by simp [gateExtraMeas, gateEprCost, hg]) next) hop
      ((distPhaseLe_castStart _ _).mpr hnext)
    exact ⟨h1.1, by rw [h1.2, distPhase4Slots_castStart]⟩
  · rename_i _ hg
    have h1 := op.emit_phase (castStart (by simp [gateExtraMeas, gateEprCost, hg]) next) hop
      ((distPhaseLe_castStart _ _).mpr hnext)
    exact ⟨h1.1, by rw [h1.2, distPhase4Slots_castStart]⟩
  · rename_i _ _ _ hg
    have h1 := op.emit_phase (castStart (by simp [gateExtraMeas, gateEprCost, hg]) next) hop
      ((distPhaseLe_castStart _ _).mpr hnext)
    exact ⟨h1.1, by rw [h1.2, distPhase4Slots_castStart]⟩
  · rename_i c t hg
    by_cases hct : topo.owner c = topo.owner t
    · simp only [hct, dite_true]
      have h1 := op.emit_phase (castStart (by simp [gateExtraMeas, gateEprCost, hg, hct]) next) hop
        ((distPhaseLe_castStart _ _).mpr hnext)
      exact ⟨h1.1, by rw [h1.2, distPhase4Slots_castStart]⟩
    · simp only [hct, dite_false]
      have h1 := hcw1 (topo.comm0 (topo.owner c)) (topo.comm0 (topo.owner t)) c
        ((op.shift (by omega : cur ≤ cur + 1)).mapGate (fun _ => .CX (topo.comm0 (topo.owner t)) t))
        (castStart (by simp [gateExtraMeas, gateEprCost, hg, hct]) next)
        (fun d k w h => by rw [SlotOp.rawGate_mapGate] at h; cases h)
        ((distPhaseLe_castStart _ _).mpr hnext)
      refine ⟨h1.1, ?_⟩
      rw [h1.2, SlotOp.rawGate_mapGate, distPhase4Slots_castStart]
      simp [hg]
  · rename_i a b t hg
    by_cases hat : topo.owner a = topo.owner t
    · by_cases hbt : topo.owner b = topo.owner t
      · simp only [hat, hbt, dite_true]
        have h1 := op.emit_phase (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt]) next) hop
          ((distPhaseLe_castStart _ _).mpr hnext)
        exact ⟨h1.1, by rw [h1.2, distPhase4Slots_castStart]⟩
      · simp only [hat, hbt, dite_true, dite_false]
        have h1 := hcw1 (topo.comm0 (topo.owner b)) (topo.comm0 (topo.owner t)) b
          ((op.shift (by omega : cur ≤ cur + 1)).mapGate (fun _ => .CCX a (topo.comm0 (topo.owner t)) t))
          (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt]) next)
          (fun d k w h => by rw [SlotOp.rawGate_mapGate] at h; cases h)
          ((distPhaseLe_castStart _ _).mpr hnext)
        refine ⟨h1.1, ?_⟩
        rw [h1.2, SlotOp.rawGate_mapGate, distPhase4Slots_castStart]
        simp [hg]
    · by_cases hbt : topo.owner b = topo.owner t
      · simp only [hat, hbt, dite_true, dite_false]
        have h1 := hcw1 (topo.comm0 (topo.owner a)) (topo.comm0 (topo.owner t)) a
          ((op.shift (by omega : cur ≤ cur + 1)).mapGate (fun _ => .CCX (topo.comm0 (topo.owner t)) b t))
          (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt]) next)
          (fun d k w h => by rw [SlotOp.rawGate_mapGate] at h; cases h)
          ((distPhaseLe_castStart _ _).mpr hnext)
        refine ⟨h1.1, ?_⟩
        rw [h1.2, SlotOp.rawGate_mapGate, distPhase4Slots_castStart]
        simp [hg]
      · simp only [hat, hbt, dite_false]
        have h1 := hcw2
          (topo.comm0 (topo.owner a)) (topo.comm0 (topo.owner t)) a
          (topo.comm1 (topo.owner b)) (topo.comm1 (topo.owner t)) b
          ((op.shift (by omega : cur ≤ cur + 2)).mapGate (fun _ => .CCX (topo.comm0 (topo.owner t)) (topo.comm1 (topo.owner t)) t))
          (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt]) next)
          (fun d k w h => by rw [SlotOp.rawGate_mapGate] at h; cases h)
          ((distPhaseLe_castStart _ _).mpr hnext)
        refine ⟨h1.1, ?_⟩
        rw [h1.2, SlotOp.rawGate_mapGate, distPhase4Slots_castStart]
        simp [hg]

theorem compileStraight_phase {K n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur)
    (hK : StraightPhaseLe K p) :
    DistPhaseLe K (compileStraight topo p cur idxMap) ∧
    DistPhase4Slots (compileStraight topo p cur idxMap) = StraightPhase4Slots p := by
  induction p generalizing cur with
  | done => simp [compileStraight]
  | gate tg next ih =>
      simp only [StraightPhaseLe] at hK
      have hrec := ih (cur + gateExtraMeas topo (templateSlotGate tg))
        (shiftIdxMap (gateExtraMeas topo (templateSlotGate tg)) idxMap) hK.2
      simp only [compileStraight]
      have h1 := compileSlot_phase (K := K) (e := cur + compiledMeas topo (.gate tg next))
        topo (.template tg)
        ((compileStraight topo next (cur + gateExtraMeas topo (templateSlotGate tg))
          (shiftIdxMap (gateExtraMeas topo (templateSlotGate tg)) idxMap)).castFinish
          (by simp [compiledMeas, Nat.add_assoc]))
        hK.1 ((distPhaseLe_castFinish _ _).mpr hrec.1)
      exact ⟨h1.1, by simpa [SlotOp.rawGate, distPhase4Slots_castFinish, hrec.2] using h1.2⟩
  | recordGate i v g next ih =>
      simp only [StraightPhaseLe] at hK
      have hrec := ih (cur + gateExtraMeas topo g)
        (shiftIdxMap (gateExtraMeas topo g) idxMap) hK.2
      simp only [compileStraight]
      have h1 := compileSlot_phase (K := K) (e := cur + compiledMeas topo (.recordGate i v g next))
        topo (.record (idxMap i) v g)
        ((compileStraight topo next (cur + gateExtraMeas topo g)
          (shiftIdxMap (gateExtraMeas topo g) idxMap)).castFinish
          (by simp [compiledMeas, Nat.add_assoc]))
        hK.1 ((distPhaseLe_castFinish _ _).mpr hrec.1)
      exact ⟨h1.1, by simpa [SlotOp.rawGate, distPhase4Slots_castFinish, hrec.2] using h1.2⟩
  | measure w next ih =>
      simp only [StraightPhaseLe] at hK
      have hrec := ih (cur + 1) (extendIdxMap idxMap) hK
      simp only [compileStraight, DistPhaseLe, DistPhase4Slots, StraightPhase4Slots]
      exact ⟨(distPhaseLe_castFinish _ _).mpr hrec.1, by rw [distPhase4Slots_castFinish, hrec.2]⟩

/-! ## Tight Compositional Cross-QPU Cbit Bounds -/

/-- Target wire of a primitive gate (the wire whose QPU executes the gate after
cat-entangling any remote controls). -/
def gateTarget : Gate → Wire
  | .X t => t | .H t => t | .P _ _ t => t | .CX _ t => t | .CCX _ _ t => t

theorem gateTarget_mem_gateWires (g : Gate) : gateTarget g ∈ gateWires g := by
  cases g <;> simp [gateTarget, gateWires]

/-- QPU owner of each measurement index `0..e-1` in an uncompiled `Straight` program. -/
def straightRecordOwners {n s e : Nat} (topo : DistTopology)
    (owners : Fin s → Fin topo.numQpus) : Straight n s e → (Fin e → Fin topo.numQpus)
  | .done => owners
  | .gate _ next => straightRecordOwners topo owners next
  | .recordGate _ _ _ next => straightRecordOwners topo owners next
  | .measure w next =>
      straightRecordOwners topo (Fin.lastCases (topo.owner w) owners) next

theorem straightRecordOwners_castLE {n s e : Nat} (topo : DistTopology)
    (owners : Fin s → Fin topo.numQpus) (p : Straight n s e) (i : Fin s) :
    straightRecordOwners topo owners p (Fin.castLE p.cursor_mono i) = owners i := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih owners i
  | recordGate _ _ _ _ ih => exact ih owners i
  | measure w next ih =>
    have h := ih (Fin.lastCases (topo.owner w) owners) i.castSucc
    simpa only [Fin.lastCases_castSucc] using h

/-- Cross-QPU classical messages `(recordIdx, dstQpu)` intrinsic to the original
`Straight` program (where each `recordGate` executes on the QPU owning `gateTarget g`). -/
def straightCrossMsgs {n s e : Nat} (topo : DistTopology)
    (owners : Fin s → Fin topo.numQpus) : Straight n s e → List (Nat × Nat)
  | .done => []
  | .gate _ next => straightCrossMsgs topo owners next
  | .recordGate i _ g next =>
      let dq := topo.owner (gateTarget g)
      let rest := straightCrossMsgs topo owners next
      if owners i ≠ dq then (i.val, dq.val) :: rest else rest
  | .measure w next =>
      straightCrossMsgs topo (Fin.lastCases (topo.owner w) owners) next

/-- Number of distinct cross-QPU classical bits intrinsic to `p`. -/
def straightCrossCbits {n s e : Nat} (topo : DistTopology)
    (owners : Fin s → Fin topo.numQpus) (p : Straight n s e) : Nat :=
  (straightCrossMsgs topo owners p).dedup.length

/-- Number of measurements in `p` whose wire is NOT owned by hub QPU `q0`. -/
def nonQpuMeas {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus) :
    Straight n s e → Nat
  | .done => 0
  | .gate _ next => nonQpuMeas topo q0 next
  | .recordGate _ _ _ next => nonQpuMeas topo q0 next
  | .measure w next => (if topo.owner w = q0 then 0 else 1) + nonQpuMeas topo q0 next

/-- All `(recordIdx, dstQpu)` messages in `p` targeting a QPU `dq ≠ q0`. -/
def nonQpuTargetMsgs {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus) :
    Straight n s e → List (Nat × Nat)
  | .done => []
  | .gate _ next => nonQpuTargetMsgs topo q0 next
  | .recordGate i _ g next =>
      let dq := topo.owner (gateTarget g)
      let rest := nonQpuTargetMsgs topo q0 next
      if dq ≠ q0 then (i.val, dq.val) :: rest else rest
  | .measure _ next => nonQpuTargetMsgs topo q0 next

/-- Distinct `(recordIdx, dstQpu)` messages in `p` targeting a QPU `dq ≠ q0`. -/
def nonQpuTargetCbits {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n s e) : Nat :=
  (nonQpuTargetMsgs topo q0 p).dedup.length

/-- Predicate asserting that every measurement in `p` acts on a wire owned by `q0`. -/
def MeasOnQpu (topo : DistTopology) (q0 : Fin topo.numQpus) :
    ∀ {n s e : Nat}, Straight n s e → Prop
  | _, _, _, .done => True
  | _, _, _, .gate _ next => MeasOnQpu topo q0 next
  | _, _, _, .recordGate _ _ _ next => MeasOnQpu topo q0 next
  | _, _, _, .measure w next => topo.owner w = q0 ∧ MeasOnQpu topo q0 next

/-- Predicate asserting that every `recordGate` in `p` has its target wire owned by `q0`. -/
def RecordTargetOnQpu (topo : DistTopology) (q0 : Fin topo.numQpus) :
    ∀ {n s e : Nat}, Straight n s e → Prop
  | _, _, _, .done => True
  | _, _, _, .gate _ next => RecordTargetOnQpu topo q0 next
  | _, _, _, .recordGate _ _ g next =>
      topo.owner (gateTarget g) = q0 ∧ RecordTargetOnQpu topo q0 next
  | _, _, _, .measure _ next => RecordTargetOnQpu topo q0 next

theorem straightRecordOwners_nonQpu_card {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (owners : Fin s → Fin topo.numQpus) (p : Straight n s e) :
    (Finset.univ.filter (fun k : Fin e => straightRecordOwners topo owners p k ≠ q0)).card =
      (Finset.univ.filter (fun i : Fin s => owners i ≠ q0)).card + nonQpuMeas topo q0 p := by
  induction p with
  | done => simp [straightRecordOwners, nonQpuMeas]
  | gate _ _ ih => exact ih owners
  | recordGate _ _ _ _ ih => exact ih owners
  | measure w next ih =>
    simp only [straightRecordOwners, nonQpuMeas]
    rw [ih (Fin.lastCases (topo.owner w) owners)]
    have hstep :
        (Finset.univ.filter (fun i : Fin (_ + 1) => Fin.lastCases (topo.owner w) owners i ≠ q0)).card =
          (Finset.univ.filter (fun i : Fin _ => owners i ≠ q0)).card +
            (if topo.owner w = q0 then 0 else 1) := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
        Fin.lastCases_last]
      by_cases hw : topo.owner w = q0
      · simp [hw]
      · simp [hw]
    omega

theorem straightCrossMsgs_mem_decomp {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (owners : Fin s → Fin topo.numQpus) (p : Straight n s e)
    {k dq : Nat} (hm : (k, dq) ∈ straightCrossMsgs topo owners p) :
    (dq = q0.val ∧ ∃ hk : k < e, straightRecordOwners topo owners p ⟨k, hk⟩ ≠ q0) ∨
      (k, dq) ∈ nonQpuTargetMsgs topo q0 p := by
  induction p with
  | done => simp [straightCrossMsgs] at hm
  | gate _ _ ih => exact ih owners hm
  | measure w _ ih =>
    simp only [straightCrossMsgs] at hm
    exact ih (Fin.lastCases (topo.owner w) owners) hm
  | recordGate i _ g next ih =>
    simp only [straightCrossMsgs] at hm
    simp only [straightRecordOwners, nonQpuTargetMsgs]
    by_cases hne : owners i ≠ topo.owner (gateTarget g)
    · rw [if_pos hne, List.mem_cons] at hm
      rcases hm with heq | hrest
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        by_cases hq0 : topo.owner (gateTarget g) = q0
        · left
          refine ⟨congrArg Fin.val hq0, Nat.lt_of_lt_of_le i.isLt next.cursor_mono, ?_⟩
          have hro := straightRecordOwners_castLE topo owners next i
          change straightRecordOwners topo owners next (Fin.castLE next.cursor_mono i) ≠ q0
          rw [hro, ← hq0]
          exact hne
        · right
          rw [if_pos hq0]
          exact List.mem_cons_self
      · rcases ih owners hrest with h1 | h2
        · exact Or.inl h1
        · right
          split_ifs
          · exact List.mem_cons_of_mem _ h2
          · exact h2
    · rw [if_neg hne] at hm
      rcases ih owners hm with h1 | h2
      · exact Or.inl h1
      · right
        split_ifs
        · exact List.mem_cons_of_mem _ h2
        · exact h2

/-- Hub-QPU decomposition of intrinsic straight-line cross-QPU classical bits:
every cross-QPU message either targets hub `q0` (from a measurement NOT on `q0`,
at most `nonQpuMeas topo q0 p` distinct messages) or targets a non-hub QPU `dq ≠ q0`
(counted by `nonQpuTargetCbits topo q0 p`). -/
theorem straightCrossCbits_le_nonQpu {n e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n 0 e) :
    straightCrossCbits topo Fin.elim0 p ≤
      nonQpuMeas topo q0 p + nonQpuTargetCbits topo q0 p := by
  classical
  let ro := straightRecordOwners topo Fin.elim0 p
  let A : Finset (Nat × Nat) :=
    (Finset.univ.filter (fun k : Fin e => ro k ≠ q0)).map
      ⟨fun k => (k.val, q0.val), fun a b h => Fin.ext (Prod.mk.inj h).1⟩
  let B : Finset (Nat × Nat) := (nonQpuTargetMsgs topo q0 p).toFinset
  have hsub : (straightCrossMsgs topo Fin.elim0 p).toFinset ⊆ A ∪ B := by
    rintro ⟨k, dq⟩ hx
    rw [List.mem_toFinset] at hx
    rcases straightCrossMsgs_mem_decomp topo q0 Fin.elim0 p hx with ⟨rfl, hk, hne⟩ | h2
    · refine Finset.mem_union_left _ (Finset.mem_map.mpr ?_)
      exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h2)
  unfold straightCrossCbits nonQpuTargetCbits
  rw [← List.card_toFinset, ← List.card_toFinset]
  have hcardA : A.card = nonQpuMeas topo q0 p := by
    dsimp only [A, ro]
    rw [Finset.card_map, straightRecordOwners_nonQpu_card]
    simp
  calc (straightCrossMsgs topo Fin.elim0 p).toFinset.card
      ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ = nonQpuMeas topo q0 p + (nonQpuTargetMsgs topo q0 p).toFinset.card := by
          rw [hcardA]

@[simp] theorem nonQpuMeas_done {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus) :
    nonQpuMeas topo q0 (@Straight.done n s) = 0 := rfl

theorem nonQpuMeas_append {n a b c : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n a b) (q : Straight n b c) :
    nonQpuMeas topo q0 (p.append q) = nonQpuMeas topo q0 p + nonQpuMeas topo q0 q := by
  induction p with
  | done => simp [Straight.append, nonQpuMeas]
  | gate _ _ ih => exact ih q
  | recordGate _ _ _ _ ih => exact ih q
  | measure w _ ih =>
    simp only [Straight.append, nonQpuMeas, ih q, Nat.add_assoc]

theorem nonQpuMeas_castFinish {n s e f : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : e = f) (p : Straight n s e) :
    nonQpuMeas topo q0 (h ▸ p) = nonQpuMeas topo q0 p := by
  subst h; rfl

theorem nonQpuMeas_le_cursor {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n s e) :
    nonQpuMeas topo q0 p ≤ e - s := by
  induction p with
  | done => simp [nonQpuMeas]
  | gate _ _ ih => exact ih
  | recordGate _ _ _ _ ih => exact ih
  | measure w next ih =>
    have hm := next.cursor_mono
    simp only [nonQpuMeas]
    split_ifs <;> omega

theorem nonQpuMeas_eq_zero_of_owner {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n s e) (h : MeasOnQpu topo q0 p) :
    nonQpuMeas topo q0 p = 0 := by
  induction p with
  | done => rfl
  | gate _ _ ih => simp only [MeasOnQpu] at h; exact ih h
  | recordGate _ _ _ _ ih => simp only [MeasOnQpu] at h; exact ih h
  | measure w _ ih =>
    simp only [MeasOnQpu] at h
    simp only [nonQpuMeas, h.1, ↓reduceIte, Nat.zero_add]
    exact ih h.2

@[simp] theorem nonQpuTargetMsgs_done {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus) :
    nonQpuTargetMsgs topo q0 (@Straight.done n s) = [] := rfl

@[simp] theorem nonQpuTargetCbits_done {n s : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus) :
    nonQpuTargetCbits topo q0 (@Straight.done n s) = 0 := rfl

theorem nonQpuTargetMsgs_append {n a b c : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n a b) (q : Straight n b c) :
    nonQpuTargetMsgs topo q0 (p.append q) =
      nonQpuTargetMsgs topo q0 p ++ nonQpuTargetMsgs topo q0 q := by
  induction p with
  | done => rfl
  | gate _ _ ih => exact ih q
  | measure _ _ ih => exact ih q
  | recordGate i _ g _ ih =>
    simp only [Straight.append, nonQpuTargetMsgs, ih q]
    split_ifs <;> rfl

theorem nonQpuTargetCbits_append_le {n a b c : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n a b) (q : Straight n b c) :
    nonQpuTargetCbits topo q0 (p.append q) ≤
      nonQpuTargetCbits topo q0 p + nonQpuTargetCbits topo q0 q := by
  classical
  unfold nonQpuTargetCbits
  rw [nonQpuTargetMsgs_append, ← List.card_toFinset, ← List.card_toFinset, ← List.card_toFinset,
    List.toFinset_append]
  exact Finset.card_union_le _ _

theorem nonQpuTargetMsgs_castFinish {n s e f : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : e = f) (p : Straight n s e) :
    nonQpuTargetMsgs topo q0 (h ▸ p) = nonQpuTargetMsgs topo q0 p := by
  subst h; rfl

theorem nonQpuTargetCbits_castFinish {n s e f : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (h : e = f) (p : Straight n s e) :
    nonQpuTargetCbits topo q0 (h ▸ p) = nonQpuTargetCbits topo q0 p := by
  subst h; rfl

theorem nonQpuTargetMsgs_length_le_gateSlots {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n s e) :
    (nonQpuTargetMsgs topo q0 p).length ≤ p.gateSlots := by
  induction p with
  | done => simp [nonQpuTargetMsgs, Straight.gateSlots]
  | gate _ _ ih => simp only [nonQpuTargetMsgs, Straight.gateSlots]; omega
  | recordGate _ _ _ _ ih =>
    simp only [nonQpuTargetMsgs, Straight.gateSlots]
    split_ifs
    · simp only [List.length_cons]; omega
    · omega
  | measure _ _ ih => exact ih

theorem nonQpuTargetCbits_le_gateSlots {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n s e) :
    nonQpuTargetCbits topo q0 p ≤ p.gateSlots :=
  ((List.dedup_sublist _).length_le).trans (nonQpuTargetMsgs_length_le_gateSlots topo q0 p)

theorem nonQpuTargetMsgs_eq_nil_of_owner {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n s e) (h : RecordTargetOnQpu topo q0 p) :
    nonQpuTargetMsgs topo q0 p = [] := by
  induction p with
  | done => rfl
  | gate _ _ ih => simp only [RecordTargetOnQpu] at h; exact ih h
  | measure _ _ ih => simp only [RecordTargetOnQpu] at h; exact ih h
  | recordGate _ _ _ _ ih =>
    simp only [RecordTargetOnQpu] at h
    simp only [nonQpuTargetMsgs, h.1, ne_eq, not_true_eq_false, ↓reduceIte]
    exact ih h.2

theorem nonQpuTargetCbits_eq_zero_of_owner {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n s e) (h : RecordTargetOnQpu topo q0 p) :
    nonQpuTargetCbits topo q0 p = 0 := by
  simp [nonQpuTargetCbits, nonQpuTargetMsgs_eq_nil_of_owner topo q0 p h]

theorem nonQpuTargetCbits_eq_zero_of_onQpu {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n s e) (h : StraightOnQpu topo q0 p) :
    nonQpuTargetCbits topo q0 p = 0 := by
  apply nonQpuTargetCbits_eq_zero_of_owner
  induction p with
  | done => unfold RecordTargetOnQpu; trivial
  | gate _ _ ih => simp only [StraightOnQpu] at h; simp only [RecordTargetOnQpu]; exact ih h.2
  | measure _ _ ih => simp only [StraightOnQpu] at h; simp only [RecordTargetOnQpu]; exact ih h
  | recordGate _ _ g _ ih =>
    simp only [StraightOnQpu] at h
    simp only [RecordTargetOnQpu]
    exact ⟨h.1 (gateTarget g) (gateTarget_mem_gateWires g), ih h.2⟩

theorem nonQpuTargetMsgs_mem_spec {n s e : Nat} (topo : DistTopology) (q0 : Fin topo.numQpus)
    (p : Straight n s e) {k dq : Nat} (hm : (k, dq) ∈ nonQpuTargetMsgs topo q0 p) :
    k < e ∧ dq < topo.numQpus ∧ dq ≠ q0.val := by
  induction p with
  | done => simp [nonQpuTargetMsgs] at hm
  | gate _ _ ih => exact ih hm
  | measure _ _ ih => exact ih hm
  | recordGate i _ g next ih =>
    simp only [nonQpuTargetMsgs] at hm
    by_cases hne : topo.owner (gateTarget g) ≠ q0
    · rw [if_pos hne, List.mem_cons] at hm
      rcases hm with heq | hrest
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨Nat.lt_of_lt_of_le i.isLt next.cursor_mono, (topo.owner (gateTarget g)).isLt,
          fun h => hne (Fin.ext h)⟩
      · exact ih hrest
    · rw [if_neg hne] at hm
      exact ih hm

theorem nonQpuTargetCbits_le_of_subset {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n s e) (S : Finset (Nat × Nat))
    (hS : ∀ x ∈ nonQpuTargetMsgs topo q0 p, x ∈ S) :
    nonQpuTargetCbits topo q0 p ≤ S.card := by
  classical
  unfold nonQpuTargetCbits
  rw [← List.card_toFinset]
  exact Finset.card_le_card (fun x hx => hS x (List.mem_toFinset.mp hx))

theorem nonQpuTargetCbits_le_of_recordSubset {n s e : Nat} (topo : DistTopology)
    (q0 : Fin topo.numQpus) (p : Straight n s e) (R : Finset Nat)
    (hR : ∀ k dq, (k, dq) ∈ nonQpuTargetMsgs topo q0 p → k ∈ R) :
    nonQpuTargetCbits topo q0 p ≤ R.card * (topo.numQpus - 1) := by
  classical
  let D : Finset Nat :=
    ((Finset.univ : Finset (Fin topo.numQpus)).erase q0).map ⟨Fin.val, Fin.val_injective⟩
  have hsub : ∀ x ∈ nonQpuTargetMsgs topo q0 p, x ∈ R ×ˢ D := by
    rintro ⟨k, dq⟩ hm
    obtain ⟨_, hdq_lt, hdq_ne⟩ := nonQpuTargetMsgs_mem_spec topo q0 p hm
    refine Finset.mem_product.mpr ⟨hR k dq hm, Finset.mem_map.mpr ?_⟩
    exact ⟨⟨dq, hdq_lt⟩, Finset.mem_erase.mpr ⟨fun h => hdq_ne (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩
  refine (nonQpuTargetCbits_le_of_subset topo q0 p (R ×ˢ D) hsub).trans ?_
  rw [Finset.card_product]
  have hD : D.card = topo.numQpus - 1 := by
    dsimp only [D]
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [hD]

theorem castStart_recordOwners {n s₁ s₂ e : Nat} (qpus : QpuLayout) (h : s₁ = s₂)
    (measOwners : Fin s₂ → Option Nat) (p : DistributedStraight n s₁ e) :
    (castStart h p).recordOwners qpus measOwners =
      p.recordOwners qpus (fun i => measOwners ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem castStart_crossQpuMsgs {n s₁ s₂ e : Nat} (qpus : QpuLayout) (h : s₁ = s₂)
    (measOwners : Fin s₂ → Option Nat) (p : DistributedStraight n s₁ e) :
    (castStart h p).crossQpuMsgs qpus measOwners =
      p.crossQpuMsgs qpus (fun i => measOwners ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem compiledIdxMap_castLE {n s e : Nat} (topo : DistTopology) (p : Straight n s e)
    (cur : Nat) (idxMap : Fin s → Fin cur) (i : Fin s) :
    (compiledIdxMap topo p cur idxMap (Fin.castLE p.cursor_mono i)).val = (idxMap i).val := by
  induction p generalizing cur with
  | done => rfl
  | gate tg next ih =>
    simp only [compiledIdxMap, Fin.val_cast]
    exact ih (cur + gateExtraMeas topo (templateSlotGate tg))
      (shiftIdxMap (gateExtraMeas topo (templateSlotGate tg)) idxMap) i
  | recordGate _ _ g next ih =>
    simp only [compiledIdxMap, Fin.val_cast]
    exact ih (cur + gateExtraMeas topo g)
      (shiftIdxMap (gateExtraMeas topo g) idxMap) i
  | measure w next ih =>
    simp only [compiledIdxMap, Fin.val_cast]
    have h := ih (cur + 1) (extendIdxMap idxMap) i.castSucc
    simpa [extendIdxMap] using h

/-- Remap a `(recordIdx, dstQpu)` message through an index map `f : Fin e → Fin m`. -/
def mapMsg {e m : Nat} (f : Fin e → Fin m) (x : Nat × Nat) : Nat × Nat :=
  if h : x.1 < e then ((f ⟨x.1, h⟩).val, x.2) else x

theorem recordGate_crossQpuMsgs_decomp {n s e : Nat} (qpus : QpuLayout)
    (measOwners : Fin s → Option Nat) (i : Fin s) (v : Bool) (g : Gate)
    (next : DistributedStraight n s e) :
    ∃ W : Finset (Nat × Nat), W.card ≤ 1 ∧
      ∀ x ∈ (DistributedStraight.recordGate i v g next).crossQpuMsgs qpus measOwners,
        x ∈ W ∨ x ∈ next.crossQpuMsgs qpus measOwners := by
  classical
  simp only [DistributedStraight.crossQpuMsgs]
  cases hmo : measOwners i with
  | none => exact ⟨∅, by simp, fun x hx => Or.inr hx⟩
  | some sq =>
    cases hgo : gateOwner? qpus g with
    | none => exact ⟨∅, by simp, fun x hx => Or.inr hx⟩
    | some dq =>
      by_cases hne : sq ≠ dq
      · refine ⟨{(i.val, dq)}, by simp, fun x hx => ?_⟩
        simp only [if_pos hne, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact Or.inl (Finset.mem_singleton_self _)
        · exact Or.inr hrest
      · exact ⟨∅, by simp, fun x hx => by simp only [if_neg hne] at hx; exact Or.inr hx⟩

theorem SlotOp.emit_crossQpuMsgs {n cur e : Nat} (qpus : QpuLayout)
    (measOwners : Fin cur → Option Nat) (op : SlotOp n cur)
    (next : DistributedStraight n cur e) :
    (op.emit next).crossQpuMsgs qpus measOwners =
      (op.emit .done).crossQpuMsgs qpus measOwners ++ next.crossQpuMsgs qpus measOwners := by
  cases op with
  | template tg => rfl
  | record i v g =>
    simp only [SlotOp.emit, DistributedStraight.crossQpuMsgs]
    cases measOwners i <;> cases gateOwner? qpus g <;> simp
    split_ifs <;> rfl

private theorem catWrap1_crossQpuMsgs_decomp {n cur e : Nat} (qpus : QpuLayout)
    (a₁ a₂ c : Wire) (innerOp : SlotOp n (cur + 1))
    (next : DistributedStraight n (cur + 2) e)
    (measOwners : Fin cur → Option Nat) :
    let mo1 := Fin.lastCases (wireOwner? qpus a₁) measOwners
    let mo2 := Fin.lastCases (wireOwner? qpus a₂) mo1
    ∃ W : Finset (Nat × Nat), W.card ≤ 2 ∧
      ∀ x ∈ (catWrap1 a₁ a₂ c innerOp next).crossQpuMsgs qpus measOwners,
        x ∈ W ∨
        x ∈ (innerOp.emit .done).crossQpuMsgs qpus mo1 ∨
        x ∈ next.crossQpuMsgs qpus mo2 := by
  classical
  dsimp only
  set mo1 : Fin (cur + 1) → Option Nat := Fin.lastCases (wireOwner? qpus a₁) measOwners
  set mo2 : Fin (cur + 2) → Option Nat := Fin.lastCases (wireOwner? qpus a₂) mo1
  obtain ⟨W1, hW1, h1⟩ := recordGate_crossQpuMsgs_decomp qpus mo1 (Fin.last cur) true (.X a₂)
    (innerOp.emit (.measure a₂ (.gate (.literal (.H c))
      (.recordGate (Fin.last (cur + 1)) true (.X c) (.gate (.literal (.H c)) next)))))
  obtain ⟨W2, hW2, h2⟩ := recordGate_crossQpuMsgs_decomp qpus mo2 (Fin.last (cur + 1)) true (.X c)
    (.gate (.literal (.H c)) next)
  refine ⟨W1 ∪ W2, (Finset.card_union_le W1 W2).trans (by omega), fun x hx => ?_⟩
  simp only [catWrap1, DistributedStraight.crossQpuMsgs] at hx
  rcases h1 x hx with hx1 | hx1
  · exact Or.inl (Finset.mem_union_left _ hx1)
  · rw [SlotOp.emit_crossQpuMsgs, List.mem_append] at hx1
    rcases hx1 with hinner | htail
    · exact Or.inr (Or.inl hinner)
    · simp only [DistributedStraight.crossQpuMsgs] at htail
      rcases h2 x htail with hx2 | hx2
      · exact Or.inl (Finset.mem_union_right _ hx2)
      · exact Or.inr (Or.inr hx2)

private theorem catWrap2_crossQpuMsgs_decomp {n cur e : Nat} (qpus : QpuLayout)
    (a₁ a₂ c₁ b₁ b₂ c₂ : Wire) (innerOp : SlotOp n (cur + 2))
    (next : DistributedStraight n (cur + 4) e)
    (measOwners : Fin cur → Option Nat) :
    let mo1 := Fin.lastCases (wireOwner? qpus a₁) measOwners
    let mo2 := Fin.lastCases (wireOwner? qpus b₁) mo1
    let mo3 := Fin.lastCases (wireOwner? qpus b₂) mo2
    let mo4 := Fin.lastCases (wireOwner? qpus a₂) mo3
    ∃ W : Finset (Nat × Nat), W.card ≤ 4 ∧
      ∀ x ∈ (catWrap2 a₁ a₂ c₁ b₁ b₂ c₂ innerOp next).crossQpuMsgs qpus measOwners,
        x ∈ W ∨
        x ∈ (innerOp.emit .done).crossQpuMsgs qpus mo2 ∨
        x ∈ next.crossQpuMsgs qpus mo4 := by
  classical
  dsimp only
  set mo1 : Fin (cur + 1) → Option Nat := Fin.lastCases (wireOwner? qpus a₁) measOwners
  set mo2 : Fin (cur + 2) → Option Nat := Fin.lastCases (wireOwner? qpus b₁) mo1
  set mo3 : Fin (cur + 3) → Option Nat := Fin.lastCases (wireOwner? qpus b₂) mo2
  set mo4 : Fin (cur + 4) → Option Nat := Fin.lastCases (wireOwner? qpus a₂) mo3
  set tail4 : DistributedStraight n (cur + 4) e := .gate (.literal (.H c₁)) next
  set tail3 : DistributedStraight n (cur + 3) e :=
    .gate (.literal (.H c₂)) (.measure a₂ (.gate (.literal (.H c₁))
      (.recordGate (Fin.last (cur + 3)) true (.X c₁) tail4)))
  set tail2 : DistributedStraight n (cur + 2) e :=
    innerOp.emit (.measure b₂ (.gate (.literal (.H c₂))
      (.recordGate (Fin.last (cur + 2)) true (.X c₂) tail3)))
  set tail1 : DistributedStraight n (cur + 1) e :=
    .epr b₁ b₂ (.gate (.literal (.CX c₂ b₁)) (.gate (.literal (.H b₁))
      (.measure b₁ (.recordGate (Fin.last (cur + 1)) true (.X b₂) tail2))))
  obtain ⟨W1, hW1, h1⟩ := recordGate_crossQpuMsgs_decomp qpus mo1 (Fin.last cur) true (.X a₂) tail1
  obtain ⟨W2, hW2, h2⟩ := recordGate_crossQpuMsgs_decomp qpus mo2 (Fin.last (cur + 1)) true (.X b₂) tail2
  obtain ⟨W3, hW3, h3⟩ := recordGate_crossQpuMsgs_decomp qpus mo3 (Fin.last (cur + 2)) true (.X c₂) tail3
  obtain ⟨W4, hW4, h4⟩ := recordGate_crossQpuMsgs_decomp qpus mo4 (Fin.last (cur + 3)) true (.X c₁) tail4
  refine ⟨(W1 ∪ W2) ∪ (W3 ∪ W4), ?_, fun x hx => ?_⟩
  · have hc12 := Finset.card_union_le W1 W2
    have hc34 := Finset.card_union_le W3 W4
    have hc := Finset.card_union_le (W1 ∪ W2) (W3 ∪ W4)
    omega
  · simp only [catWrap2, DistributedStraight.crossQpuMsgs] at hx
    rcases h1 x hx with hx1 | hx1
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hx1))
    · simp only [tail1, DistributedStraight.crossQpuMsgs] at hx1
      rcases h2 x hx1 with hx2 | hx2
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hx2))
      · dsimp only [tail2] at hx2
        rw [SlotOp.emit_crossQpuMsgs, List.mem_append] at hx2
        rcases hx2 with hinner | htail
        · exact Or.inr (Or.inl hinner)
        · simp only [DistributedStraight.crossQpuMsgs] at htail
          rcases h3 x htail with hx3 | hx3
          · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_left _ hx3))
          · simp only [tail3, DistributedStraight.crossQpuMsgs] at hx3
            rcases h4 x hx3 with hx4 | hx4
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_union_right _ hx4))
            · simp only [tail4, DistributedStraight.crossQpuMsgs] at hx4
              exact Or.inr (Or.inr hx4)

private theorem innerOp_record_mem_spec {n cur cur' : Nat} (topo : DistTopology)
    (op : SlotOp n cur) (hle : cur ≤ cur') (g' : Gate)
    (mo : Fin cur' → Option Nat) (measOwners : Fin cur → Option Nat)
    (hmo : ∀ j : Fin cur, mo ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ = measOwners j)
    (hgo : gateOwner? topo.layout g' = some (topo.owner (gateTarget op.rawGate)).val)
    {x : Nat × Nat}
    (hx : x ∈ (((op.shift hle).mapGate (fun _ => g')).emit .done).crossQpuMsgs topo.layout mo) :
    ∃ idx v g, op = .record idx v g ∧
      measOwners idx ≠ some (topo.owner (gateTarget g)).val ∧
      (measOwners idx).isSome ∧
      x = (idx.val, (topo.owner (gateTarget g)).val) := by
  cases op with
  | template tg =>
    cases tg <;> simp [SlotOp.shift, SlotOp.mapGate, SlotOp.emit, DistributedStraight.crossQpuMsgs] at hx
  | record idx v g =>
    simp only [SlotOp.shift, SlotOp.mapGate, SlotOp.emit, SlotOp.rawGate,
      DistributedStraight.crossQpuMsgs, hmo idx, hgo] at hx
    cases hmi : measOwners idx with
    | none => rw [hmi] at hx; simp at hx
    | some sq =>
      rw [hmi] at hx
      dsimp only at hx
      by_cases hne : sq ≠ (topo.owner (gateTarget g)).val
      · rw [if_pos hne, List.mem_singleton] at hx
        exact ⟨idx, v, g, rfl, fun h => hne (Option.some.inj (hmi.symm.trans h)), by rw [hmi]; rfl, hx⟩
      · rw [if_neg hne] at hx; simp at hx

private theorem directOp_record_mem_spec {n cur : Nat} (topo : DistTopology)
    (op : SlotOp n cur) (measOwners : Fin cur → Option Nat)
    (hgo : gateOwner? topo.layout op.rawGate = some (topo.owner (gateTarget op.rawGate)).val)
    {x : Nat × Nat}
    (hx : x ∈ (op.emit .done).crossQpuMsgs topo.layout measOwners) :
    ∃ idx v g, op = .record idx v g ∧
      measOwners idx ≠ some (topo.owner (gateTarget g)).val ∧
      (measOwners idx).isSome ∧
      x = (idx.val, (topo.owner (gateTarget g)).val) := by
  cases op with
  | template tg =>
    simp [SlotOp.emit, DistributedStraight.crossQpuMsgs] at hx
  | record idx v g =>
    simp only [SlotOp.rawGate] at hgo
    simp only [SlotOp.emit, DistributedStraight.crossQpuMsgs, hgo] at hx
    cases hmi : measOwners idx with
    | none => rw [hmi] at hx; simp at hx
    | some sq =>
      rw [hmi] at hx
      dsimp only at hx
      by_cases hne : sq ≠ (topo.owner (gateTarget g)).val
      · rw [if_pos hne, List.mem_singleton] at hx
        exact ⟨idx, v, g, rfl, fun h => hne (Option.some.inj (hmi.symm.trans h)), by rw [hmi]; rfl, hx⟩
      · rw [if_neg hne] at hx; simp at hx

theorem compileSlot_crossQpuMsgs_decomp {n cur e : Nat} (topo : DistTopology)
    (op : SlotOp n cur)
    (hunder : ∀ w ∈ gateWires op.rawGate, w < topo.dataLimit)
    (next : DistributedStraight n (cur + gateExtraMeas topo op.rawGate) e)
    (measOwners : Fin cur → Option Nat) :
    ∃ (W : Finset (Nat × Nat)) (mo' : Fin (cur + gateExtraMeas topo op.rawGate) → Option Nat),
      W.card ≤ 2 * gateEprCost topo op.rawGate ∧
      (∀ j : Fin cur, mo' ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ = measOwners j) ∧
      ∀ x ∈ (compileSlot topo op next).crossQpuMsgs topo.layout measOwners,
        x ∈ W ∨
        (∃ idx v g, op = .record idx v g ∧
          measOwners idx ≠ some (topo.owner (gateTarget g)).val ∧
          (measOwners idx).isSome ∧
          x = (idx.val, (topo.owner (gateTarget g)).val)) ∨
        x ∈ next.crossQpuMsgs topo.layout mo' := by
  unfold compileSlot
  split
  · rename_i t hg
    have ht : t < topo.dataLimit := hunder t (by simp [hg, gateWires])
    have hgo : gateOwner? topo.layout op.rawGate = some (topo.owner (gateTarget op.rawGate)).val := by
      rw [hg]; exact topo.wireOwner?_data ht
    have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg]
    refine ⟨∅, fun j => measOwners ⟨j.val, by omega⟩, by simp [gateEprCost, hg],
      fun j => rfl, fun x hx => ?_⟩
    rw [SlotOp.emit_crossQpuMsgs, List.mem_append, castStart_crossQpuMsgs] at hx
    rcases hx with h1 | h2
    · exact Or.inr (Or.inl (directOp_record_mem_spec topo op measOwners hgo h1))
    · exact Or.inr (Or.inr h2)
  · rename_i t hg
    have ht : t < topo.dataLimit := hunder t (by simp [hg, gateWires])
    have hgo : gateOwner? topo.layout op.rawGate = some (topo.owner (gateTarget op.rawGate)).val := by
      rw [hg]; exact topo.wireOwner?_data ht
    have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg]
    refine ⟨∅, fun j => measOwners ⟨j.val, by omega⟩, by simp [gateEprCost, hg],
      fun j => rfl, fun x hx => ?_⟩
    rw [SlotOp.emit_crossQpuMsgs, List.mem_append, castStart_crossQpuMsgs] at hx
    rcases hx with h1 | h2
    · exact Or.inr (Or.inl (directOp_record_mem_spec topo op measOwners hgo h1))
    · exact Or.inr (Or.inr h2)
  · rename_i dir k t hg
    have ht : t < topo.dataLimit := hunder t (by simp [hg, gateWires])
    have hgo : gateOwner? topo.layout op.rawGate = some (topo.owner (gateTarget op.rawGate)).val := by
      rw [hg]; exact topo.wireOwner?_data ht
    have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg]
    refine ⟨∅, fun j => measOwners ⟨j.val, by omega⟩, by simp [gateEprCost, hg],
      fun j => rfl, fun x hx => ?_⟩
    rw [SlotOp.emit_crossQpuMsgs, List.mem_append, castStart_crossQpuMsgs] at hx
    rcases hx with h1 | h2
    · exact Or.inr (Or.inl (directOp_record_mem_spec topo op measOwners hgo h1))
    · exact Or.inr (Or.inr h2)
  · rename_i c t hg
    have hc : c < topo.dataLimit := hunder c (by simp [hg, gateWires])
    split_ifs with hct
    · have hgo : gateOwner? topo.layout op.rawGate = some (topo.owner (gateTarget op.rawGate)).val := by
        rw [hg]; simp only [gateTarget]; change wireOwner? topo.layout c = _; rw [topo.wireOwner?_data hc, hct]
      have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg, hct]
      refine ⟨∅, fun j => measOwners ⟨j.val, by omega⟩, by simp [gateEprCost, hg, hct],
        fun j => rfl, fun x hx => ?_⟩
      rw [SlotOp.emit_crossQpuMsgs, List.mem_append, castStart_crossQpuMsgs] at hx
      rcases hx with h1 | h2
      · exact Or.inr (Or.inl (directOp_record_mem_spec topo op measOwners hgo h1))
      · exact Or.inr (Or.inr h2)
    · have h2 : gateExtraMeas topo op.rawGate = 2 := by simp [gateExtraMeas, gateEprCost, hg, hct]
      obtain ⟨W, hW, hcw⟩ := catWrap1_crossQpuMsgs_decomp topo.layout
        (topo.comm0 (topo.owner c)) (topo.comm0 (topo.owner t)) c
        ((op.shift (Nat.le_succ cur)).mapGate (fun _ => .CX (topo.comm0 (topo.owner t)) t))
        (castStart (by simp [gateExtraMeas, gateEprCost, hg, hct]) next) measOwners
      set mo1 : Fin (cur + 1) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm0 (topo.owner c))) measOwners
      set mo2 : Fin (cur + 2) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm0 (topo.owner t))) mo1
      refine ⟨W, fun j => mo2 ⟨j.val, by omega⟩, by simp [gateEprCost, hg, hct]; exact hW,
        fun j => by
          change mo2 j.castSucc.castSucc = measOwners j
          simp only [mo2, mo1, Fin.lastCases_castSucc],
        fun x hx => ?_⟩
      rcases hcw x hx with hxW | hxIn | hxNext
      · exact Or.inl hxW
      · refine Or.inr (Or.inl (innerOp_record_mem_spec topo op (Nat.le_succ cur)
          (.CX (topo.comm0 (topo.owner t)) t) mo1 measOwners
          (fun j => Fin.lastCases_castSucc j) ?_ hxIn))
        rw [hg]; exact topo.wireOwner?_comm0 (topo.owner t)
      · rw [castStart_crossQpuMsgs] at hxNext
        exact Or.inr (Or.inr hxNext)
  · rename_i a b t hg
    have ha : a < topo.dataLimit := hunder a (by simp [hg, gateWires])
    split_ifs with hat hbt1 hbt2
    · have hgo : gateOwner? topo.layout op.rawGate = some (topo.owner (gateTarget op.rawGate)).val := by
        rw [hg]; simp only [gateTarget]; change wireOwner? topo.layout a = _; rw [topo.wireOwner?_data ha, hat]
      have h0 : gateExtraMeas topo op.rawGate = 0 := by simp [gateExtraMeas, gateEprCost, hg, hat, hbt1]
      refine ⟨∅, fun j => measOwners ⟨j.val, by omega⟩, by simp [gateEprCost, hg, hat, hbt1],
        fun j => rfl, fun x hx => ?_⟩
      rw [SlotOp.emit_crossQpuMsgs, List.mem_append, castStart_crossQpuMsgs] at hx
      rcases hx with h1 | h2
      · exact Or.inr (Or.inl (directOp_record_mem_spec topo op measOwners hgo h1))
      · exact Or.inr (Or.inr h2)
    · have h2 : gateExtraMeas topo op.rawGate = 2 := by simp [gateExtraMeas, gateEprCost, hg, hat, hbt1]
      obtain ⟨W, hW, hcw⟩ := catWrap1_crossQpuMsgs_decomp topo.layout
        (topo.comm0 (topo.owner b)) (topo.comm0 (topo.owner t)) b
        ((op.shift (Nat.le_succ cur)).mapGate (fun _ => .CCX a (topo.comm0 (topo.owner t)) t))
        (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt1]) next) measOwners
      set mo1 : Fin (cur + 1) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm0 (topo.owner b))) measOwners
      set mo2 : Fin (cur + 2) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm0 (topo.owner t))) mo1
      refine ⟨W, fun j => mo2 ⟨j.val, by omega⟩, by simp [gateEprCost, hg, hat, hbt1]; exact hW,
        fun j => by
          change mo2 j.castSucc.castSucc = measOwners j
          simp only [mo2, mo1, Fin.lastCases_castSucc],
        fun x hx => ?_⟩
      rcases hcw x hx with hxW | hxIn | hxNext
      · exact Or.inl hxW
      · refine Or.inr (Or.inl (innerOp_record_mem_spec topo op (Nat.le_succ cur)
          (.CCX a (topo.comm0 (topo.owner t)) t) mo1 measOwners
          (fun j => Fin.lastCases_castSucc j) ?_ hxIn))
        rw [hg]; simp only [gateTarget]; change wireOwner? topo.layout a = _
        rw [topo.wireOwner?_data ha, hat]
      · rw [castStart_crossQpuMsgs] at hxNext
        exact Or.inr (Or.inr hxNext)
    · have h2 : gateExtraMeas topo op.rawGate = 2 := by simp [gateExtraMeas, gateEprCost, hg, hat, hbt2]
      obtain ⟨W, hW, hcw⟩ := catWrap1_crossQpuMsgs_decomp topo.layout
        (topo.comm0 (topo.owner a)) (topo.comm0 (topo.owner t)) a
        ((op.shift (Nat.le_succ cur)).mapGate (fun _ => .CCX (topo.comm0 (topo.owner t)) b t))
        (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt2]) next) measOwners
      set mo1 : Fin (cur + 1) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm0 (topo.owner a))) measOwners
      set mo2 : Fin (cur + 2) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm0 (topo.owner t))) mo1
      refine ⟨W, fun j => mo2 ⟨j.val, by omega⟩, by simp [gateEprCost, hg, hat, hbt2]; exact hW,
        fun j => by
          change mo2 j.castSucc.castSucc = measOwners j
          simp only [mo2, mo1, Fin.lastCases_castSucc],
        fun x hx => ?_⟩
      rcases hcw x hx with hxW | hxIn | hxNext
      · exact Or.inl hxW
      · refine Or.inr (Or.inl (innerOp_record_mem_spec topo op (Nat.le_succ cur)
          (.CCX (topo.comm0 (topo.owner t)) b t) mo1 measOwners
          (fun j => Fin.lastCases_castSucc j) ?_ hxIn))
        rw [hg]; exact topo.wireOwner?_comm0 (topo.owner t)
      · rw [castStart_crossQpuMsgs] at hxNext
        exact Or.inr (Or.inr hxNext)
    · have h4 : gateExtraMeas topo op.rawGate = 4 := by simp [gateExtraMeas, gateEprCost, hg, hat, hbt2]
      obtain ⟨W, hW, hcw⟩ := catWrap2_crossQpuMsgs_decomp topo.layout
        (topo.comm0 (topo.owner a)) (topo.comm0 (topo.owner t)) a
        (topo.comm1 (topo.owner b)) (topo.comm1 (topo.owner t)) b
        ((op.shift (by omega : cur ≤ cur + 2)).mapGate
          (fun _ => .CCX (topo.comm0 (topo.owner t)) (topo.comm1 (topo.owner t)) t))
        (castStart (by simp [gateExtraMeas, gateEprCost, hg, hat, hbt2]) next) measOwners
      set mo1 : Fin (cur + 1) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm0 (topo.owner a))) measOwners
      set mo2 : Fin (cur + 2) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm1 (topo.owner b))) mo1
      set mo3 : Fin (cur + 3) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm1 (topo.owner t))) mo2
      set mo4 : Fin (cur + 4) → Option Nat :=
        Fin.lastCases (wireOwner? topo.layout (topo.comm0 (topo.owner t))) mo3
      refine ⟨W, fun j => mo4 ⟨j.val, by omega⟩, by simp [gateEprCost, hg, hat, hbt2]; exact hW,
        fun j => by
          change mo4 j.castSucc.castSucc.castSucc.castSucc = measOwners j
          simp only [mo4, mo3, mo2, mo1, Fin.lastCases_castSucc],
        fun x hx => ?_⟩
      rcases hcw x hx with hxW | hxIn | hxNext
      · exact Or.inl hxW
      · refine Or.inr (Or.inl (innerOp_record_mem_spec topo op (by omega : cur ≤ cur + 2)
          (.CCX (topo.comm0 (topo.owner t)) (topo.comm1 (topo.owner t)) t) mo2 measOwners
          (fun j => by
            change mo2 j.castSucc.castSucc = measOwners j
            simp only [mo2, mo1, Fin.lastCases_castSucc])
          ?_ hxIn))
        rw [hg]; exact topo.wireOwner?_comm0 (topo.owner t)
      · rw [castStart_crossQpuMsgs] at hxNext
        exact Or.inr (Or.inr hxNext)

theorem compileStraight_crossQpuMsgs_decomp {n s e : Nat} (topo : DistTopology)
    (p : Straight n s e) (cur : Nat) (idxMap : Fin s → Fin cur)
    (origOwners : Fin s → Fin topo.numQpus)
    (measOwners : Fin cur → Option Nat)
    (hmo : ∀ i : Fin s, measOwners (idxMap i) = some (origOwners i).val)
    (hunder : StraightUnder topo.dataLimit p) :
    ∃ W : Finset (Nat × Nat),
      W.card ≤ 2 * compiledEpr topo p ∧
      ∀ x ∈ (compileStraight topo p cur idxMap).crossQpuMsgs topo.layout measOwners,
        x ∈ W ∨
        x ∈ (straightCrossMsgs topo origOwners p).toFinset.image
              (mapMsg (compiledIdxMap topo p cur idxMap)) := by
  classical
  induction p generalizing cur with
  | done =>
    exact ⟨∅, by simp [compiledEpr], fun x hx => by simp [compileStraight, DistributedStraight.crossQpuMsgs] at hx⟩
  | gate tg next ih =>
    simp only [StraightUnder] at hunder
    set k := gateExtraMeas topo (templateSlotGate tg)
    obtain ⟨W1, mo', hW1, hmo', hslot⟩ := compileSlot_crossQpuMsgs_decomp
      (e := cur + compiledMeas topo (.gate tg next)) topo
      (.template tg) hunder.1
      ((compileStraight topo next (cur + k) (shiftIdxMap k idxMap)).castFinish
        (by simp [compiledMeas, k, Nat.add_assoc]))
      measOwners
    have hmo_next : ∀ i : Fin _, mo' (shiftIdxMap k idxMap i) = some (origOwners i).val := by
      intro i; rw [shiftIdxMap, hmo' (idxMap i), hmo i]
    obtain ⟨W2, hW2, hrec⟩ := ih (cur + k) (shiftIdxMap k idxMap) origOwners mo' hmo_next hunder.2
    have hmap : mapMsg (compiledIdxMap topo (.gate tg next) cur idxMap) =
        mapMsg (compiledIdxMap topo next (cur + k) (shiftIdxMap k idxMap)) := by
      funext x; simp [mapMsg, compiledIdxMap, k]
    refine ⟨W1 ∪ W2, (Finset.card_union_le W1 W2).trans (by
      simp only [compiledEpr, SlotOp.rawGate] at hW1 ⊢; omega), fun x hx => ?_⟩
    simp only [compileStraight] at hx
    rcases hslot x hx with hxW1 | ⟨_, _, _, hcontra, _, _, _⟩ | hxNext
    · exact Or.inl (Finset.mem_union_left _ hxW1)
    · cases hcontra
    · rw [DistributedStraight.crossQpuMsgs_castFinish] at hxNext
      rcases hrec x hxNext with hxW2 | hxImg
      · exact Or.inl (Finset.mem_union_right _ hxW2)
      · right; rw [hmap]; exact hxImg
  | recordGate i v g next ih =>
    simp only [StraightUnder] at hunder
    set k := gateExtraMeas topo g
    obtain ⟨W1, mo', hW1, hmo', hslot⟩ := compileSlot_crossQpuMsgs_decomp
      (e := cur + compiledMeas topo (.recordGate i v g next)) topo
      (.record (idxMap i) v g) hunder.1
      ((compileStraight topo next (cur + k) (shiftIdxMap k idxMap)).castFinish
        (by simp [compiledMeas, k, Nat.add_assoc]))
      measOwners
    have hmo_next : ∀ j : Fin _, mo' (shiftIdxMap k idxMap j) = some (origOwners j).val := by
      intro j; rw [shiftIdxMap, hmo' (idxMap j), hmo j]
    obtain ⟨W2, hW2, hrec⟩ := ih (cur + k) (shiftIdxMap k idxMap) origOwners mo' hmo_next hunder.2
    have hmap : mapMsg (compiledIdxMap topo (.recordGate i v g next) cur idxMap) =
        mapMsg (compiledIdxMap topo next (cur + k) (shiftIdxMap k idxMap)) := by
      funext x; simp [mapMsg, compiledIdxMap, k]
    refine ⟨W1 ∪ W2, (Finset.card_union_le W1 W2).trans (by
      simp only [compiledEpr, SlotOp.rawGate] at hW1 ⊢; omega), fun x hx => ?_⟩
    simp only [compileStraight] at hx
    rcases hslot x hx with hxW1 | ⟨idx', v', g', heq, hne, _, rfl⟩ | hxNext
    · exact Or.inl (Finset.mem_union_left _ hxW1)
    · cases heq
      right
      rw [hmo i] at hne
      have hne' : origOwners i ≠ topo.owner (gateTarget g) := fun h =>
        hne (congrArg some (congrArg Fin.val h))
      have hmem : (i.val, (topo.owner (gateTarget g)).val) ∈
          straightCrossMsgs topo origOwners (.recordGate i v g next) := by
        simp [straightCrossMsgs, hne']
      refine Finset.mem_image.mpr ⟨(i.val, (topo.owner (gateTarget g)).val),
        List.mem_toFinset.mpr hmem, ?_⟩
      have hi : i.val < _ := Nat.lt_of_lt_of_le i.isLt next.cursor_mono
      simp only [mapMsg, hi, ↓reduceDIte]
      have hcl := compiledIdxMap_castLE topo (.recordGate i v g next) cur idxMap i
      exact Prod.ext hcl rfl
    · rw [DistributedStraight.crossQpuMsgs_castFinish] at hxNext
      rcases hrec x hxNext with hxW2 | hxImg
      · exact Or.inl (Finset.mem_union_right _ hxW2)
      · right
        rw [hmap]
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxImg
        refine Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr ?_, rfl⟩
        have hy' := List.mem_toFinset.mp hy
        simp only [straightCrossMsgs]
        split_ifs
        · exact List.mem_cons_of_mem _ hy'
        · exact hy'
  | measure w next ih =>
    simp only [StraightUnder] at hunder
    let origNext : Fin (_ + 1) → Fin topo.numQpus := Fin.lastCases (topo.owner w) origOwners
    let measNext : Fin (cur + 1) → Option Nat := Fin.lastCases (wireOwner? topo.layout w) measOwners
    have hmo_next : ∀ j : Fin (_ + 1),
        measNext (extendIdxMap idxMap j) = some (origNext j).val := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [origNext, measNext, extendIdxMap, Fin.lastCases_last, topo.wireOwner?_data hunder.1]
      · intro j'
        simp only [origNext, measNext, extendIdxMap, Fin.lastCases_castSucc, hmo j']
    obtain ⟨W, hW, hrec⟩ := ih (cur + 1) (extendIdxMap idxMap) origNext measNext hmo_next hunder.2
    have hmap : mapMsg (compiledIdxMap topo (.measure w next) cur idxMap) =
        mapMsg (compiledIdxMap topo next (cur + 1) (extendIdxMap idxMap)) := by
      funext x; simp [mapMsg, compiledIdxMap]
    refine ⟨W, hW, fun x hx => ?_⟩
    simp only [compileStraight, DistributedStraight.crossQpuMsgs,
      DistributedStraight.crossQpuMsgs_castFinish] at hx
    rcases hrec x hx with hxW | hxImg
    · exact Or.inl hxW
    · right; rw [hmap]; exact hxImg

/-- Tight compositional cross-QPU classical-bit bound for `compileStraight`:
at most `2` wrapper cbits per EPR pair plus the intrinsic cross-QPU cbits of `p`. -/
theorem compileStraight_crossQpuCbits_le {n e : Nat} (topo : DistTopology)
    (p : Straight n 0 e) (hunder : StraightUnder topo.dataLimit p) :
    (compileStraight topo p 0 Fin.elim0).crossQpuCbits topo.layout Fin.elim0 ≤
      2 * compiledEpr topo p + straightCrossCbits topo Fin.elim0 p := by
  classical
  obtain ⟨W, hW, hsub⟩ := compileStraight_crossQpuMsgs_decomp topo p 0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) hunder
  have hcb := DistributedStraight.crossQpuCbits_le_of_subset topo.layout Fin.elim0
    (compileStraight topo p 0 Fin.elim0)
    (W ∪ (straightCrossMsgs topo Fin.elim0 p).toFinset.image
      (mapMsg (compiledIdxMap topo p 0 Fin.elim0)))
    (fun x hx => by
      rcases hsub x hx with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ h2)
  refine hcb.trans ?_
  calc (W ∪ (straightCrossMsgs topo Fin.elim0 p).toFinset.image
            (mapMsg (compiledIdxMap topo p 0 Fin.elim0))).card
      ≤ W.card + ((straightCrossMsgs topo Fin.elim0 p).toFinset.image
            (mapMsg (compiledIdxMap topo p 0 Fin.elim0))).card := Finset.card_union_le _ _
    _ ≤ W.card + (straightCrossMsgs topo Fin.elim0 p).toFinset.card :=
          Nat.add_le_add_left Finset.card_image_le _
    _ = W.card + straightCrossCbits topo Fin.elim0 p := by
          unfold straightCrossCbits; rw [List.card_toFinset]
    _ ≤ 2 * compiledEpr topo p + straightCrossCbits topo Fin.elim0 p :=
          Nat.add_le_add_right hW _

/-- Master generic certificate lifting theorem: compiles ANY verified
single-QPU `StraightEntry` (`Certificate`) onto ANY multi-QPU `DistTopology`
with ZERO T-model overhead, dedicated 2-port communication interfaces, realistic
T-synthesis & cross-QPU cbit bounds, and exact Born-mass preservation (`≥ 99/100`). -/
theorem compileEntry_certificate (topo : DistTopology) (limits : DistributedLimits)
    (e : StraightEntry) (layout : DecodeLayout) (sBounds : Bounds)
    (hcert : Certificate officialLimits layout e sBounds)
    (hunder : StraightUnder topo.dataLimit e.program)
    (maxPhaseK phase4Bound : Nat)
    (hphaseK : StraightPhaseLe maxPhaseK e.program)
    (hphase4 : StraightPhase4Slots e.program ≤ phase4Bound)
    (maxQpuBound entBound allGatesBound measBound realisticTBound cbitBound : Nat)
    (hpeak : peakQubits topo.layout ≤ maxQpuBound)
    (hent : compiledEpr topo e.program ≤ entBound)
    (hall : e.program.gateSlots + 6 * entBound ≤ allGatesBound)
    (hmeas : e.finalCursor + 2 * entBound ≤ measBound)
    (hrealT : sBounds.tModel + 3 * maxPhaseK * phase4Bound ≤ realisticTBound)
    (hcbit : 2 * entBound + straightCrossCbits topo Fin.elim0 e.program ≤ cbitBound)
    (hgateLim : allGatesBound ≤ limits.gateSlots)
    (hmeasLim : measBound ≤ limits.measurements)
    (htabLim : officialLimits.coefficientRows ≤ limits.coefficientRows)
    (hcandLim : officialLimits.candidateChecks ≤ limits.candidateChecks)
    (hentLim : entBound ≤ limits.entanglement)
    (hqpuLim : topo.numQpus ≤ limits.maxQpus)
    (hmaxqLim : maxQpuBound ≤ limits.maxQubitsPerQpu)
    (hcommLim : 2 ≤ limits.maxCommQubitsPerQpu) :
    DistributedCertificate limits
      (remapLayout topo e layout)
      (compileEntry topo e)
      ⟨sBounds.tModel, realisticTBound, allGatesBound, entBound, cbitBound,
       topo.numQpus, topo.dataLimit + 2 * topo.numQpus, maxQpuBound, 2, measBound⟩ := by
  have hslots_eq : (compileEntry topo e).program.gateSlots =
      e.program.gateSlots + 6 * compiledEpr topo e.program := by
    simp [compileEntry, DistributedStraight.gateSlots_castFinish, compileStraight_gateSlots]
  have hepr_eq : (compileEntry topo e).program.eprSlots = compiledEpr topo e.program := by
    simp [compileEntry, DistributedStraight.eprSlots_castFinish, compileStraight_eprSlots]
  have hcur_eq : (compileEntry topo e).finalCursor = e.finalCursor + 2 * compiledEpr topo e.program := by
    change compiledMeas topo e.program = _
    simpa using compiledMeas_eq topo e.program
  have hplaced : (compileEntry topo e).program.Placed topo.layout := by
    simp only [compileEntry, DistributedStraight.placed_castFinish]
    exact compileStraight_placed topo e.program 0 Fin.elim0 hcert.wellFormed hunder
  have hnetPlaced : (compileEntry topo e).program.NetworkPlaced topo.layout .allToAll topo.commPorts := by
    apply networkPlaced_allToAll_of_placed topo _ hplaced
    simp only [compileEntry, eprUsesCommOnly_castFinish]
    exact compileStraight_eprUsesCommOnly topo e.program 0 Fin.elim0
  have hph := compileStraight_phase (K := maxPhaseK) topo e.program 0 Fin.elim0 hphaseK
  refine {
    gateBudget := by rw [hslots_eq]; omega
    recordBudget := by rw [hcur_eq]; omega
    tableBudget := hcert.tableBudget.trans htabLim
    candidateBudget := by
      have hl : (remapLayout topo e layout).trials.length = layout.trials.length := by
        simp [remapLayout]
      have hcb0 : (remapLayout topo e layout).trials.length *
          decoderCandidateLimit (remapLayout topo e layout).kind (remapLayout topo e layout).params ≤
          officialLimits.candidateChecks := by
        simpa [remapLayout, hl] using hcert.candidateBudget
      exact hcb0.trans hcandLim
    entanglementBudget := by rw [hepr_eq]; omega
    qpuBudget := by simpa [compileEntry, DistTopology.layout_length] using hqpuLim
    maxQubitsBudget := hpeak.trans hmaxqLim
    maxCommBudget := topo.commPorts_peak_le.trans hcommLim
    qpusNonempty := topo.layout_ne_nil
    qpusAllNonempty := topo.layout_all_nonempty
    qpusDisjoint := topo.layout_nodup
    commPortsAligned := by simp [compileEntry, topo.commPorts_length, topo.layout_length]
    commPortsSubset := topo.commPorts_subset
    placed := hnetPlaced
    commBounds := topo.commPorts_peak_le
    cbitBounds := by
      change ((compileStraight topo e.program 0 Fin.elim0).castFinish (Nat.zero_add _)).crossQpuCbits
        topo.layout Fin.elim0 ≤ cbitBound
      rw [DistributedStraight.crossQpuCbits_castFinish]
      have hcb := compileStraight_crossQpuCbits_le topo e.program hunder
      omega
    resources := fun Q => by
      have horig := hcert.resources Q
      have ht_le : ((compileEntry topo e).instantiate Q).tCount ≤ sBounds.tModel := by
        simp only [compileEntry, DistributedEntry.instantiate, DistributedStraight.instantiate_castFinish]
        exact (compileStraight_tCount_le topo e.program 0 Fin.elim0 _ Fin.elim0 Fin.elim0
          (fun i => Fin.elim0 i)).trans horig.2.1
      refine ⟨?_, ?_, ?_, ht_le, ?_, ?_, ?_, ?_⟩
      · simp [distributedResources, compileEntry, DistTopology.layout_length]
      · simp [distributedResources, compileEntry, topo.layout_totalQubits]
      · simpa [distributedResources, compileEntry] using hpeak
      · change ((compileEntry topo e).instantiate Q).realisticTCount ≤ realisticTBound
        have h1 : ((compileEntry topo e).instantiate Q).realisticTCount ≤
            ((compileEntry topo e).instantiate Q).tCount +
              3 * maxPhaseK * DistPhase4Slots (compileEntry topo e).program :=
          realisticTCount_le_tCount_add_phase4 maxPhaseK (compileEntry topo e).program
            (by simp only [compileEntry, distPhaseLe_castFinish]; exact hph.1)
            (readConstant e.coefficients.get Q) Fin.elim0
        have h2 : DistPhase4Slots (compileEntry topo e).program ≤ phase4Bound := by
          simp only [compileEntry, distPhase4Slots_castFinish, hph.2]; exact hphase4
        have h3 := Nat.mul_le_mul_left (3 * maxPhaseK) h2
        omega
      · change ((compileEntry topo e).instantiate Q).allGateCount ≤ allGatesBound
        exact ((compileEntry topo e).program.allGateCount_le _ _).trans (by rw [hslots_eq]; omega)
      · change ((compileEntry topo e).program.instantiate _ _).entanglementCount ≤ entBound
        rw [(compileEntry topo e).program.entanglementCount_eq, hepr_eq]
        exact hent
      · change ((compileEntry topo e).program.instantiate _ _).measurementCount ≤ measBound
        rw [(compileEntry topo e).program.measurementCount]
        simp only [Nat.sub_zero, hcur_eq]
        omega
    success := fun Q d hn hd => by
      have hsucc := hcert.success Q d hn hd
      apply hsucc.trans
      apply le_of_eq
      change Instrument.bornMass
          ((e.program.instantiate (readConstant e.coefficients.get Q) Fin.elim0).run.filter
            (fun b => (verifiedCandidate layout Q b.history).isSome)) (ket zeroBasisState) =
        Instrument.bornMass
          ((((compileStraight topo e.program 0 Fin.elim0).castFinish (Nat.zero_add _)).instantiate
            (readConstant e.coefficients.get Q) Fin.elim0).run.filter
            (fun b => (verifiedCandidate (remapLayout topo e layout) Q b.history).isSome))
          (ket zeroBasisState)
      rw [DistributedStraight.instantiate_castFinish]
      have hclean0 : CleanComm topo (ket zeroBasisState) :=
        cleanComm_ket (fun _ _ => rfl)
      have hbm := compileStraight_bornMass topo e.program 0 Fin.elim0 hcert.wellFormed hunder
        (readConstant e.coefficients.get Q) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)
        (ket zeroBasisState) hclean0 (fun h => (verifiedCandidate layout Q h).isSome)
      rw [← hbm]
      apply bornMass_filter_congr
      intro b hb
      have hblen : b.history.length = compiledMeas topo e.program := by
        simpa using distributedStraight_history_length
          (compileStraight topo e.program 0 Fin.elim0)
          (readConstant e.coefficients.get Q) Fin.elim0 b hb
      rw [verifiedCandidate_remapLayout topo e layout Q b.history hblen]
  }

end

end ShorECDLP.Entrant.DistributedCompiler
