import ShorECDLP.Submission.«2607_13816».Challenge.O3sSplitWindow
import ShorECDLP.Submission.«2607_13816».Challenge.B1Window

/-!
# B1.9a: the split window's basis map and its facts (layout O3s)

`O3sSplitWindow.lean` gives the split window's program and source. This file gives its basis map
and the facts B1.9b–B1.9e need, in R13's pattern (`Challenge/B1Window.lean`).

- **Narrow lookups are R0's lookups over a narrowed table.** A lookup over the address bits
  `839+off … 839+off+k−1` reads `narrowField off k a = a / 2^off % 2^k` of R0's 15-bit address value
  `a` (`narrow_address`). So the narrow coordinate source implements R0's coordinate map
  `signedLookupCoordinateState` over the tables `x ∘ narrowField off k`, `y ∘ narrowField off k`
  (`coordinateSourceAt_narrow_coherent`), on R0's `PointLookupValid`.
- **The basis map.** `o3sLeftState` (9-bit addition on 862–870) and `o3sRightState Q` (7-bit addition
  on 855–861) are the relabeled, signed-address-surrounded coordinate maps; the split map is
  `o3sSplitState Q = o3sRightState Q ∘ o3sLeftState`.
- **Coherence** on `BatchedPointReady`, for every `Q` (`o3sSplitSource_coherent`,
  `o3sSplitWindow_coherent`). No hypothesis on `Q` or on exceptional inputs.
- **Validity and the bank** (`o3sSplitState_ready`, `o3sSplitState_frame`, `o3sSplitState_bank`,
  `o3sSplitState_bankPreserving`): only the X and Y registers change.
- **Exactness off the two sub-events** (`o3sSplitState_digit`): on a point input `P` with
  `P ∉ fig14ExceptionalPoints C_L` and `P + C_L ∉ fig14ExceptionalPoints C_R`, where
  `C_L = odd₉(v_L)·h·G` and `C_R = odd₇(v_R)·2^208·h·Q` are the digit points of the bank's
  `v_L = v >> 7` and `v_R = v mod 2^7`, the split map writes `P + C_L + C_R`. The second sub-event is
  tested at the accumulator after the first (review-B1.9). The exact reference `o3sSplitExact Q`
  agrees with it there (`o3sSplitState_eq_exact`). Non-vacuity: `o3sSplitState_digit_nonvacuous`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Classical Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
noncomputable section
local instance : Fact (Nat.Prime ShorECDLP.p) := ⟨p_prime⟩

/-! ## Narrow address fields -/

/-- Bits `off … off+k−1` of an address value. -/
def narrowField (off k a : Nat) : Nat := a / 2^off % 2^k

theorem o3s_tableAddressValue_append (xs ys : List Wire) (s : BasisState) :
    tableAddressValue (xs ++ ys) s = tableAddressValue xs s + 2^xs.length * tableAddressValue ys s := by
  induction xs with
  | nil => simp [tableAddressValue]
  | cons x xs ih =>
    rw [List.cons_append, tableAddressValue, tableAddressValue, ih, List.length_cons, pow_succ]
    ring

theorem o3s_range'_split (a m n : Nat) : List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n := by
  rw [show a + m = a + 1 * m by ring, List.range'_append]

/-- A narrow address register reads a field of R0's 15-bit address value. -/
theorem narrow_address (off k : Nat) (h : off + k ≤ 15) (s : BasisState) :
    tableAddressValue (List.range' (839+off) k) s =
      narrowField off k (tableAddressValue pointLookupAddress s) := by
  have hsplit : pointLookupAddress =
      List.range' 839 off ++ (List.range' (839+off) k ++ List.range' (839+off+k) (15-off-k)) := by
    rw [← o3s_range'_split, ← o3s_range'_split]
    unfold pointLookupAddress
    congr 1
    omega
  have hA := tableAddressValue_lt (List.range' 839 off) s
  have hB := tableAddressValue_lt (List.range' (839+off) k) s
  simp only [List.length_range'] at hA hB
  rw [hsplit, o3s_tableAddressValue_append, o3s_tableAddressValue_append]
  simp only [List.length_range', narrowField]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos off), Nat.div_eq_of_lt hA, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]

theorem lookupModularAddState_narrow (off k : Nat) (h : off + k ≤ 15) (t : Nat → Nat)
    (input acc : List Wire) (correction : List Bool) (p : Nat) (q c f : Wire) :
    lookupModularAddState t (List.range' (839+off) k) input acc correction p q c f =
      lookupModularAddState (fun a => t (narrowField off k a)) pointLookupAddress input acc correction
        p q c f := by
  funext s
  simp only [lookupModularAddState, tableLookupState, narrow_address off k h]

theorem signedLookupModularAddState_narrow (off k : Nat) (h : off + k ≤ 15) (t : Nat → Nat)
    (input acc : List Wire) (correction : List Bool) (p : Nat) (q sign c f : Wire) :
    signedLookupModularAddState t (List.range' (839+off) k) input acc correction p q sign c f =
      signedLookupModularAddState (fun a => t (narrowField off k a)) pointLookupAddress input acc
        correction p q sign c f := by
  funext s
  simp only [signedLookupModularAddState, lookupModularAddState_narrow off k h]

/-! ## The narrow stages implement R0's stages over narrowed tables -/

private theorem o3s_restrict {a : AdaptiveCircuit} {v : State →ₗ[ℂ] State}
    {P R : BasisState → Prop} (h : CoherentlyImplementsOn a v R) (hp : ∀ s, P s → R s) :
    CoherentlyImplementsOn a v P := by
  obtain ⟨cs, hc, hm⟩ := h
  exact ⟨cs, hc.imp (fun _ _ hb s hs => hb s (hp s hs)), hm⟩

private theorem o3s_path_valid (k : Nat) (hk : k ≤ 15) (acc : List Wire)
    (hacc : acc = List.range' 263 256 ∨ acc = List.range' 580 256) (s : BasisState)
    (hs : PointLookupValid s) :
    LookupModularValid (List.range' 519 k) (List.range' 7 256) acc ShorECDLP.p 836 559 560 561 558 s := by
  refine ⟨?_, ?_, hs.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply hs.1.1 w
    simp only [List.mem_range'_1] at hw
    simp only [List.mem_append, List.mem_range'_1]
    omega
  · intro w hw
    apply hs.1.1 w
    simp only [List.mem_range'_1] at hw
    simp only [List.mem_append, List.mem_range'_1]
    omega
  · exact hs.1.1 559 (by decide +kernel)
  · exact hs.1.1 560 (by decide +kernel)
  · exact hs.1.1 561 (by decide +kernel)
  · exact hs.1.1 558 (by decide +kernel)
  · rcases hacc with rfl | rfl
    · exact hs.1.2.2.1
    · exact hs.1.2.2.2

theorem o3s_path_disjoint (k : Nat) (hk : k ≤ 15) (base : Nat) (hb : base = 263 ∨ base = 580) :
    (List.range' 519 k).Disjoint (List.range' base 256) := by
  apply List.disjoint_left.mpr
  intro w hw ht
  simp only [List.mem_range'_1] at hw ht
  omega

theorem o3s_address_disjoint (off k : Nat) :
    (List.range' (839+off) k).Disjoint (List.range' 580 256) := by
  apply List.disjoint_left.mpr
  intro w hw ht
  simp only [List.mem_range'_1] at hw ht
  omega

theorem narrow_disjoint (off k : Nat) :
    (836 :: List.range' (839+off) k ++ List.range' 519 k).Disjoint (List.range' 7 256) := by
  apply List.disjoint_left.mpr
  intro w hw ht
  simp only [List.mem_cons, List.mem_append, List.mem_range'_1] at hw ht
  omega

private theorem o3s_add_layout_X :
    ([836,559,560,561,558] ++ List.range' 7 256 ++ List.range' 263 256 : List Wire).Nodup := by
  decide +kernel
private theorem o3s_add_layout_Y :
    ([836,559,560,561,558] ++ List.range' 7 256 ++ List.range' 580 256 : List Wire).Nodup := by
  decide +kernel
private theorem o3s_neg_layout :
    ([854,559,560,561,558] ++ List.range' 580 256 ++ List.range' 7 256 : List Wire).Nodup := by
  decide +kernel

/-- A narrow X lookup-add implements R0's `fig14LookupXState` over the narrowed table. -/
theorem lookupXAt_narrow_coherent (off k : Nat) (hk : off + k ≤ 15)
    (hn : (836 :: List.range' (839+off) k ++ List.range' 519 k).Nodup)
    (hd : (836 :: List.range' (839+off) k ++ List.range' 519 k).Disjoint (List.range' 7 256))
    (t : Nat → Nat) (hv : ∀ a, t a < ShorECDLP.p) :
    CoherentlyImplementsOn (lookupXAt (List.range' (839+off) k) (List.range' 519 k) t)
      (Finsupp.lmapDomain ℂ ℂ (fig14LookupXState (fun a => t (narrowField off k a))))
      PointLookupValid := by
  have hc := lookupModularAddProgram_coherent t (List.range' (839+off) k) (List.range' 519 k)
    (List.range' 7 256) (List.range' 263 256) secp256k1ReductionConstantBits ShorECDLP.p
    836 559 560 561 558 (by simp) hn hd (o3s_path_disjoint k (by omega) 263 (Or.inl rfl)) (by simp)
    (by decide +kernel) (by simp [secp256k1ReductionConstantBits]) o3s_add_layout_X
    ShorECDLP.Secp256k1.p_prime.pos (by decide +kernel)
    (by rw [secp256k1ReductionConstant_value]; decide +kernel) hv
  rw [lookupModularAddState_narrow off k hk] at hc
  exact o3s_restrict hc (fun s hs => o3s_path_valid k (by omega) _ (Or.inl rfl) s hs)

/-- A narrow signed Y lookup-add implements R0's `signedPointLookupYState` over the narrowed table. -/
theorem signedLookupYAt_narrow_coherent (off k : Nat) (hk : off + k ≤ 15)
    (hn : (836 :: List.range' (839+off) k ++ List.range' 519 k).Nodup)
    (hd : (836 :: List.range' (839+off) k ++ List.range' 519 k).Disjoint (List.range' 7 256))
    (t : Nat → Nat) (hv : ∀ a, t a < ShorECDLP.p) :
    CoherentlyImplementsOn (signedLookupYAt (List.range' (839+off) k) (List.range' 519 k) 854 t)
      (Finsupp.lmapDomain ℂ ℂ (signedPointLookupYState (fun a => t (narrowField off k a))))
      PointLookupValid := by
  have hc := signedLookupModularAddProgram_coherent t (List.range' (839+off) k) (List.range' 519 k)
    (List.range' 7 256) (List.range' 580 256) secp256k1ReductionConstantBits ShorECDLP.p
    836 854 559 560 561 558 (by simp) hn hd (o3s_path_disjoint k (by omega) 580 (Or.inr rfl))
    (o3s_address_disjoint off k) (by simp) (by simp) (by simp [secp256k1ReductionConstantBits])
    o3s_add_layout_Y o3s_neg_layout ShorECDLP.Secp256k1.p_prime.pos (by decide +kernel)
    (by rw [secp256k1ReductionConstant_value]; decide +kernel) hv
  rw [signedLookupModularAddState_narrow off k hk] at hc
  exact o3s_restrict hc (fun s hs => o3s_path_valid k (by omega) _ (Or.inr rfl) s hs)

private theorem o3s_coherent_seq (a b : AdaptiveCircuit) (f g : BasisState → BasisState)
    (ha : CoherentlyImplementsOn a (Finsupp.lmapDomain ℂ ℂ f) PointLookupValid)
    (hb : CoherentlyImplementsOn b (Finsupp.lmapDomain ℂ ℂ g) PointLookupValid)
    (hf : ∀ s, PointLookupValid s → PointLookupValid (f s)) :
    CoherentlyImplementsOn (a.seq b) (Finsupp.lmapDomain ℂ ℂ (fun s => g (f s))) PointLookupValid := by
  have h := ha.seq hb (by
    intro s hs
    simpa [ket] using supportedOn_ket PointLookupValid (f s) (hf s hs))
  apply h.congrIdeal
  intro s hs
  simp [LinearMap.comp_apply, ket]

private theorem o3s_division_ready (s : BasisState) (hs : PointLookupValid s) :
    PointLookupValid (zeroAllowedDivisionOutputState s) := by
  refine ⟨fig14Division_ready s hs.1, ?_⟩
  rw [zeroAllowedDivisionOutputState_frame s hs.1]
  simpa using hs.2
private theorem o3s_multiplication_ready (s : BasisState) (hs : PointLookupValid s) :
    PointLookupValid (zeroAllowedMultiplicationOutputState s) := by
  refine ⟨fig14Multiplication_ready s hs.1, ?_⟩
  rw [zeroAllowedMultiplicationOutputState_frame s hs.1]
  simpa using hs.2
private theorem o3s_square_ready (s : BasisState) (hs : PointLookupValid s) :
    PointLookupValid (fig14SquareSubtractState s) :=
  ⟨fig14SquareSubtractState_ready s hs.1,
    ((fig14SquareSubtractState_correct s hs.1).2 836 (by decide +kernel)).trans hs.2⟩
private theorem o3s_negate_ready (s : BasisState) (hs : PointLookupValid s) :
    PointLookupValid (fig14NegateState s) :=
  ⟨fig14NegateState_ready s hs.1,
    ((fig14NegateState_correct s hs.1).2 836 (by decide +kernel)).trans hs.2⟩

private theorem o3s_lookup_restrict {program : AdaptiveCircuit} {ideal : Quantum.State →ₗ[ℂ] Quantum.State}
    (h : CoherentlyImplementsOn program ideal Secp256k1ZeroAllowedInputValid) :
    CoherentlyImplementsOn program ideal PointLookupValid :=
  o3s_restrict h (fun _ hs => hs.1)

/-- The narrow coordinate source implements R0's coordinate map over the narrowed tables
(R0's `signedLookupCoordinateProgram_coherent`, stage by stage). -/
theorem coordinateSourceAt_narrow_coherent (off k : Nat) (hk : off + k ≤ 15)
    (hn : (836 :: List.range' (839+off) k ++ List.range' 519 k).Nodup)
    (hd : (836 :: List.range' (839+off) k ++ List.range' 519 k).Disjoint (List.range' 7 256))
    (x y : Nat → Nat) :
    CoherentlyImplementsOn (coordinateSourceAt (List.range' (839+off) k) (List.range' 519 k) 854 x y)
      (Finsupp.lmapDomain ℂ ℂ (signedLookupCoordinateState (fun a => x (narrowField off k a))
        (fun a => y (narrowField off k a)))) PointLookupValid := by
  have hm (m : Nat) : m%ShorECDLP.p<ShorECDLP.p := Nat.mod_lt _ ShorECDLP.Secp256k1.p_prime.pos
  let nf := narrowField off k
  let p1 := lookupXAt (List.range' (839+off) k) (List.range' 519 k) (fun a => (ShorECDLP.p-x a)%ShorECDLP.p)
  let f1 := fig14LookupXState (fun a => (ShorECDLP.p-x (nf a))%ShorECDLP.p)
  have h1 : CoherentlyImplementsOn p1 (Finsupp.lmapDomain ℂ ℂ f1) PointLookupValid :=
    lookupXAt_narrow_coherent off k hk hn hd _ (fun _ => hm _)
  have r1 : ∀ s, PointLookupValid s → PointLookupValid (f1 s) := fig14LookupXState_ready _ (fun _ => hm _)
  let p2 := signedLookupYAt (List.range' (839+off) k) (List.range' 519 k) 854 (fun a => (ShorECDLP.p-y a)%ShorECDLP.p)
  let f2 := signedPointLookupYState (fun a => (ShorECDLP.p-y (nf a))%ShorECDLP.p)
  have h2 : CoherentlyImplementsOn p2 (Finsupp.lmapDomain ℂ ℂ f2) PointLookupValid :=
    signedLookupYAt_narrow_coherent off k hk hn hd _ (fun _ => hm _)
  have r2 : ∀ s, PointLookupValid s → PointLookupValid (f2 s) := signedPointLookupYState_ready _ (fun _ => hm _)
  let p3 := secp256k1ZeroAllowedDivision
  let f3 := zeroAllowedDivisionOutputState
  have h3 : CoherentlyImplementsOn p3 (Finsupp.lmapDomain ℂ ℂ f3) PointLookupValid :=
    o3s_lookup_restrict secp256k1ZeroAllowedDivision_coherent
  have r3 : ∀ s, PointLookupValid s → PointLookupValid (f3 s) := o3s_division_ready
  let p4 := fig14SquareSubtract
  let f4 := fig14SquareSubtractState
  have h4 : CoherentlyImplementsOn p4 (Finsupp.lmapDomain ℂ ℂ f4) PointLookupValid :=
    o3s_lookup_restrict fig14SquareSubtract_coherent
  have r4 : ∀ s, PointLookupValid s → PointLookupValid (f4 s) := o3s_square_ready
  let p5 := lookupXAt (List.range' (839+off) k) (List.range' 519 k) (fun a => (3*x a)%ShorECDLP.p)
  let f5 := fig14LookupXState (fun a => (3*x (nf a))%ShorECDLP.p)
  have h5 : CoherentlyImplementsOn p5 (Finsupp.lmapDomain ℂ ℂ f5) PointLookupValid :=
    lookupXAt_narrow_coherent off k hk hn hd _ (fun _ => hm _)
  have r5 : ∀ s, PointLookupValid s → PointLookupValid (f5 s) := fig14LookupXState_ready _ (fun _ => hm _)
  let p6 := secp256k1ZeroAllowedMultiplication
  let f6 := zeroAllowedMultiplicationOutputState
  have h6 : CoherentlyImplementsOn p6 (Finsupp.lmapDomain ℂ ℂ f6) PointLookupValid :=
    o3s_lookup_restrict secp256k1ZeroAllowedMultiplication_coherent
  have r6 : ∀ s, PointLookupValid s → PointLookupValid (f6 s) := o3s_multiplication_ready
  let p7 := fig14Negate
  let f7 := fig14NegateState
  have h7 : CoherentlyImplementsOn p7 (Finsupp.lmapDomain ℂ ℂ f7) PointLookupValid :=
    o3s_lookup_restrict fig14Negate_coherent
  have r7 : ∀ s, PointLookupValid s → PointLookupValid (f7 s) := o3s_negate_ready
  let p8 := lookupXAt (List.range' (839+off) k) (List.range' 519 k) (fun a => x a%ShorECDLP.p)
  let f8 := fig14LookupXState (fun a => x (nf a)%ShorECDLP.p)
  have h8 : CoherentlyImplementsOn p8 (Finsupp.lmapDomain ℂ ℂ f8) PointLookupValid :=
    lookupXAt_narrow_coherent off k hk hn hd _ (fun _ => hm _)
  have r8 : ∀ s, PointLookupValid s → PointLookupValid (f8 s) := fig14LookupXState_ready _ (fun _ => hm _)
  let p9 := signedLookupYAt (List.range' (839+off) k) (List.range' 519 k) 854 (fun a => (ShorECDLP.p-y a)%ShorECDLP.p)
  let f9 := signedPointLookupYState (fun a => (ShorECDLP.p-y (nf a))%ShorECDLP.p)
  have h9 : CoherentlyImplementsOn p9 (Finsupp.lmapDomain ℂ ℂ f9) PointLookupValid :=
    signedLookupYAt_narrow_coherent off k hk hn hd _ (fun _ => hm _)
  have c2 := o3s_coherent_seq _ _ _ _ h1 h2 r1
  have v2 := fun s hs => r2 _ (r1 s hs)
  have c3 := o3s_coherent_seq _ _ _ _ c2 h3 v2
  have v3 := fun s hs => r3 _ (v2 s hs)
  have c4 := o3s_coherent_seq _ _ _ _ c3 h4 v3
  have v4 := fun s hs => r4 _ (v3 s hs)
  have c5 := o3s_coherent_seq _ _ _ _ c4 h5 v4
  have v5 := fun s hs => r5 _ (v4 s hs)
  have c6 := o3s_coherent_seq _ _ _ _ c5 h6 v5
  have v6 := fun s hs => r6 _ (v5 s hs)
  have c7 := o3s_coherent_seq _ _ _ _ c6 h7 v6
  have v7 := fun s hs => r7 _ (v6 s hs)
  have c8 := o3s_coherent_seq _ _ _ _ c7 h8 v7
  have v8 := fun s hs => r8 _ (v7 s hs)
  have c9 := o3s_coherent_seq _ _ _ _ c8 h9 v8
  exact c9

/-! ## The two additions' basis maps -/

/-- The 9-bit addition's coordinate map: R0's coordinate map over the 9-bit table, read at the
address bits 7–14 (the internal wires 846–853). -/
def o3sLeftCoordState : BasisState → BasisState :=
  signedLookupCoordinateState (fun a => fieldValue (o3sLeftPoint (narrowField 7 8 a)) .x)
    (fun a => fieldValue (o3sLeftPoint (narrowField 7 8 a)) .y)

/-- The 7-bit addition's coordinate map, read at the address bits 0–5 (the internal wires 839–844). -/
def o3sRightCoordState (Q : Point) : BasisState → BasisState :=
  signedLookupCoordinateState (fun a => fieldValue (o3sRightPoint Q (narrowField 0 6 a)) .x)
    (fun a => fieldValue (o3sRightPoint Q (narrowField 0 6 a)) .y)

/-- The coordinate maps inside the signed-address surround (internal wires). -/
def o3sLeftPreparedState (s : BasisState) : BasisState :=
  signedAddressState 836 854 o3sLeftAddress
    (o3sLeftCoordState (signedAddressState 836 854 o3sLeftAddress s))

def o3sRightPreparedState (Q : Point) (s : BasisState) : BasisState :=
  signedAddressState 836 854 o3sRightAddress
    (o3sRightCoordState Q (signedAddressState 836 854 o3sRightAddress s))

/-- The 9-bit addition on the bank wires 862–870. -/
def o3sLeftState (s : BasisState) : BasisState :=
  relabelBasis o3sLeftPerm (o3sLeftPreparedState (relabelBasis o3sLeftPerm.symm s))

/-- The 7-bit addition on the bank wires 855–861. -/
def o3sRightState (Q : Point) (s : BasisState) : BasisState :=
  relabelBasis o3sRightPerm (o3sRightPreparedState Q (relabelBasis o3sRightPerm.symm s))

/-- The split window's basis map: the 9-bit addition, then the 7-bit addition. -/
def o3sSplitState (Q : Point) (s : BasisState) : BasisState := o3sRightState Q (o3sLeftState s)

/-! ## Validity under relabeling and the signed-address surround -/

private theorem o3s_core_word (s t : BasisState) (he : ∀ w, w < 839 → t w = s w) (bits : List Wire)
    (hb : ∀ w ∈ bits, w < 839) : wireValues bits t = wireValues bits s := by
  apply List.map_congr_left
  intro w hw
  exact he w (hb w hw)

/-- `BatchedPointReady` depends only on the wires below 839 and on the batch workspace. -/
theorem batchedPointReady_congr (s t : BasisState) (hcore : ∀ w, w < 839 → t w = s w)
    (hws : ∀ w ∈ batchWorkspace, t w = s w) (hs : BatchedPointReady s) : BatchedPointReady t := by
  obtain ⟨⟨⟨hclean, hzero, hxb, hyb⟩, hq⟩, hwork⟩ := hs
  have hx := o3s_core_word s t hcore (List.range' 263 256) (by
    intro w hw; simp only [List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
  have hy := o3s_core_word s t hcore (List.range' 580 256) (by
    intro w hw; simp only [List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro v hv
    rw [hcore v (by simp only [List.mem_append, List.mem_range'_1] at hv; dsimp only [Wire] at *; omega)]
    exact hclean v hv
  · rw [hcore 837 (by decide)]; exact hzero
  · rw [hx]; exact hxb
  · rw [hy]; exact hyb
  · rw [hcore 836 (by decide)]; exact hq
  · intro v hv
    rw [hws v hv]
    exact hwork v hv

/-- The point coordinates depend only on the wires below 839. -/
theorem pointStateCoordinates_congr (s t : BasisState) (hcore : ∀ w, w < 839 → t w = s w) :
    pointStateCoordinates t = pointStateCoordinates s := by
  have hx := o3s_core_word s t hcore (List.range' 263 256) (by
    intro w hw; simp only [List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
  have hy := o3s_core_word s t hcore (List.range' 580 256) (by
    intro w hw; simp only [List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
  simp only [pointStateCoordinates, hx, hy, hcore 838 (by decide)]

theorem o3s_point_bound (w : Wire) (hw : w ∈ pointLogicalWires) : w < 839 := by
  simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

theorem o3s_workspace_bound (w : Wire) (hw : w ∈ batchWorkspace) : 1024 ≤ w := by
  simp only [batchWorkspace, List.mem_append, List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

/-- A relabeling that fixes the arithmetic core and every wire from 871 on. -/
def CoreFixing (e : Wire ≃ Wire) : Prop := (∀ w, w < 839 → e w = w) ∧ (∀ w, 871 ≤ w → e w = w)

theorem CoreFixing.symm {e : Wire ≃ Wire} (h : CoreFixing e) : CoreFixing e.symm :=
  ⟨fun w hw => (Equiv.symm_apply_eq e).mpr (h.1 w hw).symm,
   fun w hw => (Equiv.symm_apply_eq e).mpr (h.2 w hw).symm⟩

theorem o3sLeftPerm_coreFixing : CoreFixing o3sLeftPerm := by
  refine ⟨fun w hw => windowAddressPerm_core 855 (by decide) w hw, fun w hw => ?_⟩
  change windowAddressSwap 855 w = w
  unfold windowAddressSwap
  rw [if_neg (by dsimp only [Wire] at *; omega), if_neg (by dsimp only [Wire] at *; omega)]

theorem o3sRightPerm_coreFixing : CoreFixing o3sRightPerm := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [o3sRightPerm_apply, Equiv.swap_apply_of_ne_of_ne (by dsimp only [Wire] at *; omega)
      (by dsimp only [Wire] at *; omega), windowAddressPerm_core 855 (by decide) w hw]
  · rw [o3sRightPerm_apply, Equiv.swap_apply_of_ne_of_ne (by dsimp only [Wire] at *; omega)
      (by dsimp only [Wire] at *; omega)]
    change windowAddressSwap 855 w = w
    unfold windowAddressSwap
    rw [if_neg (by dsimp only [Wire] at *; omega), if_neg (by dsimp only [Wire] at *; omega)]

theorem relabel_ready {e : Wire ≃ Wire} (he : CoreFixing e) (s : BasisState)
    (hs : BatchedPointReady s) : BatchedPointReady (relabelBasis e s) := by
  have hc := he.symm
  apply batchedPointReady_congr s _ _ _ hs
  · intro w hw
    simp only [relabelBasis, hc.1 w hw]
  · intro w hw
    simp only [relabelBasis, hc.2 w (by have := o3s_workspace_bound w hw; dsimp only [Wire] at *; omega)]

theorem relabel_coordinates {e : Wire ≃ Wire} (he : CoreFixing e) (s : BasisState) :
    pointStateCoordinates (relabelBasis e s) = pointStateCoordinates s :=
  pointStateCoordinates_congr s _ (fun w hw => by simp only [relabelBasis, he.symm.1 w hw])

theorem relabel_pointWrite {e : Wire ≃ Wire} (he : CoreFixing e) (P : Point) (s : BasisState) :
    relabelBasis e (pointWrite P (relabelBasis e.symm s)) = pointWrite P s := by
  funext w
  by_cases hw : w ∈ pointLogicalWires
  · have h1 := he.symm.1 w (o3s_point_bound w hw)
    simp [relabelBasis, h1, pointWrite, hw]
  · have hn : e.symm w ∉ pointLogicalWires := by
      intro h
      have h2 := he.1 _ (o3s_point_bound _ h)
      rw [Equiv.apply_symm_apply] at h2
      exact hw (h2 ▸ h)
    simp [relabelBasis, pointWrite, hw, hn]

/-- Address registers of the narrow additions lie in R0's address block 839–853. -/
def InAddressBlock (bits : List Wire) : Prop := ∀ w ∈ bits, 839 ≤ w ∧ w < 854

theorem o3sLeftAddress_block : InAddressBlock o3sLeftAddress := by
  intro w hw
  simp only [o3sLeftAddress, List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

theorem o3sRightAddress_block : InAddressBlock o3sRightAddress := by
  intro w hw
  simp only [o3sRightAddress, List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

theorem InAddressBlock.not_mem {bits : List Wire} (hb : InAddressBlock bits) (w : Wire)
    (h : w < 839 ∨ 854 ≤ w) : w ∉ bits := fun hm => by
  have := hb w hm
  dsimp only [Wire] at *
  omega

theorem signedAddressState_ready {bits : List Wire} (hb : InAddressBlock bits) (s : BasisState)
    (hs : BatchedPointReady s) : BatchedPointReady (signedAddressState 836 854 bits s) := by
  apply batchedPointReady_congr s _ _ _ hs
  · intro w hw
    exact signedAddressState_frame 836 854 bits s w (hb.not_mem w (Or.inl hw))
  · intro w hw
    exact signedAddressState_frame 836 854 bits s w (hb.not_mem w (Or.inr (by
      have := o3s_workspace_bound w hw; dsimp only [Wire] at *; omega)))

theorem signedAddressState_coordinates {bits : List Wire} (hb : InAddressBlock bits) (s : BasisState) :
    pointStateCoordinates (signedAddressState 836 854 bits s) = pointStateCoordinates s :=
  pointStateCoordinates_congr s _ (fun w hw =>
    signedAddressState_frame 836 854 bits s w (hb.not_mem w (Or.inl hw)))

theorem signedAddressState_pointWrite {bits : List Wire} (hb : InAddressBlock bits) (P : Point)
    (s : BasisState) :
    signedAddressState 836 854 bits (pointWrite P s) = pointWrite P (signedAddressState 836 854 bits s) := by
  have hout (w : Wire) (hw : w ∈ pointLogicalWires) : w ∉ bits :=
    hb.not_mem w (Or.inl (o3s_point_bound w hw))
  funext w
  by_cases hw : w ∈ pointLogicalWires
  · rw [signedAddressState_frame _ _ _ _ w (hout w hw)]
    simp only [pointWrite, if_pos hw]
  · rw [pointWrite_frame _ _ w hw]
    unfold signedAddressState tableXorState
    rw [pointWrite_frame P s 854 (by decide +kernel), pointWrite_frame P s 836 (by decide +kernel),
      pointWrite_frame P s w hw]

theorem signedAddressState_involution' {bits : List Wire} (hb : InAddressBlock bits) (s : BasisState) :
    signedAddressState 836 854 bits (signedAddressState 836 854 bits s) = s :=
  signedAddressState_involution 836 854 bits (hb.not_mem 836 (Or.inl (by decide)))
    (hb.not_mem 854 (Or.inr (by decide))) s

theorem signedAddressState_coherent {bits : List Wire} (hb : InAddressBlock bits) (hn : bits.Nodup) :
    CoherentlyImplementsOn (.unitary (signedAddressCircuit 836 854 bits) .done)
      (Finsupp.lmapDomain ℂ ℂ (signedAddressState 836 854 bits)) BatchedPointReady := by
  have h := CoherentlyImplementsOn.unitary (signedAddressCircuit 836 854 bits) BatchedPointReady
  apply h.congrIdeal
  intro s _
  simpa only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ket] using
    signedAddressCircuit_ket 836 854 bits hn (hb.not_mem 836 (Or.inl (by decide)))
      (hb.not_mem 854 (Or.inr (by decide))) s

/-! ## Readiness, frame and bank -/

theorem o3sLeftCoordState_ready (s : BasisState) (hs : BatchedPointReady s) :
    BatchedPointReady (o3sLeftCoordState s) :=
  signedLookupCoordinateState_batchedReady _ _ s hs

theorem o3sRightCoordState_ready (Q : Point) (s : BasisState) (hs : BatchedPointReady s) :
    BatchedPointReady (o3sRightCoordState Q s) :=
  signedLookupCoordinateState_batchedReady _ _ s hs

theorem o3sLeftPreparedState_ready (s : BasisState) (hs : BatchedPointReady s) :
    BatchedPointReady (o3sLeftPreparedState s) :=
  signedAddressState_ready o3sLeftAddress_block _
    (o3sLeftCoordState_ready _ (signedAddressState_ready o3sLeftAddress_block s hs))

theorem o3sRightPreparedState_ready (Q : Point) (s : BasisState) (hs : BatchedPointReady s) :
    BatchedPointReady (o3sRightPreparedState Q s) :=
  signedAddressState_ready o3sRightAddress_block _
    (o3sRightCoordState_ready Q _ (signedAddressState_ready o3sRightAddress_block s hs))

theorem o3sLeftState_ready (s : BasisState) (hs : BatchedPointReady s) :
    BatchedPointReady (o3sLeftState s) :=
  relabel_ready o3sLeftPerm_coreFixing _
    (o3sLeftPreparedState_ready _ (relabel_ready o3sLeftPerm_coreFixing.symm s hs))

theorem o3sRightState_ready (Q : Point) (s : BasisState) (hs : BatchedPointReady s) :
    BatchedPointReady (o3sRightState Q s) :=
  relabel_ready o3sRightPerm_coreFixing _
    (o3sRightPreparedState_ready Q _ (relabel_ready o3sRightPerm_coreFixing.symm s hs))

/-- The split map keeps `BatchedPointReady` on every valid input, exceptional ones included. -/
theorem o3sSplitState_ready (Q : Point) (s : BasisState) (hs : BatchedPointReady s) :
    BatchedPointReady (o3sSplitState Q s) :=
  o3sRightState_ready Q _ (o3sLeftState_ready s hs)

private theorem o3s_prepare_local (bits : List Wire) (t t' : BasisState) (w : Wire) (h : t w = t' w)
    (h836 : t 836 = t' 836) (h854 : t 854 = t' 854) :
    signedAddressState 836 854 bits t w = signedAddressState 836 854 bits t' w := by
  simp only [signedAddressState, tableXorState, h, h836, h854]

/-- The surround around a map that changes only the X and Y registers changes only them. -/
theorem prepared_frame {bits : List Wire} (hb : InAddressBlock bits) (f : BasisState → BasisState)
    (hf : ∀ t, BatchedPointReady t → ∀ u, u ∉ List.range' 263 256 → u ∉ List.range' 580 256 → f t u = t u)
    (s : BasisState) (hs : BatchedPointReady s) (v : Wire) (hx : v ∉ List.range' 263 256)
    (hy : v ∉ List.range' 580 256) :
    signedAddressState 836 854 bits (f (signedAddressState 836 854 bits s)) v = s v := by
  have hv := signedAddressState_ready hb s hs
  have hc (u : Wire) (hux : u ∉ List.range' 263 256) (huy : u ∉ List.range' 580 256) :
      f (signedAddressState 836 854 bits s) u = signedAddressState 836 854 bits s u := hf _ hv u hux huy
  rw [o3s_prepare_local bits _ (signedAddressState 836 854 bits s) v (hc v hx hy)
      (hc 836 (by simp only [List.mem_range'_1]; omega) (by simp only [List.mem_range'_1]; omega))
      (hc 854 (by simp only [List.mem_range'_1]; omega) (by simp only [List.mem_range'_1]; omega)),
    signedAddressState_involution' hb]

private theorem o3s_perm_preimage {e : Wire ≃ Wire} (he : CoreFixing e) (v : Wire) (S : List Wire)
    (hS : ∀ u ∈ S, u < 839) (hv : v ∉ S) : e.symm v ∉ S := by
  intro hm
  apply hv
  have h := he.1 _ (hS _ hm)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact hm

/-- A relabeled map that changes only the X and Y registers changes only them. -/
theorem relabeled_frame {e : Wire ≃ Wire} (he : CoreFixing e) (f : BasisState → BasisState)
    (hf : ∀ t, BatchedPointReady t → ∀ u, u ∉ List.range' 263 256 → u ∉ List.range' 580 256 → f t u = t u)
    (s : BasisState) (hs : BatchedPointReady s) (v : Wire) (hx : v ∉ List.range' 263 256)
    (hy : v ∉ List.range' 580 256) :
    relabelBasis e (f (relabelBasis e.symm s)) v = s v := by
  have hb := hf _ (relabel_ready he.symm s hs) _
    (o3s_perm_preimage he v _ (fun u hu => by
      simp only [List.mem_range'_1] at hu; dsimp only [Wire] at *; omega) hx)
    (o3s_perm_preimage he v _ (fun u hu => by
      simp only [List.mem_range'_1] at hu; dsimp only [Wire] at *; omega) hy)
  show f (relabelBasis e.symm s) (e.symm v) = s v
  rw [hb]
  show s (e.symm.symm (e.symm v)) = s v
  rw [Equiv.symm_symm, Equiv.apply_symm_apply]

theorem o3sLeftState_frame (s : BasisState) (hs : BatchedPointReady s) (v : Wire)
    (hx : v ∉ List.range' 263 256) (hy : v ∉ List.range' 580 256) : o3sLeftState s v = s v :=
  relabeled_frame o3sLeftPerm_coreFixing _
    (fun t ht u hux huy => prepared_frame o3sLeftAddress_block _
      (fun t' ht' u' hx' hy' => signedLookupCoordinateState_frame _ _ t' ht'.1 u' hx' hy') t ht u hux huy)
    s hs v hx hy

theorem o3sRightState_frame (Q : Point) (s : BasisState) (hs : BatchedPointReady s) (v : Wire)
    (hx : v ∉ List.range' 263 256) (hy : v ∉ List.range' 580 256) : o3sRightState Q s v = s v :=
  relabeled_frame o3sRightPerm_coreFixing _
    (fun t ht u hux huy => prepared_frame o3sRightAddress_block _
      (fun t' ht' u' hx' hy' => signedLookupCoordinateState_frame _ _ t' ht'.1 u' hx' hy') t ht u hux huy)
    s hs v hx hy

/-- The split map changes only the X and Y registers, on every valid input. -/
theorem o3sSplitState_frame (Q : Point) (s : BasisState) (hs : BatchedPointReady s) (v : Wire)
    (hx : v ∉ List.range' 263 256) (hy : v ∉ List.range' 580 256) : o3sSplitState Q s v = s v :=
  (o3sRightState_frame Q _ (o3sLeftState_ready s hs) v hx hy).trans (o3sLeftState_frame s hs v hx hy)

/-- The split map leaves the window bank unchanged. -/
theorem o3sSplitState_bank (Q : Point) (s : BasisState) (hs : BatchedPointReady s) (v : Wire)
    (hv : v ∈ streamAddress) : o3sSplitState Q s v = s v := by
  have hv' : 855 ≤ v ∧ v < 871 := by simpa [streamAddress, List.mem_range'_1] using hv
  exact o3sSplitState_frame Q s hs v
    (by simp only [List.mem_range'_1]; dsimp only [Wire] at *; omega)
    (by simp only [List.mem_range'_1]; dsimp only [Wire] at *; omega)

/-- R9's interface: the split map, as a constant window family, is bank preserving on
`BatchedPointReady`. -/
theorem o3sSplitState_bankPreserving (Q : Point) :
    BankPreserving BatchedPointReady (fun _ => o3sSplitState Q) where
  valid _ s hs := o3sSplitState_ready Q s hs
  bank _ s hs v hv := o3sSplitState_bank Q s hs v hv

/-! ## Coherence -/

theorem o3sLeftCoordSource_coherent :
    CoherentlyImplementsOn (coordinateSourceAt o3sLeftAddress o3sLeftPath 854
        (fun l => fieldValue (o3sLeftPoint l) .x) (fun l => fieldValue (o3sLeftPoint l) .y))
      (Finsupp.lmapDomain ℂ ℂ o3sLeftCoordState) BatchedPointReady :=
  o3s_restrict (coordinateSourceAt_narrow_coherent 7 8 (by decide) (by decide)
    (narrow_disjoint 7 8) _ _)
    (fun _ hs => hs.1)

theorem o3sRightCoordSource_coherent (Q : Point) :
    CoherentlyImplementsOn (coordinateSourceAt o3sRightAddress o3sRightPath 854
        (fun l => fieldValue (o3sRightPoint Q l) .x) (fun l => fieldValue (o3sRightPoint Q l) .y))
      (Finsupp.lmapDomain ℂ ℂ (o3sRightCoordState Q)) BatchedPointReady :=
  o3s_restrict (coordinateSourceAt_narrow_coherent 0 6 (by decide) (by decide)
    (narrow_disjoint 0 6) _ _)
    (fun _ hs => hs.1)

theorem o3sLeftPreparedSource_coherent :
    CoherentlyImplementsOn o3sLeftPreparedSource (Finsupp.lmapDomain ℂ ℂ o3sLeftPreparedState)
      BatchedPointReady := by
  have hp := signedAddressState_coherent o3sLeftAddress_block (by decide)
  have hc := composeCoherent o3sLeftCoordSource_coherent hp o3sLeftCoordState_ready
  exact composeCoherent (f := signedAddressState 836 854 o3sLeftAddress)
    (g := fun s => signedAddressState 836 854 o3sLeftAddress (o3sLeftCoordState s))
    hp hc (signedAddressState_ready o3sLeftAddress_block)

theorem o3sRightPreparedSource_coherent (Q : Point) :
    CoherentlyImplementsOn (o3sRightPreparedSource Q)
      (Finsupp.lmapDomain ℂ ℂ (o3sRightPreparedState Q)) BatchedPointReady := by
  have hp := signedAddressState_coherent o3sRightAddress_block (by decide)
  have hc := composeCoherent (o3sRightCoordSource_coherent Q) hp (o3sRightCoordState_ready Q)
  exact composeCoherent (f := signedAddressState 836 854 o3sRightAddress)
    (g := fun s => signedAddressState 836 854 o3sRightAddress (o3sRightCoordState Q s))
    hp hc (signedAddressState_ready o3sRightAddress_block)

theorem relabeled_coherent {e : Wire ≃ Wire} (he : CoreFixing e) {a : AdaptiveCircuit}
    {f : BasisState → BasisState}
    (h : CoherentlyImplementsOn a (Finsupp.lmapDomain ℂ ℂ f) BatchedPointReady) :
    CoherentlyImplementsOn (a.relabel e)
      (Finsupp.lmapDomain ℂ ℂ (fun s => relabelBasis e (f (relabelBasis e.symm s))))
      BatchedPointReady := by
  have hr : CoherentlyImplementsOn (a.relabel e)
      ((relabelState e).comp ((Finsupp.lmapDomain ℂ ℂ f).comp (relabelState e.symm)))
      BatchedPointReady := by
    obtain ⟨cs, hc, hm⟩ := h.relabel e
    exact ⟨cs, hc.imp (fun _ _ hb s hs => hb s (relabel_ready he.symm s hs)), hm⟩
  apply hr.congrIdeal
  intro s _
  simp [LinearMap.comp_apply, relabelState, ket]

attribute [local irreducible] o3sLeftPreparedSource o3sRightPreparedSource o3sLeftPreparedState
  o3sRightPreparedState

theorem o3sLeftSource_coherent :
    CoherentlyImplementsOn o3sLeftSource (Finsupp.lmapDomain ℂ ℂ o3sLeftState) BatchedPointReady :=
  relabeled_coherent o3sLeftPerm_coreFixing o3sLeftPreparedSource_coherent

theorem o3sRightSource_coherent (Q : Point) :
    CoherentlyImplementsOn (o3sRightSource Q) (Finsupp.lmapDomain ℂ ℂ (o3sRightState Q))
      BatchedPointReady :=
  relabeled_coherent o3sRightPerm_coreFixing (o3sRightPreparedSource_coherent Q)

attribute [local irreducible] o3sLeftSource o3sRightSource o3sLeftState o3sRightState

/-- The split window's source implements `o3sSplitState Q` on every `BatchedPointReady` input,
for every `Q`. -/
theorem o3sSplitSource_coherent (Q : Point) :
    CoherentlyImplementsOn (o3sSplitSource Q) (Finsupp.lmapDomain ℂ ℂ (o3sSplitState Q))
      BatchedPointReady := by
  unfold o3sSplitSource o3sSplitState
  exact composeCoherent (f := o3sLeftState) (g := o3sRightState Q) o3sLeftSource_coherent
    (o3sRightSource_coherent Q) o3sLeftState_ready

/-- The compiled split window, read from any table with the narrow rows. -/
theorem o3sSplitWindow_coherent (coeffs : Fin 983040 → PointCoeff) (h : O3sNarrowRows coeffs)
    (Q : Point) (hQ : order • Q = 0) (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn
      ((o3sSplitWindow.program start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (o3sSplitState Q)) BatchedPointReady := by
  have h' := o3sSplitSource_coherent Q
  unfold CoherentlyImplementsOn at h' ⊢
  rw [o3sSplitWindow_run coeffs h Q hQ start history]
  exact h'

/-! ## Exactness off the two sub-events -/

/-- R0's coordinate map adds the selected signed addend to every non-exceptional point, for any
point table (B1's `b1CoordinateState_finite` with the window table abstracted). -/
theorem coordinateState_finite (T : Nat → Point) (s : BasisState) (hs : PointLookupValid s)
    {x y : Fp} (hC : curve.toAffine.Nonsingular x y)
    (hr : T (tableAddressValue pointLookupAddress s) = .some hC)
    (P : Point) (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (if s 854 then .some hC else -(.some hC))) :
    signedLookupCoordinateState (fun a => fieldValue (T a) .x) (fun a => fieldValue (T a) .y) s =
      pointWrite (P + if s 854 then .some hC else -(.some hC)) s := by
  let xs := fun a => fieldValue (T a) .x
  let ys := fun a => fieldValue (T a) .y
  have hx : xs (tableAddressValue pointLookupAddress s) = x.val := by
    simp [xs, hr, fieldValue, pointCoordinates]
  have hy : ys (tableAddressValue pointLookupAddress s) = y.val := by
    simp [ys, hr, fieldValue, pointCoordinates]
  have hyv : signedPointTableValue ys s = (if s 854 then y else -y).val := by
    unfold signedPointTableValue
    rw [hy]
    cases s 854 <;> simp [ZMod.neg_val']
  have hd : pointStateCoordinates (signedLookupCoordinateState xs ys s) =
      fig14EncodedEquiv x (if s 854 then y else -y) (fig14PointEncoding P) := by
    rw [signedLookupCoordinateState_eq xs ys s hs, hx, hyv,
      fig14CoordinateState_encoded x (if s 854 then y else -y) s hs.1 hs.2, hP]
  have he : fig14EncodedEquiv x (if s 854 then y else -y) (fig14PointEncoding P) =
      fig14PointEncoding (P + if s 854 then .some hC else -(.some hC)) := by
    cases hsg : s 854
    · simp only [hsg, Bool.false_eq_true, if_false] at hout ⊢
      have hout' : -P ∉ fig14ExceptionalPoints (.some hC) := by
        rw [fig14ExceptionalPoints_neg_mem]
        exact hout
      have h1 := fig14EncodedEquiv_negY x y (fig14PointEncoding P)
      rw [← fig14PointEncoding_neg, fig14EncodedEquiv_nonexceptional hC (-P) hout'] at h1
      have h2 := congrArg encodedNegY h1
      rw [encodedNegY_involution, ← fig14PointEncoding_neg] at h2
      rw [h2, neg_add, neg_neg]
    · simp only [hsg, if_true] at hout ⊢
      exact fig14EncodedEquiv_nonexceptional hC P hout
  apply eq_pointWrite_of_coordinates _ s _ (signedLookupCoordinateState_ready xs ys s hs).1
    (hd.trans he)
  intro v hv
  exact signedLookupCoordinateState_frame xs ys s hs v
    (fun h => hv (List.mem_append_left _ h))
    (fun h => hv (List.mem_append_right _ (List.mem_append_left _ h)))

/-- The same with the selected addend as a point: any nonzero table row. -/
theorem coordinateState_selected (T : Nat → Point) (s : BasisState) (hs : PointLookupValid s)
    (hT : T (tableAddressValue pointLookupAddress s) ≠ 0) (P : Point)
    (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (if s 854 then T (tableAddressValue pointLookupAddress s)
      else -T (tableAddressValue pointLookupAddress s))) :
    signedLookupCoordinateState (fun a => fieldValue (T a) .x) (fun a => fieldValue (T a) .y) s =
      pointWrite (P + if s 854 then T (tableAddressValue pointLookupAddress s)
        else -T (tableAddressValue pointLookupAddress s)) s := by
  cases hr : T (tableAddressValue pointLookupAddress s) with
  | zero => exact absurd hr hT
  | some hC =>
    rw [hr] at hout
    exact coordinateState_finite T s hs hC hr P hP hout

theorem o3s_address_word (bits : List Wire) (s : BasisState) :
    tableAddressValue bits s = boolWordToNat (wireValues bits s) := by
  induction bits with
  | nil => rfl
  | cons w ws ih =>
    simpa only [tableAddressValue, wireValues, List.map_cons, boolWordToNat] using
      congrArg (fun n => (s w).toNat + 2 * n) ih

/-- A signed-address surround around a coordinate map over the table `T ∘ narrowField off k`:
the selected row is the narrow register's signed address. -/
theorem prepared_selected (off k : Nat) (hk : off + k ≤ 15)
    (hb : InAddressBlock (List.range' (839+off) k)) (T : Nat → Point) (u : BasisState)
    (hu : BatchedPointReady u)
    (hT : T (signedTableAddress (2^k) (tableAddressValue (List.range' (839+off) k) u +
      2^k * (u 854).toNat)) ≠ 0)
    (P : Point) (hP : pointStateCoordinates u = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (if u 854 then T (signedTableAddress (2^k)
        (tableAddressValue (List.range' (839+off) k) u + 2^k * (u 854).toNat))
      else -T (signedTableAddress (2^k)
        (tableAddressValue (List.range' (839+off) k) u + 2^k * (u 854).toNat)))) :
    signedAddressState 836 854 (List.range' (839+off) k)
      (signedLookupCoordinateState (fun a => fieldValue (T (narrowField off k a)) .x)
        (fun a => fieldValue (T (narrowField off k a)) .y)
        (signedAddressState 836 854 (List.range' (839+off) k) u)) =
      pointWrite (P + if u 854 then T (signedTableAddress (2^k)
          (tableAddressValue (List.range' (839+off) k) u + 2^k * (u 854).toNat))
        else -T (signedTableAddress (2^k)
          (tableAddressValue (List.range' (839+off) k) u + 2^k * (u 854).toNat))) u := by
  let bits := List.range' (839+off) k
  let pu := signedAddressState 836 854 bits u
  have hpu := signedAddressState_ready hb u hu
  have h854 : pu 854 = u 854 :=
    signedAddressState_frame 836 854 bits u 854 (hb.not_mem 854 (Or.inr (by decide)))
  have hq : u 836 = true := hu.1.2
  have haddr : narrowField off k (tableAddressValue pointLookupAddress pu) =
      signedTableAddress (2^k) (tableAddressValue bits u + 2^k * (u 854).toNat) := by
    rw [← narrow_address off k hk pu]
    have hv := signedAddressState_value 836 854 bits u hq
    simp only [bits, List.length_range'] at hv
    rw [← o3s_address_word, ← o3s_address_word] at hv
    exact hv
  have hsel := coordinateState_selected (fun a => T (narrowField off k a)) pu hpu.1
    (by beta_reduce; rw [haddr]; exact hT) P ((signedAddressState_coordinates hb u).trans hP)
    (by beta_reduce; rw [h854, haddr]; exact hout)
  beta_reduce at hsel
  change signedAddressState 836 854 bits
      (signedLookupCoordinateState (fun a => fieldValue (T (narrowField off k a)) .x)
        (fun a => fieldValue (T (narrowField off k a)) .y) pu) = _
  rw [hsel, h854, haddr, signedAddressState_pointWrite hb, signedAddressState_involution' hb]

theorem tableAddressValue_relabel (e : Wire ≃ Wire) (bits : List Wire) (s : BasisState) :
    tableAddressValue bits (relabelBasis e.symm s) = tableAddressValue (bits.map e) s := by
  induction bits with
  | nil => rfl
  | cons w ws ih =>
    simp only [tableAddressValue, List.map_cons, ih, relabelBasis, Equiv.symm_symm]

theorem o3sLeftAddress_map : o3sLeftAddress.map o3sLeftPerm = List.range' 862 8 := by decide
theorem o3sRightAddress_map : o3sRightAddress.map o3sRightPerm = List.range' 855 6 := by decide
theorem o3sLeftPerm_sign : o3sLeftPerm 854 = 870 := windowAddressPerm_address 855 (by decide) 15 (by decide)
theorem o3sRightPerm_sign : o3sRightPerm 854 = 861 := by
  rw [o3sRightPerm_apply, Equiv.swap_apply_right]
  exact windowAddressPerm_address 855 (by decide) 6 (by decide)

/-- The 9-bit digit `v_L = v >> 7` on the bank wires 862–870. -/
def o3sLeftDigit (s : BasisState) : Nat := tableAddressValue (List.range' 862 9) s

/-- The 7-bit digit `v_R = v mod 2^7` on the bank wires 855–861. -/
def o3sRightDigit (s : BasisState) : Nat := tableAddressValue (List.range' 855 7) s

theorem o3sLeftDigit_eq (s : BasisState) :
    o3sLeftDigit s = tableAddressValue (List.range' 862 8) s + 256 * (s 870).toNat := by
  rw [o3sLeftDigit, show List.range' 862 9 = List.range' 862 8 ++ [870] from rfl,
    o3s_tableAddressValue_append]
  simp [tableAddressValue]

theorem o3sRightDigit_eq (s : BasisState) :
    o3sRightDigit s = tableAddressValue (List.range' 855 6) s + 64 * (s 861).toNat := by
  rw [o3sRightDigit, show List.range' 855 7 = List.range' 855 6 ++ [861] from rfl,
    o3s_tableAddressValue_append]
  simp [tableAddressValue]

theorem o3sLeftDigit_lt (s : BasisState) : o3sLeftDigit s < 512 := by
  have h := tableAddressValue_lt (List.range' 862 9) s
  simpa [o3sLeftDigit] using h

theorem o3sRightDigit_lt (s : BasisState) : o3sRightDigit s < 128 := by
  have h := tableAddressValue_lt (List.range' 855 7) s
  simpa [o3sRightDigit] using h

/-- The sign bit selects `±`: the selected row is the signed odd digit point. -/
private theorem o3s_sign_select {A : Type} (b : Bool) (raw half : Nat) (hraw : raw < half) (x y : A) :
    (if b then x else y) = (if half ≤ raw + half * b.toNat then x else y) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    rw [if_neg (by omega)]
  · simp only [if_true, Bool.toNat_true, Nat.mul_one]
    rw [if_pos (by omega)]

theorem o3sLeftState_digit (s : BasisState) (hs : BatchedPointReady s) (P : Point)
    (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (o3sLeftAddend (o3sLeftDigit s))) :
    o3sLeftState s = pointWrite (P + o3sLeftAddend (o3sLeftDigit s)) s := by
  let u := relabelBasis o3sLeftPerm.symm s
  have hu := relabel_ready o3sLeftPerm_coreFixing.symm s hs
  have h854 : u 854 = s 870 := by
    show s (o3sLeftPerm.symm.symm 854) = s 870
    rw [Equiv.symm_symm, o3sLeftPerm_sign]
  have hraw : tableAddressValue (List.range' (839+7) 8) u = tableAddressValue (List.range' 862 8) s := by
    rw [show List.range' (839+7) 8 = o3sLeftAddress from rfl, tableAddressValue_relabel,
      o3sLeftAddress_map]
  have hlt := tableAddressValue_lt (List.range' 862 8) s
  simp only [List.length_range'] at hlt
  have hsel : (if u 854 then o3sLeftPoint (signedTableAddress (2^8)
        (tableAddressValue (List.range' (839+7) 8) u + 2^8 * (u 854).toNat))
      else -o3sLeftPoint (signedTableAddress (2^8)
        (tableAddressValue (List.range' (839+7) 8) u + 2^8 * (u 854).toNat))) =
      o3sLeftAddend (o3sLeftDigit s) := by
    rw [h854, hraw, ← o3sLeftPoint_signed _ (o3sLeftDigit_lt s), o3sLeftDigit_eq,
      o3s_sign_select (s 870) _ 256 hlt]
    rfl
  have hp := prepared_selected 7 8 (by decide) o3sLeftAddress_block o3sLeftPoint u hu
    (oddWindowPoint_ne_zero G G_ne_zero generator_nsmul_eq_zero 0 _) P
    ((relabel_coordinates o3sLeftPerm_coreFixing.symm s).trans hP) (by rw [hsel]; exact hout)
  rw [hsel] at hp
  unfold o3sLeftState
  change relabelBasis o3sLeftPerm (o3sLeftPreparedState u) = _
  unfold o3sLeftPreparedState o3sLeftCoordState
  rw [show o3sLeftAddress = List.range' (839+7) 8 from rfl, hp,
    relabel_pointWrite o3sLeftPerm_coreFixing]

theorem o3sRightState_digit (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (s : BasisState)
    (hs : BatchedPointReady s) (P : Point) (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hout : P ∉ fig14ExceptionalPoints (o3sRightAddend Q (o3sRightDigit s))) :
    o3sRightState Q s = pointWrite (P + o3sRightAddend Q (o3sRightDigit s)) s := by
  let u := relabelBasis o3sRightPerm.symm s
  have hu := relabel_ready o3sRightPerm_coreFixing.symm s hs
  have h854 : u 854 = s 861 := by
    show s (o3sRightPerm.symm.symm 854) = s 861
    rw [Equiv.symm_symm, o3sRightPerm_sign]
  have hraw : tableAddressValue (List.range' (839+0) 6) u = tableAddressValue (List.range' 855 6) s := by
    rw [show List.range' (839+0) 6 = o3sRightAddress from rfl, tableAddressValue_relabel,
      o3sRightAddress_map]
  have hlt := tableAddressValue_lt (List.range' 855 6) s
  simp only [List.length_range'] at hlt
  have hsel : (if u 854 then o3sRightPoint Q (signedTableAddress (2^6)
        (tableAddressValue (List.range' (839+0) 6) u + 2^6 * (u 854).toNat))
      else -o3sRightPoint Q (signedTableAddress (2^6)
        (tableAddressValue (List.range' (839+0) 6) u + 2^6 * (u 854).toNat))) =
      o3sRightAddend Q (o3sRightDigit s) := by
    rw [h854, hraw, ← o3sRightPoint_signed Q _ (o3sRightDigit_lt s), o3sRightDigit_eq,
      o3s_sign_select (s 861) _ 64 hlt]
    rfl
  have hp := prepared_selected 0 6 (by decide) o3sRightAddress_block (o3sRightPoint Q) u hu
    (oddWindowPoint_ne_zero Q hn hQ 13 _) P
    ((relabel_coordinates o3sRightPerm_coreFixing.symm s).trans hP) (by rw [hsel]; exact hout)
  rw [hsel] at hp
  unfold o3sRightState
  change relabelBasis o3sRightPerm (o3sRightPreparedState Q u) = _
  unfold o3sRightPreparedState o3sRightCoordState
  rw [show o3sRightAddress = List.range' (839+0) 6 from rfl, hp,
    relabel_pointWrite o3sRightPerm_coreFixing]

theorem o3sLeftDigit_pointWrite (P : Point) (s : BasisState) :
    o3sLeftDigit (pointWrite P s) = o3sLeftDigit s := by
  apply tableAddressValue_congr
  intro w hw
  apply pointWrite_frame
  intro h
  have h1 := o3s_point_bound w h
  simp only [List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

theorem o3sRightDigit_pointWrite (P : Point) (s : BasisState) :
    o3sRightDigit (pointWrite P s) = o3sRightDigit s := by
  apply tableAddressValue_congr
  intro w hw
  apply pointWrite_frame
  intro h
  have h1 := o3s_point_bound w h
  simp only [List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

/-- **Exactness off the two sub-events.** On a point input `P`, if `P` avoids the exceptional set
of the 9-bit addend `C_L` and the accumulator after the first addition, `P + C_L`, avoids that of
the 7-bit addend `C_R`, the split map writes `P + C_L + C_R`. -/
theorem o3sSplitState_digit (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (s : BasisState)
    (hs : BatchedPointReady s) (P : Point) (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hL : P ∉ fig14ExceptionalPoints (o3sLeftAddend (o3sLeftDigit s)))
    (hR : P + o3sLeftAddend (o3sLeftDigit s) ∉
      fig14ExceptionalPoints (o3sRightAddend Q (o3sRightDigit s))) :
    o3sSplitState Q s = pointWrite (P + o3sLeftAddend (o3sLeftDigit s) +
      o3sRightAddend Q (o3sRightDigit s)) s := by
  unfold o3sSplitState
  rw [o3sLeftState_digit s hs P hP hL]
  have ht := pointWrite_batchedReady (P + o3sLeftAddend (o3sLeftDigit s)) s hs
  have hd := o3sRightDigit_pointWrite (P + o3sLeftAddend (o3sLeftDigit s)) s
  rw [o3sRightState_digit Q hQ hn _ ht _ (pointWrite_coordinates _ s) (by rw [hd]; exact hR), hd,
    pointWrite_overwrite]

/-- The exact split addition: on a point-encoded input `P`, write `P + C_L + C_R`; other inputs are
left unchanged. This is O3′'s mixed addition, the exact reference for B1.9c–B1.9e. -/
def o3sSplitExact (Q : Point) (s : BasisState) : BasisState := by
  classical
  exact if h : ∃ P : Point, pointStateCoordinates s = fig14PointEncoding P then
    pointWrite (h.choose + o3sLeftAddend (o3sLeftDigit s) +
      o3sRightAddend Q (o3sRightDigit s)) s
  else s

theorem o3sSplitExact_point (Q : Point) (s : BasisState) (P : Point)
    (hP : pointStateCoordinates s = fig14PointEncoding P) :
    o3sSplitExact Q s = pointWrite (P + o3sLeftAddend (o3sLeftDigit s) +
      o3sRightAddend Q (o3sRightDigit s)) s := by
  have h : ∃ P : Point, pointStateCoordinates s = fig14PointEncoding P := ⟨P, hP⟩
  rw [o3sSplitExact, dif_pos h, fig14PointEncoding_injective (h.choose_spec.symm.trans hP)]

theorem o3sSplitExact_ready (Q : Point) (s : BasisState) (hs : BatchedPointReady s) :
    BatchedPointReady (o3sSplitExact Q s) := by
  unfold o3sSplitExact
  split
  · exact pointWrite_batchedReady _ s hs
  · exact hs

theorem o3sSplitExact_bank (Q : Point) (s : BasisState) (v : Wire) (hv : v ∈ streamAddress) :
    o3sSplitExact Q s v = s v := by
  unfold o3sSplitExact
  split
  · apply pointWrite_frame
    intro h
    have h1 := o3s_point_bound v h
    have hv' : 855 ≤ v ∧ v < 871 := by simpa [streamAddress, List.mem_range'_1] using hv
    dsimp only [Wire] at *
    omega
  · rfl

theorem o3sSplitExact_bankPreserving (Q : Point) :
    BankPreserving BatchedPointReady (fun _ => o3sSplitExact Q) where
  valid _ s hs := o3sSplitExact_ready Q s hs
  bank _ s _ v hv := o3sSplitExact_bank Q s v hv

/-- Off the two sub-events the split map is the exact reference. -/
theorem o3sSplitState_eq_exact (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (s : BasisState)
    (hs : BatchedPointReady s) (P : Point) (hP : pointStateCoordinates s = fig14PointEncoding P)
    (hL : P ∉ fig14ExceptionalPoints (o3sLeftAddend (o3sLeftDigit s)))
    (hR : P + o3sLeftAddend (o3sLeftDigit s) ∉
      fig14ExceptionalPoints (o3sRightAddend Q (o3sRightDigit s))) :
    o3sSplitState Q s = o3sSplitExact Q s :=
  (o3sSplitState_digit Q hQ hn s hs P hP hL hR).trans (o3sSplitExact_point Q s P hP).symm

/-! ## The step form (a written bank word, then the bank cleared) -/

/-- On a bank holding the 16-bit word `input`, the two digits are its high nine and low seven bits. -/
theorem o3sDigits_assigned (input : List Bool) (hi : input.length = 16) (t : BasisState) :
    o3sLeftDigit (phaseWordState streamAddress input t) = boolWordToNat input / 128 ∧
    o3sRightDigit (phaseWordState streamAddress input t) = boolWordToNat input % 128 := by
  have hi' : input.length = streamAddress.length := hi.trans (by decide +kernel)
  have ha : tableAddressValue (List.range' 855 16) (phaseWordState streamAddress input t) =
      boolWordToNat input := by
    have word := phaseWordState_word streamAddress (by decide +kernel) input hi' t
    rw [o3s_address_word]
    exact congrArg boolWordToNat word
  have hsplit : tableAddressValue (List.range' 855 16) (phaseWordState streamAddress input t) =
      o3sRightDigit (phaseWordState streamAddress input t) +
        128 * o3sLeftDigit (phaseWordState streamAddress input t) := by
    rw [show List.range' 855 16 = List.range' 855 7 ++ List.range' 862 9 from rfl,
      o3s_tableAddressValue_append]
    rfl
  have hr := o3sRightDigit_lt (phaseWordState streamAddress input t)
  rw [ha] at hsplit
  omega

/-- One split step on a point-written state with a clean bank, off the two sub-events: write the
bank word, apply the split map, clear the bank. -/
theorem o3s_split_assigned_clear (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (P : Point)
    (s : BasisState) (hs : FirstWindowInput s) (hz : Clean streamAddress s) (input : List Bool)
    (hi : input.length = 16)
    (hL : P ∉ fig14ExceptionalPoints (o3sLeftAddend (boolWordToNat input / 128)))
    (hR : P + o3sLeftAddend (boolWordToNat input / 128) ∉
      fig14ExceptionalPoints (o3sRightAddend Q (boolWordToNat input % 128))) :
    mapStep (o3sSplitState Q) input (pointWrite P s) =
      pointWrite (P + o3sLeftAddend (boolWordToNat input / 128) +
        o3sRightAddend Q (boolWordToNat input % 128)) s := by
  have hv : BatchedPointReady (phaseWordState streamAddress input (pointWrite P s)) :=
    phaseWordState_preserves BatchedPointReady streamAddress batchedPointReady_bankStable
      input _ (pointWrite_batchedReady P s (firstWindowInput_ready s hs))
  have hc : Clean streamAddress (pointWrite P s) := by
    intro v hv
    have hp := (show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv
    simpa only [pointWrite, if_neg hp] using hz v hv
  obtain ⟨hdL, hdR⟩ := o3sDigits_assigned input hi (pointWrite P s)
  rw [mapStep, o3sSplitState_digit Q hQ hn _ hv P (assigned_point_coordinates input s P)
      (by rw [hdL]; exact hL) (by rw [hdL, hdR]; exact hR), hdL, hdR,
    clear_assigned_point streamAddress input (pointWrite P s) hc (by decide +kernel),
    pointWrite_overwrite]

/-- The exact reference's step: it writes the full digit sum on every point-written state. -/
theorem o3sExact_assigned_clear (Q : Point) (P : Point) (s : BasisState) (hz : Clean streamAddress s)
    (input : List Bool) (hi : input.length = 16) :
    mapStep (o3sSplitExact Q) input (pointWrite P s) =
      pointWrite (P + o3sLeftAddend (boolWordToNat input / 128) +
        o3sRightAddend Q (boolWordToNat input % 128)) s := by
  have hc : Clean streamAddress (pointWrite P s) := by
    intro v hv
    have hp := (show ∀ v ∈ streamAddress, v ∉ pointLogicalWires by decide +kernel) v hv
    simpa only [pointWrite, if_neg hp] using hz v hv
  obtain ⟨hdL, hdR⟩ := o3sDigits_assigned input hi (pointWrite P s)
  rw [mapStep, o3sSplitExact_point Q _ P (assigned_point_coordinates input s P), hdL, hdR,
    clear_assigned_point streamAddress input (pointWrite P s) hc (by decide +kernel),
    pointWrite_overwrite]

/-! ## Non-vacuity -/

/-- For any two addends, one of `0•G, …, 8•G` avoids both sub-events (each exceptional set has at
most four points, and `G` has order `order > 8`). -/
theorem exists_split_nonexceptional (CL CR : Point) :
    ∃ k : Nat, k < 9 ∧ k • G ∉ fig14ExceptionalPoints CL ∧
      k • G + CL ∉ fig14ExceptionalPoints CR := by
  classical
  by_contra h
  push_neg at h
  have hinj : Set.InjOn (fun k : Nat => k • G) ↑(Finset.range 9) := by
    intro a ha b hb hab
    have hlt : ∀ c ∈ (↑(Finset.range 9) : Set Nat), c ∈ Set.Iio (addOrderOf G) := by
      intro c hc
      simp only [Finset.coe_range, Set.mem_Iio] at hc ⊢
      rw [generator_order]
      exact lt_of_lt_of_le hc (by decide)
    exact nsmul_injOn_Iio_addOrderOf (hlt a ha) (hlt b hb) hab
  have hsub : (Finset.range 9).image (fun k : Nat => k • G) ⊆
      fig14ExceptionalPoints CL ∪ (fig14ExceptionalPoints CR).image (fun R => R - CL) := by
    intro P hP
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hP
    by_cases h1 : k • G ∈ fig14ExceptionalPoints CL
    · exact Finset.mem_union_left _ h1
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨_, h k (Finset.mem_range.mp hk) h1, add_sub_cancel_right _ _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hc
  have h1 := fig14ExceptionalPoints_card_le CL
  have h2 := (Finset.card_image_le (s := fig14ExceptionalPoints CR) (f := fun R => R - CL)).trans
    (fig14ExceptionalPoints_card_le CR)
  have h3 := Finset.card_union_le (fig14ExceptionalPoints CL)
    ((fig14ExceptionalPoints CR).image (fun R => R - CL))
  omega

/-- The hypotheses of `o3sSplitState_digit` are satisfiable for every eligible key and every
ready state: some multiple of `G` written into it avoids both sub-events. -/
theorem o3sSplitState_digit_nonvacuous (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (s : BasisState) (hs : BatchedPointReady s) :
    ∃ P : Point, P ∉ fig14ExceptionalPoints (o3sLeftAddend (o3sLeftDigit s)) ∧
      P + o3sLeftAddend (o3sLeftDigit s) ∉
        fig14ExceptionalPoints (o3sRightAddend Q (o3sRightDigit s)) ∧
      o3sSplitState Q (pointWrite P s) = pointWrite (P + o3sLeftAddend (o3sLeftDigit s) +
        o3sRightAddend Q (o3sRightDigit s)) s := by
  obtain ⟨k, _, hL, hR⟩ := exists_split_nonexceptional (o3sLeftAddend (o3sLeftDigit s))
    (o3sRightAddend Q (o3sRightDigit s))
  refine ⟨k • G, hL, hR, ?_⟩
  have h := o3sSplitState_digit Q hQ hn (pointWrite (k • G) s) (pointWrite_batchedReady _ s hs)
    (k • G) (pointWrite_coordinates _ s)
    (by rw [o3sLeftDigit_pointWrite]; exact hL)
    (by rw [o3sLeftDigit_pointWrite, o3sRightDigit_pointWrite]; exact hR)
  rw [h, o3sLeftDigit_pointWrite, o3sRightDigit_pointWrite, pointWrite_overwrite]

/-- The step form's hypotheses are satisfiable for every eligible key and every 16-bit bank word,
on R0's start state. -/
theorem o3s_split_assigned_clear_nonvacuous (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (input : List Bool) (hi : input.length = 16) :
    ∃ P : Point, P ∉ fig14ExceptionalPoints (o3sLeftAddend (boolWordToNat input / 128)) ∧
      P + o3sLeftAddend (boolWordToNat input / 128) ∉
        fig14ExceptionalPoints (o3sRightAddend Q (boolWordToNat input % 128)) ∧
      mapStep (o3sSplitState Q) input (pointWrite P (zeroBasisState[836 ↦ true])) =
        pointWrite (P + o3sLeftAddend (boolWordToNat input / 128) +
          o3sRightAddend Q (boolWordToNat input % 128)) (zeroBasisState[836 ↦ true]) := by
  obtain ⟨k, _, hL, hR⟩ := exists_split_nonexceptional (o3sLeftAddend (boolWordToNat input / 128))
    (o3sRightAddend Q (boolWordToNat input % 128))
  refine ⟨k • G, hL, hR, o3s_split_assigned_clear Q hQ hn _ _ firstWindowInput_start ?_ input hi hL hR⟩
  intro v hv
  have hb : 855 ≤ v ∧ v < 871 := by simpa [streamAddress, List.mem_range'_1] using hv
  simp [upd, zeroBasisState, show v ≠ 836 by dsimp only [Wire] at *; omega]

/-- The instantiated split window, under any constant read, uses only B1's 855 labels. -/
theorem o3sSplitWindow_support (start : Nat) (read : ConstantBit 983040 → Bool)
    (history : Fin start → Bool) :
    ((o3sSplitWindow.program start).instantiate read history).wires ⊆ b1Support :=
  (straight_instantiate_support _ read history).trans (o3sSplitWindow_support_static start)

/-- A concrete ready state: R0's start state `zeroBasisState[836 ↦ true]`. -/
theorem o3s_start_ready : BatchedPointReady (zeroBasisState[836 ↦ true]) :=
  firstWindowInput_ready _ firstWindowInput_start

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
