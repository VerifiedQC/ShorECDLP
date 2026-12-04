import ShorECDLP.Submission.«2607_13816».Challenge.B1Axis

/-!
# B1.6: Parseval for the two-axis round kernel

B1.5 compares B1's round with the exact reference through `twoAxesBasisState_sub` (`B1Axis.lean`):
on each output path `o = (firstOut, lp, rp)` the two branch states differ by `Σ_x K(o, x) • v x`, a
sum over the input words `x = (firstIn, inputsL, inputsR)` with the window-independent Fourier
weights `K`. This file proves the Parseval identity for that kernel:

  `Σ_o normSq (Σ_x K(o, x) • v x) = 2^-(16·(1 + |left| + |right|)) · Σ_x normSq (v x)`,

which is `2^-464 · Σ_x normSq (v x)` for R0's 15 left and 13 right windows.

- **One window** (`fourierBitAmplitude_orthogonal`): the rows of `fourierBitAmplitude` are orthonormal,
  `Σ_bs conj(amp xs prior bs) · amp xs' prior bs = [xs = xs']`, by the bit recursion: the two Hadamard
  rows `xResetCoeff · a` are orthogonal and the history phases have modulus one.
- **One axis** (`axisInputWeight_orthogonal`): by induction over the windows, summing the later outputs
  first. A window's prior depends only on earlier outputs, so the inner sum is the induction hypothesis
  at that prior.
- **Two axes** (`twoAxesKernel_orthogonal`) and **Parseval** for any orthogonal kernel (`list_parseval`),
  then `twoAxesKernelState_parseval` and the form B1.5 uses, `twoAxesBasisState_sub_parseval`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
noncomputable section
attribute [local irreducible] fourierOutcomes

/-! ## List sums -/

theorem b1p_sum_flatMap {A B : Type} [AddCommMonoid B] (xs : List A) (f : A → List B) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem b1p_sum_comm {A B M : Type} [AddCommMonoid M] (xs : List A) (ys : List B) (f : A → B → M) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← List.sum_map_add]

/-- On a duplicate-free list, an indicator sum picks out one term. -/
theorem b1p_sum_ite_eq {A M : Type} [AddCommMonoid M] [DecidableEq A] (xs : List A) (hx : xs.Nodup)
    (x : A) (hmem : x ∈ xs) (g : A → M) :
    (xs.map (fun y => if x = y then g y else 0)).sum = g x := by
  induction xs with
  | nil => simp at hmem
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hx
    simp only [List.map_cons, List.sum_cons]
    by_cases he : x = y
    · have hz : (ys.map (fun z => if x = z then g z else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro m hm
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
        have hxz : ¬ (x = z) := fun h => hy (by rw [← he, h]; exact hz)
        rw [if_neg hxz]
      rw [if_pos he, hz, add_zero, he]
    · rw [if_neg he, zero_add]
      exact ih hys ((List.mem_cons.mp hmem).resolve_left he)

theorem b1p_re_sum {A : Type} (xs : List A) (f : A → ℂ) :
    (xs.map f).sum.re = (xs.map (fun x => (f x).re)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem inner_list_sum_left {A : Type} (xs : List A) (f : A → State) (φ : State) :
    inner (xs.map f).sum φ = (xs.map (fun x => inner (f x) φ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, inner_add_left, ih]

theorem inner_list_sum_right {A : Type} (xs : List A) (f : A → State) (ψ : State) :
    inner ψ (xs.map f).sum = (xs.map (fun x => inner ψ (f x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, inner_add_right, ih]

/-! ## One window: orthonormal rows of `fourierBitAmplitude` -/

private theorem b1p_conj_mul_mul (A B A' B' : ℂ) :
    starRingEnd ℂ (A * B) * (A' * B') = (starRingEnd ℂ A * A') * (starRingEnd ℂ B * B') := by
  rw [map_mul]
  ring

private theorem b1p_phase (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf
  exact Complex.exp_zero

/-- The head factor of one Fourier bit: Hadamard rows are orthogonal, phases have modulus one. -/
private theorem b1p_head (θ : ℝ) (a a' : Bool) :
    (starRingEnd ℂ (if a then Complex.exp (Complex.I * (θ : ℂ)) else 1) *
        (if a' then Complex.exp (Complex.I * (θ : ℂ)) else 1)) *
        (starRingEnd ℂ (xResetCoeff false a) * xResetCoeff false a') +
      (starRingEnd ℂ (if a then Complex.exp (Complex.I * (θ : ℂ)) else 1) *
        (if a' then Complex.exp (Complex.I * (θ : ℂ)) else 1)) *
        (starRingEnd ℂ (xResetCoeff true a) * xResetCoeff true a') =
      if a = a' then 1 else 0 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have he := b1p_phase θ
  cases a <;> cases a' <;> simp [xResetCoeff]
  · linear_combination 2 * hs
  · linear_combination (2 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) * he + 2 * hs

/-- One window: the rows of `fourierBitAmplitude` are orthonormal over the emitted outputs,
for every input length, direction and prior history. -/
theorem fourierBitAmplitude_orthogonal (dir : PhaseDir) (n : Nat) :
    ∀ (xs xs' prior : List Bool), xs.length = n → xs'.length = n →
      ((fourierOutcomes n).map (fun bs => starRingEnd ℂ (fourierBitAmplitude dir xs prior bs) *
        fourierBitAmplitude dir xs' prior bs)).sum = if xs = xs' then 1 else 0 := by
  induction n with
  | zero =>
    intro xs xs' prior hx hx'
    rw [List.length_eq_zero_iff.mp hx, List.length_eq_zero_iff.mp hx']
    simp [fourierOutcomes, fourierBitAmplitude]
  | succ n ih =>
    intro xs xs' prior hx hx'
    cases xs with
    | nil => simp at hx
    | cons a xs =>
      cases xs' with
      | nil => simp at hx'
      | cons a' xs' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hx'
        simp only [fourierOutcomes, List.map_append, List.map_map, Function.comp_def,
          List.sum_append, fourierBitAmplitude, b1p_conj_mul_mul, List.sum_map_mul_left,
          ih xs xs' (false :: prior) hx hx', ih xs xs' (true :: prior) hx hx']
        by_cases hxs : xs = xs'
        · subst hxs
          simp only [if_true, mul_one]
          rw [b1p_head]
          by_cases ha : a = a' <;> simp [ha]
        · simp [hxs]

/-! ## One axis -/

theorem axisInputWords_nodup (n : Nat) : (axisInputWords n).Nodup := by
  induction n with
  | zero => simp [axisInputWords]
  | succ n ih =>
    rw [axisInputWords, List.nodup_flatMap]
    refine ⟨fun input _ => ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    refine (fourierOutcomes_nodup 16).imp ?_
    intro i j hne
    rw [Function.onFun, List.disjoint_left]
    intro l h1 h2
    obtain ⟨r1, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨r2, _, he⟩ := List.mem_map.mp h2
    exact hne (List.cons.inj he).1.symm

theorem windowOutputPaths_mem (ws : List OddWindow) (lp : List (OddWindow × List Bool))
    (h : lp ∈ windowOutputPaths ws) :
    ∃ outs ∈ axisInputWords ws.length, lp = ws.zip outs := by
  rw [windowOutputPaths_zip] at h
  obtain ⟨outs, ho, rfl⟩ := List.mem_map.mp h
  exact ⟨outs, ho, rfl⟩

theorem windowOutputPaths_length (ws : List OddWindow) (lp : List (OddWindow × List Bool))
    (h : lp ∈ windowOutputPaths ws) : lp.length = ws.length := by
  obtain ⟨outs, ho, rfl⟩ := windowOutputPaths_mem ws lp h
  rw [List.length_zip, ((axisInputWords_mem _ _).mp ho).1, min_self]

/-- One axis: the input weights of distinct input words are orthogonal over the output paths, and
each has mass `2^-(16·|ws|)`. The prior of a window depends only on earlier outputs, so the later
outputs are summed first, at each fixed prior. -/
theorem axisInputWeight_orthogonal (ws : List OddWindow) :
    ∀ (prior : List Bool) (inputs inputs' : List (List Bool)),
      inputs ∈ axisInputWords ws.length → inputs' ∈ axisInputWords ws.length →
      ((windowOutputPaths ws).map (fun lp => starRingEnd ℂ (axisInputWeight lp prior inputs) *
        axisInputWeight lp prior inputs')).sum =
        if inputs = inputs' then ((((1:ℝ)/2) ^ (16 * ws.length) : ℝ) : ℂ) else 0 := by
  induction ws with
  | nil =>
    intro prior inputs inputs' hi hi'
    have h0 : inputs = [] := List.length_eq_zero_iff.mp ((axisInputWords_mem _ _).mp hi).1
    have h0' : inputs' = [] := List.length_eq_zero_iff.mp ((axisInputWords_mem _ _).mp hi').1
    subst h0 h0'
    simp [windowOutputPaths, axisInputWeight]
  | cons w ws ih =>
    intro prior inputs inputs' hi hi'
    obtain ⟨hl, hb⟩ := (axisInputWords_mem _ _).mp hi
    obtain ⟨hl', hb'⟩ := (axisInputWords_mem _ _).mp hi'
    cases inputs with
    | nil => simp at hl
    | cons x xs =>
      cases inputs' with
      | nil => simp at hl'
      | cons x' xs' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hl'
        have hx : x.reverse.length = 16 := by rw [List.length_reverse]; exact hb x (by simp)
        have hx' : x'.reverse.length = 16 := by rw [List.length_reverse]; exact hb' x' (by simp)
        have hxs : xs ∈ axisInputWords ws.length :=
          (axisInputWords_mem _ _).mpr ⟨hl, fun b h => hb b (List.mem_cons_of_mem _ h)⟩
        have hxs' : xs' ∈ axisInputWords ws.length :=
          (axisInputWords_mem _ _).mpr ⟨hl', fun b h => hb' b (List.mem_cons_of_mem _ h)⟩
        have hc : starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16 =
            ((((1:ℝ)/2) ^ 16 : ℝ) : ℂ) := by
          rw [map_pow, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt (by norm_num)]
          norm_num
        simp only [windowOutputPaths, List.map_flatMap, b1p_sum_flatMap, List.map_map,
          Function.comp_def, axisInputWeight, b1p_conj_mul_mul, List.sum_map_mul_left,
          ih _ xs xs' hxs hxs', List.sum_map_mul_right,
          fourierBitAmplitude_orthogonal .inverse 16 x.reverse x'.reverse prior hx hx',
          List.reverse_inj, hc]
        by_cases hxe : x = x'
        · by_cases hxse : xs = xs'
          · subst hxe hxse
            rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one, List.length_cons]
            push_cast
            ring
          · simp [hxe, hxse]
        · simp [hxe]

/-! ## Parseval for an orthogonal kernel -/

/-- Parseval for a kernel whose columns are orthogonal with common mass `κ`, on duplicate-free
inputs: `Σ_o normSq (Σ_x K o x • v x) = κ · Σ_x normSq (v x)`. -/
theorem list_parseval {O X : Type} [DecidableEq X] (os : List O) (xs : List X) (hx : xs.Nodup)
    (K : O → X → ℂ) (κ : ℝ)
    (horth : ∀ x ∈ xs, ∀ x' ∈ xs,
      (os.map (fun o => starRingEnd ℂ (K o x) * K o x')).sum = if x = x' then (κ : ℂ) else 0)
    (v : X → State) :
    (os.map (fun o => normSq ((xs.map (fun x => K o x • v x)).sum))).sum =
      κ * (xs.map (fun x => normSq (v x))).sum := by
  have hT : ∀ o, normSq ((xs.map (fun x => K o x • v x)).sum) =
      (xs.map (fun x => (xs.map (fun x' =>
        starRingEnd ℂ (K o x) * K o x' * inner (v x) (v x'))).sum)).sum.re := by
    intro o
    rw [normSq, inner_list_sum_left]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [inner_list_sum_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x' _
    rw [inner_smul_smul]
  have hsum : (os.map (fun o => (xs.map (fun x => (xs.map (fun x' =>
        starRingEnd ℂ (K o x) * K o x' * inner (v x) (v x'))).sum)).sum)).sum =
      (κ : ℂ) * (xs.map (fun x => inner (v x) (v x))).sum := by
    rw [b1p_sum_comm os xs, ← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hxm
    rw [b1p_sum_comm os xs]
    have hc : ∀ x' ∈ xs, (os.map (fun o =>
        starRingEnd ℂ (K o x) * K o x' * inner (v x) (v x'))).sum =
          if x = x' then (κ : ℂ) * inner (v x) (v x') else 0 := by
      intro x' hx'
      rw [List.sum_map_mul_right, horth x hxm x' hx']
      split_ifs <;> simp
    rw [List.map_congr_left hc]
    exact b1p_sum_ite_eq xs hx x hxm (fun x' => (κ : ℂ) * inner (v x) (v x'))
  calc (os.map (fun o => normSq ((xs.map (fun x => K o x • v x)).sum))).sum
      = (os.map (fun o => (xs.map (fun x => (xs.map (fun x' =>
          starRingEnd ℂ (K o x) * K o x' * inner (v x) (v x'))).sum)).sum.re)).sum :=
        congrArg List.sum (List.map_congr_left (fun o _ => hT o))
    _ = (os.map (fun o => (xs.map (fun x => (xs.map (fun x' =>
          starRingEnd ℂ (K o x) * K o x' * inner (v x) (v x'))).sum)).sum)).sum.re :=
        (b1p_re_sum _ _).symm
    _ = ((κ : ℂ) * (xs.map (fun x => inner (v x) (v x))).sum).re := by rw [hsum]
    _ = κ * (xs.map (fun x => normSq (v x))).sum := by
        rw [Complex.re_ofReal_mul, b1p_re_sum]
        rfl

/-! ## The two-axis round kernel -/

/-- The output paths `(firstOut, lp, rp)` of a two-axis round, in the order of
`selectedSourceTwoAxesOf_basis_mass`. -/
def twoAxesOutputs (left right : List OddWindow) :
    List (List Bool × List (OddWindow × List Bool) × List (OddWindow × List Bool)) :=
  (fourierOutcomes 16).flatMap (fun firstOut => (windowOutputPaths left).flatMap (fun lp =>
    (windowOutputPaths right).map (fun rp => (firstOut, lp, rp))))

/-- The input words `(firstIn, inputsL, inputsR)` of a two-axis round. -/
def twoAxesInputs (nl nr : Nat) : List (List Bool × List (List Bool) × List (List Bool)) :=
  (fourierOutcomes 16).flatMap (fun firstIn => (axisInputWords nl).flatMap (fun inputsL =>
    (axisInputWords nr).map (fun inputsR => (firstIn, inputsL, inputsR))))

/-- The weight `K(o, x)` of `twoAxesBasisState`: it does not depend on the window maps. -/
def twoAxesKernel (o : List Bool × List (OddWindow × List Bool) × List (OddWindow × List Bool))
    (x : List Bool × List (List Bool) × List (List Bool)) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16 * fourierBitAmplitude .inverse x.1.reverse List.nil o.1 *
    axisInputWeight o.2.1 o.1.reverse x.2.1 * axisInputWeight o.2.2 List.nil x.2.2

theorem twoAxesInputs_mem (nl nr : Nat) (x : List Bool × List (List Bool) × List (List Bool)) :
    x ∈ twoAxesInputs nl nr ↔
      x.1 ∈ fourierOutcomes 16 ∧ x.2.1 ∈ axisInputWords nl ∧ x.2.2 ∈ axisInputWords nr := by
  obtain ⟨a, b, c⟩ := x
  simp only [twoAxesInputs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, c', hc, rfl, rfl, rfl⟩
    exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨a, ha, b, hb, c, hc, rfl, rfl, rfl⟩

theorem twoAxesInputs_nodup (nl nr : Nat) : (twoAxesInputs nl nr).Nodup := by
  rw [twoAxesInputs, List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ => (axisInputWords_nodup nr).map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2), ?_⟩
    refine (axisInputWords_nodup nl).imp ?_
    intro b b' hne
    rw [Function.onFun, List.disjoint_left]
    intro y h1 h2
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨c', _, he⟩ := List.mem_map.mp h2
    exact hne (Prod.mk.inj (Prod.mk.inj he).2).1.symm
  · refine (fourierOutcomes_nodup 16).imp ?_
    intro a a' hne
    rw [Function.onFun, List.disjoint_left]
    intro y h1 h2
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h1
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
    obtain ⟨b', _, hb'⟩ := List.mem_flatMap.mp h2
    obtain ⟨c', _, he⟩ := List.mem_map.mp hb'
    exact hne (Prod.mk.inj he).1.symm

/-- Two axes: the round kernel has orthogonal columns of mass `2^-(16·(1 + |left| + |right|))`. -/
theorem twoAxesKernel_orthogonal (left right : List OddWindow)
    (x x' : List Bool × List (List Bool) × List (List Bool))
    (hx : x ∈ twoAxesInputs left.length right.length)
    (hx' : x' ∈ twoAxesInputs left.length right.length) :
    ((twoAxesOutputs left right).map (fun o =>
      starRingEnd ℂ (twoAxesKernel o x) * twoAxesKernel o x')).sum =
      if x = x' then ((((1:ℝ)/2) ^ (16 * (1 + left.length + right.length)) : ℝ) : ℂ) else 0 := by
  obtain ⟨fi, iL, iR⟩ := x
  obtain ⟨fi', iL', iR'⟩ := x'
  obtain ⟨hfi, hiL, hiR⟩ := (twoAxesInputs_mem _ _ _).mp hx
  obtain ⟨hfi', hiL', hiR'⟩ := (twoAxesInputs_mem _ _ _).mp hx'
  have hf : fi.reverse.length = 16 := by rw [List.length_reverse]; exact (fourierOutcomes_mem _ _).mp hfi
  have hf' : fi'.reverse.length = 16 := by rw [List.length_reverse]; exact (fourierOutcomes_mem _ _).mp hfi'
  have hL : ∀ prior : List Bool, ((windowOutputPaths left).map (fun lp =>
      starRingEnd ℂ (axisInputWeight lp prior iL) * axisInputWeight lp prior iL')).sum =
        if iL = iL' then ((((1:ℝ)/2) ^ (16 * left.length) : ℝ) : ℂ) else 0 :=
    fun prior => axisInputWeight_orthogonal left prior iL iL' hiL hiL'
  have hR := axisInputWeight_orthogonal right List.nil iR iR' hiR hiR'
  have hc : starRingEnd ℂ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 16 =
      ((((1:ℝ)/2) ^ 16 : ℝ) : ℂ) := by
    rw [map_pow, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [twoAxesOutputs, List.map_flatMap, b1p_sum_flatMap, List.map_map, Function.comp_def,
    twoAxesKernel, b1p_conj_mul_mul, List.sum_map_mul_left, List.sum_map_mul_right, hR, hL,
    fourierBitAmplitude_orthogonal .inverse 16 fi.reverse fi'.reverse List.nil hf hf',
    List.reverse_inj, hc, Prod.mk.injEq]
  by_cases h1 : fi = fi'
  · by_cases h2 : iL = iL'
    · by_cases h3 : iR = iR'
      · subst h1 h2 h3
        simp only [and_self, if_true, mul_one]
        push_cast
        ring
      · simp [h3]
    · simp [h2]
  · simp [h1]

/-- The two-axis kernel applied to a family of states indexed by the input words: the shape of
`twoAxesBasisState`, and of the right side of `twoAxesBasisState_sub`. -/
def twoAxesKernelState (firstOut : List Bool) (lp rp : List (OddWindow × List Bool))
    (v : List Bool → List (List Bool) → List (List Bool) → State) : State :=
  (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) •
    ((fourierOutcomes 16).map (fun firstIn =>
      fourierBitAmplitude .inverse firstIn.reverse List.nil firstOut •
        ((axisInputWords lp.length).map (fun inputsL =>
          axisInputWeight lp firstOut.reverse inputsL •
            ((axisInputWords rp.length).map (fun inputsR =>
              axisInputWeight rp List.nil inputsR • v firstIn inputsL inputsR)).sum)).sum)).sum

theorem twoAxesKernelState_flat (firstOut : List Bool) (lp rp : List (OddWindow × List Bool))
    (v : List Bool → List (List Bool) → List (List Bool) → State) :
    twoAxesKernelState firstOut lp rp v =
      ((twoAxesInputs lp.length rp.length).map (fun x =>
        twoAxesKernel (firstOut, lp, rp) x • v x.1 x.2.1 x.2.2)).sum := by
  simp only [twoAxesKernelState, twoAxesInputs, twoAxesKernel, List.map_flatMap, b1p_sum_flatMap,
    List.map_map, Function.comp_def, List.smul_sum, smul_smul, mul_assoc]

/-- **B1.6, Parseval for the two-axis round kernel**: summed over every output path, the squared
norm of the kernel applied to `v` is `2^-(16·(1 + |left| + |right|))` times the total squared norm
of `v`. For R0's windows (15 left, 13 right) the factor is `2^-464`. -/
theorem twoAxesKernelState_parseval (left right : List OddWindow)
    (v : List Bool → List (List Bool) → List (List Bool) → State) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths left).map (fun lp =>
        ((windowOutputPaths right).map (fun rp =>
          normSq (twoAxesKernelState firstOut lp rp v))).sum)).sum)).sum =
      ((1:ℝ)/2) ^ (16 * (1 + left.length + right.length)) *
        ((fourierOutcomes 16).map (fun firstIn =>
          ((axisInputWords left.length).map (fun inputsL =>
            ((axisInputWords right.length).map (fun inputsR =>
              normSq (v firstIn inputsL inputsR))).sum)).sum)).sum := by
  have hl : ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths left).map (fun lp =>
        ((windowOutputPaths right).map (fun rp =>
          normSq (twoAxesKernelState firstOut lp rp v))).sum)).sum)).sum =
      ((twoAxesOutputs left right).map (fun o => normSq (((twoAxesInputs left.length right.length).map
        (fun x => twoAxesKernel o x • v x.1 x.2.1 x.2.2)).sum))).sum := by
    simp only [twoAxesOutputs, List.map_flatMap, b1p_sum_flatMap, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro firstOut _
    apply congrArg List.sum
    apply List.map_congr_left
    intro lp hlp
    apply congrArg List.sum
    apply List.map_congr_left
    intro rp hrp
    rw [twoAxesKernelState_flat, windowOutputPaths_length _ _ hlp, windowOutputPaths_length _ _ hrp]
  have hr : ((fourierOutcomes 16).map (fun firstIn =>
      ((axisInputWords left.length).map (fun inputsL =>
        ((axisInputWords right.length).map (fun inputsR =>
          normSq (v firstIn inputsL inputsR))).sum)).sum)).sum =
      ((twoAxesInputs left.length right.length).map (fun x => normSq (v x.1 x.2.1 x.2.2))).sum := by
    simp only [twoAxesInputs, List.map_flatMap, b1p_sum_flatMap, List.map_map, Function.comp_def]
  rw [hl, hr]
  exact list_parseval _ _ (twoAxesInputs_nodup _ _) twoAxesKernel _
    (fun x hx x' hx' => twoAxesKernel_orthogonal left right x x' hx hx') _

theorem leftOddIndices_length : leftOddIndices.length = 15 := by simp [leftOddIndices]
theorem rightOddIndices_length : rightOddIndices.length = 13 := by simp [rightOddIndices]

/-- Parseval on R0's layout (15 left and 13 right addition windows): the factor is `2^-464`. -/
theorem twoAxesKernelState_parseval_464
    (v : List Bool → List (List Bool) → List (List Bool) → State) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths leftOddIndices).map (fun lp =>
        ((windowOutputPaths rightOddIndices).map (fun rp =>
          normSq (twoAxesKernelState firstOut lp rp v))).sum)).sum)).sum =
      ((1:ℝ)/2) ^ 464 *
        ((fourierOutcomes 16).map (fun firstIn =>
          ((axisInputWords 15).map (fun inputsL =>
            ((axisInputWords 13).map (fun inputsR =>
              normSq (v firstIn inputsL inputsR))).sum)).sum)).sum := by
  rw [twoAxesKernelState_parseval, leftOddIndices_length, rightOddIndices_length]

/-! ## The form B1.5 uses: the difference of two round branch states -/

/-- The end state of a walk depends on the windows, not on the recorded outputs. -/
theorem axisInputEndState_zip (F : OddWindow → BasisState → BasisState) (ws : List OddWindow) :
    ∀ (outs inputs : List (List Bool)) (t : BasisState), outs.length = ws.length →
      axisInputEndState F (ws.zip outs) inputs t =
        axisInputEndState F (ws.map (fun w => (w, List.nil))) inputs t := by
  induction ws with
  | nil => intro outs inputs t _; rfl
  | cons w ws ih =>
    intro outs inputs t h
    cases outs with
    | nil => simp at h
    | cons o outs =>
      cases inputs with
      | nil => rfl
      | cons i inputs =>
        simp only [List.zip_cons_cons, List.map_cons, axisInputEndState]
        exact ih outs inputs _ (by simpa using h)

/-- **B1.6 for B1.5**: two window families whose round walks agree off the bad input words give
branch states whose differences, summed in squared norm over every output path, are
`2^-(16·(1 + |left| + |right|))` times the squared norms of `ket F(x) − ket E(x)` over the bad
words `x`. This is `twoAxesBasisState_sub` followed by `twoAxesKernelState_parseval`. -/
theorem twoAxesBasisState_sub_parseval (first : BasisState → BasisState)
    (F E : OddWindow → BasisState → BasisState) (left right : List OddWindow) (s : BasisState)
    (bad : List Bool → List (List Bool) → List (List Bool) → Bool)
    (hgood : ∀ firstIn inputsL inputsR, bad firstIn inputsL inputsR = false →
      axisInputEndState F (right.map (fun w => (w, List.nil))) inputsR
          (axisInputEndState F (left.map (fun w => (w, List.nil))) inputsL (mapStep first firstIn s)) =
        axisInputEndState E (right.map (fun w => (w, List.nil))) inputsR
          (axisInputEndState E (left.map (fun w => (w, List.nil))) inputsL (mapStep first firstIn s))) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths left).map (fun lp =>
        ((windowOutputPaths right).map (fun rp =>
          normSq (twoAxesBasisState first F firstOut lp rp s -
            twoAxesBasisState first E firstOut lp rp s))).sum)).sum)).sum =
      ((1:ℝ)/2) ^ (16 * (1 + left.length + right.length)) *
        ((fourierOutcomes 16).map (fun firstIn =>
          ((axisInputWords left.length).map (fun inputsL =>
            ((axisInputWords right.length).map (fun inputsR =>
              if bad firstIn inputsL inputsR then
                normSq (ket (axisInputEndState F (right.map (fun w => (w, List.nil))) inputsR
                    (axisInputEndState F (left.map (fun w => (w, List.nil))) inputsL
                      (mapStep first firstIn s))) -
                  ket (axisInputEndState E (right.map (fun w => (w, List.nil))) inputsR
                    (axisInputEndState E (left.map (fun w => (w, List.nil))) inputsL
                      (mapStep first firstIn s))))
              else 0)).sum)).sum)).sum := by
  let v : List Bool → List (List Bool) → List (List Bool) → State := fun firstIn inputsL inputsR =>
    if bad firstIn inputsL inputsR then
      ket (axisInputEndState F (right.map (fun w => (w, List.nil))) inputsR
          (axisInputEndState F (left.map (fun w => (w, List.nil))) inputsL (mapStep first firstIn s))) -
        ket (axisInputEndState E (right.map (fun w => (w, List.nil))) inputsR
          (axisInputEndState E (left.map (fun w => (w, List.nil))) inputsL (mapStep first firstIn s)))
    else 0
  have hstep : ∀ firstOut, ∀ lp ∈ windowOutputPaths left, ∀ rp ∈ windowOutputPaths right,
      twoAxesBasisState first F firstOut lp rp s - twoAxesBasisState first E firstOut lp rp s =
        twoAxesKernelState firstOut lp rp v := by
    intro firstOut lp hlp rp hrp
    obtain ⟨outsL, hoL, rfl⟩ := windowOutputPaths_mem left lp hlp
    obtain ⟨outsR, hoR, rfl⟩ := windowOutputPaths_mem right rp hrp
    have hL := ((axisInputWords_mem _ _).mp hoL).1
    have hR := ((axisInputWords_mem _ _).mp hoR).1
    have hzL : ∀ (G : OddWindow → BasisState → BasisState) inputs t,
        axisInputEndState G (left.zip outsL) inputs t =
          axisInputEndState G (left.map (fun w => (w, List.nil))) inputs t :=
      fun G inputs t => axisInputEndState_zip G left outsL inputs t hL
    have hzR : ∀ (G : OddWindow → BasisState → BasisState) inputs t,
        axisInputEndState G (right.zip outsR) inputs t =
          axisInputEndState G (right.map (fun w => (w, List.nil))) inputs t :=
      fun G inputs t => axisInputEndState_zip G right outsR inputs t hR
    rw [twoAxesBasisState_sub first F E firstOut (left.zip outsL) (right.zip outsR) s bad
      (by intro firstIn inputsL inputsR hb; rw [hzL, hzL, hzR, hzR]; exact hgood firstIn inputsL inputsR hb)]
    simp only [twoAxesKernelState, v, hzL, hzR]
  have hsum : ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths left).map (fun lp =>
        ((windowOutputPaths right).map (fun rp =>
          normSq (twoAxesBasisState first F firstOut lp rp s -
            twoAxesBasisState first E firstOut lp rp s))).sum)).sum)).sum =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths left).map (fun lp =>
          ((windowOutputPaths right).map (fun rp =>
            normSq (twoAxesKernelState firstOut lp rp v))).sum)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro firstOut _
    apply congrArg List.sum
    apply List.map_congr_left
    intro lp hlp
    apply congrArg List.sum
    apply List.map_congr_left
    intro rp hrp
    rw [hstep firstOut lp hlp rp hrp]
  rw [hsum, twoAxesKernelState_parseval]
  congr 1
  simp only [v, apply_ite normSq, normSq_zero]

/-! ## Sanity check: the kernel is `twoAxesBasisState`'s, and it has total mass one -/

/-- `twoAxesBasisState` is the kernel applied to the end states (definitional). -/
theorem twoAxesBasisState_eq_kernelState (first : BasisState → BasisState)
    (F : OddWindow → BasisState → BasisState) (firstOut : List Bool)
    (lp rp : List (OddWindow × List Bool)) (s : BasisState) :
    twoAxesBasisState first F firstOut lp rp s =
      twoAxesKernelState firstOut lp rp (fun firstIn inputsL inputsR =>
        ket (axisInputEndState F rp inputsR (axisInputEndState F lp inputsL (mapStep first firstIn s)))) :=
  rfl

theorem axisInputWords_length (n : Nat) : (axisInputWords n).length = 2 ^ (16 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [axisInputWords, List.length_flatMap]
    simp only [List.length_map, ih, List.map_const', List.sum_replicate, fourierOutcomes_length,
      smul_eq_mul]
    ring

/-- With every window map, the round branch states have total squared norm one over all output
paths, as the deferred form of a unitary round must: Parseval with `‖ket‖² = 1` on all
`2^(16·(1 + |left| + |right|))` input words. -/
theorem twoAxesBasisState_total_mass (first : BasisState → BasisState)
    (F : OddWindow → BasisState → BasisState) (left right : List OddWindow) (s : BasisState) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths left).map (fun lp =>
        ((windowOutputPaths right).map (fun rp =>
          normSq (twoAxesBasisState first F firstOut lp rp s))).sum)).sum)).sum = 1 := by
  let v : List Bool → List (List Bool) → List (List Bool) → State := fun firstIn inputsL inputsR =>
    ket (axisInputEndState F (right.map (fun w => (w, List.nil))) inputsR
      (axisInputEndState F (left.map (fun w => (w, List.nil))) inputsL (mapStep first firstIn s)))
  have hstep : ∀ firstOut, ∀ lp ∈ windowOutputPaths left, ∀ rp ∈ windowOutputPaths right,
      twoAxesBasisState first F firstOut lp rp s = twoAxesKernelState firstOut lp rp v := by
    intro firstOut lp hlp rp hrp
    obtain ⟨outsL, hoL, rfl⟩ := windowOutputPaths_mem left lp hlp
    obtain ⟨outsR, hoR, rfl⟩ := windowOutputPaths_mem right rp hrp
    have hL := ((axisInputWords_mem _ _).mp hoL).1
    have hR := ((axisInputWords_mem _ _).mp hoR).1
    rw [twoAxesBasisState_eq_kernelState]
    simp only [v, axisInputEndState_zip F left outsL _ _ hL, axisInputEndState_zip F right outsR _ _ hR]
  have hsum : ((fourierOutcomes 16).map (fun firstOut =>
      ((windowOutputPaths left).map (fun lp =>
        ((windowOutputPaths right).map (fun rp =>
          normSq (twoAxesBasisState first F firstOut lp rp s))).sum)).sum)).sum =
      ((fourierOutcomes 16).map (fun firstOut =>
        ((windowOutputPaths left).map (fun lp =>
          ((windowOutputPaths right).map (fun rp =>
            normSq (twoAxesKernelState firstOut lp rp v))).sum)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro firstOut _
    apply congrArg List.sum
    apply List.map_congr_left
    intro lp hlp
    apply congrArg List.sum
    apply List.map_congr_left
    intro rp hrp
    rw [hstep firstOut lp hlp rp hrp]
  rw [hsum, twoAxesKernelState_parseval]
  simp only [v, normSq_ket, List.map_const', List.sum_replicate, axisInputWords_length,
    fourierOutcomes_length, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← pow_add, ← pow_add,
    show 16 + (16 * left.length + 16 * right.length) = 16 * (1 + left.length + right.length) by ring,
    Nat.cast_pow, ← mul_pow]
  norm_num

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
