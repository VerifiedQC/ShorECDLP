import ShorECDLP.Submission.«2607_13816».Window.CharacterMixture

/-!
# A3.3d, part 2: the character mass with a right offset and a translation

R0's `asymmetric_point_character_mass` (`Window/CharacterMixture.lean`) turns the normalized double
Fourier sum over point kets `(a + d·b)•P` into the character-mixture law `asymmetricPairMass`.
The A3 round differs in two ways (A3-design §2.5, §3.3):

- the right axis carries the offset gates, so the amplitude of the right value `b` gains `e^{2πi·φ·b}`;
- the first window loads no constant, so every point is translated by a fixed `c•P`
  (the dropped table constant).

`offset_point_character_sum` expands that sum in the cyclic character basis: the offset shifts the
right phase to `k·d/r + φ`, and the translation multiplies the `k`-th component by the unit phase
`e^{2πi·k·c/r}`. `offset_point_character_mass` takes the Born mass: the unit phases drop out, and the
law is `(1/r) Σ_k |A_n(k/r, x)|²·|A_m((d·k mod r)/r + φ, y)|²`, which is `offsetPairMass r n m d φ`
of A3.1a (`OrderFinding/OffsetPair.lean`) written out.
-/

namespace ShorECDLP.Paper2607_13816
open Classical Quantum ShorECDLP.Secp256k1 Quantum.PhaseEstimation Quantum.OrderFinding
open scoped BigOperators
noncomputable section

private theorem a3_list_sum_mul_left {α : Type} (xs : List α) (f : α → ℂ) (c : ℂ) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem a3_eigenvalue_natCast (k : Nat) : eigenvalue (k : ℝ) = 1 := by
  unfold eigenvalue
  have h : Complex.I * (((2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- The phase amplitude is periodic in the phase with period 1. -/
theorem paperPhaseAmplitude_add_nat (p : Nat) (θ : ℝ) (j value : Nat) :
    paperPhaseAmplitude p (θ + j) value = paperPhaseAmplitude p θ value := by
  unfold paperPhaseAmplitude
  have hd : θ + (j:ℝ) - (value:ℝ)/(2^p:Nat) = (θ - (value:ℝ)/(2^p:Nat)) + j := by ring
  rw [hd, eigenvalue_add, a3_eigenvalue_natCast, mul_one]

/-- `paperPhaseAmplitude_mod` with an added offset. -/
theorem paperPhaseAmplitude_mod_add (p r x value : Nat) (φ : ℝ) (hr : 0 < r) :
    paperPhaseAmplitude p ((x:ℝ)/(r:ℝ) + φ) value =
      paperPhaseAmplitude p (((x%r:Nat):ℝ)/(r:ℝ) + φ) value := by
  have he : (x:ℝ)/(r:ℝ) + φ = (((x%r:Nat):ℝ)/(r:ℝ) + φ) + (x/r:Nat) := by
    have h : (x:ℝ) = ((x%r:Nat):ℝ) + (r:ℝ)*(x/r:Nat) := by exact_mod_cast (Nat.mod_add_div x r).symm
    rw [h]
    have hn : (r:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [he, paperPhaseAmplitude_add_nat]

/-- `weighted_point_character_sum` with a translation `c•P`: the `k`-th character component gains the
unit phase `e^{2πi·(k/r)·c}`. -/
theorem shifted_point_character_sum {r : Nat} (hr : Nat.Prime r) (P : Point)
    (horder : addOrderOf P = r) (s : BasisState) (xs ys : List Nat)
    (f g : Nat → ℂ) (d c : Nat) :
    (xs.map (fun a => (ys.map (fun b => (f a * g b) •
      ket (pointWrite ((a+d*b+c) • P) s))).sum)).sum =
    (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • ∑ k : Fin r,
      (eigenvalue (((k.val:ℝ)/(r:ℝ))*c) *
       (((xs.map (fun a => f a * eigenvalue (((k.val:ℝ)/(r:ℝ))*a))).sum) *
        ((ys.map (fun b => g b * eigenvalue (((k.val*d:Nat):ℝ)/(r:ℝ)*b))).sum))) •
        pointCyclicState P s k := by
  have hw := weighted_point_character_sum hr P horder s (xs.map (· + c)) ys (fun a => f (a - c)) g d
  simp only [List.map_map, Function.comp_def, Nat.add_sub_cancel] at hw
  have hpt (a b : Nat) : a + c + d * b = a + d * b + c := by ring
  simp only [hpt] at hw
  rw [hw]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have hs : (xs.map (fun a => f a * eigenvalue (((k.val:ℝ)/(r:ℝ)) * ((a + c : Nat) : ℝ)))).sum =
      eigenvalue (((k.val:ℝ)/(r:ℝ))*c) * (xs.map (fun a => f a * eigenvalue (((k.val:ℝ)/(r:ℝ))*a))).sum := by
    rw [← a3_list_sum_mul_left]
    congr 1
    apply List.map_congr_left
    intro a _
    push_cast
    rw [mul_add, eigenvalue_add]
    ring
  rw [hs]
  ring

/-- The normalized double Fourier sum with a right offset `φ` and a translation `c•P` has the shifted
product amplitudes; the `k`-th component carries the unit phase `e^{2πi·(k/r)·c}`. -/
theorem offset_point_character_sum {r : Nat} (hr : Nat.Prime r) (P : Point)
    (horder : addOrderOf P = r) (s : BasisState) (n m d c : Nat) (φ : ℝ) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = m) :
    let N : ℂ := ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^n) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^m)
    (N*N) • ((fourierOutcomes n).map (fun a => ((fourierOutcomes m).map (fun b =>
      (dyadicFourierKernel .inverse n (boolWordToNat a) (fourierWordLSB x) *
       (dyadicFourierKernel .inverse m (boolWordToNat b) (fourierWordLSB y) *
         eigenvalue (φ * boolWordToNat b))) •
       ket (pointWrite ((boolWordToNat a+d*boolWordToNat b+c) • P) s))).sum)).sum =
    (((Real.sqrt r)⁻¹:ℝ):ℂ) • ∑ k : Fin r,
      (eigenvalue (((k.val:ℝ)/(r:ℝ))*c) *
       (paperPhaseAmplitude n ((k.val:ℝ)/(r:ℝ)) (fourierWordLSB x) *
        paperPhaseAmplitude m (((k.val*d:Nat):ℝ)/(r:ℝ) + φ) (fourierWordLSB y))) •
        pointCyclicState P s k := by
  dsimp only
  have hw := shifted_point_character_sum hr P horder s
    ((fourierOutcomes n).map boolWordToNat) ((fourierOutcomes m).map boolWordToNat)
    (fun a => dyadicFourierKernel .inverse n a (fourierWordLSB x))
    (fun b => dyadicFourierKernel .inverse m b (fourierWordLSB y) * eigenvalue (φ * b)) d c
  simp only [List.map_map, Function.comp_def] at hw
  rw [hw, smul_comm]
  apply congrArg (fun v : State => (((Real.sqrt r)⁻¹:ℝ):ℂ) • v)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul]
  have ha := phaseWord_weighted_sum ((k.val:ℝ)/(r:ℝ)) n x hx
  have hb := phaseWord_weighted_sum (((k.val*d:Nat):ℝ)/(r:ℝ) + φ) m y hy
  have hg (bs : List Bool) :
      dyadicFourierKernel .inverse m (boolWordToNat bs) (fourierWordLSB y) *
          eigenvalue (φ * (boolWordToNat bs : ℝ)) *
          eigenvalue (((k.val*d:Nat):ℝ)/(r:ℝ) * (boolWordToNat bs : ℝ)) =
        dyadicFourierKernel .inverse m (boolWordToNat bs) (fourierWordLSB y) *
          eigenvalue ((((k.val*d:Nat):ℝ)/(r:ℝ) + φ) * (boolWordToNat bs : ℝ)) := by
    rw [add_mul, eigenvalue_add]
    ring
  simp only [hg]
  rw [← ha, ← hb]
  congr 1
  ring

/-- The Born mass of the offset, translated double Fourier sum is the offset character mixture
`(1/r) Σ_k |A_n(k/r, x)|²·|A_m((d·k mod r)/r + φ, y)|²` (`offsetPairMass r n m d φ out`, unfolded).
The translation `c•P` drops out. -/
theorem offset_point_character_mass {r : Nat} (hr : Nat.Prime r) (P : Point)
    (horder : addOrderOf P = r) (s : BasisState) (n m d c : Nat) (φ : ℝ) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = m)
    (out : Fin (2^n) × Fin (2^m)) (hox : fourierWordLSB x = out.1.val)
    (hoy : fourierWordLSB y = out.2.val) :
    let N : ℂ := ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^n) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^m)
    normSq ((N*N) • ((fourierOutcomes n).map (fun a => ((fourierOutcomes m).map (fun b =>
      (dyadicFourierKernel .inverse n (boolWordToNat a) (fourierWordLSB x) *
       (dyadicFourierKernel .inverse m (boolWordToNat b) (fourierWordLSB y) *
         eigenvalue (φ * boolWordToNat b))) •
       ket (pointWrite ((boolWordToNat a+d*boolWordToNat b+c) • P) s))).sum)).sum) =
    (1/(r:ℝ)) * ∑ k : Fin r,
      Complex.normSq (paperPhaseAmplitude n ((k.val:ℝ)/r) out.1.val) *
        Complex.normSq (paperPhaseAmplitude m ((((d*k.val)%r:Nat):ℝ)/r + φ) out.2.val) := by
  dsimp only
  rw [offset_point_character_sum hr P horder s n m d c φ x y hx hy]
  rw [Finset.smul_sum]
  simp only [smul_smul, pointCyclicState]
  rw [cyclicState_mass hr _ (pointCyclicBasis_orthonormal P s horder)]
  have hn : Complex.normSq ((((Real.sqrt r)⁻¹:ℝ):ℂ)) = 1/(r:ℝ) := by
    simp [Complex.normSq_ofReal]
  have he (k : Fin r) : paperPhaseAmplitude m (((k.val*d:Nat):ℝ)/(r:ℝ) + φ) out.2.val =
      paperPhaseAmplitude m ((((d*k.val)%r:Nat):ℝ)/(r:ℝ) + φ) out.2.val := by
    rw [Nat.mul_comm k.val d]
    exact paperPhaseAmplitude_mod_add m r (d*k.val) out.2.val φ hr.pos
  have hu (k : Fin r) : Complex.normSq (eigenvalue (((k.val:ℝ)/(r:ℝ))*c)) = 1 := by
    unfold eigenvalue
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  simp_rw [Complex.normSq_mul, hn, hu, hox, hoy, he, one_mul]
  rw [← Finset.mul_sum]

end
end ShorECDLP.Paper2607_13816
