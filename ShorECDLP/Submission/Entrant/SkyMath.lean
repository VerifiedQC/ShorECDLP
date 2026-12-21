import ShorECDLP.Submission.Entrant.ECDSAAdd.Part1

set_option Elab.async false

/-! ### Skywalk tail: pure-math part (potentials, certificates, path sums, dyadic evaluator).
Split out of `Main` so that it builds in parallel with the circuit modules (it only needs `SkywalkNat`). -/

namespace ShorECDLP.Entrant.SkywalkTail485
open ECDSAAdd ECDSAAdd.SkywalkNat
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ### 1. Exact step kinds, adjoint forward/backward recurrences, linear invariants, and martingales -/

inductive StepKind where
  | E | O0 | O1
  deriving DecidableEq

def allKinds : List StepKind := [.E, .O0, .O1]
def eo0Kinds : List StepKind := [.E, .O0]

def stepKind (z : SkywalkNat.State) : StepKind :=
  if z.u % 2 = 0 then .E
  else if z.v ≤ z.u then .O0
  else .O1

def stepF : StepKind → Nat × Nat → Nat × Nat
  | .E,  (C, D) => (2 * C, D)
  | .O0, (C, D) => (2 * C, C + D)
  | .O1, (C, D) => (2 * D, C + D)

def stepB : StepKind → Nat × Nat → Nat × Nat
  | .E,  (u, v) => (2 * u, v)
  | .O0, (u, v) => (2 * u + v, v)
  | .O1, (u, v) => (v, 2 * u + v)

def runF (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldl (fun q k => stepF k q) p

def runB (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldr stepB p

def runBL (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldl (fun q k => stepB k q) p

theorem runF_nil (p : Nat × Nat) : runF p List.nil = p := rfl
theorem runF_cons (p : Nat × Nat) (k : StepKind) (γ : List StepKind) :
    runF p (k :: γ) = runF (stepF k p) γ := rfl
theorem runF_append (p : Nat × Nat) (γ₁ γ₂ : List StepKind) :
    runF p (γ₁ ++ γ₂) = runF (runF p γ₁) γ₂ := List.foldl_append

theorem runB_cons (p : Nat × Nat) (k : StepKind) (γ : List StepKind) :
    runB p (k :: γ) = stepB k (runB p γ) := rfl

theorem runBL_reverse (p : Nat × Nat) (γ : List StepKind) : runBL p γ.reverse = runB p γ := by
  induction γ generalizing p with
  | nil => rfl
  | cons k γ ih => simp [runBL, runB, List.foldl_append, ih]

theorem step_of_u_zero {z : SkywalkNat.State} (h : z.u = 0) : SkywalkNat.step z = z := by
  unfold SkywalkNat.step; rw [if_pos h]

theorem iter_of_u_zero {z : SkywalkNat.State} (h : z.u = 0) (k : Nat) :
    (SkywalkNat.step^[k] z).u = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', step_of_u_zero ih]; exact ih

theorem stepB_step (z : SkywalkNat.State) (hu : 0 < z.u) (hvodd : z.v % 2 = 1) :
    stepB (stepKind z) ((SkywalkNat.step z).u, (SkywalkNat.step z).v) = (z.u, z.v) := by
  unfold stepKind SkywalkNat.step
  have hne : z.u ≠ 0 := by omega
  rw [if_neg hne]
  split_ifs with he hle
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)

theorem stepF_dot (k : StepKind) (C D u v : Nat) :
    (stepF k (C, D)).1 * u + (stepF k (C, D)).2 * v =
      C * (stepB k (u, v)).1 + D * (stepB k (u, v)).2 := by
  cases k <;> dsimp only [stepF, stepB] <;> ring

theorem runF_runB_dot (γ : List StepKind) (C D u v : Nat) :
    (runF (C, D) γ).1 * u + (runF (C, D) γ).2 * v =
      C * (runB (u, v) γ).1 + D * (runB (u, v) γ).2 := by
  induction γ generalizing C D with
  | nil => simp [runF, runB]
  | cons k γ ih =>
    rw [runF_cons, runB_cons]
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 := stepF_dot k C D (runB (u, v) γ).1 (runB (u, v) γ).2
    simpa only [Prod.mk.eta] using h1.trans h2

theorem stepF_pos (k : StepKind) {C D : Nat} (hC : 0 < C) (hD : 0 < D) :
    0 < (stepF k (C, D)).1 ∧ 0 < (stepF k (C, D)).2 := by
  cases k <;> dsimp only [stepF] <;> omega

theorem runF_pos (γ : List StepKind) {C D : Nat} (hC : 0 < C) (hD : 0 < D) :
    0 < (runF (C, D) γ).1 ∧ 0 < (runF (C, D) γ).2 := by
  induction γ generalizing C D with
  | nil => exact ⟨hC, hD⟩
  | cons k γ ih => have h1 := stepF_pos k hC hD; exact ih h1.1 h1.2

theorem runF_mul (γ : List StepKind) (c A B : Nat) :
    runF (c * A, c * B) γ = (c * (runF (A, B) γ).1, c * (runF (A, B) γ).2) := by
  induction γ generalizing A B with
  | nil => rfl
  | cons k γ ih =>
    rw [runF_cons, runF_cons]
    cases k <;> dsimp only [stepF]
    · rw [show 2 * (c * A) = c * (2 * A) by ring]; exact ih (2 * A) B
    · rw [show 2 * (c * A) = c * (2 * A) by ring, show c * A + c * B = c * (A + B) by ring]
      exact ih (2 * A) (A + B)
    · rw [show 2 * (c * B) = c * (2 * B) by ring, show c * A + c * B = c * (A + B) by ring]
      exact ih (2 * B) (A + B)

theorem runF_mono_2 (γ : List StepKind) {C₁ C₂ D₁ D₂ : Nat} (hC : C₁ ≤ C₂) (hD : D₁ ≤ D₂) :
    (runF (C₁, D₁) γ).1 ≤ (runF (C₂, D₂) γ).1 ∧ (runF (C₁, D₁) γ).2 ≤ (runF (C₂, D₂) γ).2 := by
  induction γ generalizing C₁ C₂ D₁ D₂ with
  | nil => exact ⟨hC, hD⟩
  | cons k γ ih =>
    rw [runF_cons, runF_cons]
    cases k <;> dsimp only [stepF] <;> exact ih (by omega) (by omega)

theorem runF_max_le (γ : List StepKind) (C D : Nat) :
    max (runF (C, D) γ).1 (runF (C, D) γ).2 ≤ 2 ^ γ.length * max C D := by
  induction γ generalizing C D with
  | nil => simp [runF]
  | cons k γ ih =>
    rw [runF_cons, List.length_cons, pow_succ']
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 : max (stepF k (C, D)).1 (stepF k (C, D)).2 ≤ 2 * max C D := by
      cases k <;> dsimp only [stepF] <;> omega
    exact h1.trans (by rw [show 2 * 2 ^ γ.length * max C D = 2 ^ γ.length * (2 * max C D) by ring]; exact Nat.mul_le_mul_left _ h2)

theorem stepB_pos (k : StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (stepB k (u, v)).1 ∧ 0 < (stepB k (u, v)).2 := by
  cases k <;> dsimp only [stepB] <;> omega

theorem runB_pos (γ : List StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (runB (u, v) γ).1 ∧ 0 < (runB (u, v) γ).2 := by
  induction γ with
  | nil => exact ⟨hu, hv⟩
  | cons k γ ih => exact stepB_pos k ih.1 ih.2

theorem runBL_pos (γ : List StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (runBL (u, v) γ).1 ∧ 0 < (runBL (u, v) γ).2 := by
  have h := runB_pos γ.reverse hu hv
  rwa [← runBL_reverse, List.reverse_reverse] at h

theorem stepF_coprime_even_odd (k : StepKind) {C D : Nat}
    (hc : C.Coprime D) (hCe : C % 2 = 0) (hDo : D % 2 = 1) :
    (stepF k (C, D)).1.Coprime (stepF k (C, D)).2 ∧
      (stepF k (C, D)).1 % 2 = 0 ∧ (stepF k (C, D)).2 % 2 = 1 := by
  cases k
  · refine ⟨?_, by dsimp [stepF]; omega, hDo⟩
    dsimp only [stepF]
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hDo)).mul_left hc
  · refine ⟨?_, by dsimp [stepF]; omega, by dsimp [stepF]; omega⟩
    dsimp only [stepF]
    have h1 : C.Coprime (C + D) := by
      change C.gcd (C + D) = 1; rw [add_comm C D, Nat.gcd_add_self_right]; exact hc
    have h2 : (2 : Nat).Coprime (C + D) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    exact h2.mul_left h1
  · refine ⟨?_, by dsimp [stepF]; omega, by dsimp [stepF]; omega⟩
    dsimp only [stepF]
    have h1 : D.Coprime (C + D) := by
      change D.gcd (C + D) = 1; rw [Nat.gcd_add_self_right, Nat.gcd_comm]; exact hc
    have h2 : (2 : Nat).Coprime (C + D) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    exact h2.mul_left h1

theorem runF_coprime_even_odd (γ : List StepKind) {C D : Nat}
    (hc : C.Coprime D) (hCe : C % 2 = 0) (hDo : D % 2 = 1) :
    (runF (C, D) γ).1.Coprime (runF (C, D) γ).2 ∧
      (runF (C, D) γ).1 % 2 = 0 ∧ (runF (C, D) γ).2 % 2 = 1 := by
  induction γ generalizing C D with
  | nil => exact ⟨hc, hCe, hDo⟩
  | cons k γ ih => have h1 := stepF_coprime_even_odd k hc hCe hDo; exact ih h1.1 h1.2.1 h1.2.2

theorem stepF_det (k : StepKind) (A B C D : Nat) :
    (((stepF k (A, B)).1 : ℤ) * (stepF k (C, D)).2 - ((stepF k (A, B)).2 : ℤ) * (stepF k (C, D)).1) =
      (if k = .O1 then -2 else 2) * ((A : ℤ) * D - (B : ℤ) * C) := by
  cases k <;> simp only [stepF, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, reduceCtorEq, ↓reduceIte] <;> ring

theorem runF_det_abs (γ : List StepKind) (A B C D : Nat) :
    ∃ sgn : Bool,
      (((runF (A, B) γ).1 : ℤ) * (runF (C, D) γ).2 - ((runF (A, B) γ).2 : ℤ) * (runF (C, D) γ).1) =
        (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ γ.length * ((A : ℤ) * D - (B : ℤ) * C) := by
  induction γ generalizing A B C D with
  | nil => exact ⟨true, by simp [runF]⟩
  | cons k γ ih =>
    rw [runF_cons, runF_cons, List.length_cons, pow_succ']
    obtain ⟨sgn, hs⟩ := ih (stepF k (A, B)).1 (stepF k (A, B)).2 (stepF k (C, D)).1 (stepF k (C, D)).2
    have hd := stepF_det k A B C D
    simp only [Prod.mk.eta] at hs
    rw [hs, hd]
    cases k <;> cases sgn
    · exact ⟨false, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨false, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨false, by simp; ring⟩

def traceKinds (z : SkywalkNat.State) : Nat → List StepKind
  | 0 => []
  | n + 1 => stepKind z :: traceKinds (SkywalkNat.step z) n

theorem traceKinds_length (z : SkywalkNat.State) (n : Nat) : (traceKinds z n).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [traceKinds, ih]

theorem traceKinds_add (z : SkywalkNat.State) (a b : Nat) :
    traceKinds z (a + b) = traceKinds z a ++ traceKinds (SkywalkNat.step^[a] z) b := by
  induction a generalizing z with
  | zero => simp [traceKinds]
  | succ a ih =>
    rw [Nat.succ_add, traceKinds, traceKinds, List.cons_append, Function.iterate_succ_apply]
    exact congrArg (stepKind z :: ·) (ih (SkywalkNat.step z))

theorem runB_traceKinds (z : SkywalkNat.State) (n : Nat) (hv0 : 0 < z.v) (hvodd : z.v % 2 = 1)
    (halive : ∀ i < n, 0 < (SkywalkNat.step^[i] z).u) :
    runB ((SkywalkNat.step^[n] z).u, (SkywalkNat.step^[n] z).v) (traceKinds z n) = (z.u, z.v) := by
  induction n generalizing z with
  | zero => simp [traceKinds, runB]
  | succ n ih =>
    rw [traceKinds, runB_cons, Function.iterate_succ_apply]
    have hv1 := SkywalkNat.step_v_odd_pos z hv0 hvodd
    have hrec := ih (SkywalkNat.step z) hv1.1 hv1.2 (fun i hi => by
      simpa only [Function.iterate_succ_apply] using halive (i + 1) (by omega))
    rw [hrec]
    exact stepB_step z (halive 0 (by omega)) hvodd

theorem iter_alive_of_u_ne_zero (z : SkywalkNat.State) {n i : Nat} (hi : i ≤ n)
    (h : (SkywalkNat.step^[n] z).u ≠ 0) : 0 < (SkywalkNat.step^[i] z).u := by
  by_contra h0
  have hz : (SkywalkNat.step^[i] z).u = 0 := by omega
  have hrew : n = (n - i) + i := by omega
  rw [hrew, Function.iterate_add_apply] at h
  exact h (iter_of_u_zero hz (n - i))

/-! ### 2. Linear Diophantine solution counting (`linear_diophantine_card` & `linear_diophantine_bounded_card`) -/

theorem linear_diophantine_card (C D N : Nat) (hC : 0 < C) (hD : 0 < D) (hc : C.Coprime D) :
    ((Finset.Ioo 0 N).filter (fun v => ∃ u > 0, C * u + D * v = N)).card ≤ N / (C * D) + 1 := by
  set S := (Finset.Ioo 0 N).filter (fun v => ∃ u > 0, C * u + D * v = N)
  by_cases hne : S.Nonempty
  · let v0 := S.min' hne
    have hv0_mem : v0 ∈ S := Finset.min'_mem S hne
    obtain ⟨u0, _, heq0⟩ := (Finset.mem_filter.mp hv0_mem).2
    have hinj : Set.InjOn (fun v => (v - v0) / C) (S : Set Nat) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ S := Finset.mem_coe.mp hv₁
      have hv₂' : v₂ ∈ S := Finset.mem_coe.mp hv₂
      have hle₁ : v0 ≤ v₁ := Finset.min'_le S v₁ hv₁'
      have hle₂ : v0 ≤ v₂ := Finset.min'_le S v₂ hv₂'
      obtain ⟨u₁, _, heq₁⟩ := (Finset.mem_filter.mp hv₁').2
      obtain ⟨u₂, _, heq₂⟩ := (Finset.mem_filter.mp hv₂').2
      have hdvd₁ : C ∣ (v₁ - v0) := by
        have hm : (v₁ - v0) * D = (u0 - u₁) * C := by
          have : D * v0 ≤ D * v₁ := Nat.mul_le_mul_left D hle₁
          have : C * u₁ ≤ C * u0 := by omega
          have : u₁ ≤ u0 := Nat.le_of_mul_le_mul_left this hC
          zify [hle₁, this] at heq0 heq₁ ⊢; linarith
        exact hc.dvd_of_dvd_mul_right ⟨u0 - u₁, by linarith⟩
      have hdvd₂ : C ∣ (v₂ - v0) := by
        have hm : (v₂ - v0) * D = (u0 - u₂) * C := by
          have : D * v0 ≤ D * v₂ := Nat.mul_le_mul_left D hle₂
          have : C * u₂ ≤ C * u0 := by omega
          have : u₂ ≤ u0 := Nat.le_of_mul_le_mul_left this hC
          zify [hle₂, this] at heq0 heq₂ ⊢; linarith
        exact hc.dvd_of_dvd_mul_right ⟨u0 - u₂, by linarith⟩
      have h1 : C * ((v₁ - v0) / C) = v₁ - v0 := Nat.mul_div_cancel' hdvd₁
      have h2 : C * ((v₂ - v0) / C) = v₂ - v0 := Nat.mul_div_cancel' hdvd₂
      dsimp only at heq; rw [heq] at h1; omega
    have hmap : Set.MapsTo (fun v => (v - v0) / C) (S : Set Nat) (Finset.range (N / (C * D) + 1) : Set Nat) := by
      intro v hv
      have hv' : v ∈ S := Finset.mem_coe.mp hv
      rw [Finset.mem_coe, Finset.mem_range]
      obtain ⟨u, hu, heq⟩ := (Finset.mem_filter.mp hv').2
      have hmul : (v - v0) / C * (C * D) < N := by
        have h1 : (v - v0) / C * C ≤ v - v0 := Nat.div_mul_le_self (v - v0) C
        have h2 : (v - v0) / C * (C * D) = (v - v0) / C * C * D := by ring
        rw [h2]
        have h3 : (v - v0) / C * C * D ≤ (v - v0) * D := Nat.mul_le_mul_right D h1
        have h4 : (v - v0) * D ≤ v * D := Nat.mul_le_mul_right D (Nat.sub_le v v0)
        have h5 : C * u ≥ 1 := Nat.mul_pos hC hu
        nlinarith
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.mul_pos hC hD)).mpr hmul.le)
    have hc_le := Finset.card_le_card_of_injOn (fun v => (v - v0) / C) hmap hinj
    simpa only [Finset.card_range] using hc_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _


/-! ### 3. Path-list enumeration, exact `EO0` odd-number bijection, and martingales -/

def pathsOf (alphabet : List StepKind) : Nat → List (List StepKind)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap (fun k => (pathsOf alphabet n).map (k :: ·))

theorem pathsOf_length (alphabet : List StepKind) (n : Nat) :
    (pathsOf alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => simp [pathsOf]
  | succ n ih =>
    simp only [pathsOf, List.length_flatMap, List.map_map, Function.comp_def, List.length_map, ih,
      List.map_const', List.sum_replicate, smul_eq_mul, pow_succ']

theorem mem_pathsOf {alphabet : List StepKind} {n : Nat} {γ : List StepKind} :
    γ ∈ pathsOf alphabet n ↔ γ.length = n ∧ ∀ k ∈ γ, k ∈ alphabet := by
  induction n generalizing γ with
  | zero =>
    simp only [pathsOf, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ n ih =>
    simp only [pathsOf, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨k, hk, γ', hγ', rfl⟩
      obtain ⟨hl, hm⟩ := ih.mp hγ'
      refine ⟨by simp [hl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk
      · exact hm x hx
    · rintro ⟨hl, hm⟩
      cases γ with
      | nil => simp at hl
      | cons k γ' =>
        refine ⟨k, hm k List.mem_cons_self, γ', ih.mpr ⟨by simpa using hl, fun x hx => hm x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

theorem mem_pathsOf_all {n : Nat} {γ : List StepKind} (hl : γ.length = n) :
    γ ∈ pathsOf allKinds n :=
  mem_pathsOf.mpr ⟨hl, fun k _ => by cases k <;> decide⟩

theorem list_sum_flatMap_real {α β : Type} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem list_sum_mul_left {α : Type} (xs : List α) (c : ℝ) (f : α → ℝ) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem list_sum_add_real {α : Type} (xs : List α) (f g : α → ℝ) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih]; ring

theorem finset_sum_range_two_mul (n : Nat) (f : Nat → ℝ) :
    ∑ k ∈ Finset.range (2 * n), f k =
      (∑ j ∈ Finset.range n, f (2 * j)) + (∑ j ∈ Finset.range n, f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem pathsOf_eo0Kinds_succ (n : Nat) (f : List StepKind → ℝ) :
    ((pathsOf eo0Kinds (n + 1)).map f).sum =
      ((pathsOf eo0Kinds n).map (fun γ => f (.E :: γ))).sum +
      ((pathsOf eo0Kinds n).map (fun γ => f (.O0 :: γ))).sum := by
  rw [pathsOf, list_sum_flatMap_real]
  simp only [List.map_map, Function.comp_def]
  change (([StepKind.E, StepKind.O0] : List StepKind).map (fun k => ((pathsOf eo0Kinds n).map (fun γ => f (k :: γ))).sum)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem pathsOf_allKinds_succ (n : Nat) (f : List StepKind → ℝ) :
    ((pathsOf allKinds (n + 1)).map f).sum =
      ((pathsOf allKinds n).map (fun γ => f (.E :: γ))).sum +
      (((pathsOf allKinds n).map (fun γ => f (.O0 :: γ))).sum +
       ((pathsOf allKinds n).map (fun γ => f (.O1 :: γ))).sum) := by
  rw [pathsOf, list_sum_flatMap_real]
  simp only [List.map_map, Function.comp_def]
  change (([StepKind.E, StepKind.O0, StepKind.O1] : List StepKind).map (fun k => ((pathsOf allKinds n).map (fun γ => f (k :: γ))).sum)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem eo0_sum_eq_aux (n a b : Nat) (g : Nat → ℝ) :
    ((pathsOf eo0Kinds n).map (fun γ => g (runF (2 ^ a, b) γ).2)).sum =
      ∑ j ∈ Finset.range (2 ^ n), g (b + 2 ^ a * j) := by
  induction n generalizing a b with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_eo0Kinds_succ]
    simp only [runF_cons, stepF]
    rw [show 2 * 2 ^ a = 2 ^ (a + 1) by rw [pow_succ'], ih (a + 1) b, ih (a + 1) (2 ^ a + b)]
    rw [pow_succ' 2 n, finset_sum_range_two_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro j _; congr 1; rw [pow_succ']; ring
    · apply Finset.sum_congr rfl; intro j _; congr 1; rw [pow_succ']; ring

theorem eo0_sum_eq (n : Nat) (g : Nat → ℝ) :
    ((pathsOf eo0Kinds n).map (fun γ => g (runF (2, 1) γ).2)).sum =
      ∑ j ∈ Finset.range (2 ^ n), g (2 * j + 1) := by
  simpa only [pow_one, add_comm 1 (2 * _)] using eo0_sum_eq_aux n 1 1 g

theorem sum_pathsAll_F (Φ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ C D : ℝ, 0 < C → 0 < D → Φ (2 * C) D + Φ (2 * C) (C + D) + Φ (2 * D) (C + D) ≤ ρ * Φ C D)
    (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => Φ (runF (C, D) γ).1 (runF (C, D) γ).2)).sum ≤
      Φ C D * ρ ^ n := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf, list_sum_flatMap_real]
    simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, runF_cons, stepF]
    have hE := ih (2 * C) D (by omega) hD
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hO1 := ih (2 * D) (C + D) (by omega) (by omega)
    have hc := hcontract (C : ℝ) (D : ℝ) (by exact_mod_cast hC) (by exact_mod_cast hD)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ n)
    have hsum : Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
        (Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n +
         Φ ((2 * D : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n) =
        (Φ (2 * (C : ℝ)) (D : ℝ) + Φ (2 * (C : ℝ)) ((C : ℝ) + (D : ℝ)) +
         Φ (2 * (D : ℝ)) ((C : ℝ) + (D : ℝ))) * ρ ^ n := by push_cast; ring
    calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
              (Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n +
               Φ ((2 * D : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n) :=
            add_le_add hE (add_le_add hO0 hO1)
      _ = _ := hsum
      _ ≤ (ρ * Φ C D) * ρ ^ n := hmul
      _ = Φ C D * ρ ^ (n + 1) := by rw [pow_succ']; ring

theorem sum_pathsEO0_F (Φ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ C D : ℝ, 0 < D → D ≤ C → Φ (2 * C) D + Φ (2 * C) (C + D) ≤ ρ * Φ C D)
    (n C D : Nat) (hD : 0 < D) (hCD : D ≤ C) :
    ((pathsOf eo0Kinds n).map (fun γ => Φ (runF (C, D) γ).1 (runF (C, D) γ).2)).sum ≤
      Φ C D * ρ ^ n := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_eo0Kinds_succ]
    simp only [runF_cons, stepF]
    have hE := ih (2 * C) D hD (by omega)
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hc := hcontract (C : ℝ) (D : ℝ) (by exact_mod_cast hD) (by exact_mod_cast hCD)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ n)
    have hsum : Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
        Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n =
        (Φ (2 * (C : ℝ)) (D : ℝ) + Φ (2 * (C : ℝ)) ((C : ℝ) + (D : ℝ))) * ρ ^ n := by push_cast; ring
    calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
              Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n := add_le_add hE hO0
      _ = _ := hsum
      _ ≤ (ρ * Φ C D) * ρ ^ n := hmul
      _ = Φ C D * ρ ^ (n + 1) := by rw [pow_succ']; ring

theorem sum_pathsAll_B (Ψ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ u v : ℝ, 0 < u → 0 < v → Ψ (2 * u) v + Ψ (2 * u + v) v + Ψ v (2 * u + v) ≤ ρ * Ψ u v)
    (n u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    ((pathsOf allKinds n).map (fun γ => Ψ (runBL (u, v) γ).1 (runBL (u, v) γ).2)).sum ≤
      Ψ u v * ρ ^ n := by
  induction n generalizing u v with
  | zero => simp [pathsOf, runBL]
  | succ n ih =>
    rw [pathsOf, list_sum_flatMap_real]
    simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, runBL, List.foldl_cons, stepB]
    have hE := ih (2 * u) v (by omega) hv
    have hO0 := ih (2 * u + v) v (by omega) hv
    have hO1 := ih v (2 * u + v) hv (by omega)
    have hc := hcontract (u : ℝ) (v : ℝ) (by exact_mod_cast hu) (by exact_mod_cast hv)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ n)
    have hsum : Ψ ((2 * u : Nat) : ℝ) (v : ℝ) * ρ ^ n +
        (Ψ ((2 * u + v : Nat) : ℝ) (v : ℝ) * ρ ^ n +
         Ψ (v : ℝ) ((2 * u + v : Nat) : ℝ) * ρ ^ n) =
        (Ψ (2 * (u : ℝ)) (v : ℝ) + Ψ (2 * (u : ℝ) + (v : ℝ)) (v : ℝ) +
         Ψ (v : ℝ) (2 * (u : ℝ) + (v : ℝ))) * ρ ^ n := by push_cast; ring
    calc _ ≤ Ψ ((2 * u : Nat) : ℝ) (v : ℝ) * ρ ^ n +
              (Ψ ((2 * u + v : Nat) : ℝ) (v : ℝ) * ρ ^ n +
               Ψ (v : ℝ) ((2 * u + v : Nat) : ℝ) * ρ ^ n) := add_le_add hE (add_le_add hO0 hO1)
      _ = _ := hsum
      _ ≤ (ρ * Ψ u v) * ρ ^ n := hmul
      _ = Ψ u v * ρ ^ (n + 1) := by rw [pow_succ']; ring


theorem sum_pathsAll_invDSq (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => 1 / ((runF (C, D) γ).2 : ℝ) ^ 2)).sum ≤
      1 / (D : ℝ) ^ 2 + (n : ℝ) / (2 * (C : ℝ) * (D : ℝ)) := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_allKinds_succ]
    simp only [runF_cons, stepF]
    have hE := ih (2 * C) D (by omega) hD
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hO1 := ih (2 * D) (C + D) (by omega) (by omega)
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have h4 : 2 / ((C : ℝ) + D) ^ 2 ≤ 1 / (2 * (C : ℝ) * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((C : ℝ) - D)]
    have halg : (n : ℝ) / (2 * (2 * (C : ℝ)) * D) + (n : ℝ) / (2 * (2 * (C : ℝ)) * ((C : ℝ) + D)) +
        (n : ℝ) / (2 * (2 * (D : ℝ)) * ((C : ℝ) + D)) = (n : ℝ) / (2 * (C : ℝ) * D) := by
      field_simp [hCR.ne', hDR.ne', (show (0 : ℝ) < C + D by positivity).ne']; ring
    have hadd := add_le_add hE (add_le_add hO0 hO1)
    push_cast at hadd ⊢
    linarith [show 1 / (D : ℝ) ^ 2 + 1 / ((C : ℝ) + D) ^ 2 + 1 / ((C : ℝ) + D) ^ 2 =
        1 / (D : ℝ) ^ 2 + 2 / ((C : ℝ) + D) ^ 2 by ring,
      show 1 / (2 * (C : ℝ) * D) + (n : ℝ) / (2 * (C : ℝ) * D) = ((n : ℝ) + 1) / (2 * (C : ℝ) * D) by ring]

theorem sum_pathsAll_invCSq_aux (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => 1 / ((runF (C, D) γ).1 : ℝ) ^ 2)).sum ≤
      (1 / 2 : ℝ) ^ n / (C : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / (D : ℝ) ^ 2 +
        (n : ℝ) / (4 * (C : ℝ) * (D : ℝ)) := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf_allKinds_succ]
    simp only [runF_cons, stepF]
    have hE := ih (2 * C) D (by omega) hD
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hO1 := ih (2 * D) (C + D) (by omega) (by omega)
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have h2 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ n := by
      have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h4 : 2 / ((C : ℝ) + D) ^ 2 ≤ 1 / (2 * (C : ℝ) * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((C : ℝ) - D)]
    have hDterm : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) * (2 / ((C : ℝ) + D) ^ 2) ≤ 1 / (4 * (C : ℝ) * D) := by
      have h1 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (1 / 2) * (1 - (1 / 2) ^ n))
      have h2' : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) * (1 / (2 * (C : ℝ) * D)) ≤
          (1 / 2 : ℝ) * 1 * (1 / (2 * (C : ℝ) * D)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith
      exact h1.trans (h2'.trans_eq (by ring))
    have hCD_alg : (n : ℝ) / (4 * (2 * (C : ℝ)) * D) + (n : ℝ) / (4 * (2 * (C : ℝ)) * ((C : ℝ) + D)) +
        (n : ℝ) / (4 * (2 * (D : ℝ)) * ((C : ℝ) + D)) = (n : ℝ) / (4 * (C : ℝ) * D) := by
      field_simp [hCR.ne', hDR.ne', (show (0 : ℝ) < C + D by positivity).ne']; ring
    have hC_alg : (1 / 2 : ℝ) ^ n / (2 * (C : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ n / (2 * (C : ℝ)) ^ 2 =
        (1 / 2 : ℝ) ^ (n + 1) / (C : ℝ) ^ 2 := by rw [pow_succ']; ring
    have hD_alg : (1 / 2 : ℝ) ^ n / (2 * (D : ℝ)) ^ 2 + (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / (D : ℝ) ^ 2 =
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n + 1)) / (D : ℝ) ^ 2 := by rw [pow_succ']; ring
    have hadd := add_le_add hE (add_le_add hO0 hO1)
    push_cast at hadd ⊢
    have hrew : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / ((C : ℝ) + D) ^ 2 +
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / ((C : ℝ) + D) ^ 2 =
        (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) * (2 / ((C : ℝ) + D) ^ 2) := by ring
    linarith [show 1 / (4 * (C : ℝ) * D) + (n : ℝ) / (4 * (C : ℝ) * D) = ((n : ℝ) + 1) / (4 * (C : ℝ) * D) by ring]

theorem sum_pathsAll_invCSq (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => 1 / ((runF (C, D) γ).1 : ℝ) ^ 2)).sum ≤
      1 / (C : ℝ) ^ 2 + 1 / (2 * (D : ℝ) ^ 2) + (n : ℝ) / (4 * (C : ℝ) * (D : ℝ)) := by
  have h1 := sum_pathsAll_invCSq_aux n C D hC hD
  have hp1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hA : (1 / 2 : ℝ) ^ n / (C : ℝ) ^ 2 ≤ 1 / (C : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hp1 (by positivity)
  have hB : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) / (D : ℝ) ^ 2 ≤ 1 / (2 * (D : ℝ) ^ 2) := by
    have : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ n) ≤ 1 / 2 := by linarith
    exact (div_le_div_of_nonneg_right this (by positivity)).trans_eq (by ring)
  linarith


namespace HPoly

def evalH : List Int → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: r, X, Y => (c : ℝ) * Y ^ r.length + X * evalH r X Y

def smulH (c : Int) (p : List Int) : List Int := p.map (c * ·)

def addH : List Int → List Int → List Int
  | a :: p, b :: q => (a + b) :: addH p q
  | p, [] => p
  | [], q => q

def zerosH (n : Nat) : List Int := List.replicate n 0

def mulH : List Int → List Int → List Int
  | [], q => zerosH (q.length - 1)
  | c :: r, q => addH (smulH c q ++ zerosH r.length) (0 :: mulH r q)

/-- `(b Y + a X) · s` -/
def mulLin (b a : Int) (s : List Int) : List Int := addH (smulH b s ++ [0]) (0 :: smulH a s)

/-- `(p(aX+bY, cX+dY), (cX+dY)^len p)` -/
def substAux (a b c d : Int) : List Int → List Int × List Int
  | [] => ([], [1])
  | c0 :: r =>
    let sp := substAux a b c d r
    (addH (smulH c0 sp.2) (mulLin b a sp.1), mulLin d c sp.2)

def substH (a b c d : Int) (p : List Int) : List Int := (substAux a b c d p).1

def powH (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => mulH p (powH p k)

/-! ### lengths -/

theorem smulH_length (c : Int) (p : List Int) : (smulH c p).length = p.length := by simp [smulH]

theorem addH_length : ∀ (p q : List Int), p.length = q.length → (addH p q).length = p.length
  | [], [], _ => rfl
  | a :: p, b :: q, h => by simp [addH, addH_length p q (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem mulH_length : ∀ (p q : List Int), q ≠ [] → (mulH p q).length = p.length + q.length - 1
  | [], q, _ => by simp [mulH, zerosH]
  | c :: r, q, hq => by
    have ih := mulH_length r q hq
    have hq1 : 1 ≤ q.length := List.length_pos_iff.mpr hq
    rw [mulH, addH_length _ _ (by simp [smulH_length, zerosH, ih]; omega)]
    simp [smulH_length, zerosH]; omega

theorem mulLin_length (b a : Int) (s : List Int) : (mulLin b a s).length = s.length + 1 := by
  unfold mulLin; rw [addH_length _ _ (by simp [smulH_length])]; simp [smulH_length]

theorem substAux_length (a b c d : Int) : ∀ p : List Int,
    (substAux a b c d p).1.length = p.length ∧ (substAux a b c d p).2.length = p.length + 1
  | [] => by simp [substAux]
  | c0 :: r => by
    obtain ⟨h1, h2⟩ := substAux_length a b c d r
    simp only [substAux, List.length_cons]
    refine ⟨?_, by rw [mulLin_length, h2]⟩
    rw [addH_length _ _ (by rw [smulH_length, mulLin_length, h1, h2]), smulH_length, h2]

/-! ### evaluation -/

theorem evalH_smulH (c : Int) (p : List Int) (X Y : ℝ) : evalH (smulH c p) X Y = c * evalH p X Y := by
  induction p with
  | nil => simp [smulH, evalH]
  | cons a r ih =>
    simp only [smulH, List.map_cons, evalH, List.length_map] at ih ⊢
    rw [ih]; push_cast; ring

theorem evalH_addH : ∀ (p q : List Int), p.length = q.length → ∀ X Y : ℝ,
    evalH (addH p q) X Y = evalH p X Y + evalH q X Y
  | [], [], _, X, Y => by simp [addH, evalH]
  | a :: p, b :: q, h, X, Y => by
    have hl : p.length = q.length := by simpa using h
    simp only [addH, evalH, addH_length p q hl, evalH_addH p q hl X Y]
    rw [hl]; push_cast; ring
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

theorem evalH_zeros (n : Nat) (X Y : ℝ) : evalH (zerosH n) X Y = 0 := by
  induction n with
  | zero => simp [zerosH, evalH]
  | succ n ih => simp only [zerosH, List.replicate_succ, evalH] at ih ⊢; rw [ih]; simp

theorem evalH_append_zeros (p : List Int) (n : Nat) (X Y : ℝ) :
    evalH (p ++ zerosH n) X Y = Y ^ n * evalH p X Y := by
  induction p with
  | nil => simp [evalH_zeros, evalH]
  | cons a r ih =>
    simp only [List.cons_append, evalH, List.length_append, ih]
    simp [zerosH]; ring

theorem evalH_mulH : ∀ (p q : List Int), q ≠ [] → ∀ X Y : ℝ,
    evalH (mulH p q) X Y = evalH p X Y * evalH q X Y
  | [], q, _, X, Y => by simp [mulH, evalH_zeros, evalH]
  | c :: r, q, hq, X, Y => by
    have ih := evalH_mulH r q hq X Y
    have hq1 : 1 ≤ q.length := List.length_pos_iff.mpr hq
    rw [mulH, evalH_addH _ _ (by simp [smulH_length, zerosH, mulH_length r q hq]; omega)]
    rw [evalH_append_zeros, evalH_smulH]
    simp only [evalH, ih]; push_cast; ring

theorem evalH_mulLin (b a : Int) (s : List Int) (X Y : ℝ) :
    evalH (mulLin b a s) X Y = (b * Y + a * X) * evalH s X Y := by
  unfold mulLin
  rw [evalH_addH _ _ (by simp [smulH_length])]
  have h1 : smulH b s ++ [0] = smulH b s ++ zerosH 1 := rfl
  rw [h1, evalH_append_zeros, evalH_smulH]
  simp only [evalH, evalH_smulH]; push_cast; ring

theorem evalH_substAux (a b c d : Int) (X Y : ℝ) : ∀ p : List Int,
    evalH (substAux a b c d p).1 X Y = evalH p (a * X + b * Y) (c * X + d * Y) ∧
    evalH (substAux a b c d p).2 X Y = (c * X + d * Y) ^ p.length
  | [] => by simp [substAux, evalH]
  | c0 :: r => by
    obtain ⟨h1, h2⟩ := evalH_substAux a b c d X Y r
    obtain ⟨l1, l2⟩ := substAux_length a b c d r
    simp only [substAux]
    refine ⟨?_, ?_⟩
    · rw [evalH_addH _ _ (by rw [smulH_length, mulLin_length, l1, l2]), evalH_smulH, evalH_mulLin, h1, h2]
      simp only [evalH]; ring
    · rw [evalH_mulLin, h2]; simp only [List.length_cons]; ring

theorem evalH_substH (a b c d : Int) (p : List Int) (X Y : ℝ) :
    evalH (substH a b c d p) X Y = evalH p (a * X + b * Y) (c * X + d * Y) :=
  (evalH_substAux a b c d X Y p).1


/-! ### cone pieces -/

def allNonneg (p : List Int) : Bool := p.all (fun c => decide (0 ≤ c))

/-- consecutive breakpoints `(p₁,q₁) < (p₂,q₂)` (ratio `X/Y = p/q`), each piece certified. -/
def checkPieces (E : List Int) : List (Nat × Nat) → Bool
  | (p1, q1) :: (p2, q2) :: rest =>
    decide (p1 * q2 < p2 * q1) && allNonneg (substH p2 p1 q2 q1 E) && checkPieces E ((p2, q2) :: rest)
  | _ => true

def lastIsInf : List (Nat × Nat) → Bool
  | [] => false
  | [(p, q)] => decide (0 < p) && decide (q = 0)
  | _ :: r => lastIsInf r





def pairsOf : List (Nat × Nat) → List ((Nat × Nat) × (Nat × Nat))
  | a :: b :: r => (a, b) :: pairsOf (b :: r)
  | _ => []




end HPoly


namespace HPoly

theorem powH_ne (p : List Int) (hp : p ≠ []) : ∀ k, powH p k ≠ []
  | 0 => by simp [powH]
  | k + 1 => by
    have ih := powH_ne p hp k
    rw [powH, ← List.length_pos_iff, mulH_length _ _ ih]
    have := List.length_pos_iff.mpr hp; have := List.length_pos_iff.mpr ih; omega

theorem powH_length (p : List Int) (hp : p ≠ []) : ∀ k, (powH p k).length = k * (p.length - 1) + 1
  | 0 => by simp [powH]
  | k + 1 => by
    rw [powH, mulH_length _ _ (powH_ne p hp k), powH_length p hp k]
    have := List.length_pos_iff.mpr hp
    rw [Nat.succ_mul]; omega

theorem evalH_powH (p : List Int) (hp : p ≠ []) (X Y : ℝ) : ∀ k, evalH (powH p k) X Y = (evalH p X Y) ^ k
  | 0 => by simp [powH, evalH]
  | k + 1 => by rw [powH, evalH_mulH _ _ (powH_ne p hp k), evalH_powH p hp X Y k, pow_succ']

theorem substH_length (a b c d : Int) (p : List Int) : (substH a b c d p).length = p.length :=
  (substAux_length a b c d p).1


end HPoly


namespace HPoly

/-! ### Packed (Kronecker) piece check -/

def evalN : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | c :: r, X, Y => c * Y ^ r.length + X * evalN r X Y

def digitsN (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % 2 ^ B) :: digitsN B k (n / 2 ^ B)

def geList : List Nat → List Nat → Bool
  | a :: p, b :: q => decide (b ≤ a) && geList p q
  | [], [] => true
  | _, _ => false

theorem evalN_cast : ∀ (p : List Nat) (X Y : Nat), ((evalN p X Y : Nat) : ℝ) = evalH (p.map Int.ofNat) X Y
  | [], _, _ => by simp [evalN, evalH]
  | c :: r, X, Y => by
    have ih := evalN_cast r X Y
    simp only [evalN, evalH, List.map_cons, List.length_map, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ih]
    simp


theorem digitsN_eval (B : Nat) : ∀ g : List Nat, (∀ x ∈ g, x < 2 ^ B) → digitsN B g.length (evalN g (2 ^ B) 1) = g
  | [], _ => by simp [digitsN]
  | c :: r, h => by
    have hc : c < 2 ^ B := h c (by simp)
    have ih := digitsN_eval B r (fun x hx => h x (by simp [hx]))
    have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
    simp only [List.length_cons, digitsN, evalN, one_pow, mul_one]
    have h1 : (c + 2 ^ B * evalN r (2 ^ B) 1) % 2 ^ B = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have h2 : (c + 2 ^ B * evalN r (2 ^ B) 1) / 2 ^ B = evalN r (2 ^ B) 1 := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc, zero_add]
    rw [h1, h2, ih]

theorem le_evalN_one : ∀ (g : List Nat), ∀ x ∈ g, x ≤ evalN g 1 1
  | [], x, hx => by simp at hx
  | c :: r, x, hx => by
    simp only [evalN, one_pow, mul_one, one_mul]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := le_evalN_one r x hx; omega

theorem geList_sound : ∀ (p q : List Nat), geList p q = true → p.length = q.length ∧ ∀ i, q.getD i 0 ≤ p.getD i 0
  | a :: p, b :: q, h => by
    simp only [geList, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := geList_sound p q h.2
    refine ⟨by simp [h1], fun i => ?_⟩
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using h2 i
  | [], [], _ => ⟨rfl, fun _ => by simp⟩
  | [], _ :: _, h => by simp [geList] at h
  | _ :: _, [], h => by simp [geList] at h

/-- `evalH` of Int lists is monotone in coefficients on the closed quadrant. -/
theorem evalH_mono : ∀ (p q : List Int), p.length = q.length → (∀ i, q.getD i 0 ≤ p.getD i 0) →
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → evalH q X Y ≤ evalH p X Y
  | [], [], _, _, _, _, _, _ => le_rfl
  | a :: p, b :: q, hl, h, X, Y, hX, hY => by
    have hl' : p.length = q.length := by simpa using hl
    have ih := evalH_mono p q hl' (fun i => by simpa using h (i + 1)) X Y hX hY
    have h0 : (b : ℝ) ≤ a := by exact_mod_cast (by simpa using h 0)
    simp only [evalH, hl']
    have := mul_le_mul_of_nonneg_right h0 (pow_nonneg hY q.length)
    have := mul_le_mul_of_nonneg_left ih hX
    linarith
  | [], _ :: _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _, _ => by simp at hl


theorem smulH_nonneg (c : Int) (hc : 0 ≤ c) (p : List Int) (hp : ∀ x ∈ p, 0 ≤ x) : ∀ x ∈ smulH c p, 0 ≤ x := by
  intro x hx; simp only [smulH, List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact mul_nonneg hc (hp y hy)

theorem addH_nonneg : ∀ (p q : List Int), (∀ x ∈ p, 0 ≤ x) → (∀ x ∈ q, 0 ≤ x) → ∀ x ∈ addH p q, 0 ≤ x
  | a :: p, b :: q, hp, hq => by
    intro x hx
    simp only [addH, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact add_nonneg (hp a (by simp)) (hq b (by simp))
    · exact addH_nonneg p q (fun y hy => hp y (by simp [hy])) (fun y hy => hq y (by simp [hy])) x hx
  | [], [], _, _ => by intro x hx; simp [addH] at hx
  | [], b :: q, _, hq => by intro x hx; simp only [addH] at hx; exact hq x hx
  | _ :: _, [], hp, _ => by intro x hx; simp only [addH] at hx; exact hp x hx

theorem mulLin_nonneg (b a : Int) (hb : 0 ≤ b) (ha : 0 ≤ a) (s : List Int) (hs : ∀ x ∈ s, 0 ≤ x) :
    ∀ x ∈ mulLin b a s, 0 ≤ x := by
  unfold mulLin
  apply addH_nonneg
  · intro x hx; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact smulH_nonneg b hb s hs x hx
    · simp at hx; omega
  · intro x hx; rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact smulH_nonneg a ha s hs x hx

theorem substAux_nonneg (a b c d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∀ p : List Int, (∀ x ∈ p, 0 ≤ x) → (∀ x ∈ (substAux a b c d p).1, 0 ≤ x) ∧ (∀ x ∈ (substAux a b c d p).2, 0 ≤ x)
  | [], _ => by simp [substAux]
  | c0 :: r, hp => by
    obtain ⟨h1, h2⟩ := substAux_nonneg a b c d ha hb hc hd r (fun x hx => hp x (by simp [hx]))
    simp only [substAux]
    exact ⟨addH_nonneg _ _ (smulH_nonneg c0 (hp c0 (by simp)) _ h2) (mulLin_nonneg b a hb ha _ h1),
      mulLin_nonneg d c hd hc _ h2⟩

theorem evalH_toNat : ∀ (G : List Int), (∀ x ∈ G, 0 ≤ x) → ∀ X Y : Nat,
    ((evalN (G.map Int.toNat) X Y : Nat) : ℝ) = evalH G X Y
  | [], _, _, _ => by simp [evalN, evalH]
  | g :: r, h, X, Y => by
    have ih := evalH_toNat r (fun x hx => h x (by simp [hx])) X Y
    have hg : ((g.toNat : Nat) : ℝ) = (g : ℝ) := by
      have := Int.toNat_of_nonneg (h g (by simp)); exact_mod_cast this
    simp only [List.map_cons, evalN, evalH, List.length_map, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ih, hg]

theorem getD_nonneg : ∀ (G : List Int), (∀ x ∈ G, 0 ≤ x) → ∀ i, 0 ≤ G.getD i 0
  | [], _, _ => by simp
  | g :: r, h, 0 => by simpa using h g (by simp)
  | g :: r, h, i + 1 => by simpa using getD_nonneg r (fun x hx => h x (by simp [hx])) i

theorem getD_toNat : ∀ (G : List Int), (∀ x ∈ G, 0 ≤ x) → ∀ i, (((G.map Int.toNat).getD i 0 : Nat) : Int) = G.getD i 0
  | [], _, _ => by simp
  | g :: r, h, 0 => by simpa using Int.toNat_of_nonneg (h g (by simp))
  | g :: r, h, i + 1 => by simpa using getD_toNat r (fun x hx => h x (by simp [hx])) i











theorem ne_nil_iff' (p : List Int) : p ≠ [] ↔ 0 < p.length := by
  rw [List.length_pos_iff]


/-! ### Factored packed check: sums of products of substituted powers of small base polynomials -/

structure Fac where
  p : List Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  k : Nat

def Fac.evN (f : Fac) (X Y : Nat) : Nat := evalN f.p (f.a * X + f.b * Y) (f.c * X + f.d * Y) ^ f.k
def Fac.evR (f : Fac) (x y : ℝ) : ℝ := evalH (f.p.map Int.ofNat) (f.a * x + f.b * y) (f.c * x + f.d * y) ^ f.k
def Fac.spec (f : Fac) : List Int := powH (substH f.a f.b f.c f.d (f.p.map Int.ofNat)) f.k
def Fac.deg (f : Fac) : Nat := f.k * (f.p.length - 1)

def prodEvN (fs : List Fac) (X Y : Nat) : Nat := (fs.map (fun f => f.evN X Y)).prod
def prodEvR (fs : List Fac) (x y : ℝ) : ℝ := (fs.map (fun f => f.evR x y)).prod
def prodSpec : List Fac → List Int
  | [] => [1]
  | f :: fs => mulH f.spec (prodSpec fs)
def prodDeg (fs : List Fac) : Nat := (fs.map Fac.deg).sum

/-- a factored polynomial: list of (scalar, factors), all terms of degree `N` -/
abbrev FPoly := List (Nat × List Fac)

def fEvN (F : FPoly) (X Y : Nat) : Nat := (F.map (fun t => t.1 * prodEvN t.2 X Y)).sum
def fEvR (F : FPoly) (x y : ℝ) : ℝ := (F.map (fun t => (t.1 : ℝ) * prodEvR t.2 x y)).sum
def fSpec (N : Nat) : FPoly → List Int
  | [] => zerosH (N + 1)
  | t :: ts => addH (smulH t.1 (prodSpec t.2)) (fSpec N ts)
def fDegOK (N : Nat) (F : FPoly) : Bool :=
  F.all (fun t => decide (prodDeg t.2 = N) && t.2.all (fun f => decide (f.p ≠ [])))


theorem Fac.spec_length (f : Fac) (h : f.p ≠ []) : f.spec.length = f.deg + 1 := by
  unfold Fac.spec Fac.deg
  rw [powH_length _ (by rw [ne_nil_iff', substH_length]; simp; exact List.length_pos_iff.mpr h), substH_length]
  simp

theorem Fac.spec_eval (f : Fac) (h : f.p ≠ []) (x y : ℝ) : evalH f.spec x y = f.evR x y := by
  unfold Fac.spec Fac.evR
  rw [evalH_powH _ (by rw [ne_nil_iff', substH_length]; simp; exact List.length_pos_iff.mpr h), evalH_substH]
  push_cast; ring_nf

theorem prodSpec_facts : ∀ (fs : List Fac), (∀ f ∈ fs, f.p ≠ []) →
    prodSpec fs ≠ [] ∧ (prodSpec fs).length = prodDeg fs + 1 ∧ ∀ x y : ℝ, evalH (prodSpec fs) x y = prodEvR fs x y
  | [], _ => by simp [prodSpec, prodDeg, prodEvR, evalH]
  | f :: fs, h => by
    obtain ⟨h1, h2, h3⟩ := prodSpec_facts fs (fun g hg => h g (by simp [hg]))
    have hf : f.p ≠ [] := h f (by simp)
    refine ⟨?_, ?_, fun x y => ?_⟩
    · rw [prodSpec, ne_nil_iff', mulH_length _ _ h1, Fac.spec_length f hf, h2]; omega
    · rw [prodSpec, mulH_length _ _ h1, Fac.spec_length f hf, h2]; simp [prodDeg]; omega
    · rw [prodSpec, evalH_mulH _ _ h1, Fac.spec_eval f hf, h3]; simp [prodEvR]

theorem fSpec_facts (N : Nat) : ∀ (F : FPoly), fDegOK N F = true →
    (fSpec N F).length = N + 1 ∧ ∀ x y : ℝ, evalH (fSpec N F) x y = fEvR F x y
  | [], _ => ⟨by simp [fSpec, zerosH], fun x y => by simp only [fSpec, fEvR, List.map_nil, List.sum_nil]; exact evalH_zeros _ x y⟩
  | t :: ts, h => by
    simp only [fDegOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hdeg, hne⟩, hrest⟩ := h
    have hne' : ∀ f ∈ t.2, f.p ≠ [] := fun f hf => by simpa using hne f hf
    obtain ⟨p1, p2, p3⟩ := prodSpec_facts t.2 hne'
    obtain ⟨r1, r2⟩ := fSpec_facts N ts (by simpa [fDegOK, List.all_eq_true] using hrest)
    have hl : (smulH t.1 (prodSpec t.2)).length = (fSpec N ts).length := by rw [smulH_length, p2, hdeg, r1]
    refine ⟨by rw [fSpec, addH_length _ _ hl, smulH_length, p2, hdeg], fun x y => ?_⟩
    rw [fSpec, evalH_addH _ _ hl, evalH_smulH, p3, r2]; simp [fEvR]


theorem zerosH_nonneg (n : Nat) : ∀ x ∈ zerosH n, 0 ≤ x := by
  intro x hx; simp [zerosH, List.mem_replicate] at hx; omega

theorem mulH_nonneg : ∀ (p q : List Int), (∀ x ∈ p, 0 ≤ x) → (∀ x ∈ q, 0 ≤ x) → ∀ x ∈ mulH p q, 0 ≤ x
  | [], q, _, _ => by rw [mulH]; exact zerosH_nonneg _
  | c :: r, q, hp, hq => by
    rw [mulH]
    apply addH_nonneg
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact smulH_nonneg c (hp c (by simp)) q hq x hx
      · exact zerosH_nonneg _ x hx
    · intro x hx; rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact mulH_nonneg r q (fun y hy => hp y (by simp [hy])) hq x hx

theorem powH_nonneg (p : List Int) (hp : ∀ x ∈ p, 0 ≤ x) : ∀ k, ∀ x ∈ powH p k, 0 ≤ x
  | 0 => by simp [powH]
  | k + 1 => by rw [powH]; exact mulH_nonneg _ _ hp (powH_nonneg p hp k)

theorem Fac.spec_nonneg (f : Fac) : ∀ x ∈ f.spec, 0 ≤ x := by
  unfold Fac.spec
  apply powH_nonneg
  exact (substAux_nonneg f.a f.b f.c f.d (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) _ (fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact Int.natCast_nonneg y)).1

theorem prodSpec_nonneg : ∀ (fs : List Fac), ∀ x ∈ prodSpec fs, 0 ≤ x
  | [] => by simp [prodSpec]
  | f :: fs => by rw [prodSpec]; exact mulH_nonneg _ _ f.spec_nonneg (prodSpec_nonneg fs)

theorem fSpec_nonneg (N : Nat) : ∀ (F : FPoly), ∀ x ∈ fSpec N F, 0 ≤ x
  | [] => by rw [fSpec]; exact zerosH_nonneg _
  | t :: ts => by
    rw [fSpec]
    exact addH_nonneg _ _ (smulH_nonneg _ (Int.natCast_nonneg _) _ (prodSpec_nonneg _)) (fSpec_nonneg N ts)

theorem Fac.evN_cast (f : Fac) (X Y : Nat) : ((f.evN X Y : Nat) : ℝ) = f.evR X Y := by
  unfold Fac.evN Fac.evR
  push_cast [evalN_cast]
  rfl

theorem fEvN_cast (F : FPoly) (X Y : Nat) : ((fEvN F X Y : Nat) : ℝ) = fEvR F X Y := by
  unfold fEvN fEvR prodEvN prodEvR
  push_cast [List.map_map]
  congr 1; apply List.map_congr_left; intro t _
  simp only [Function.comp_def, Nat.cast_mul, Nat.cast_list_prod, List.map_map, Fac.evN_cast]

/-- substituted spec of a factored polynomial, with Nat evaluation identity -/
theorem fSpec_subst_facts (N : Nat) (F : FPoly) (hF : fDegOK N F = true) (a b c d : Nat) :
    let G := substH a b c d (fSpec N F)
    (∀ x ∈ G, 0 ≤ x) ∧ G.length = N + 1 ∧
    (∀ X Y : Nat, evalN (G.map Int.toNat) X Y = fEvN F (a * X + b * Y) (c * X + d * Y)) := by
  intro G
  obtain ⟨hl, hev⟩ := fSpec_facts N F hF
  have hnn : ∀ x ∈ G, 0 ≤ x := (substAux_nonneg a b c d (Int.natCast_nonneg a) (Int.natCast_nonneg b)
    (Int.natCast_nonneg c) (Int.natCast_nonneg d) _ (fSpec_nonneg N F)).1
  refine ⟨hnn, by simp [G, substH_length, hl], fun X Y => ?_⟩
  have h1 := evalH_toNat G hnn X Y
  have h3 := evalH_substH (a : Int) b c d (fSpec N F) (X : ℝ) Y
  have h4 := fEvN_cast F (a * X + b * Y) (c * X + d * Y)
  have : ((evalN (G.map Int.toNat) X Y : Nat) : ℝ) = ((fEvN F (a * X + b * Y) (c * X + d * Y) : Nat) : ℝ) := by
    rw [h1, h4]; simp only [G] at h3 ⊢; rw [h3, hev]; push_cast; ring_nf
  exact_mod_cast this

def pieceOKF (A Bf : FPoly) (N B : Nat) (pq : (Nat × Nat) × (Nat × Nat)) : Bool :=
  decide (pq.1.1 * pq.2.2 < pq.2.1 * pq.1.2) && fDegOK N A && fDegOK N Bf &&
  decide (fEvN A (pq.2.1 + pq.1.1) (pq.2.2 + pq.1.2) < 2 ^ B) &&
  decide (fEvN Bf (pq.2.1 + pq.1.1) (pq.2.2 + pq.1.2) < 2 ^ B) &&
  geList (digitsN B (N + 1) (fEvN A (pq.2.1 * 2 ^ B + pq.1.1) (pq.2.2 * 2 ^ B + pq.1.2)))
         (digitsN B (N + 1) (fEvN Bf (pq.2.1 * 2 ^ B + pq.1.1) (pq.2.2 * 2 ^ B + pq.1.2)))

theorem pieceOKF_sound (A Bf : FPoly) (N B p1 q1 p2 q2 : Nat)
    (h : pieceOKF A Bf N B ((p1, q1), (p2, q2)) = true) (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    fEvR Bf (p2 * S + p1 * T) (q2 * S + q1 * T) ≤ fEvR A (p2 * S + p1 * T) (q2 * S + q1 * T) := by
  simp only [pieceOKF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_hdet, hA⟩, hB⟩, hbP⟩, hbN⟩, hge⟩ := h
  obtain ⟨nP, lP, eP⟩ := fSpec_subst_facts N A hA p2 p1 q2 q1
  obtain ⟨nN, lN, eN⟩ := fSpec_subst_facts N Bf hB p2 p1 q2 q1
  set GP := substH p2 p1 q2 q1 (fSpec N A)
  set GN := substH p2 p1 q2 q1 (fSpec N Bf)
  have hsmall : ∀ (G : List Int) (F : FPoly), (∀ x ∈ G, 0 ≤ x) → G.length = N + 1 →
      (∀ X Y : Nat, evalN (G.map Int.toNat) X Y = fEvN F (p2 * X + p1 * Y) (q2 * X + q1 * Y)) →
      fEvN F (p2 + p1) (q2 + q1) < 2 ^ B →
      digitsN B (N + 1) (fEvN F (p2 * 2 ^ B + p1) (q2 * 2 ^ B + q1)) = G.map Int.toNat := by
    intro G F _ hl hev hb
    have h1 := hev (2 ^ B) 1; simp only [mul_one] at h1
    have h2 := hev 1 1; simp only [mul_one] at h2
    rw [← h1, ← hl, ← List.length_map (f := Int.toNat)]
    apply digitsN_eval
    intro x hx
    exact lt_of_le_of_lt (le_evalN_one _ x hx) (h2 ▸ hb)
  have dP := hsmall GP A nP lP eP hbP
  have dN := hsmall GN Bf nN lN eN hbN
  rw [dP, dN] at hge
  obtain ⟨hl2, hcmp⟩ := geList_sound _ _ hge
  have hmono := evalH_mono GP GN (by simpa using hl2) (fun i => by
      have this : (((GN.map Int.toNat).getD i 0 : Nat) : Int) ≤ (((GP.map Int.toNat).getD i 0 : Nat) : Int) := by
        exact_mod_cast hcmp i
      rw [getD_toNat GP nP i, getD_toNat GN nN i] at this
      exact this) S T hS hT
  have e1 := evalH_substH (p2 : Int) p1 q2 q1 (fSpec N A) S T
  have e2 := evalH_substH (p2 : Int) p1 q2 q1 (fSpec N Bf) S T
  rw [(fSpec_facts N A hA).2] at e1
  rw [(fSpec_facts N Bf hB).2] at e2
  push_cast at e1 e2
  rw [← e1, ← e2]; exact hmono

def checkPiecesF (A Bf : FPoly) (N B : Nat) (bp : List (Nat × Nat)) : Bool := (pairsOf bp).all (pieceOKF A Bf N B)

theorem checkPiecesF_sound (A Bf : FPoly) (N B : Nat) : ∀ (bp : List (Nat × Nat)) (p1 q1 : Nat),
    checkPiecesF A Bf N B ((p1, q1) :: bp) = true → lastIsInf ((p1, q1) :: bp) = true →
    ∀ X Y : ℝ, 0 < X → 0 < Y → (p1 : ℝ) * Y ≤ q1 * X → fEvR Bf X Y ≤ fEvR A X Y
  | [], p1, q1, _, hl, X, Y, hX, hY, hlo => by
    simp only [lastIsInf, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨hp, hq⟩ := hl
    subst hq
    have : (0 : ℝ) < p1 * Y := mul_pos (by exact_mod_cast hp) hY
    simp at hlo; linarith
  | (p2, q2) :: rest, p1, q1, hc, hl, X, Y, hX, hY, hlo => by
    simp only [checkPiecesF, pairsOf, List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨hpc, hrest⟩ := hc
    have hl' : lastIsInf ((p2, q2) :: rest) = true := by simpa [lastIsInf] using hl
    have hdet : p1 * q2 < p2 * q1 := by
      simp only [pieceOKF, Bool.and_eq_true, decide_eq_true_eq] at hpc; exact hpc.1.1.1.1.1
    by_cases hin : (q2 : ℝ) * X ≤ p2 * Y
    · have hdetR : (0 : ℝ) < (p2 : ℝ) * q1 - p1 * q2 := by
        have : ((p1 * q2 : Nat) : ℝ) < ((p2 * q1 : Nat) : ℝ) := by exact_mod_cast hdet
        push_cast at this; linarith
      set dt := (p2 : ℝ) * q1 - p1 * q2
      set S := ((q1 : ℝ) * X - p1 * Y) / dt
      set T := ((p2 : ℝ) * Y - q2 * X) / dt
      have hS : 0 ≤ S := div_nonneg (by linarith) hdetR.le
      have hT : 0 ≤ T := div_nonneg (by linarith) hdetR.le
      have hXe : X = (p2 : ℝ) * S + p1 * T := by simp only [S, T]; field_simp; ring
      have hYe : Y = (q2 : ℝ) * S + q1 * T := by simp only [S, T]; field_simp; ring
      rw [hXe, hYe]
      exact pieceOKF_sound A Bf N B p1 q1 p2 q2 hpc S T hS hT
    · exact checkPiecesF_sound A Bf N B rest p2 q2 (by simpa [checkPiecesF] using hrest) hl' X Y hX hY
        (by push_neg at hin; linarith)

theorem le_of_piecesF (A Bf : FPoly) (N B : Nat) (bp : List (Nat × Nat)) (q0 : Nat)
    (hc : checkPiecesF A Bf N B ((0, q0) :: bp) = true) (hli : lastIsInf ((0, q0) :: bp) = true)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : fEvR Bf X Y ≤ fEvR A X Y :=
  checkPiecesF_sound A Bf N B bp 0 q0 hc hli X Y hX hY (by simp; positivity)



end HPoly

namespace HPoly
/-- Composition of every factor of a factor list with the linear substitution `(x, y) ↦ (a x + b y, c x + d y)`. -/
def substFacs (a b c d : Nat) (fs : List Fac) : List Fac :=
  fs.map (fun f => ⟨f.p, f.a * a + f.b * c, f.a * b + f.b * d, f.c * a + f.d * c, f.c * b + f.d * d, f.k⟩)

theorem prodEvR_substFacs (a b c d : Nat) (fs : List Fac) (x y : ℝ) :
    prodEvR (substFacs a b c d fs) x y = prodEvR fs (a * x + b * y) (c * x + d * y) := by
  induction fs with
  | nil => simp [substFacs, prodEvR]
  | cons f fs ih =>
    simp only [substFacs, List.map_cons, prodEvR, List.prod_cons] at ih ⊢
    rw [ih]; congr 1; simp only [Fac.evR]; push_cast; ring_nf

theorem prodEvR_append (fs gs : List Fac) (x y : ℝ) : prodEvR (fs ++ gs) x y = prodEvR fs x y * prodEvR gs x y := by
  simp [prodEvR, List.map_append, List.prod_append]

/-- The 32 linear factors `(2^a u + v)`, `(u + 2^a v)`, `a = 1 … 16`, of the geometric-pole denominator. -/
def dB6r : List Fac := [⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 4], 1, 0, 0, 1, 1⟩, ⟨[1, 8], 1, 0, 0, 1, 1⟩, ⟨[1, 16], 1, 0, 0, 1, 1⟩, ⟨[1, 32], 1, 0, 0, 1, 1⟩, ⟨[1, 64], 1, 0, 0, 1, 1⟩, ⟨[1, 128], 1, 0, 0, 1, 1⟩, ⟨[1, 256], 1, 0, 0, 1, 1⟩, ⟨[1, 512], 1, 0, 0, 1, 1⟩, ⟨[1, 1024], 1, 0, 0, 1, 1⟩, ⟨[1, 2048], 1, 0, 0, 1, 1⟩, ⟨[1, 4096], 1, 0, 0, 1, 1⟩, ⟨[1, 8192], 1, 0, 0, 1, 1⟩, ⟨[1, 16384], 1, 0, 0, 1, 1⟩, ⟨[1, 32768], 1, 0, 0, 1, 1⟩, ⟨[1, 65536], 1, 0, 0, 1, 1⟩, ⟨[2, 1], 1, 0, 0, 1, 1⟩, ⟨[4, 1], 1, 0, 0, 1, 1⟩, ⟨[8, 1], 1, 0, 0, 1, 1⟩, ⟨[16, 1], 1, 0, 0, 1, 1⟩, ⟨[32, 1], 1, 0, 0, 1, 1⟩, ⟨[64, 1], 1, 0, 0, 1, 1⟩, ⟨[128, 1], 1, 0, 0, 1, 1⟩, ⟨[256, 1], 1, 0, 0, 1, 1⟩, ⟨[512, 1], 1, 0, 0, 1, 1⟩, ⟨[1024, 1], 1, 0, 0, 1, 1⟩, ⟨[2048, 1], 1, 0, 0, 1, 1⟩, ⟨[4096, 1], 1, 0, 0, 1, 1⟩, ⟨[8192, 1], 1, 0, 0, 1, 1⟩, ⟨[16384, 1], 1, 0, 0, 1, 1⟩, ⟨[32768, 1], 1, 0, 0, 1, 1⟩, ⟨[65536, 1], 1, 0, 0, 1, 1⟩]
end HPoly

/-- Geometric-pole denominator `∏_{a=1}^{16} (2^a u + v)(u + 2^a v)`. -/
def DR_B6 (u v : ℝ) : ℝ := HPoly.prodEvR HPoly.dB6r u v

theorem HPoly.prodEvR_dB6r (x y : ℝ) : HPoly.prodEvR HPoly.dB6r x y = DR_B6 x y := rfl

set_option maxRecDepth 100000 in
theorem DR_B6_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < DR_B6 u v := by
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  positivity




/-! ### 4. Wave 11 manifest-positive `Q_F`/`Q_B` degree-8 potentials (`phiF3,4,5,7,9`, `psiB6,7,9`) -/

def Q_F (C D : ℝ) : ℝ := D ^ 2 + 10 * C * D + C ^ 2
def Q_B (u v : ℝ) : ℝ := v ^ 2 + 20 * u * v + 2 * u ^ 2

def P_F3 (C D : ℝ) : ℝ :=
  871131570546195642490903657415276874593573273600 * D ^ 36 + 114190539648614577108546302602658835644981097235742720 * C * D ^ 35 + 4989898139714766971424498919133383947864029599043569057792 * C ^ 2 * D ^ 34 + 93465062350609293334365157433774670602962763484743144004648960 * C ^ 3 * D ^ 33 +
  817258226392413101620936412584375381026130185474842006810347438080 * C ^ 4 * D ^ 32 + 3460108106671018909625365838085734816822014033821695882958765339705344 * C ^ 5 * D ^ 31 + 7218071687175205592564176631413617128473321036606835941700801724445360128 * C ^ 6 * D ^ 30 + 7489334805052112270526243138977111882443438400345469785555983342210618753024 * C ^ 7 * D ^ 29 +
  4413006625828725983472430577657067055472305229399124123177200173230315341348864 * C ^ 8 * D ^ 28 + 644628907423631441171344113835691919042571650768849047583783772785759047546568704 * C ^ 9 * D ^ 27 + 211746435995097083386560807898018017912040426677147109193126476715320960252347678720 * C ^ 10 * D ^ 26 + 13359864443516115563177855096277932572325592716062625514040633961332652233065077145600 * C ^ 11 * D ^ 25 +
  711501717582766213236421249371322700355165758259754695493557341266941394438908289220608 * C ^ 12 * D ^ 24 + 16184378743808194605286128428585220199066249829093295274869996616605944773452924899557376 * C ^ 13 * D ^ 23 + 230717227056502703396152707201630290884864771695756219838840794880755492460535237302026240 * C ^ 14 * D ^ 22 + 1779765638385904587538720388743685111447462849139112814949738051913545488380269867678302208 * C ^ 15 * D ^ 21 +
  8020209943736298162298191870962244263347523716812143150461796048202205091554010385663131648 * C ^ 16 * D ^ 20 + 20194137329256533919622857864699942882788387274041840293999227488580366395635299333242355712 * C ^ 17 * D ^ 19 + 28540147534583893112496692176866092760984220099762909965210952527328252475824918388646346752 * C ^ 18 * D ^ 18 + 22594562296943652725881352004203680436818071961071308173271821645307320883939269823183192064 * C ^ 19 * D ^ 17 +
  9705844389249488937585830494019429350243865569410915223211539060876417911533118088300986368 * C ^ 20 * D ^ 16 + 2311210731678900528303511098815469486221914116663533018697123926320076143803017494962110464 * C ^ 21 * D ^ 15 + 307414354306966419127844513592845153183986586935889838074063304558061018010940716236144640 * C ^ 22 * D ^ 14 + 23519077713385104964287962162770512030686915163765918475678117705236626754953500864544768 * C ^ 23 * D ^ 13 +
  995537624301188242005583199422944221726381434917429380752134202726776923655329019854848 * C ^ 24 * D ^ 12 + 23813534908901677420585468640986399964902656009944140242185911635821042454329523437568 * C ^ 25 * D ^ 11 + 294249216729212959944414717837001915415842229072254366912478221448470036037970690048 * C ^ 26 * D ^ 10 + 2079213368257599881624377203936915507085889004252388091125110718223662431040700416 * C ^ 27 * D ^ 9 +
  6957944127718086943022593990346784994155034590869254103978574309506342618923008 * C ^ 28 * D ^ 8 + 14589096957723136269288645545285601144692235662678035355152731857986003140608 * C ^ 29 * D ^ 7 + 13683872887205958186247931415351563066593566649773363096313582278546554880 * C ^ 30 * D ^ 6 + 6558546864761011786204094589656700164344618193804840409192010258317312 * C ^ 31 * D ^ 5 +
  1549636616786916776835285028856739514246002763801416320242503647232 * C ^ 32 * D ^ 4 + 177205590954418863185792455573755171891592013089248332088344576 * C ^ 33 * D ^ 3 + 9461403634767011664905993004405651015696860301132486934528 * C ^ 34 * D ^ 2 + 216514920956344652110628507401138461121543622665175040 * C ^ 35 * D +
  1651747384425854766479955510779380794802325946368 * C ^ 36

def phiF3 (C D : ℝ) : ℝ :=
  P_F3 C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * DR_B6 C D) * Q_F C D)

def rhoF3 : ℝ := 6319 / 10000
def rhoEO3 : ℝ := 51017 / 100000

namespace HPoly
def pF3n : List Nat := [871131570546195642490903657415276874593573273600, 114190539648614577108546302602658835644981097235742720, 4989898139714766971424498919133383947864029599043569057792, 93465062350609293334365157433774670602962763484743144004648960, 817258226392413101620936412584375381026130185474842006810347438080, 3460108106671018909625365838085734816822014033821695882958765339705344, 7218071687175205592564176631413617128473321036606835941700801724445360128, 7489334805052112270526243138977111882443438400345469785555983342210618753024, 4413006625828725983472430577657067055472305229399124123177200173230315341348864, 644628907423631441171344113835691919042571650768849047583783772785759047546568704, 211746435995097083386560807898018017912040426677147109193126476715320960252347678720, 13359864443516115563177855096277932572325592716062625514040633961332652233065077145600, 711501717582766213236421249371322700355165758259754695493557341266941394438908289220608, 16184378743808194605286128428585220199066249829093295274869996616605944773452924899557376, 230717227056502703396152707201630290884864771695756219838840794880755492460535237302026240, 1779765638385904587538720388743685111447462849139112814949738051913545488380269867678302208, 8020209943736298162298191870962244263347523716812143150461796048202205091554010385663131648, 20194137329256533919622857864699942882788387274041840293999227488580366395635299333242355712, 28540147534583893112496692176866092760984220099762909965210952527328252475824918388646346752, 22594562296943652725881352004203680436818071961071308173271821645307320883939269823183192064, 9705844389249488937585830494019429350243865569410915223211539060876417911533118088300986368, 2311210731678900528303511098815469486221914116663533018697123926320076143803017494962110464, 307414354306966419127844513592845153183986586935889838074063304558061018010940716236144640, 23519077713385104964287962162770512030686915163765918475678117705236626754953500864544768, 995537624301188242005583199422944221726381434917429380752134202726776923655329019854848, 23813534908901677420585468640986399964902656009944140242185911635821042454329523437568, 294249216729212959944414717837001915415842229072254366912478221448470036037970690048, 2079213368257599881624377203936915507085889004252388091125110718223662431040700416, 6957944127718086943022593990346784994155034590869254103978574309506342618923008, 14589096957723136269288645545285601144692235662678035355152731857986003140608, 13683872887205958186247931415351563066593566649773363096313582278546554880, 6558546864761011786204094589656700164344618193804840409192010258317312, 1549636616786916776835285028856739514246002763801416320242503647232, 177205590954418863185792455573755171891592013089248332088344576, 9461403634767011664905993004405651015696860301132486934528, 216514920956344652110628507401138461121543622665175040, 1651747384425854766479955510779380794802325946368]
def bpF30 : List (Nat × Nat) := [(1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (1, 0)]

set_option maxRecDepth 100000 in
theorem evalH_pF3n (X Y : ℝ) : evalH (pF3n.map Int.ofNat) X Y = P_F3 X Y := by
  simp only [pF3n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F3; push_cast; ring
theorem evalH_qFn3 (X Y : ℝ) : evalH [1, 10, 1] X Y = Q_F X Y := by simp [evalH]; unfold Q_F; ring
theorem evalH_g21 (X Y : ℝ) : evalH [1, 2] X Y = 2 * X + Y := by simp [evalH]; ring
theorem evalH_g31 (X Y : ℝ) : evalH [1, 3] X Y = 3 * X + Y := by simp [evalH]; ring
theorem evalH_g13 (X Y : ℝ) : evalH [3, 1] X Y = X + 3 * Y := by simp [evalH]; ring
theorem evalH_g11 (X Y : ℝ) : evalH [1, 1] X Y = X + Y := by simp [evalH]; ring
theorem evalH_gdd (X Y : ℝ) : evalH [1, 0, 0] X Y = Y ^ 2 := by simp [evalH]
theorem evalH_gcc (X Y : ℝ) : evalH [0, 0, 1] X Y = X ^ 2 := by simp [evalH]; ring

def cF3A : FPoly := [(25276, [⟨pF3n, 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩])]
def cF3B : FPoly := [(10000, [⟨pF3n, 2, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 3⟩] ++ dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pF3n, 2, 0, 1, 1, 1⟩] ++ [⟨[1, 0, 0], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pF3n, 0, 2, 1, 1, 1⟩] ++ [⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cF3_ident (C D : ℝ) : fEvR cF3A C D - fEvR cF3B C D =
    (25276 : ℝ) * P_F3 C D * (C + D) ^ 2 * ((2 * C + D) * DR_B6 (2 * C) D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
        ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
      - (10000 * P_F3 (2 * C) D * (C + D) ^ 2 * ((C + D) * DR_B6 C D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
            ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
        + 10000 * P_F3 (2 * C) (C + D) * D ^ 2 * ((C + D) * DR_B6 C D) * ((2 * C + D) * DR_B6 (2 * C) D) *
            ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D)
        + 10000 * P_F3 (2 * D) (C + D) * C ^ 2 * ((C + D) * DR_B6 C D) * ((2 * C + D) * DR_B6 (2 * C) D) *
            ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)) := by
  simp only [cF3A, cF3B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF3n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_gdd, evalH_gcc]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0
  generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0
  generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF3_cert : checkPiecesF cF3A cF3B 143 1915 ((0, 1) :: bpF30) = true := by
  decide +kernel

def eF3A : FPoly := [(2, [⟨pF3n, 1, 0, 0, 1, 1⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩])]
def eF3B : FPoly := [(1, [⟨pF3n, 2, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem eF3_ident (C D : ℝ) : fEvR eF3A C D - fEvR eF3B C D =
    2 * P_F3 C D * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D - P_F3 (2 * C) D * ((C + D) * DR_B6 C D) * Q_F C D := by
  simp only [eF3A, eF3B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF3n, evalH_qFn3, evalH_g21, evalH_g11]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0
  generalize DR_B6 (2 * C) D = dE
  ring

set_option maxRecDepth 100000 in
theorem eF3_cert : checkPiecesF eF3A eF3B 71 918 ((0, 1) :: bpF30) = true := by
  decide +kernel

def loF3A : FPoly := [(1, [⟨pF3n, 1, 0, 0, 1, 1⟩])]
def loF3B : FPoly := [(10000000, [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF3_ident (C D : ℝ) : fEvR loF3A C D - fEvR loF3B C D =
    P_F3 C D - 10000000 * (C + D) ^ 2 * DR_B6 C D * Q_F C D := by
  simp only [loF3A, loF3B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF3n, evalH_qFn3, evalH_g11]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF3_cert : checkPiecesF loF3A loF3B 36 462 ((0, 1) :: bpF30) = true := by
  decide +kernel
end HPoly

theorem phiF3_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF3 C D := by
  have := DR_B6_pos hC hD
  unfold phiF3 P_F3 Q_F; positivity

theorem phiF3_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 2 * D ^ 2) ≤ phiF3 C D := by
  unfold phiF3
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F3 C D - 10000000 * (C + D) ^ 2 * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF3A HPoly.loF3B 36 462 HPoly.bpF30 1 HPoly.loF3_cert (by decide) C D hC hD
    have hid := HPoly.loF3_ident C D
    linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 := by positivity
  have hid : (C + D) * (10000000 * C ^ 2 * D ^ 2 * ((C + D) * DR_B6 C D) * Q_F C D) =
      (10000000 * (C + D) ^ 2 * DR_B6 C D * Q_F C D) * (C ^ 2 * D ^ 2) := by ring
  rw [hid]
  nlinarith [mul_nonneg hpol hm]

theorem phiF3_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF3 (2 * C) D + phiF3 (2 * C) (C + D) + phiF3 (2 * D) (C + D) ≤ rhoF3 * phiF3 C D := by
  have h := HPoly.le_of_piecesF HPoly.cF3A HPoly.cF3B 143 1915 HPoly.bpF30 1 HPoly.cF3_cert (by decide) C D hC hD
  have h2 : 0 ≤ HPoly.fEvR HPoly.cF3A C D - HPoly.fEvR HPoly.cF3B C D := by linarith
  rw [HPoly.cF3_ident] at h2
  unfold phiF3 rhoF3
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  generalize DR_B6 C D = d0 at hR0 h2 ⊢
  generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢
  generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢
  generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢
  generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
  set M := (10000 * 10000000 * 4 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 2 * ((C + D) * d0) * ((2 * C + D) * dE) *
      ((3 * C + D) * dO0) * ((C + 3 * D) * dO1) * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((6319 / 10000 : ℝ) * (P_F3 C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * d0) * q0)) -
      (P_F3 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * dE) * qe) +
       P_F3 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * ((3 * C + D) * dO0) * qo0) +
       P_F3 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * ((C + 3 * D) * dO1) * qo1))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((6319 / 10000 : ℝ) * (P_F3 C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * d0) * q0)) -
      (P_F3 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * dE) * qe) +
       P_F3 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * ((3 * C + D) * dO0) * qo0) +
       P_F3 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * ((C + 3 * D) * dO1) * qo1))) =
      (25276 : ℝ) * P_F3 C D * (C + D) ^ 2 * ((2 * C + D) * dE) * ((3 * C + D) * dO0) *
        ((C + 3 * D) * dO1) * qe * qo0 * qo1
      - (10000 * P_F3 (2 * C) D * (C + D) ^ 2 * ((C + D) * d0) * ((3 * C + D) * dO0) *
            ((C + 3 * D) * dO1) * q0 * qo0 * qo1
        + 10000 * P_F3 (2 * C) (C + D) * D ^ 2 * ((C + D) * d0) * ((2 * C + D) * dE) *
            ((C + 3 * D) * dO1) * q0 * qe * qo1
        + 10000 * P_F3 (2 * D) (C + D) * C ^ 2 * ((C + D) * d0) * ((2 * C + D) * dE) *
            ((3 * C + D) * dO0) * q0 * qe * qo0) := by
    rw [hMdef]
    field_simp
    ring
  rw [hclear]
  exact h2

theorem phiF3_11_le : phiF3 1 1 ≤ 4526620581991 / 500000000000 := by
  unfold phiF3 P_F3 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem phiF3_21_le : phiF3 2 1 ≤ 1728489752577 / 500000000000 := by
  unfold phiF3 P_F3 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem inv_sqrt_two_le : 1 / Real.sqrt 2 ≤ (99 / 140 : ℝ) := by
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
  have hsq : (1 * 140 : ℝ) ^ 2 ≤ (99 * Real.sqrt 2) ^ 2 := by
    rw [one_mul, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact le_of_sq_le_sq hsq (by positivity)

theorem sqrt_div_le_amgm {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Real.sqrt (a / b) ≤ (2500 * a * b ^ 3 + t ^ 2) / (100 * b ^ 2 * t) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : Real.sqrt (a / b) * (100 * b ^ 2 * t) = 2 * (50 * b * Real.sqrt (a * b)) * t := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hsb]; rw [Real.sq_sqrt hb.le]; ring
  rw [h1]
  have hsq : 0 ≤ (50 * b * Real.sqrt (a * b) - t) ^ 2 := sq_nonneg _
  have hr : (50 * b * Real.sqrt (a * b)) ^ 2 = 2500 * a * b ^ 3 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith


theorem inv_qsqrt_two_le : 1 / Real.sqrt (Real.sqrt 2) ≤ (841 / 1000 : ℝ) := by
  have h1 : (1 / Real.sqrt (Real.sqrt 2)) ^ 4 ≤ (841 / 1000 : ℝ) ^ 4 := by
    have hsq : Real.sqrt (Real.sqrt 2) ^ 4 = 2 := by
      calc Real.sqrt (Real.sqrt 2) ^ 4 = (Real.sqrt (Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg 2)]
        _ = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, one_pow, hsq]; norm_num
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) h1

theorem qsqrt_div_le_amgm {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Real.sqrt (Real.sqrt (a / b)) ≤ (100000000 * a * b ^ 3 + 3 * t ^ 4) / (400 * b * t ^ 3) := by
  set x : ℝ := 100 * b * Real.sqrt (Real.sqrt (a / b)) with hx
  have hx4 : x ^ 4 = 100000000 * a * b ^ 3 := by
    rw [hx, mul_pow, mul_pow]
    have hq4 : Real.sqrt (Real.sqrt (a / b)) ^ 4 = a / b := by
      calc Real.sqrt (Real.sqrt (a / b)) ^ 4 = (Real.sqrt (Real.sqrt (a / b)) ^ 2) ^ 2 := by ring
        _ = Real.sqrt (a / b) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = a / b := Real.sq_sqrt (by positivity)
    rw [hq4]; field_simp [hb.ne']; ring
  have ham : 4 * x * t ^ 3 ≤ x ^ 4 + 3 * t ^ 4 := by
    have hdiff : x ^ 4 + 3 * t ^ 4 - 4 * x * t ^ 3 = (x - t) ^ 2 * (x ^ 2 + 2 * x * t + 3 * t ^ 2) := by ring
    have hxnn : 0 ≤ x := by rw [hx]; positivity
    have hnn : 0 ≤ x ^ 4 + 3 * t ^ 4 - 4 * x * t ^ 3 := by
      rw [hdiff]; exact mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  rw [hx4] at ham
  rw [le_div_iff₀ (by positivity)]
  rw [hx] at ham; linarith

theorem qsqrt_div_le_amgm10 {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Real.sqrt (Real.sqrt (a / b)) ≤ (10000 * a * b ^ 3 + 3 * t ^ 4) / (40 * b * t ^ 3) := by
  set x : ℝ := 10 * b * Real.sqrt (Real.sqrt (a / b)) with hx
  have hx4 : x ^ 4 = 10000 * a * b ^ 3 := by
    rw [hx, mul_pow, mul_pow]
    have hq4 : Real.sqrt (Real.sqrt (a / b)) ^ 4 = a / b := by
      calc Real.sqrt (Real.sqrt (a / b)) ^ 4 = (Real.sqrt (Real.sqrt (a / b)) ^ 2) ^ 2 := by ring
        _ = Real.sqrt (a / b) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = a / b := Real.sq_sqrt (by positivity)
    rw [hq4]; field_simp [hb.ne']; ring
  have ham : 4 * x * t ^ 3 ≤ x ^ 4 + 3 * t ^ 4 := by
    have hdiff : x ^ 4 + 3 * t ^ 4 - 4 * x * t ^ 3 = (x - t) ^ 2 * (x ^ 2 + 2 * x * t + 3 * t ^ 2) := by ring
    have hxnn : 0 ≤ x := by rw [hx]; positivity
    have hnn : 0 ≤ x ^ 4 + 3 * t ^ 4 - 4 * x * t ^ 3 := by
      rw [hdiff]; exact mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  rw [hx4] at ham
  rw [le_div_iff₀ (by positivity)]
  rw [hx] at ham; linarith

theorem qsqrt_mul {x y : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt (x * y)) = Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt y) := by
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]

theorem qsqrt_div {x y : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt (x / y)) = Real.sqrt (Real.sqrt x) / Real.sqrt (Real.sqrt y) := by
  rw [Real.sqrt_div hx, Real.sqrt_div (Real.sqrt_nonneg x)]

theorem qsqrt_2CD (C D : ℝ) :
    Real.sqrt (Real.sqrt (2 * C * D)) = Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (C * D)) := by
  rw [mul_assoc, qsqrt_mul (by norm_num)]

theorem qsqrt_2C_CD {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    Real.sqrt (Real.sqrt (2 * C * (C + D))) =
      Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (C * D)) / Real.sqrt (Real.sqrt (D / (C + D))) := by
  rw [qsqrt_div hD.le, qsqrt_mul hC.le, mul_assoc, qsqrt_mul (by norm_num), qsqrt_mul hC.le]
  have h1 : Real.sqrt (Real.sqrt C) ≠ 0 := by positivity
  have h2 : Real.sqrt (Real.sqrt D) ≠ 0 := by positivity
  have h3 : Real.sqrt (Real.sqrt (C + D)) ≠ 0 := by positivity
  field_simp [h1, h2, h3]

theorem qsqrt_2D_CD {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    Real.sqrt (Real.sqrt (2 * D * (C + D))) =
      Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (C * D)) / Real.sqrt (Real.sqrt (C / (C + D))) := by
  rw [qsqrt_div hC.le, qsqrt_mul hC.le, mul_assoc, qsqrt_mul (by norm_num), qsqrt_mul hD.le]
  have h1 : Real.sqrt (Real.sqrt C) ≠ 0 := by positivity
  have h2 : Real.sqrt (Real.sqrt D) ≠ 0 := by positivity
  have h3 : Real.sqrt (Real.sqrt (C + D)) ≠ 0 := by positivity
  field_simp [h1, h2, h3]

theorem qsqrt_2uv_v {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.sqrt (Real.sqrt ((2 * u + v) * v)) =
      Real.sqrt (Real.sqrt (u * v)) / Real.sqrt (Real.sqrt (u / (2 * u + v))) := by
  rw [qsqrt_div hu.le, qsqrt_mul hu.le, qsqrt_mul (by positivity)]
  have h1 : Real.sqrt (Real.sqrt u) ≠ 0 := by positivity
  have h2 : Real.sqrt (Real.sqrt v) ≠ 0 := by positivity
  have h3 : Real.sqrt (Real.sqrt (2 * u + v)) ≠ 0 := by positivity
  field_simp [h1, h2, h3]

def powHalf (x : ℝ) (n : Nat) : ℝ :=
  if n % 2 = 0 then x ^ (n / 2) else x ^ (n / 2) * Real.sqrt x

theorem powHalf_nonneg {x : ℝ} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powHalf x n := by
  unfold powHalf; split_ifs <;> positivity

theorem powHalf_pos {x : ℝ} (hx : 0 < x) (n : Nat) : 0 < powHalf x n := by
  unfold powHalf; split_ifs <;> positivity

theorem powHalf_sq {x : ℝ} (hx : 0 ≤ x) (n : Nat) : (powHalf x n) ^ 2 = x ^ n := by
  unfold powHalf; split_ifs with h
  · rw [← pow_mul, show n / 2 * 2 = n by omega]
  · rw [mul_pow, ← pow_mul, Real.sq_sqrt hx, ← pow_succ, show n / 2 * 2 + 1 = n by omega]

theorem powHalf_even (x : ℝ) (k : Nat) : powHalf x (2 * k) = x ^ k := by
  unfold powHalf; simp

theorem powHalf_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : powHalf x n ≤ powHalf y n := by
  have hsq : (powHalf x n) ^ 2 ≤ (powHalf y n) ^ 2 := by
    rw [powHalf_sq hx, powHalf_sq (hx.trans hxy)]
    exact pow_le_pow_left₀ hx hxy n
  exact le_of_sq_le_sq hsq (powHalf_nonneg (hx.trans hxy) n)

theorem powHalf_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    powHalf (x * y) n = powHalf x n * powHalf y n := by
  have hsq : (powHalf (x * y) n) ^ 2 = (powHalf x n * powHalf y n) ^ 2 := by
    rw [powHalf_sq (mul_nonneg hx hy), mul_pow x y, mul_pow, powHalf_sq hx, powHalf_sq hy]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (mul_nonneg (powHalf_nonneg hx n) (powHalf_nonneg hy n)))
    (le_of_sq_le_sq hsq.symm.le (powHalf_nonneg (mul_nonneg hx hy) n))

theorem powHalf_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    powHalf (x / y) n = powHalf x n / powHalf y n := by
  have hsq : (powHalf (x / y) n) ^ 2 = (powHalf x n / powHalf y n) ^ 2 := by
    rw [powHalf_sq (div_nonneg hx hy), div_pow x y, div_pow, powHalf_sq hx, powHalf_sq hy]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (div_nonneg (powHalf_nonneg hx n) (powHalf_nonneg hy n)))
    (le_of_sq_le_sq hsq.symm.le (powHalf_nonneg (div_nonneg hx hy) n))

theorem powHalf_add {x : ℝ} (hx : 0 ≤ x) (m n : Nat) :
    powHalf x (m + n) = powHalf x m * powHalf x n := by
  have hsq : (powHalf x (m + n)) ^ 2 = (powHalf x m * powHalf x n) ^ 2 := by
    rw [powHalf_sq hx, mul_pow, powHalf_sq hx, powHalf_sq hx, pow_add]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (mul_nonneg (powHalf_nonneg hx m) (powHalf_nonneg hx n)))
    (le_of_sq_le_sq hsq.symm.le (powHalf_nonneg hx (m + n)))

theorem powHalf_two_256 (n : Nat) : powHalf ((2 : ℝ) ^ 256) n = (2 : ℝ) ^ (128 * n) := by
  have hsq : (powHalf ((2 : ℝ) ^ 256) n) ^ 2 = ((2 : ℝ) ^ (128 * n)) ^ 2 := by
    rw [powHalf_sq (by positivity), ← pow_mul, ← pow_mul]; congr 1; omega
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (by positivity))
    (le_of_sq_le_sq hsq.symm.le (powHalf_nonneg (by positivity) n))

theorem powHalf_two_pow_k (k n : Nat) : powHalf ((2 : ℝ) ^ k) n = powHalf (2 : ℝ) (n * k) := by
  have hsq : (powHalf ((2 : ℝ) ^ k) n) ^ 2 = (powHalf (2 : ℝ) (n * k)) ^ 2 := by
    rw [powHalf_sq (by positivity), powHalf_sq (by positivity), ← pow_mul, mul_comm]
  exact le_antisymm
    (le_of_sq_le_sq hsq.le (powHalf_nonneg (by positivity) _))
    (le_of_sq_le_sq hsq.symm.le (powHalf_nonneg (by positivity) _))

def powHalfHi (n : Nat) : ℝ :=
  if n % 2 = 0 then (2 : ℝ) ^ (n / 2) else (14143 / 10000 : ℝ) * (2 : ℝ) ^ (n / 2)

theorem powHalfHi_pos (n : Nat) : 0 < powHalfHi n := by
  unfold powHalfHi; split_ifs <;> positivity

theorem pow_le_powHalfHi_sq (n : Nat) : (2 : ℝ) ^ n ≤ (powHalfHi n) ^ 2 := by
  unfold powHalfHi; split_ifs with h
  · rw [← pow_mul, show n / 2 * 2 = n by omega]
  · rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n / 2 * 2) by
      rw [← pow_succ', show n / 2 * 2 + 1 = n by omega]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

def powQuartHi (n : Nat) : ℝ :=
  if n % 2 = 0 then powHalfHi (n / 2)
  else if n = 3 then 1682 / 1000
  else powHalfHi (n / 2 + 1)

theorem powQuartHi_pos (n : Nat) : 0 < powQuartHi n := by
  unfold powQuartHi; split_ifs
  · exact powHalfHi_pos _
  · norm_num
  · exact powHalfHi_pos _

theorem pow_le_powQuartHi_pow4 (n : Nat) : (2 : ℝ) ^ n ≤ (powQuartHi n) ^ 4 := by
  unfold powQuartHi; split_ifs with h1 h2
  · have h := pow_le_powHalfHi_sq (n / 2)
    calc (2 : ℝ) ^ n = ((2 : ℝ) ^ (n / 2)) ^ 2 := by rw [← pow_mul, show n / 2 * 2 = n by omega]
      _ ≤ ((powHalfHi (n / 2)) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = (powHalfHi (n / 2)) ^ 4 := by ring
  · subst h2; norm_num
  · have h := pow_le_powHalfHi_sq (n / 2 + 1)
    have hle : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((n / 2 + 1) * 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ (n / 2 + 1)) ^ 2 := by rw [← pow_mul]; exact hle
      _ ≤ ((powHalfHi (n / 2 + 1)) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = (powHalfHi (n / 2 + 1)) ^ 4 := by ring

/-! #### `P_F35` (4th-root forward potential `twoA = 7`, LP-certified on `DR_B6`) -/

def P_F35 (C D : ℝ) : ℝ :=
  893884254284140237792042060478544375550698323968 * D ^ 36 + 117963757013319898370747263471249312799183549151313920 * C * D ^ 35 + 5188797981473707202887409701960025133205722801215864045568 * C ^ 2 * D ^ 34 + 93913970555997215233980512810199940163454009526330826749378560 * C ^ 3 * D ^ 33 +
  819109379489483648622776301625894873810849334482819300527332917248 * C ^ 4 * D ^ 32 + 3467252812453425041491282063966461727747263919053084592703528025194496 * C ^ 5 * D ^ 31 + 7232772586771480891400089887792285473872757692027415582463621495445782528 * C ^ 6 * D ^ 30 + 7504864534406576625163411794432579869232810496822179661525029165032898822144 * C ^ 7 * D ^ 29 +
  5811247782003398039574092631527817256294625288746678630621307353812783322890240 * C ^ 8 * D ^ 28 + 1622734695609351101081367011871612460766837933743587814633218874219845856253706240 * C ^ 9 * D ^ 27 + 280562318532030528668474458911936522825985550627593443563707505715071171698869927936 * C ^ 10 * D ^ 26 + 22316807584067528569597060869845934677532565473923676681107433018230427557720690294784 * C ^ 11 * D ^ 25 +
  997226437524409639246807899473375350274084923699302094660619239370948934760950930846720 * C ^ 12 * D ^ 24 + 23354469320315850198472116547122000017106367673148966586487548564163848904043868348677120 * C ^ 13 * D ^ 23 + 314677200778963443439931549436483966536341411644838130502521308362519356424618423911520432 * C ^ 14 * D ^ 22 + 2396140493073006050288477701126004407655983583883617708518660134224792818933648650175096818 * C ^ 15 * D ^ 21 +
  10570285129188359981391703217083984405669250424054651355799470550999974201189353609618675198 * C ^ 16 * D ^ 20 + 26533103886575640218935936038276068383365513105397424658318004838021100605858127842635248720 * C ^ 17 * D ^ 19 + 38274786615811601514996722034042241765764913409424003638358071642559040018188129157815307540 * C ^ 18 * D ^ 18 + 31660363044442442334373984323419604461714597204814106719364391818325457494322081208724909370 * C ^ 19 * D ^ 17 +
  14198152378054101946979912541433146526865177100219073635990338991482782198816109805215685429 * C ^ 20 * D ^ 16 + 3483774588339215908187565801980896524267618233967123801552228242986320918279450942543144846 * C ^ 21 * D ^ 15 + 478473716761911062175099635539081328042854062484133314455981668045866544495285596550836896 * C ^ 22 * D ^ 14 + 37197204890054287203990757138888597883236749394679219949930018139842505819400565884780928 * C ^ 23 * D ^ 13 +
  1617180077438710972717435062700550031378569723220623904168091035268643996465528541858816 * C ^ 24 * D ^ 12 + 38414852121270218040349499991487974325289420880602023978431786427772754331642932461568 * C ^ 25 * D ^ 11 + 483254804706888302997446705059073006311701107028079053955624472034640590012269199360 * C ^ 26 * D ^ 10 + 3195575023409922150901329032800811740432866537025434123874741990822777629846798336 * C ^ 27 * D ^ 9 +
  10824742964316883012865521991482750273188244789842351152784357748355014003261440 * C ^ 28 * D ^ 8 + 19308201778381406542302802899247497407771816960874922653514451649462798385152 * C ^ 29 * D ^ 7 + 17218176924402853771576059701443163660585649188253200675365575173603328000 * C ^ 30 * D ^ 6 + 8279921990984390568732168987076231570289077827523296621949650739396608 * C ^ 31 * D ^ 5 +
  1965077999758027790931412148313726153474878671553088920361048735744 * C ^ 32 * D ^ 4 + 226652836951910545816049423802741235309342179197710878048780288 * C ^ 33 * D ^ 3 + 12129847537837764625787430891934859502692085052732921085952 * C ^ 34 * D ^ 2 + 278528677918191895211425839329157156712999867008417792 * C ^ 35 * D +
  2123608932917272552310700729129323319582586306560 * C ^ 36

def phiF35 (C D : ℝ) : ℝ :=
  P_F35 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * ((C + D) * DR_B6 C D) * Q_F C D)

def rhoF35 : ℝ := 5110 / 10000
def rhoEO35 : ℝ := 4920 / 10000

namespace HPoly
def pF35n : List Nat := [893884254284140237792042060478544375550698323968, 117963757013319898370747263471249312799183549151313920, 5188797981473707202887409701960025133205722801215864045568, 93913970555997215233980512810199940163454009526330826749378560, 819109379489483648622776301625894873810849334482819300527332917248, 3467252812453425041491282063966461727747263919053084592703528025194496, 7232772586771480891400089887792285473872757692027415582463621495445782528, 7504864534406576625163411794432579869232810496822179661525029165032898822144, 5811247782003398039574092631527817256294625288746678630621307353812783322890240, 1622734695609351101081367011871612460766837933743587814633218874219845856253706240, 280562318532030528668474458911936522825985550627593443563707505715071171698869927936, 22316807584067528569597060869845934677532565473923676681107433018230427557720690294784, 997226437524409639246807899473375350274084923699302094660619239370948934760950930846720, 23354469320315850198472116547122000017106367673148966586487548564163848904043868348677120, 314677200778963443439931549436483966536341411644838130502521308362519356424618423911520432, 2396140493073006050288477701126004407655983583883617708518660134224792818933648650175096818, 10570285129188359981391703217083984405669250424054651355799470550999974201189353609618675198, 26533103886575640218935936038276068383365513105397424658318004838021100605858127842635248720, 38274786615811601514996722034042241765764913409424003638358071642559040018188129157815307540, 31660363044442442334373984323419604461714597204814106719364391818325457494322081208724909370, 14198152378054101946979912541433146526865177100219073635990338991482782198816109805215685429, 3483774588339215908187565801980896524267618233967123801552228242986320918279450942543144846, 478473716761911062175099635539081328042854062484133314455981668045866544495285596550836896, 37197204890054287203990757138888597883236749394679219949930018139842505819400565884780928, 1617180077438710972717435062700550031378569723220623904168091035268643996465528541858816, 38414852121270218040349499991487974325289420880602023978431786427772754331642932461568, 483254804706888302997446705059073006311701107028079053955624472034640590012269199360, 3195575023409922150901329032800811740432866537025434123874741990822777629846798336, 10824742964316883012865521991482750273188244789842351152784357748355014003261440, 19308201778381406542302802899247497407771816960874922653514451649462798385152, 17218176924402853771576059701443163660585649188253200675365575173603328000, 8279921990984390568732168987076231570289077827523296621949650739396608, 1965077999758027790931412148313726153474878671553088920361048735744, 226652836951910545816049423802741235309342179197710878048780288, 12129847537837764625787430891934859502692085052732921085952, 278528677918191895211425839329157156712999867008417792, 2123608932917272552310700729129323319582586306560]
def bpF0 : List (Nat × Nat) := [(1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (1, 0)]
def bpFEO : List (Nat × Nat) := [(2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (1, 0)]
def bpB_ext : List (Nat × Nat) := [(1, 65536), (1, 4096), (1, 256)] ++ bpF0

set_option maxRecDepth 100000 in
theorem evalH_pF35n (X Y : ℝ) : evalH (pF35n.map Int.ofNat) X Y = P_F35 X Y := by
  simp only [pF35n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F35; push_cast; ring
theorem evalH_qFn (X Y : ℝ) : evalH [1, 10, 1] X Y = Q_F X Y := by simp [evalH]; unfold Q_F; ring
theorem evalH_f21 (X Y : ℝ) : evalH [1, 2] X Y = 2 * X + Y := by simp [evalH]; ring
theorem evalH_f31 (X Y : ℝ) : evalH [1, 3] X Y = 3 * X + Y := by simp [evalH]; ring
theorem evalH_f13 (X Y : ℝ) : evalH [3, 1] X Y = X + 3 * Y := by simp [evalH]; ring
theorem evalH_f11 (X Y : ℝ) : evalH [1, 1] X Y = X + Y := by simp [evalH]; ring
theorem evalH_dd (X Y : ℝ) : evalH [1, 0, 0] X Y = Y ^ 2 := by simp [evalH]
theorem evalH_cc (X Y : ℝ) : evalH [0, 0, 1] X Y = X ^ 2 := by simp [evalH]; ring
theorem evalH_d3 (X Y : ℝ) : evalH [1, 0, 0, 0] X Y = Y ^ 3 := by simp [evalH]
theorem evalH_c3 (X Y : ℝ) : evalH [0, 0, 0, 1] X Y = X ^ 3 := by simp [evalH]; ring
theorem evalH_f1023 (X Y : ℝ) : evalH [10, 23] X Y = 23 * X + 10 * Y := by simp [evalH]; ring
theorem evalH_f1028 (X Y : ℝ) : evalH [10, 28] X Y = 28 * X + 10 * Y := by simp [evalH]; ring
theorem evalH_f1038 (X Y : ℝ) : evalH [10, 38] X Y = 38 * X + 10 * Y := by simp [evalH]; ring
theorem evalH_t35_2 (X Y : ℝ) : evalH [100, 65] X Y = 65 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_t35_3 (X Y : ℝ) : evalH [65, 100] X Y = 100 * X + 65 * Y := by simp [evalH]; ring
theorem evalH_w35_2 (X Y : ℝ) : evalH [400000000, 1080000000, 1060500000, 429550000, 53551875] X Y = 100000000 * Y * (X + Y) ^ 3 + 3 * (65 * X + 100 * Y) ^ 4 := by simp [evalH]; ring
theorem evalH_w35_3 (X Y : ℝ) : evalH [53551875, 429550000, 1060500000, 1080000000, 400000000] X Y = 100000000 * X * (X + Y) ^ 3 + 3 * (100 * X + 65 * Y) ^ 4 := by simp [evalH]; ring
theorem evalH_tf4_2 (X Y : ℝ) : evalH [50, 82, 10] X Y = 50 * Y ^ 2 + 82 * X * Y + 10 * X ^ 2 := by simp [evalH]; ring
theorem evalH_tf4_3 (X Y : ℝ) : evalH [10, 82, 50] X Y = 50 * X ^ 2 + 82 * X * Y + 10 * Y ^ 2 := by simp [evalH]; ring
theorem evalH_wf4_2 (X Y : ℝ) : evalH [5000, 15700, 15224, 4140, 100] X Y = 2500 * Y * (X + Y) ^ 3 + (50 * Y ^ 2 + 82 * X * Y + 10 * X ^ 2) ^ 2 := by simp [evalH]; ring
theorem evalH_wf4_3 (X Y : ℝ) : evalH [100, 4140, 15224, 15700, 5000] X Y = 2500 * X * (X + Y) ^ 3 + (50 * X ^ 2 + 82 * X * Y + 10 * Y ^ 2) ^ 2 := by simp [evalH]; ring

def cF35A : FPoly := [(817600, [⟨pF35n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[100, 65], 1, 0, 0, 1, 3⟩, ⟨[65, 100], 1, 0, 0, 1, 3⟩] ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 0 1 1 dB6r ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩])]
def cF35B : FPoly := [
  (336400, [⟨pF35n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[100, 65], 1, 0, 0, 1, 3⟩, ⟨[65, 100], 1, 0, 0, 1, 3⟩] ++ dB6r ++ substFacs 2 0 1 1 dB6r ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (841, [⟨pF35n, 2, 0, 1, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[400000000, 1080000000, 1060500000, 429550000, 53551875], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[65, 100], 1, 0, 0, 1, 3⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (841, [⟨pF35n, 0, 2, 1, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩, ⟨[53551875, 429550000, 1060500000, 1080000000, 400000000], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[100, 65], 1, 0, 0, 1, 3⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cF35_ident (C D : ℝ) : fEvR cF35A C D - fEvR cF35B C D =
    (817600 : ℝ) * P_F35 C D * (C + D) ^ 2 * (2 * C + D) * (3 * C + D) * (C + 3 * D) *
      (65 * C + 100 * D) ^ 3 * (100 * C + 65 * D) ^ 3 * DR_B6 (2 * C) D * DR_B6 (2 * C) (C + D) * DR_B6 (2 * D) (C + D) *
      Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
    - (336400 * P_F35 (2 * C) D * (C + D) ^ 3 * (3 * C + D) * (C + 3 * D) *
        (65 * C + 100 * D) ^ 3 * (100 * C + 65 * D) ^ 3 * DR_B6 C D * DR_B6 (2 * C) (C + D) * DR_B6 (2 * D) (C + D) *
        Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
      + 841 * P_F35 (2 * C) (C + D) * D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * (65 * C + 100 * D) ^ 4) *
        (2 * C + D) * (C + 3 * D) * (100 * C + 65 * D) ^ 3 * DR_B6 C D * DR_B6 (2 * C) D * DR_B6 (2 * D) (C + D) *
        Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D)
      + 841 * P_F35 (2 * D) (C + D) * C ^ 2 * (100000000 * C * (C + D) ^ 3 + 3 * (100 * C + 65 * D) ^ 4) *
        (2 * C + D) * (3 * C + D) * (65 * C + 100 * D) ^ 3 * DR_B6 C D * DR_B6 (2 * C) D * DR_B6 (2 * C) (C + D) *
        Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)) := by
  simp only [cF35A, cF35B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF35n, evalH_qFn, evalH_f21, evalH_f31, evalH_f13, evalH_f11, evalH_dd, evalH_cc,
    evalH_t35_2, evalH_t35_3, evalH_w35_2, evalH_w35_3]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF35_cert : checkPiecesF cF35A cF35B 149 1998 ((0, 1) :: bpF0) = true := by decide +kernel

def eF35A : FPoly := [(787200, [⟨pF35n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[100, 65], 1, 0, 0, 1, 3⟩] ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]
def eF35B : FPoly := [
  (336400, [⟨pF35n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[100, 65], 1, 0, 0, 1, 3⟩] ++ dB6r ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]),
  (841, [⟨pF35n, 2, 0, 1, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[400000000, 1080000000, 1060500000, 429550000, 53551875], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem eF35_ident (C D : ℝ) : fEvR eF35A C D - fEvR eF35B C D =
    (787200 : ℝ) * P_F35 C D * (C + D) ^ 2 * (2 * C + D) * (3 * C + D) *
      (65 * C + 100 * D) ^ 3 * DR_B6 (2 * C) D * DR_B6 (2 * C) (C + D) * Q_F (2 * C) D * Q_F (2 * C) (C + D)
    - (336400 * P_F35 (2 * C) D * (C + D) ^ 3 * (3 * C + D) *
        (65 * C + 100 * D) ^ 3 * DR_B6 C D * DR_B6 (2 * C) (C + D) * Q_F C D * Q_F (2 * C) (C + D)
      + 841 * P_F35 (2 * C) (C + D) * D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * (65 * C + 100 * D) ^ 4) *
        (2 * C + D) * DR_B6 C D * DR_B6 (2 * C) D * Q_F C D * Q_F (2 * C) D) := by
  simp only [eF35A, eF35B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF35n, evalH_qFn, evalH_f21, evalH_f31, evalH_f11, evalH_dd, evalH_t35_2, evalH_w35_2]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE; generalize DR_B6 (2 * C) (C + D) = dO0
  ring

set_option maxRecDepth 100000 in
theorem eF35_cert : checkPiecesF eF35A eF35B 111 1516 ((1, 1) :: bpFEO) = true := by decide +kernel

def loF35A : FPoly := [(1, [⟨pF35n, 1, 0, 0, 1, 1⟩])]
def loF35B : FPoly := [(1000000, [⟨[10, 23], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF35_ident (C D : ℝ) : fEvR loF35A C D - fEvR loF35B C D =
    P_F35 C D - 1000000 * (23 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D := by
  simp only [loF35A, loF35B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF35n, evalH_qFn, evalH_f11, evalH_f1023]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF35_cert : checkPiecesF loF35A loF35B 36 463 ((0, 1) :: bpF0) = true := by decide +kernel
end HPoly

theorem phiF35_le_of_qsqrt {C D s : ℝ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hss : s ^ 4 ≤ C * D) :
    phiF35 C D ≤ P_F35 C D / (10000000 * C ^ 2 * D ^ 2 * s * ((C + D) * DR_B6 C D) * Q_F C D) := by
  have hsq : s ≤ Real.sqrt (Real.sqrt (C * D)) := by
    have h4 : s ^ 4 ≤ Real.sqrt (Real.sqrt (C * D)) ^ 4 := by
      have hq4 : Real.sqrt (Real.sqrt (C * D)) ^ 4 = C * D := by
        calc Real.sqrt (Real.sqrt (C * D)) ^ 4 = (Real.sqrt (Real.sqrt (C * D)) ^ 2) ^ 2 := by ring
          _ = Real.sqrt (C * D) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = C * D := Real.sq_sqrt (by positivity)
      rwa [hq4]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hP : 0 ≤ P_F35 C D := by unfold P_F35; positivity
  unfold phiF35
  apply div_le_div_of_nonneg_left hP (by positivity)
  gcongr

theorem phiF35_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF35 C D := by
  have hR := DR_B6_pos hC hD; unfold phiF35 P_F35 Q_F; positivity

theorem phiF35_lower2 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (23 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)))) ≤ phiF35 C D := by
  unfold phiF35
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (Real.sqrt (C * D)) := by positivity
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F35 C D - 1000000 * (23 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF35A HPoly.loF35B 36 463 HPoly.bpF0 1 HPoly.loF35_cert (by decide) C D hC hD
    have hid := HPoly.loF35_ident C D; linarith
  have hm : 0 ≤ 10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D))) := by positivity
  have hid : P_F35 C D * (10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)))) -
      (23 * C + 10 * D) * (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * ((C + D) * DR_B6 C D) * Q_F C D) =
      (10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)))) * (P_F35 C D - 1000000 * (23 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem phiF35_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D))) ≤ phiF35 C D := by
  refine le_trans ?_ (phiF35_lower2 hC hD)
  have h1 : (C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D))) =
      (10 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)))) := by
    field_simp
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem phiF35_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF35 (2 * C) D + phiF35 (2 * C) (C + D) + phiF35 (2 * D) (C + D) ≤ rhoF35 * phiF35 C D := by
  unfold phiF35 rhoF35
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
  have hP0 : 0 < P_F35 (2 * C) D := by unfold P_F35; positivity
  have hP1 : 0 < P_F35 (2 * C) (C + D) := by unfold P_F35; positivity
  have hP2 : 0 < P_F35 (2 * D) (C + D) := by unfold P_F35; positivity
  set T2 : ℝ := 65 * C + 100 * D
  set T3 : ℝ := 100 * C + 65 * D
  have hT2 : 0 < T2 := by dsimp [T2]; positivity
  have hT3 : 0 < T3 := by dsimp [T3]; positivity
  have hqCD : 0 < Real.sqrt (Real.sqrt (C * D)) := by positivity
  have hq2 : 0 < Real.sqrt (Real.sqrt 2) := by positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  have hE_le : P_F35 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (2 * C * D)) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) ≤
      (841 / 4000 : ℝ) * (P_F35 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D)) := by
    rw [qsqrt_2CD]
    have hlhs : P_F35 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (C * D))) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) =
        (1 / Real.sqrt (Real.sqrt 2) / 4) * (P_F35 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D)) := by
      field_simp [hq2.ne', hqCD.ne', hC.ne', hD.ne', hRE.ne', hQE.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_qsqrt_two_le]) (by positivity)
  have hO0_le : P_F35 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * Real.sqrt (Real.sqrt (2 * C * (C + D))) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D)) ≤
      (841 / 1600000 : ℝ) * (D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) * P_F35 (2 * C) (C + D) /
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * (C + D) ^ 3 * T2 ^ 3 * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D))) := by
    rw [qsqrt_2C_CD hC hD]
    have h1 : (1 / Real.sqrt (Real.sqrt 2) / 4) * Real.sqrt (Real.sqrt (D / (C + D))) ≤
        (841 / 4000 : ℝ) * ((100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) / (400 * (C + D) * T2 ^ 3)) :=
      mul_le_mul (by linarith [inv_qsqrt_two_le]) (qsqrt_div_le_amgm hD (by positivity) hT2) (Real.sqrt_nonneg _) (by norm_num)
    have hlhs : P_F35 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (C * D)) / Real.sqrt (Real.sqrt (D / (C + D)))) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D)) =
        ((1 / Real.sqrt (Real.sqrt 2) / 4) * Real.sqrt (Real.sqrt (D / (C + D)))) *
          (D ^ 2 * P_F35 (2 * C) (C + D) / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * (C + D) ^ 2 * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D))) := by
      have hqR : Real.sqrt (Real.sqrt (D / (C + D))) ≠ 0 := by positivity
      field_simp [hq2.ne', hqCD.ne', hqR, hC.ne', hD.ne', hRO0.ne', hQO0.ne']; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp [hC.ne', hD.ne', hqCD.ne', hT2.ne', hRO0.ne', hQO0.ne']; ring
  have hO1_le : P_F35 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * Real.sqrt (Real.sqrt (2 * D * (C + D))) * ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * D) (C + D)) ≤
      (841 / 1600000 : ℝ) * (C ^ 2 * (100000000 * C * (C + D) ^ 3 + 3 * T3 ^ 4) * P_F35 (2 * D) (C + D) /
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * (C + D) ^ 3 * T3 ^ 3 * ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * D) (C + D))) := by
    rw [qsqrt_2D_CD hC hD]
    have h1 : (1 / Real.sqrt (Real.sqrt 2) / 4) * Real.sqrt (Real.sqrt (C / (C + D))) ≤
        (841 / 4000 : ℝ) * ((100000000 * C * (C + D) ^ 3 + 3 * T3 ^ 4) / (400 * (C + D) * T3 ^ 3)) :=
      mul_le_mul (by linarith [inv_qsqrt_two_le]) (qsqrt_div_le_amgm hC (by positivity) hT3) (Real.sqrt_nonneg _) (by norm_num)
    have hlhs : P_F35 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (C * D)) / Real.sqrt (Real.sqrt (C / (C + D)))) * ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * D) (C + D)) =
        ((1 / Real.sqrt (Real.sqrt 2) / 4) * Real.sqrt (Real.sqrt (C / (C + D)))) *
          (C ^ 2 * P_F35 (2 * D) (C + D) / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * (C + D) ^ 2 * ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * D) (C + D))) := by
      have hqR : Real.sqrt (Real.sqrt (C / (C + D))) ≠ 0 := by positivity
      field_simp [hq2.ne', hqCD.ne', hqR, hC.ne', hD.ne', hRO1.ne', hQO1.ne']; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp [hC.ne', hD.ne', hqCD.ne', hT3.ne', hRO1.ne', hQO1.ne']; ring
  refine (add_le_add (add_le_add hE_le hO0_le) hO1_le).trans ?_
  have hcert := HPoly.le_of_piecesF HPoly.cF35A HPoly.cF35B 149 1998 HPoly.bpF0 1 HPoly.cF35_cert (by decide) C D hC hD
  have h2 : 0 ≤ HPoly.fEvR HPoly.cF35A C D - HPoly.fEvR HPoly.cF35B C D := by linarith
  rw [HPoly.cF35_ident] at h2
  generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢; generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢; generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
  generalize Real.sqrt (Real.sqrt (C * D)) = sCD at hqCD ⊢
  set M := (1600000 * 10000000 : ℝ) * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 3 * (2 * C + D) * (3 * C + D) * (C + 3 * D) *
      T2 ^ 3 * T3 ^ 3 * d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((5110 / 10000 : ℝ) * (P_F35 C D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((C + D) * d0) * q0)) -
      ((841 / 4000 : ℝ) * (P_F35 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((2 * C + D) * dE) * qe)) +
       (841 / 1600000 : ℝ) * (D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) * P_F35 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 3 * T2 ^ 3 * ((3 * C + D) * dO0) * qo0)) +
       (841 / 1600000 : ℝ) * (C ^ 2 * (100000000 * C * (C + D) ^ 3 + 3 * T3 ^ 4) * P_F35 (2 * D) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 3 * T3 ^ 3 * ((C + 3 * D) * dO1) * qo1)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((5110 / 10000 : ℝ) * (P_F35 C D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((C + D) * d0) * q0)) -
      ((841 / 4000 : ℝ) * (P_F35 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((2 * C + D) * dE) * qe)) +
       (841 / 1600000 : ℝ) * (D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) * P_F35 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 3 * T2 ^ 3 * ((3 * C + D) * dO0) * qo0)) +
       (841 / 1600000 : ℝ) * (C ^ 2 * (100000000 * C * (C + D) ^ 3 + 3 * T3 ^ 4) * P_F35 (2 * D) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 3 * T3 ^ 3 * ((C + 3 * D) * dO1) * qo1)))) =
      (817600 : ℝ) * P_F35 C D * (C + D) ^ 2 * (2 * C + D) * (3 * C + D) * (C + 3 * D) *
        T2 ^ 3 * T3 ^ 3 * dE * dO0 * dO1 * qe * qo0 * qo1
      - (336400 * P_F35 (2 * C) D * (C + D) ^ 3 * (3 * C + D) * (C + 3 * D) *
          T2 ^ 3 * T3 ^ 3 * d0 * dO0 * dO1 * q0 * qo0 * qo1
        + 841 * P_F35 (2 * C) (C + D) * D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) *
          (2 * C + D) * (C + 3 * D) * T3 ^ 3 * d0 * dE * dO1 * q0 * qe * qo1
        + 841 * P_F35 (2 * D) (C + D) * C ^ 2 * (100000000 * C * (C + D) ^ 3 + 3 * T3 ^ 4) *
          (2 * C + D) * (3 * C + D) * T2 ^ 3 * d0 * dE * dO0 * q0 * qe * qo0) := by
    rw [hMdef]; clear_value T2 T3; field_simp; ring
  rw [hclear]; exact h2

theorem phiF35_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF35 (2 * C) D + phiF35 (2 * C) (C + D) ≤ rhoEO35 * phiF35 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  unfold phiF35 rhoEO35
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hP0 : 0 < P_F35 (2 * C) D := by unfold P_F35; positivity
  have hP1 : 0 < P_F35 (2 * C) (C + D) := by unfold P_F35; positivity
  set T2 : ℝ := 65 * C + 100 * D
  have hT2 : 0 < T2 := by dsimp [T2]; positivity
  have hqCD : 0 < Real.sqrt (Real.sqrt (C * D)) := by positivity
  have hq2 : 0 < Real.sqrt (Real.sqrt 2) := by positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  have hE_le : P_F35 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (2 * C * D)) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) ≤
      (841 / 4000 : ℝ) * (P_F35 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D)) := by
    rw [qsqrt_2CD]
    have hlhs : P_F35 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (C * D))) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) =
        (1 / Real.sqrt (Real.sqrt 2) / 4) * (P_F35 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D)) := by
      field_simp [hq2.ne', hqCD.ne', hC.ne', hD.ne', hRE.ne', hQE.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_qsqrt_two_le]) (by positivity)
  have hO0_le : P_F35 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * Real.sqrt (Real.sqrt (2 * C * (C + D))) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D)) ≤
      (841 / 1600000 : ℝ) * (D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) * P_F35 (2 * C) (C + D) /
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * (C + D) ^ 3 * T2 ^ 3 * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D))) := by
    rw [qsqrt_2C_CD hC hD]
    have h1 : (1 / Real.sqrt (Real.sqrt 2) / 4) * Real.sqrt (Real.sqrt (D / (C + D))) ≤
        (841 / 4000 : ℝ) * ((100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) / (400 * (C + D) * T2 ^ 3)) :=
      mul_le_mul (by linarith [inv_qsqrt_two_le]) (qsqrt_div_le_amgm hD (by positivity) hT2) (Real.sqrt_nonneg _) (by norm_num)
    have hlhs : P_F35 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (C * D)) / Real.sqrt (Real.sqrt (D / (C + D)))) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D)) =
        ((1 / Real.sqrt (Real.sqrt 2) / 4) * Real.sqrt (Real.sqrt (D / (C + D)))) *
          (D ^ 2 * P_F35 (2 * C) (C + D) / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)) * (C + D) ^ 2 * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D))) := by
      have hqR : Real.sqrt (Real.sqrt (D / (C + D))) ≠ 0 := by positivity
      field_simp [hq2.ne', hqCD.ne', hqR, hC.ne', hD.ne', hRO0.ne', hQO0.ne']; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp [hC.ne', hD.ne', hqCD.ne', hT2.ne', hRO0.ne', hQO0.ne']; ring
  refine (add_le_add hE_le hO0_le).trans ?_
  have hcert := HPoly.checkPiecesF_sound HPoly.eF35A HPoly.eF35B 111 1516 HPoly.bpFEO 1 1 HPoly.eF35_cert (by decide) C D hC hD (by simpa using hCD)
  have h2 : 0 ≤ HPoly.fEvR HPoly.eF35A C D - HPoly.fEvR HPoly.eF35B C D := by linarith
  rw [HPoly.eF35_ident] at h2
  generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢
  generalize Real.sqrt (Real.sqrt (C * D)) = sCD at hqCD ⊢
  set M := (1600000 * 10000000 : ℝ) * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 3 * (2 * C + D) * (3 * C + D) *
      T2 ^ 3 * d0 * dE * dO0 * q0 * qe * qo0 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((4920 / 10000 : ℝ) * (P_F35 C D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((C + D) * d0) * q0)) -
      ((841 / 4000 : ℝ) * (P_F35 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((2 * C + D) * dE) * qe)) +
       (841 / 1600000 : ℝ) * (D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) * P_F35 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 3 * T2 ^ 3 * ((3 * C + D) * dO0) * qo0)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((4920 / 10000 : ℝ) * (P_F35 C D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((C + D) * d0) * q0)) -
      ((841 / 4000 : ℝ) * (P_F35 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((2 * C + D) * dE) * qe)) +
       (841 / 1600000 : ℝ) * (D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) * P_F35 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 3 * T2 ^ 3 * ((3 * C + D) * dO0) * qo0)))) =
      (787200 : ℝ) * P_F35 C D * (C + D) ^ 2 * (2 * C + D) * (3 * C + D) *
        T2 ^ 3 * dE * dO0 * qe * qo0
      - (336400 * P_F35 (2 * C) D * (C + D) ^ 3 * (3 * C + D) * T2 ^ 3 * d0 * dO0 * q0 * qo0
        + 841 * P_F35 (2 * C) (C + D) * D ^ 2 * (100000000 * D * (C + D) ^ 3 + 3 * T2 ^ 4) *
          (2 * C + D) * d0 * dE * q0 * qe) := by
    rw [hMdef]; clear_value T2; field_simp; ring
  rw [hclear]; exact h2

theorem phiF35_11_le : phiF35 1 1 ≤ 12361319132 / 1000000000 := by
  unfold phiF35 P_F35 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem phiF35_21_le : phiF35 2 1 ≤ 4121871353 / 1000000000 := by
  refine (phiF35_le_of_qsqrt (C := 2) (D := 1) (s := 11892071150 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  unfold P_F35 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

/-! #### `P_F4` (LP-certified on `DR_B6`, `rhoF4 = 4170/10000`, `rhoEO4 = 3570/10000`, `lo = 28`) -/

def P_F4 (C D : ℝ) : ℝ :=
  894208834661521976471047381128090812249804898304 * D ^ 36 + 120504916452011814797488736712047427400316743883685888 * C * D ^ 35 + 5085168813199793632280168240841817284552186625585166942208 * C ^ 2 * D ^ 34 + 93714321832797310722930888876777633632603837295528483150102528 * C ^ 3 * D ^ 33 +
  818995536556976510540374421404769469063268703863248429487472246784 * C ^ 4 * D ^ 32 + 3467218903733066869097774737753394349924576290427313484946005613871104 * C ^ 5 * D ^ 31 + 7233071411951078149001860307994611972845927637268939690077681792166395904 * C ^ 6 * D ^ 30 + 9669779654817423604828930552576480996836555401288273806994805452376234786816 * C ^ 7 * D ^ 29 +
  5878847017317650151329320911211268679836647998070525325789407721039569480581120 * C ^ 8 * D ^ 28 + 1762058930464331519192567097902857844947297603549205830221933339497617219399974912 * C ^ 9 * D ^ 27 + 283813838213987460633656671321350453346410160793249780507509299900404314648124325888 * C ^ 10 * D ^ 26 + 22255100679767616635391284415597941994045214592498894547132379307244371255173029494784 * C ^ 11 * D ^ 25 +
  967481656102753861060767221233381548141227624152945377408579739302387029090743765214208 * C ^ 12 * D ^ 24 + 22083683657055488324526413677101952267427022620945696490045381606827710387235201557663680 * C ^ 13 * D ^ 23 + 292709176461345269535881696117906888739398617521220990567934092803964457921363934547159104 * C ^ 14 * D ^ 22 + 2187133788118730061751059130399433004025553659513463546002323421631117424597475362941276226 * C ^ 15 * D ^ 21 +
  9570678530746415040689810976494861634009807589751465526343978897521532947015373552398552543 * C ^ 16 * D ^ 20 + 24102004807979352197854182236245227883229993439317689620551805693907866735961127059398981630 * C ^ 17 * D ^ 19 + 35332113151631362681170752910589466834346931794725769180002746608298448879232027428988006310 * C ^ 18 * D ^ 18 + 30868406625530815430921257763965987768502856750494008584166077006683743777520193119443190490 * C ^ 19 * D ^ 17 +
  14303655851038907375698514459069852134028385073462984952349854691293195440244882604087465366 * C ^ 20 * D ^ 16 + 3618621940629790910557671842944981187943378770577739205153323130705685095818343103242141292 * C ^ 21 * D ^ 15 + 510715724527346308892206537804769655533105642962946754320296173898493390356427768227028256 * C ^ 22 * D ^ 14 + 40755405448749621387774966246243770158458864241873328370855181988664321890163951409610688 * C ^ 23 * D ^ 13 +
  1819658416461877247251263968700066063231257733031629256839434247502726190956283874435072 * C ^ 24 * D ^ 12 + 44363521814812091749219724085633870690181974692866801826833588274864393850485986590720 * C ^ 25 * D ^ 11 + 572772020496632099821003267357572437758276215487307045122252493633726817237158854656 * C ^ 26 * D ^ 10 + 3864657971974094108029131172271897981879060727598905326980913342289017423334998016 * C ^ 27 * D ^ 9 +
  13366665469796358569990268516613365544283864681137379578670942342254167777607680 * C ^ 28 * D ^ 8 + 23830294052897619914134162303412852853779938514734649873957263324703530942464 * C ^ 29 * D ^ 7 + 21613532972703252650826455972010002438803149216407980436592882279348436992 * C ^ 30 * D ^ 6 + 9970601791851750675515298965702018872520875002916953403836512153370624 * C ^ 31 * D ^ 5 +
  2364895686323182963325608327751472829042634376681905552866179809280 * C ^ 32 * D ^ 4 + 272150809810715394068174248135234317198014772373536323949035520 * C ^ 33 * D ^ 3 + 14645382725599177024591889777643584159202889383549981425664 * C ^ 34 * D ^ 2 + 335283309350057312826327399906882249189957281167441920 * C ^ 35 * D +
  2560180429531452545603687830756718496463695380480 * C ^ 36

def phiF4 (C D : ℝ) : ℝ :=
  P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * ((C + D) * DR_B6 C D) * Q_F C D)

def rhoF4 : ℝ := 4170 / 10000
def rhoEO4 : ℝ := 3570 / 10000

namespace HPoly
def pF4n : List Nat := [894208834661521976471047381128090812249804898304, 120504916452011814797488736712047427400316743883685888, 5085168813199793632280168240841817284552186625585166942208, 93714321832797310722930888876777633632603837295528483150102528, 818995536556976510540374421404769469063268703863248429487472246784, 3467218903733066869097774737753394349924576290427313484946005613871104, 7233071411951078149001860307994611972845927637268939690077681792166395904, 9669779654817423604828930552576480996836555401288273806994805452376234786816, 5878847017317650151329320911211268679836647998070525325789407721039569480581120, 1762058930464331519192567097902857844947297603549205830221933339497617219399974912, 283813838213987460633656671321350453346410160793249780507509299900404314648124325888, 22255100679767616635391284415597941994045214592498894547132379307244371255173029494784, 967481656102753861060767221233381548141227624152945377408579739302387029090743765214208, 22083683657055488324526413677101952267427022620945696490045381606827710387235201557663680, 292709176461345269535881696117906888739398617521220990567934092803964457921363934547159104, 2187133788118730061751059130399433004025553659513463546002323421631117424597475362941276226, 9570678530746415040689810976494861634009807589751465526343978897521532947015373552398552543, 24102004807979352197854182236245227883229993439317689620551805693907866735961127059398981630, 35332113151631362681170752910589466834346931794725769180002746608298448879232027428988006310, 30868406625530815430921257763965987768502856750494008584166077006683743777520193119443190490, 14303655851038907375698514459069852134028385073462984952349854691293195440244882604087465366, 3618621940629790910557671842944981187943378770577739205153323130705685095818343103242141292, 510715724527346308892206537804769655533105642962946754320296173898493390356427768227028256, 40755405448749621387774966246243770158458864241873328370855181988664321890163951409610688, 1819658416461877247251263968700066063231257733031629256839434247502726190956283874435072, 44363521814812091749219724085633870690181974692866801826833588274864393850485986590720, 572772020496632099821003267357572437758276215487307045122252493633726817237158854656, 3864657971974094108029131172271897981879060727598905326980913342289017423334998016, 13366665469796358569990268516613365544283864681137379578670942342254167777607680, 23830294052897619914134162303412852853779938514734649873957263324703530942464, 21613532972703252650826455972010002438803149216407980436592882279348436992, 9970601791851750675515298965702018872520875002916953403836512153370624, 2364895686323182963325608327751472829042634376681905552866179809280, 272150809810715394068174248135234317198014772373536323949035520, 14645382725599177024591889777643584159202889383549981425664, 335283309350057312826327399906882249189957281167441920, 2560180429531452545603687830756718496463695380480]

set_option maxRecDepth 100000 in
theorem evalH_pF4n (X Y : ℝ) : evalH (pF4n.map Int.ofNat) X Y = P_F4 X Y := by
  simp only [pF4n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F4; push_cast; ring

def cF4A : FPoly := [(233520, [⟨pF4n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[50, 82, 10], 1, 0, 0, 1, 1⟩, ⟨[10, 82, 50], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 0 1 1 dB6r ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩])]
def cF4B : FPoly := [
  (99000, [⟨pF4n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 4⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[50, 82, 10], 1, 0, 0, 1, 1⟩, ⟨[10, 82, 50], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 1 1 dB6r ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (990, [⟨pF4n, 2, 0, 1, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[5000, 15700, 15224, 4140, 100], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[10, 82, 50], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (990, [⟨pF4n, 0, 2, 1, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩, ⟨[100, 4140, 15224, 15700, 5000], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[50, 82, 10], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cF4_ident (C D : ℝ) : fEvR cF4A C D - fEvR cF4B C D =
    (233520 : ℝ) * P_F4 C D * (C + D) ^ 3 * (2 * C + D) * (3 * C + D) * (C + 3 * D) *
      (50 * D ^ 2 + 82 * C * D + 10 * C ^ 2) * (50 * C ^ 2 + 82 * C * D + 10 * D ^ 2) *
      DR_B6 (2 * C) D * DR_B6 (2 * C) (C + D) * DR_B6 (2 * D) (C + D) * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
    - (99000 * P_F4 (2 * C) D * (C + D) ^ 4 * (3 * C + D) * (C + 3 * D) *
        (50 * D ^ 2 + 82 * C * D + 10 * C ^ 2) * (50 * C ^ 2 + 82 * C * D + 10 * D ^ 2) *
        DR_B6 C D * DR_B6 (2 * C) (C + D) * DR_B6 (2 * D) (C + D) * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
      + 990 * P_F4 (2 * C) (C + D) * D ^ 2 * (2500 * D * (C + D) ^ 3 + (50 * D ^ 2 + 82 * C * D + 10 * C ^ 2) ^ 2) *
        (2 * C + D) * (C + 3 * D) * (50 * C ^ 2 + 82 * C * D + 10 * D ^ 2) *
        DR_B6 C D * DR_B6 (2 * C) D * DR_B6 (2 * D) (C + D) * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D)
      + 990 * P_F4 (2 * D) (C + D) * C ^ 2 * (2500 * C * (C + D) ^ 3 + (50 * C ^ 2 + 82 * C * D + 10 * D ^ 2) ^ 2) *
        (2 * C + D) * (3 * C + D) * (50 * D ^ 2 + 82 * C * D + 10 * C ^ 2) *
        DR_B6 C D * DR_B6 (2 * C) D * DR_B6 (2 * C) (C + D) * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)) := by
  simp only [cF4A, cF4B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF4n, evalH_qFn, evalH_f21, evalH_f31, evalH_f13, evalH_f11, evalH_dd, evalH_cc,
    evalH_tf4_2, evalH_tf4_3, evalH_wf4_2, evalH_wf4_3]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF4_cert : checkPiecesF cF4A cF4B 148 1961 ((0, 1) :: bpF0) = true := by decide +kernel

def eF4A : FPoly := [(199920, [⟨pF4n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[50, 82, 10], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]
def eF4B : FPoly := [
  (99000, [⟨pF4n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 4⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[50, 82, 10], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]),
  (990, [⟨pF4n, 2, 0, 1, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[5000, 15700, 15224, 4140, 100], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem eF4_ident (C D : ℝ) : fEvR eF4A C D - fEvR eF4B C D =
    (199920 : ℝ) * P_F4 C D * (C + D) ^ 3 * (2 * C + D) * (3 * C + D) *
      (50 * D ^ 2 + 82 * C * D + 10 * C ^ 2) * DR_B6 (2 * C) D * DR_B6 (2 * C) (C + D) * Q_F (2 * C) D * Q_F (2 * C) (C + D)
    - (99000 * P_F4 (2 * C) D * (C + D) ^ 4 * (3 * C + D) *
        (50 * D ^ 2 + 82 * C * D + 10 * C ^ 2) * DR_B6 C D * DR_B6 (2 * C) (C + D) * Q_F C D * Q_F (2 * C) (C + D)
      + 990 * P_F4 (2 * C) (C + D) * D ^ 2 * (2500 * D * (C + D) ^ 3 + (50 * D ^ 2 + 82 * C * D + 10 * C ^ 2) ^ 2) *
        (2 * C + D) * DR_B6 C D * DR_B6 (2 * C) D * Q_F C D * Q_F (2 * C) D) := by
  simp only [eF4A, eF4B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF4n, evalH_qFn, evalH_f21, evalH_f31, evalH_f11, evalH_dd, evalH_tf4_2, evalH_wf4_2]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE; generalize DR_B6 (2 * C) (C + D) = dO0
  ring

set_option maxRecDepth 100000 in
theorem eF4_cert : checkPiecesF eF4A eF4B 111 1500 ((1, 1) :: bpFEO) = true := by decide +kernel

def loF4A : FPoly := [(1, [⟨pF4n, 1, 0, 0, 1, 1⟩])]
def loF4B : FPoly := [(1000000, [⟨[10, 28], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF4_ident (C D : ℝ) : fEvR loF4A C D - fEvR loF4B C D =
    P_F4 C D - 1000000 * (28 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D := by
  simp only [loF4A, loF4B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF4n, evalH_qFn, evalH_f11, evalH_f1028]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF4_cert : checkPiecesF loF4A loF4B 36 463 ((0, 1) :: bpF0) = true := by decide +kernel
end HPoly

theorem phiF4_le_of_sqrt {C D s : ℝ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hss : s ^ 2 ≤ C * D) :
    phiF4 C D ≤ P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * s * ((C + D) * DR_B6 C D) * Q_F C D) := by
  have hsq : s ≤ Real.sqrt (C * D) := by
    rw [show s = Real.sqrt (s ^ 2) from (Real.sqrt_sq hs.le).symm]; exact Real.sqrt_le_sqrt hss
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hP : 0 ≤ P_F4 C D := by unfold P_F4; positivity
  unfold phiF4
  apply div_le_div_of_nonneg_left hP (by positivity)
  gcongr

theorem phiF4_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF4 C D := by
  have hR := DR_B6_pos hC hD; unfold phiF4 P_F4 Q_F; positivity

theorem phiF4_lower2 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (28 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D))) ≤ phiF4 C D := by
  unfold phiF4
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F4 C D - 1000000 * (28 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF4A HPoly.loF4B 36 463 HPoly.bpF0 1 HPoly.loF4_cert (by decide) C D hC hD
    have hid := HPoly.loF4_ident C D; linarith
  have hm : 0 ≤ 10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) := by positivity
  have hid : P_F4 C D * (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D))) -
      (28 * C + 10 * D) * (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * ((C + D) * DR_B6 C D) * Q_F C D) =
      (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D))) * (P_F4 C D - 1000000 * (28 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem phiF4_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) ≤ phiF4 C D := by
  refine le_trans ?_ (phiF4_lower2 hC hD)
  have h1 : (C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) =
      (10 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D))) := by field_simp
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem phiF4_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF4 (2 * C) D + phiF4 (2 * C) (C + D) + phiF4 (2 * D) (C + D) ≤ rhoF4 * phiF4 C D := by
  unfold phiF4 rhoF4
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
  have hP0 : 0 < P_F4 (2 * C) D := by unfold P_F4; positivity
  have hP1 : 0 < P_F4 (2 * C) (C + D) := by unfold P_F4; positivity
  have hP2 : 0 < P_F4 (2 * D) (C + D) := by unfold P_F4; positivity
  set T2 : ℝ := 50 * D ^ 2 + 82 * C * D + 10 * C ^ 2
  set T3 : ℝ := 50 * C ^ 2 + 82 * C * D + 10 * D ^ 2
  have hT2 : 0 < T2 := by dsimp [T2]; positivity
  have hT3 : 0 < T3 := by dsimp [T3]; positivity
  have hsCD : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  have hE_le : P_F4 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * Real.sqrt (2 * C * D) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) ≤
      (99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D)) := by
    have hsr : Real.sqrt (2 * C * D) = Real.sqrt 2 * Real.sqrt (C * D) := by rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [hsr]
    have hlhs : P_F4 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * (Real.sqrt 2 * Real.sqrt (C * D)) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) =
        (1 / Real.sqrt 2 / 4) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D)) := by
      field_simp [hs2.ne', hsCD.ne', hC.ne', hD.ne', hRE.ne', hQE.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_sqrt_two_le]) (by positivity)
  have hO0_le : P_F4 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * Real.sqrt (2 * C * (C + D)) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D)) ≤
      (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T2 * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D))) := by
    have hsr : Real.sqrt (2 * C * (C + D)) = Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (D / (C + D)) := by
      rw [Real.sqrt_div hD.le, Real.sqrt_mul hC.le, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hC.le]
      have hsC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
      have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      have hsS : Real.sqrt (C + D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsC, hsD, hsS]
    rw [hsr]
    have h1 : (1 / Real.sqrt 2 / 4) * Real.sqrt (D / (C + D)) ≤ (99 / 560 : ℝ) * ((2500 * D * (C + D) ^ 3 + T2 ^ 2) / (100 * (C + D) ^ 2 * T2)) :=
      mul_le_mul (by linarith [inv_sqrt_two_le]) (sqrt_div_le_amgm hD (by positivity) hT2) (Real.sqrt_nonneg _) (by norm_num)
    have hlhs : P_F4 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * (Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (D / (C + D))) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D)) =
        ((1 / Real.sqrt 2 / 4) * Real.sqrt (D / (C + D))) *
          (D ^ 2 * P_F4 (2 * C) (C + D) / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 2 * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D))) := by
      have hsR : Real.sqrt (D / (C + D)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs2.ne', hsCD.ne', hsR, hC.ne', hD.ne', hRO0.ne', hQO0.ne']; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp [hC.ne', hD.ne', hsCD.ne', hT2.ne', hRO0.ne', hQO0.ne']; ring
  have hO1_le : P_F4 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * Real.sqrt (2 * D * (C + D)) * ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * D) (C + D)) ≤
      (99 / 56000 : ℝ) * (C ^ 2 * (2500 * C * (C + D) ^ 3 + T3 ^ 2) * P_F4 (2 * D) (C + D) /
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T3 * ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * D) (C + D))) := by
    have hsr : Real.sqrt (2 * D * (C + D)) = Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (C / (C + D)) := by
      rw [Real.sqrt_div hC.le, Real.sqrt_mul hC.le, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hD.le]
      have hsC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
      have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      have hsS : Real.sqrt (C + D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsC, hsD, hsS]
    rw [hsr]
    have h1 : (1 / Real.sqrt 2 / 4) * Real.sqrt (C / (C + D)) ≤ (99 / 560 : ℝ) * ((2500 * C * (C + D) ^ 3 + T3 ^ 2) / (100 * (C + D) ^ 2 * T3)) :=
      mul_le_mul (by linarith [inv_sqrt_two_le]) (sqrt_div_le_amgm hC (by positivity) hT3) (Real.sqrt_nonneg _) (by norm_num)
    have hlhs : P_F4 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * (Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (C / (C + D))) * ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * D) (C + D)) =
        ((1 / Real.sqrt 2 / 4) * Real.sqrt (C / (C + D))) *
          (C ^ 2 * P_F4 (2 * D) (C + D) / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 2 * ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * D) (C + D))) := by
      have hsR : Real.sqrt (C / (C + D)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs2.ne', hsCD.ne', hsR, hC.ne', hD.ne', hRO1.ne', hQO1.ne']; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp [hC.ne', hD.ne', hsCD.ne', hT3.ne', hRO1.ne', hQO1.ne']; ring
  refine (add_le_add (add_le_add hE_le hO0_le) hO1_le).trans ?_
  have hcert := HPoly.le_of_piecesF HPoly.cF4A HPoly.cF4B 148 1961 HPoly.bpF0 1 HPoly.cF4_cert (by decide) C D hC hD
  have h2 : 0 ≤ HPoly.fEvR HPoly.cF4A C D - HPoly.fEvR HPoly.cF4B C D := by linarith
  rw [HPoly.cF4_ident] at h2
  generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢; generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢; generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
  generalize Real.sqrt (C * D) = sCD at hsCD ⊢
  set M := (560000 * 10000000 : ℝ) * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 4 * (2 * C + D) * (3 * C + D) * (C + 3 * D) *
      T2 * T3 * d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((4170 / 10000 : ℝ) * (P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((C + D) * d0) * q0)) -
      ((99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((2 * C + D) * dE) * qe)) +
       (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 4 * T2 * ((3 * C + D) * dO0) * qo0)) +
       (99 / 56000 : ℝ) * (C ^ 2 * (2500 * C * (C + D) ^ 3 + T3 ^ 2) * P_F4 (2 * D) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 4 * T3 * ((C + 3 * D) * dO1) * qo1)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((4170 / 10000 : ℝ) * (P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((C + D) * d0) * q0)) -
      ((99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((2 * C + D) * dE) * qe)) +
       (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 4 * T2 * ((3 * C + D) * dO0) * qo0)) +
       (99 / 56000 : ℝ) * (C ^ 2 * (2500 * C * (C + D) ^ 3 + T3 ^ 2) * P_F4 (2 * D) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 4 * T3 * ((C + 3 * D) * dO1) * qo1)))) =
      (233520 : ℝ) * P_F4 C D * (C + D) ^ 3 * (2 * C + D) * (3 * C + D) * (C + 3 * D) *
        T2 * T3 * dE * dO0 * dO1 * qe * qo0 * qo1
      - (99000 * P_F4 (2 * C) D * (C + D) ^ 4 * (3 * C + D) * (C + 3 * D) *
          T2 * T3 * d0 * dO0 * dO1 * q0 * qo0 * qo1
        + 990 * P_F4 (2 * C) (C + D) * D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) *
          (2 * C + D) * (C + 3 * D) * T3 * d0 * dE * dO1 * q0 * qe * qo1
        + 990 * P_F4 (2 * D) (C + D) * C ^ 2 * (2500 * C * (C + D) ^ 3 + T3 ^ 2) *
          (2 * C + D) * (3 * C + D) * T2 * d0 * dE * dO0 * q0 * qe * qo0) := by
    rw [hMdef]; clear_value T2 T3; field_simp; ring
  rw [hclear]; exact h2

theorem phiF4_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF4 (2 * C) D + phiF4 (2 * C) (C + D) ≤ rhoEO4 * phiF4 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  unfold phiF4 rhoEO4
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hP0 : 0 < P_F4 (2 * C) D := by unfold P_F4; positivity
  have hP1 : 0 < P_F4 (2 * C) (C + D) := by unfold P_F4; positivity
  set T2 : ℝ := 50 * D ^ 2 + 82 * C * D + 10 * C ^ 2
  have hT2 : 0 < T2 := by dsimp [T2]; positivity
  have hsCD : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  have hE_le : P_F4 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * Real.sqrt (2 * C * D) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) ≤
      (99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D)) := by
    have hsr : Real.sqrt (2 * C * D) = Real.sqrt 2 * Real.sqrt (C * D) := by rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [hsr]
    have hlhs : P_F4 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * (Real.sqrt 2 * Real.sqrt (C * D)) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) =
        (1 / Real.sqrt 2 / 4) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D)) := by
      field_simp [hs2.ne', hsCD.ne', hC.ne', hD.ne', hRE.ne', hQE.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_sqrt_two_le]) (by positivity)
  have hO0_le : P_F4 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * Real.sqrt (2 * C * (C + D)) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D)) ≤
      (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 4 * T2 * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D))) := by
    have hsr : Real.sqrt (2 * C * (C + D)) = Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (D / (C + D)) := by
      rw [Real.sqrt_div hD.le, Real.sqrt_mul hC.le, mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul hC.le]
      have hsC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
      have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
      have hsS : Real.sqrt (C + D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsC, hsD, hsS]
    rw [hsr]
    have h1 : (1 / Real.sqrt 2 / 4) * Real.sqrt (D / (C + D)) ≤ (99 / 560 : ℝ) * ((2500 * D * (C + D) ^ 3 + T2 ^ 2) / (100 * (C + D) ^ 2 * T2)) :=
      mul_le_mul (by linarith [inv_sqrt_two_le]) (sqrt_div_le_amgm hD (by positivity) hT2) (Real.sqrt_nonneg _) (by norm_num)
    have hlhs : P_F4 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * (Real.sqrt 2 * Real.sqrt (C * D) / Real.sqrt (D / (C + D))) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D)) =
        ((1 / Real.sqrt 2 / 4) * Real.sqrt (D / (C + D))) *
          (D ^ 2 * P_F4 (2 * C) (C + D) / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ 2 * ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F (2 * C) (C + D))) := by
      have hsR : Real.sqrt (D / (C + D)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hs2.ne', hsCD.ne', hsR, hC.ne', hD.ne', hRO0.ne', hQO0.ne']; ring
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp [hC.ne', hD.ne', hsCD.ne', hT2.ne', hRO0.ne', hQO0.ne']; ring
  refine (add_le_add hE_le hO0_le).trans ?_
  have hcert := HPoly.checkPiecesF_sound HPoly.eF4A HPoly.eF4B 111 1500 HPoly.bpFEO 1 1 HPoly.eF4_cert (by decide) C D hC hD (by simpa using hCD)
  have h2 : 0 ≤ HPoly.fEvR HPoly.eF4A C D - HPoly.fEvR HPoly.eF4B C D := by linarith
  rw [HPoly.eF4_ident] at h2
  generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢
  generalize Real.sqrt (C * D) = sCD at hsCD ⊢
  set M := (560000 * 10000000 : ℝ) * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 4 * (2 * C + D) * (3 * C + D) *
      T2 * d0 * dE * dO0 * q0 * qe * qo0 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((3570 / 10000 : ℝ) * (P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((C + D) * d0) * q0)) -
      ((99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((2 * C + D) * dE) * qe)) +
       (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 4 * T2 * ((3 * C + D) * dO0) * qo0)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((3570 / 10000 : ℝ) * (P_F4 C D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((C + D) * d0) * q0)) -
      ((99 / 560 : ℝ) * (P_F4 (2 * C) D / (10000000 * C ^ 2 * D ^ 2 * sCD * ((2 * C + D) * dE) * qe)) +
       (99 / 56000 : ℝ) * (D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * P_F4 (2 * C) (C + D) /
         (10000000 * C ^ 2 * D ^ 2 * sCD * (C + D) ^ 4 * T2 * ((3 * C + D) * dO0) * qo0)))) =
      (199920 : ℝ) * P_F4 C D * (C + D) ^ 3 * (2 * C + D) * (3 * C + D) * T2 * dE * dO0 * qe * qo0
      - (99000 * P_F4 (2 * C) D * (C + D) ^ 4 * (3 * C + D) * T2 * d0 * dO0 * q0 * qo0
        + 990 * P_F4 (2 * C) (C + D) * D ^ 2 * (2500 * D * (C + D) ^ 3 + T2 ^ 2) * (2 * C + D) * d0 * dE * q0 * qe) := by
    rw [hMdef]; clear_value T2; field_simp; ring
  rw [hclear]; exact h2

theorem phiF4_11_le : phiF4 1 1 ≤ 11673454733 / 1000000000 := by
  unfold phiF4 P_F4 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem phiF4_21_le : phiF4 2 1 ≤ 3402540763 / 1000000000 := by
  refine (phiF4_le_of_sqrt (C := 2) (D := 1) (s := 14142135623 / 10000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  unfold P_F4 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

/-! #### `P_F5` (LP-certified on `DR_B6`, `rhoF5 = 2836/10000`, `rhoEO5 = 2525/10000`, `lo = 38`) -/

def P_F5 (C D : ℝ) : ℝ :=
  896124085380017657253820054182553495359455232 * D ^ 36 + 119784678244614217357488144981204293026782778490880 * C * D ^ 35 + 5160002066258379399313770942909222664321155586464940032 * C ^ 2 * D ^ 34 + 93791252156314862056222844056591266189854329670966622289920 * C ^ 3 * D ^ 33 +
  819129729015825556291489918406268330940890667594286024783560704 * C ^ 4 * D ^ 32 + 3467339660298424034050163072940746542374759784206845287062080323584 * C ^ 5 * D ^ 31 + 7233879106095931606142877458251624901229930460276827314280902739099648 * C ^ 6 * D ^ 30 + 9412501857970917299220719651776425020479125925627477985474122772404764672 * C ^ 7 * D ^ 29 +
  5313274840790664331417709034824499529872141885860321580572226914006115287040 * C ^ 8 * D ^ 28 + 1587456359169912670174099167763063200483420046121283421553235974614532902354944 * C ^ 9 * D ^ 27 + 240143264766219787277217032453809204789369766690176644426438220393548480692355072 * C ^ 10 * D ^ 26 + 18504078776654734525492949990799969803391664694221525554210773005632030138444447744 * C ^ 11 * D ^ 25 +
  769649455287864594107266396451838382183758450090385646227123837638497407944357636096 * C ^ 12 * D ^ 24 + 17210123418899076729720036715310798461584843101213411361010292090955563076168616891968 * C ^ 13 * D ^ 23 + 221587416232244032736329326653491376053036206017397267043175141132508605665850285845944 * C ^ 14 * D ^ 22 + 1634543037341447878877739495297193890034655165712776730613253969981977912353520756133406 * C ^ 15 * D ^ 21 +
  7070152733268478557273565040221166435621666547347418385780343956968105784423305830028900 * C ^ 16 * D ^ 20 + 18146114462065835803707025396315162098383196619227058402030120459585333404130202893417380 * C ^ 17 * D ^ 19 + 27485179122772418085213917971464556346542455320043759335140967112954965164187972008462420 * C ^ 18 * D ^ 18 + 26573114072901167034482714082736240387959549170997145551316529317801216376453034087553020 * C ^ 19 * D ^ 17 +
  12949575638174468189197508848008603873009455353304331675093341422884369002279366927452053 * C ^ 20 * D ^ 16 + 3426529960756605356912613196185446453481477464943530375134213806776586017667057370727040 * C ^ 21 * D ^ 15 + 503096311927867666927238936328991710289458301766198099569553774083325542918938311777832 * C ^ 22 * D ^ 14 + 41719342840823957311545868627967548869455149804604652072636175837950491781315191883648 * C ^ 23 * D ^ 13 +
  1940355565305281077616232721048469604224760938297840672276170106725637138186548543488 * C ^ 24 * D ^ 12 + 49264911801680548096658983122515514909756567321731205262552214547694443571498549248 * C ^ 25 * D ^ 11 + 664411775340623719006255662319547084205488790571972138293643419643932740205674496 * C ^ 26 * D ^ 10 + 4661592754304202120490704713192413845286314928426501955787755270984379691696128 * C ^ 27 * D ^ 9 +
  16779786474577238970055340900049839988532289634411339955340129369633429913600 * C ^ 28 * D ^ 8 + 30803326019919146126428087148119379463105223529683177080088372822168043520 * C ^ 29 * D ^ 7 + 28689382641188883810552878700172354315424670325745665062933849647874048 * C ^ 30 * D ^ 6 + 13436849452951701321056185288352554757667041359134680159442054414336 * C ^ 31 * D ^ 5 +
  3176569234472326004938034684079940512355729757430141025372864512 * C ^ 32 * D ^ 4 + 366893433322983548581666940053960154886171570626187818434560 * C ^ 33 * D ^ 3 + 19612598512163775484965454686301808028347647261000335360 * C ^ 34 * D ^ 2 + 449940483972596187467788882430352026514234682638336 * C ^ 35 * D +
  3430481819992718512944049162409736234787143680 * C ^ 36

def phiF5 (C D : ℝ) : ℝ :=
  P_F5 C D / (10000 * C ^ 3 * D ^ 3 * ((C + D) * DR_B6 C D) * Q_F C D)

def rhoF5 : ℝ := 2836 / 10000
def rhoEO5 : ℝ := 2525 / 10000

namespace HPoly
def pF5n : List Nat := [896124085380017657253820054182553495359455232, 119784678244614217357488144981204293026782778490880, 5160002066258379399313770942909222664321155586464940032, 93791252156314862056222844056591266189854329670966622289920, 819129729015825556291489918406268330940890667594286024783560704, 3467339660298424034050163072940746542374759784206845287062080323584, 7233879106095931606142877458251624901229930460276827314280902739099648, 9412501857970917299220719651776425020479125925627477985474122772404764672, 5313274840790664331417709034824499529872141885860321580572226914006115287040, 1587456359169912670174099167763063200483420046121283421553235974614532902354944, 240143264766219787277217032453809204789369766690176644426438220393548480692355072, 18504078776654734525492949990799969803391664694221525554210773005632030138444447744, 769649455287864594107266396451838382183758450090385646227123837638497407944357636096, 17210123418899076729720036715310798461584843101213411361010292090955563076168616891968, 221587416232244032736329326653491376053036206017397267043175141132508605665850285845944, 1634543037341447878877739495297193890034655165712776730613253969981977912353520756133406, 7070152733268478557273565040221166435621666547347418385780343956968105784423305830028900, 18146114462065835803707025396315162098383196619227058402030120459585333404130202893417380, 27485179122772418085213917971464556346542455320043759335140967112954965164187972008462420, 26573114072901167034482714082736240387959549170997145551316529317801216376453034087553020, 12949575638174468189197508848008603873009455353304331675093341422884369002279366927452053, 3426529960756605356912613196185446453481477464943530375134213806776586017667057370727040, 503096311927867666927238936328991710289458301766198099569553774083325542918938311777832, 41719342840823957311545868627967548869455149804604652072636175837950491781315191883648, 1940355565305281077616232721048469604224760938297840672276170106725637138186548543488, 49264911801680548096658983122515514909756567321731205262552214547694443571498549248, 664411775340623719006255662319547084205488790571972138293643419643932740205674496, 4661592754304202120490704713192413845286314928426501955787755270984379691696128, 16779786474577238970055340900049839988532289634411339955340129369633429913600, 30803326019919146126428087148119379463105223529683177080088372822168043520, 28689382641188883810552878700172354315424670325745665062933849647874048, 13436849452951701321056185288352554757667041359134680159442054414336, 3176569234472326004938034684079940512355729757430141025372864512, 366893433322983548581666940053960154886171570626187818434560, 19612598512163775484965454686301808028347647261000335360, 449940483972596187467788882430352026514234682638336, 3430481819992718512944049162409736234787143680]

set_option maxRecDepth 100000 in
theorem evalH_pF5n (X Y : ℝ) : evalH (pF5n.map Int.ofNat) X Y = P_F5 X Y := by
  simp only [pF5n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F5; push_cast; ring

def cF5A : FPoly := [(22688, [⟨pF5n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩])]
def cF5B : FPoly := [
  (10000, [⟨pF5n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 4⟩] ++ dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pF5n, 2, 0, 1, 1, 1⟩, ⟨[1, 0, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pF5n, 0, 2, 1, 1, 1⟩, ⟨[0, 0, 0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cF5_ident (C D : ℝ) : fEvR cF5A C D - fEvR cF5B C D =
    (22688 : ℝ) * P_F5 C D * (C + D) ^ 3 * ((2 * C + D) * DR_B6 (2 * C) D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
      ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
    - (10000 * P_F5 (2 * C) D * (C + D) ^ 3 * ((C + D) * DR_B6 C D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
          ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
      + 10000 * P_F5 (2 * C) (C + D) * D ^ 3 * ((C + D) * DR_B6 C D) * ((2 * C + D) * DR_B6 (2 * C) D) *
          ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D)
      + 10000 * P_F5 (2 * D) (C + D) * C ^ 3 * ((C + D) * DR_B6 C D) * ((2 * C + D) * DR_B6 (2 * C) D) *
          ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)) := by
  simp only [cF5A, cF5B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF5n, evalH_qFn, evalH_f21, evalH_f31, evalH_f13, evalH_f11, evalH_d3, evalH_c3]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF5_cert : checkPiecesF cF5A cF5B 144 1912 ((0, 1) :: bpF0) = true := by decide +kernel

def eF5A : FPoly := [(20200, [⟨pF5n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]
def eF5B : FPoly := [
  (10000, [⟨pF5n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 4⟩] ++ dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]),
  (10000, [⟨pF5n, 2, 0, 1, 1, 1⟩, ⟨[1, 0, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem eF5_ident (C D : ℝ) : fEvR eF5A C D - fEvR eF5B C D =
    (20200 : ℝ) * P_F5 C D * (C + D) ^ 3 * ((2 * C + D) * DR_B6 (2 * C) D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
      Q_F (2 * C) D * Q_F (2 * C) (C + D)
    - (10000 * P_F5 (2 * C) D * (C + D) ^ 3 * ((C + D) * DR_B6 C D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
          Q_F C D * Q_F (2 * C) (C + D)
      + 10000 * P_F5 (2 * C) (C + D) * D ^ 3 * ((C + D) * DR_B6 C D) * ((2 * C + D) * DR_B6 (2 * C) D) *
          Q_F C D * Q_F (2 * C) D) := by
  simp only [eF5A, eF5B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF5n, evalH_qFn, evalH_f21, evalH_f31, evalH_f11, evalH_d3]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE; generalize DR_B6 (2 * C) (C + D) = dO0
  ring

set_option maxRecDepth 100000 in
theorem eF5_cert : checkPiecesF eF5A eF5B 109 1470 ((1, 1) :: bpFEO) = true := by decide +kernel

def loF5A : FPoly := [(1, [⟨pF5n, 1, 0, 0, 1, 1⟩])]
def loF5B : FPoly := [(1000, [⟨[10, 38], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF5_ident (C D : ℝ) : fEvR loF5A C D - fEvR loF5B C D =
    P_F5 C D - 1000 * (38 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D := by
  simp only [loF5A, loF5B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF5n, evalH_qFn, evalH_f11, evalH_f1038]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF5_cert : checkPiecesF loF5A loF5B 36 454 ((0, 1) :: bpF0) = true := by decide +kernel
end HPoly

theorem phiF5_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF5 C D := by
  have hR := DR_B6_pos hC hD; unfold phiF5 P_F5 Q_F; positivity

theorem phiF5_lower2 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (38 * C + 10 * D) / (10 * (C ^ 3 * D ^ 3)) ≤ phiF5 C D := by
  unfold phiF5
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hden : 0 < 10000 * C ^ 3 * D ^ 3 * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F5 C D - 1000 * (38 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF5A HPoly.loF5B 36 454 HPoly.bpF0 1 HPoly.loF5_cert (by decide) C D hC hD
    have hid := HPoly.loF5_ident C D; linarith
  have hm : 0 ≤ 10 * (C ^ 3 * D ^ 3) := by positivity
  have hid : P_F5 C D * (10 * (C ^ 3 * D ^ 3)) - (38 * C + 10 * D) * (10000 * C ^ 3 * D ^ 3 * ((C + D) * DR_B6 C D) * Q_F C D) =
      (10 * (C ^ 3 * D ^ 3)) * (P_F5 C D - 1000 * (38 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem phiF5_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 3 * D ^ 3) ≤ phiF5 C D := by
  refine le_trans ?_ (phiF5_lower2 hC hD)
  have h1 : (C + D) / (C ^ 3 * D ^ 3) = (10 * C + 10 * D) / (10 * (C ^ 3 * D ^ 3)) := by field_simp
  rw [h1]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem phiF5_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF5 (2 * C) D + phiF5 (2 * C) (C + D) + phiF5 (2 * D) (C + D) ≤ rhoF5 * phiF5 C D := by
  have h := HPoly.le_of_piecesF HPoly.cF5A HPoly.cF5B 144 1912 HPoly.bpF0 1 HPoly.cF5_cert (by decide) C D hC hD
  have h2 : 0 ≤ HPoly.fEvR HPoly.cF5A C D - HPoly.fEvR HPoly.cF5B C D := by linarith
  rw [HPoly.cF5_ident] at h2
  unfold phiF5 rhoF5
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢; generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢; generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
  set M := (10000 * 10000 * 8 : ℝ) * C ^ 3 * D ^ 3 * (C + D) ^ 3 * ((C + D) * d0) * ((2 * C + D) * dE) *
      ((3 * C + D) * dO0) * ((C + 3 * D) * dO1) * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((2836 / 10000 : ℝ) * (P_F5 C D / (10000 * C ^ 3 * D ^ 3 * ((C + D) * d0) * q0)) -
      (P_F5 (2 * C) D / (10000 * (2 * C) ^ 3 * D ^ 3 * ((2 * C + D) * dE) * qe) +
       P_F5 (2 * C) (C + D) / (10000 * (2 * C) ^ 3 * (C + D) ^ 3 * ((3 * C + D) * dO0) * qo0) +
       P_F5 (2 * D) (C + D) / (10000 * (2 * D) ^ 3 * (C + D) ^ 3 * ((C + 3 * D) * dO1) * qo1))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((2836 / 10000 : ℝ) * (P_F5 C D / (10000 * C ^ 3 * D ^ 3 * ((C + D) * d0) * q0)) -
      (P_F5 (2 * C) D / (10000 * (2 * C) ^ 3 * D ^ 3 * ((2 * C + D) * dE) * qe) +
       P_F5 (2 * C) (C + D) / (10000 * (2 * C) ^ 3 * (C + D) ^ 3 * ((3 * C + D) * dO0) * qo0) +
       P_F5 (2 * D) (C + D) / (10000 * (2 * D) ^ 3 * (C + D) ^ 3 * ((C + 3 * D) * dO1) * qo1))) =
      (22688 : ℝ) * P_F5 C D * (C + D) ^ 3 * ((2 * C + D) * dE) * ((3 * C + D) * dO0) *
        ((C + 3 * D) * dO1) * qe * qo0 * qo1
      - (10000 * P_F5 (2 * C) D * (C + D) ^ 3 * ((C + D) * d0) * ((3 * C + D) * dO0) *
            ((C + 3 * D) * dO1) * q0 * qo0 * qo1
        + 10000 * P_F5 (2 * C) (C + D) * D ^ 3 * ((C + D) * d0) * ((2 * C + D) * dE) *
            ((C + 3 * D) * dO1) * q0 * qe * qo1
        + 10000 * P_F5 (2 * D) (C + D) * C ^ 3 * ((C + D) * d0) * ((2 * C + D) * dE) *
            ((3 * C + D) * dO0) * q0 * qe * qo0) := by
    rw [hMdef]; field_simp; ring
  rw [hclear]; linarith [h2]

theorem phiF5_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF5 (2 * C) D + phiF5 (2 * C) (C + D) ≤ rhoEO5 * phiF5 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  have h := HPoly.checkPiecesF_sound HPoly.eF5A HPoly.eF5B 109 1470 HPoly.bpFEO 1 1 HPoly.eF5_cert (by decide) C D hC hD (by simpa using hCD)
  have h2 : 0 ≤ HPoly.fEvR HPoly.eF5A C D - HPoly.fEvR HPoly.eF5B C D := by linarith
  rw [HPoly.eF5_ident] at h2
  unfold phiF5 rhoEO5
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢
  set M := (10000 * 10000 * 8 : ℝ) * C ^ 3 * D ^ 3 * (C + D) ^ 3 * ((C + D) * d0) * ((2 * C + D) * dE) *
      ((3 * C + D) * dO0) * q0 * qe * qo0 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((2525 / 10000 : ℝ) * (P_F5 C D / (10000 * C ^ 3 * D ^ 3 * ((C + D) * d0) * q0)) -
      (P_F5 (2 * C) D / (10000 * (2 * C) ^ 3 * D ^ 3 * ((2 * C + D) * dE) * qe) +
       P_F5 (2 * C) (C + D) / (10000 * (2 * C) ^ 3 * (C + D) ^ 3 * ((3 * C + D) * dO0) * qo0))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((2525 / 10000 : ℝ) * (P_F5 C D / (10000 * C ^ 3 * D ^ 3 * ((C + D) * d0) * q0)) -
      (P_F5 (2 * C) D / (10000 * (2 * C) ^ 3 * D ^ 3 * ((2 * C + D) * dE) * qe) +
       P_F5 (2 * C) (C + D) / (10000 * (2 * C) ^ 3 * (C + D) ^ 3 * ((3 * C + D) * dO0) * qo0))) =
      (20200 : ℝ) * P_F5 C D * (C + D) ^ 3 * ((2 * C + D) * dE) * ((3 * C + D) * dO0) * qe * qo0
      - (10000 * P_F5 (2 * C) D * (C + D) ^ 3 * ((C + D) * d0) * ((3 * C + D) * dO0) * q0 * qo0
        + 10000 * P_F5 (2 * C) (C + D) * D ^ 3 * ((C + D) * d0) * ((2 * C + D) * dE) * q0 * qe) := by
    rw [hMdef]; field_simp; ring
  rw [hclear]; linarith [h2]

theorem phiF5_11_le : phiF5 1 1 ≤ 9473049020 / 1000000000 := by
  unfold phiF5 P_F5 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem phiF5_21_le : phiF5 2 1 ≤ 2091256445 / 1000000000 := by
  unfold phiF5 P_F5 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

def P_F7 (C D : ℝ) : ℝ :=
  871131570546195674182168663121011912011153408 * D ^ 36 + 117904865399076389700568670859373062636170863706112 * C * D ^ 35 + 6035498282315716071357569637269810291322700532191068160 * C ^ 2 * D ^ 34 + 121365255984943466539803487393283951203097140188412140060672 * C ^ 3 * D ^ 33 +
  1169094235734535990125007223783227034964495330082570209087979520 * C ^ 4 * D ^ 32 + 5347676559006729591357023670035632986061005598865038940851155238912 * C ^ 5 * D ^ 31 + 12149578451522680179478547509049088782610198951373046491758592109051904 * C ^ 6 * D ^ 30 + 13640882546122787102697507333477898024330726669981221038999262599525171200 * C ^ 7 * D ^ 29 +
  7691314314299821453130312687329919464166947633217271390167650870855873855488 * C ^ 8 * D ^ 28 + 2181003803880461317568878927845250762808567979000466559090353564833721981337600 * C ^ 9 * D ^ 27 + 315158563790595116013933499293690269964626224139690557665333329399619840955645952 * C ^ 10 * D ^ 26 + 23598780723755713457257285381252340990367020607610781317124072546126417723184381952 * C ^ 11 * D ^ 25 +
  937822001115558567814688260719288047221672624779462756544221581240944499655962525696 * C ^ 12 * D ^ 24 + 20646486487601461689639831878106447648620108361701536251651712756899687942500686757888 * C ^ 13 * D ^ 23 + 257459143858069629092947448653851133040742172794410435964217564921607345333829566988288 * C ^ 14 * D ^ 22 + 1908384687443864248755253023606798762054627962851475491361031103007054312798978431778816 * C ^ 15 * D ^ 21 +
  8200098239377772853835737551738234291320884743386063877959860321480390181310582243721216 * C ^ 16 * D ^ 20 + 22209744360631015026993696502297569323553183864893870352725276835890157915921931556618240 * C ^ 17 * D ^ 19 + 35014802026711651775104358656923229954893179046393163513591126801290387656410920273313792 * C ^ 18 * D ^ 18 + 39077672177311040208833463864637289403747885291086766616403415050740935413090950177619968 * C ^ 19 * D ^ 17 +
  19864986354635775676084830962643247743883272525662780627228222140170669419989774349893632 * C ^ 20 * D ^ 16 + 5474031901869025810301071571189925897630150736490633031450235526593242241399009675575296 * C ^ 21 * D ^ 15 + 827522887250510358104935108914275236912759147823987305460190229151653384316961452720128 * C ^ 22 * D ^ 14 + 70594591091168906092464949064380707134329718208927508968340777073762625069231435153408 * C ^ 23 * D ^ 13 +
  3368948717719248848977100219672510414700638796142374472116322256161092573679868444672 * C ^ 24 * D ^ 12 + 87498663183857655823329798857678594181245628468422329092495665385143934507492048896 * C ^ 25 * D ^ 11 + 1204233926129480799282321957954680626177459128185203280297007296788700671871287296 * C ^ 26 * D ^ 10 + 8552579676483793220954215447830837773304095706269935790955915471914031845998592 * C ^ 27 * D ^ 9 +
  31032073869633160942613478652915812229901045303389674970108553724456775712768 * C ^ 28 * D ^ 8 + 56729116799487584182498907675150861156389819579928617992292595354449215488 * C ^ 29 * D ^ 7 + 52255418704903481520510328879364352317682567847395815280647257337102336 * C ^ 30 * D ^ 6 + 23938717406832383117218492776453427754825145692597777764145076109312 * C ^ 31 * D ^ 5 +
  5451923124801741522283258073729567927368327564953228694834380800 * C ^ 32 * D ^ 4 + 600275725142409024443649802283523784278319145776270446428160 * C ^ 33 * D ^ 3 + 31217863102833380309366838273030350961498158879207325696 * C ^ 34 * D ^ 2 + 691813928279190888018510591251110948028987775909888 * C ^ 35 * D +
  5190250062834816821191740393921766215921958912 * C ^ 36

def phiF7 (C D : ℝ) : ℝ :=
  P_F7 C D / (10000 * C ^ 4 * D ^ 4 * ((C + D) * DR_B6 C D) * Q_F C D)

def rhoF7 : ℝ := 1355 / 10000
def rhoEO7 : ℝ := 1295 / 10000

namespace HPoly
def pF7n : List Nat := [871131570546195674182168663121011912011153408, 117904865399076389700568670859373062636170863706112, 6035498282315716071357569637269810291322700532191068160, 121365255984943466539803487393283951203097140188412140060672, 1169094235734535990125007223783227034964495330082570209087979520, 5347676559006729591357023670035632986061005598865038940851155238912, 12149578451522680179478547509049088782610198951373046491758592109051904, 13640882546122787102697507333477898024330726669981221038999262599525171200, 7691314314299821453130312687329919464166947633217271390167650870855873855488, 2181003803880461317568878927845250762808567979000466559090353564833721981337600, 315158563790595116013933499293690269964626224139690557665333329399619840955645952, 23598780723755713457257285381252340990367020607610781317124072546126417723184381952, 937822001115558567814688260719288047221672624779462756544221581240944499655962525696, 20646486487601461689639831878106447648620108361701536251651712756899687942500686757888, 257459143858069629092947448653851133040742172794410435964217564921607345333829566988288, 1908384687443864248755253023606798762054627962851475491361031103007054312798978431778816, 8200098239377772853835737551738234291320884743386063877959860321480390181310582243721216, 22209744360631015026993696502297569323553183864893870352725276835890157915921931556618240, 35014802026711651775104358656923229954893179046393163513591126801290387656410920273313792, 39077672177311040208833463864637289403747885291086766616403415050740935413090950177619968, 19864986354635775676084830962643247743883272525662780627228222140170669419989774349893632, 5474031901869025810301071571189925897630150736490633031450235526593242241399009675575296, 827522887250510358104935108914275236912759147823987305460190229151653384316961452720128, 70594591091168906092464949064380707134329718208927508968340777073762625069231435153408, 3368948717719248848977100219672510414700638796142374472116322256161092573679868444672, 87498663183857655823329798857678594181245628468422329092495665385143934507492048896, 1204233926129480799282321957954680626177459128185203280297007296788700671871287296, 8552579676483793220954215447830837773304095706269935790955915471914031845998592, 31032073869633160942613478652915812229901045303389674970108553724456775712768, 56729116799487584182498907675150861156389819579928617992292595354449215488, 52255418704903481520510328879364352317682567847395815280647257337102336, 23938717406832383117218492776453427754825145692597777764145076109312, 5451923124801741522283258073729567927368327564953228694834380800, 600275725142409024443649802283523784278319145776270446428160, 31217863102833380309366838273030350961498158879207325696, 691813928279190888018510591251110948028987775909888, 5190250062834816821191740393921766215921958912]
def bpF7EO : List (Nat × Nat) := [(2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (1, 0)]

set_option maxRecDepth 100000 in
theorem evalH_pF7n (X Y : ℝ) : evalH (pF7n.map Int.ofNat) X Y = P_F7 X Y := by
  simp only [pF7n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F7; push_cast; ring
theorem evalH_h4510 (X Y : ℝ) : evalH [10, 45] X Y = 45 * X + 10 * Y := by simp [evalH]; ring
theorem evalH_hC4 (X Y : ℝ) : evalH [0, 0, 0, 0, 1] X Y = X ^ 4 := by simp [evalH]; ring
theorem evalH_hD4 (X Y : ℝ) : evalH [1, 0, 0, 0, 0] X Y = Y ^ 4 := by simp [evalH]

def cF7A : FPoly := [(21680, [⟨pF7n, 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 4⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩])]
def cF7B : FPoly := [(10000, [⟨pF7n, 2, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 5⟩] ++ dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pF7n, 2, 0, 1, 1, 1⟩] ++ [⟨[1, 0, 0, 0, 0], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pF7n, 0, 2, 1, 1, 1⟩] ++ [⟨[0, 0, 0, 0, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cF7_ident (C D : ℝ) : fEvR cF7A C D - fEvR cF7B C D =
    (21680 : ℝ) * P_F7 C D * (C + D) ^ 4 * ((2 * C + D) * DR_B6 (2 * C) D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
        ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
      - (10000 * P_F7 (2 * C) D * (C + D) ^ 4 * ((C + D) * DR_B6 C D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
            ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
        + 10000 * P_F7 (2 * C) (C + D) * D ^ 4 * ((C + D) * DR_B6 C D) * ((2 * C + D) * DR_B6 (2 * C) D) *
            ((C + 3 * D) * DR_B6 (2 * D) (C + D)) * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D)
        + 10000 * P_F7 (2 * D) (C + D) * C ^ 4 * ((C + D) * DR_B6 C D) * ((2 * C + D) * DR_B6 (2 * C) D) *
            ((3 * C + D) * DR_B6 (2 * C) (C + D)) * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)) := by
  simp only [cF7A, cF7B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF7n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_hC4, evalH_hD4]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0
  generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0
  generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF7_cert : checkPiecesF cF7A cF7B 145 1919 ((0, 1) :: bpF30) = true := by
  decide +kernel

def eF7A : FPoly := [(20720, [⟨pF7n, 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 4⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]
def eF7B : FPoly := [(10000, [⟨pF7n, 2, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 5⟩] ++ dB6r ++ [⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]),
  (10000, [⟨pF7n, 2, 0, 1, 1, 1⟩] ++ [⟨[1, 0, 0, 0, 0], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 10, 1], 2, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem eF7_ident (C D : ℝ) : fEvR eF7A C D - fEvR eF7B C D =
    (20720 : ℝ) * P_F7 C D * (C + D) ^ 4 * ((2 * C + D) * DR_B6 (2 * C) D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
        Q_F (2 * C) D * Q_F (2 * C) (C + D)
      - (10000 * P_F7 (2 * C) D * (C + D) ^ 4 * ((C + D) * DR_B6 C D) * ((3 * C + D) * DR_B6 (2 * C) (C + D)) *
            Q_F C D * Q_F (2 * C) (C + D)
        + 10000 * P_F7 (2 * C) (C + D) * D ^ 4 * ((C + D) * DR_B6 C D) * ((2 * C + D) * DR_B6 (2 * C) D) *
            Q_F C D * Q_F (2 * C) D) := by
  simp only [eF7A, eF7B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF7n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g11, evalH_hD4]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0
  generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0
  ring

set_option maxRecDepth 100000 in
theorem eF7_cert : checkPiecesF eF7A eF7B 110 1477 ((1, 1) :: bpF7EO) = true := by
  decide +kernel

def loF7A : FPoly := [(1, [⟨pF7n, 1, 0, 0, 1, 1⟩])]
def loF7B : FPoly := [(1000, [⟨[10, 45], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF7_ident (C D : ℝ) : fEvR loF7A C D - fEvR loF7B C D =
    P_F7 C D - 1000 * (45 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D := by
  simp only [loF7A, loF7B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF7n, evalH_qFn3, evalH_g11, evalH_h4510]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF7_cert : checkPiecesF loF7A loF7B 36 454 ((0, 1) :: bpF30) = true := by
  decide +kernel
end HPoly

theorem phiF7_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF7 C D := by
  have := DR_B6_pos hC hD
  unfold phiF7 P_F7 Q_F; positivity

theorem phiF7_lower2 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (45 * C + 10 * D) / (10 * (C ^ 4 * D ^ 4)) ≤ phiF7 C D := by
  unfold phiF7
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hden : 0 < 10000 * C ^ 4 * D ^ 4 * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F7 C D - 1000 * (45 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF7A HPoly.loF7B 36 454 HPoly.bpF30 1 HPoly.loF7_cert (by decide) C D hC hD
    have hid := HPoly.loF7_ident C D
    linarith
  have hm : 0 ≤ 10 * (C ^ 4 * D ^ 4) := by positivity
  have hid : P_F7 C D * (10 * (C ^ 4 * D ^ 4)) - (45 * C + 10 * D) * (10000 * C ^ 4 * D ^ 4 * ((C + D) * DR_B6 C D) * Q_F C D) =
      (10 * (C ^ 4 * D ^ 4)) * (P_F7 C D - 1000 * (45 * C + 10 * D) * (C + D) * DR_B6 C D * Q_F C D) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem phiF7_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 4 * D ^ 4) ≤ phiF7 C D := by
  have h2 := phiF7_lower2 hC hD
  have hX : 0 < C ^ 4 * D ^ 4 := by positivity
  have h1 : (C + D) / (C ^ 4 * D ^ 4) ≤ (45 * C + 10 * D) / (10 * (C ^ 4 * D ^ 4)) := by
    rw [div_le_div_iff₀ hX (by positivity)]
    nlinarith [mul_pos hC hX]
  linarith

theorem phiF7_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF7 (2 * C) D + phiF7 (2 * C) (C + D) + phiF7 (2 * D) (C + D) ≤ rhoF7 * phiF7 C D := by
  have h := HPoly.le_of_piecesF HPoly.cF7A HPoly.cF7B 145 1919 HPoly.bpF30 1 HPoly.cF7_cert (by decide) C D hC hD
  have h2 : 0 ≤ HPoly.fEvR HPoly.cF7A C D - HPoly.fEvR HPoly.cF7B C D := by linarith
  rw [HPoly.cF7_ident] at h2
  unfold phiF7 rhoF7
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  generalize DR_B6 C D = d0 at hR0 h2 ⊢
  generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢
  generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢
  generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢
  generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
  set M := (10000 * 10000 * 16 : ℝ) * C ^ 4 * D ^ 4 * (C + D) ^ 4 * ((C + D) * d0) * ((2 * C + D) * dE) *
      ((3 * C + D) * dO0) * ((C + 3 * D) * dO1) * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((1355 / 10000 : ℝ) * (P_F7 C D / (10000 * C ^ 4 * D ^ 4 * ((C + D) * d0) * q0)) -
      (P_F7 (2 * C) D / (10000 * (2 * C) ^ 4 * D ^ 4 * ((2 * C + D) * dE) * qe) +
       P_F7 (2 * C) (C + D) / (10000 * (2 * C) ^ 4 * (C + D) ^ 4 * ((3 * C + D) * dO0) * qo0) +
       P_F7 (2 * D) (C + D) / (10000 * (2 * D) ^ 4 * (C + D) ^ 4 * ((C + 3 * D) * dO1) * qo1))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((1355 / 10000 : ℝ) * (P_F7 C D / (10000 * C ^ 4 * D ^ 4 * ((C + D) * d0) * q0)) -
      (P_F7 (2 * C) D / (10000 * (2 * C) ^ 4 * D ^ 4 * ((2 * C + D) * dE) * qe) +
       P_F7 (2 * C) (C + D) / (10000 * (2 * C) ^ 4 * (C + D) ^ 4 * ((3 * C + D) * dO0) * qo0) +
       P_F7 (2 * D) (C + D) / (10000 * (2 * D) ^ 4 * (C + D) ^ 4 * ((C + 3 * D) * dO1) * qo1))) =
      (21680 : ℝ) * P_F7 C D * (C + D) ^ 4 * ((2 * C + D) * dE) * ((3 * C + D) * dO0) *
        ((C + 3 * D) * dO1) * qe * qo0 * qo1
      - (10000 * P_F7 (2 * C) D * (C + D) ^ 4 * ((C + D) * d0) * ((3 * C + D) * dO0) *
            ((C + 3 * D) * dO1) * q0 * qo0 * qo1
        + 10000 * P_F7 (2 * C) (C + D) * D ^ 4 * ((C + D) * d0) * ((2 * C + D) * dE) *
            ((C + 3 * D) * dO1) * q0 * qe * qo1
        + 10000 * P_F7 (2 * D) (C + D) * C ^ 4 * ((C + D) * d0) * ((2 * C + D) * dE) *
            ((3 * C + D) * dO0) * q0 * qe * qo0) := by
    rw [hMdef]
    field_simp
    ring
  rw [hclear]
  linarith [h2]

theorem phiF7_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF7 (2 * C) D + phiF7 (2 * C) (C + D) ≤ rhoEO7 * phiF7 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  have h := HPoly.checkPiecesF_sound HPoly.eF7A HPoly.eF7B 110 1477 HPoly.bpF7EO 1 1 HPoly.eF7_cert (by decide) C D hC hD
    (by simpa using hCD)
  have h2 : 0 ≤ HPoly.fEvR HPoly.eF7A C D - HPoly.fEvR HPoly.eF7B C D := by linarith
  rw [HPoly.eF7_ident] at h2
  unfold phiF7 rhoEO7
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  generalize DR_B6 C D = d0 at hR0 h2 ⊢
  generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢
  generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢
  set M := (10000 * 10000 * 16 : ℝ) * C ^ 4 * D ^ 4 * (C + D) ^ 4 * ((C + D) * d0) * ((2 * C + D) * dE) *
      ((3 * C + D) * dO0) * q0 * qe * qo0 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((1295 / 10000 : ℝ) * (P_F7 C D / (10000 * C ^ 4 * D ^ 4 * ((C + D) * d0) * q0)) -
      (P_F7 (2 * C) D / (10000 * (2 * C) ^ 4 * D ^ 4 * ((2 * C + D) * dE) * qe) +
       P_F7 (2 * C) (C + D) / (10000 * (2 * C) ^ 4 * (C + D) ^ 4 * ((3 * C + D) * dO0) * qo0))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((1295 / 10000 : ℝ) * (P_F7 C D / (10000 * C ^ 4 * D ^ 4 * ((C + D) * d0) * q0)) -
      (P_F7 (2 * C) D / (10000 * (2 * C) ^ 4 * D ^ 4 * ((2 * C + D) * dE) * qe) +
       P_F7 (2 * C) (C + D) / (10000 * (2 * C) ^ 4 * (C + D) ^ 4 * ((3 * C + D) * dO0) * qo0))) =
      (20720 : ℝ) * P_F7 C D * (C + D) ^ 4 * ((2 * C + D) * dE) * ((3 * C + D) * dO0) * qe * qo0
      - (10000 * P_F7 (2 * C) D * (C + D) ^ 4 * ((C + D) * d0) * ((3 * C + D) * dO0) * q0 * qo0
        + 10000 * P_F7 (2 * C) (C + D) * D ^ 4 * ((C + D) * d0) * ((2 * C + D) * dE) * q0 * qe) := by
    rw [hMdef]
    field_simp
    ring
  rw [hclear]
  linarith [h2]

theorem phiF7_11_le : phiF7 1 1 ≤ 3210042015343 / 250000000000 := by
  unfold phiF7 P_F7 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem phiF7_21_le : phiF7 2 1 ≤ 61563343739 / 40000000000 := by
  unfold phiF7 P_F7 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

def P_F9 (C D : ℝ) : ℝ :=
  10010 * D ^ 8 + 219536 * C * D ^ 7 + 1269464 * C ^ 2 * D ^ 6 + 3992744 * C ^ 3 * D ^ 5 +
  6909490 * C ^ 4 * D ^ 4 + 8097040 * C ^ 5 * D ^ 3 + 4320092 * C ^ 6 * D ^ 2 + 1040000 * C ^ 7 * D +
  63646 * C ^ 8

def phiF9 (C D : ℝ) : ℝ :=
  P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)

def rhoF9 : ℝ := 6743 / 100000
def rhoEO9 : ℝ := 409 / 6250

theorem phiF9_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF9 C D := by
  unfold phiF9 P_F9 Q_F; positivity

theorem phiF9_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (C + D) / (C ^ 5 * D ^ 5) ≤ phiF9 C D := by
  unfold phiF9
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hden : 0 < 10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hid : P_F9 C D * (C ^ 5 * D ^ 5) - (C + D) * (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D) =
      (C ^ 5 * D ^ 5) * (
      10 * D ^ 8 + 59536 * C * D ^ 7 + 509464 * C ^ 2 * D ^ 6 + 2232744 * C ^ 3 * D ^ 5 +
      4609490 * C ^ 4 * D ^ 4 + 6337040 * C ^ 5 * D ^ 3 + 3560092 * C ^ 6 * D ^ 2 +
      880000 * C ^ 7 * D + 53646 * C ^ 8) := by
    unfold P_F9 Q_F; ring
  have hnn : 0 ≤ P_F9 C D * (C ^ 5 * D ^ 5) - (C + D) * (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D) := by
    rw [hid]; positivity
  linarith

theorem phiF9_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF9 (2 * C) D + phiF9 (2 * C) (C + D) + phiF9 (2 * D) (C + D) ≤ rhoF9 * phiF9 C D := by
  unfold phiF9 rhoF9
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  set M := 100000 * 10000 * 32 * C ^ 5 * D ^ 5 * (C + D) ^ 8 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((6743 / 100000 : ℝ) * (P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)) -
      (P_F9 (2 * C) D / (10000 * (2 * C) ^ 5 * D ^ 5 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F9 (2 * C) (C + D) / (10000 * (2 * C) ^ 5 * (C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)) +
       P_F9 (2 * D) (C + D) / (10000 * (2 * D) ^ 5 * (C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * D) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((6743 / 100000 : ℝ) * (P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)) -
      (P_F9 (2 * C) D / (10000 * (2 * C) ^ 5 * D ^ 5 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F9 (2 * C) (C + D) / (10000 * (2 * C) ^ 5 * (C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)) +
       P_F9 (2 * D) (C + D) / (10000 * (2 * D) ^ 5 * (C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * D) (C + D)))) =
      (C + D) ^ 3 * (
        6743 * 32 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F9 C D
        - 100000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F9 (2 * C) D
                + D ^ 5 * (2 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F9 (2 * C) (C + D)
                + C ^ 5 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F9 (2 * D) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    generalize Q_F (2 * D) (C + D) = qo1 at hQO1 ⊢
    field_simp
    ring
  rw [hclear]
  have hid : (C + D) ^ 3 * (
        6743 * 32 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F9 C D
        - 100000 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * Q_F (2 * D) (C + D) * P_F9 (2 * C) D
                + D ^ 5 * (2 * C + D) ^ 5 * (C + 3 * D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * D) (C + D) * P_F9 (2 * C) (C + D)
                + C ^ 5 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F9 (2 * D) (C + D))) =
      959350392000 * D ^ 32 + 30658137716160 * C * D ^ 31 + 245011888043136 * C ^ 2 * D ^ 30 +
      402885230516352 * C ^ 3 * D ^ 29 + 4470721472344704 * C ^ 4 * D ^ 28 +
      100086253447123200 * C ^ 5 * D ^ 27 + 725806552264568320 * C ^ 6 * D ^ 26 +
      3039386431471816576 * C ^ 7 * D ^ 25 + 16533277967157438976 * C ^ 8 * D ^ 24 +
      130424197744113350400 * C ^ 9 * D ^ 23 + 772092051273116571904 * C ^ 10 * D ^ 22 +
      2976292941696165105152 * C ^ 11 * D ^ 21 + 7580214000842347463424 * C ^ 12 * D ^ 20 +
      12866836888356243369984 * C ^ 13 * D ^ 19 + 14757540085362149166848 * C ^ 14 * D ^ 18 +
      14466986278120757834240 * C ^ 15 * D ^ 17 + 24398445549786786863808 * C ^ 16 * D ^ 16 +
      54333378127541422159296 * C ^ 17 * D ^ 15 + 89424573342981449290112 * C ^ 18 * D ^ 14 +
      99027298651968220489600 * C ^ 19 * D ^ 13 + 73620510111589075189888 * C ^ 20 * D ^ 12 +
      35817525817511382862080 * C ^ 21 * D ^ 11 + 10575733222725939968768 * C ^ 22 * D ^ 10 +
      1810679640951540621952 * C ^ 23 * D ^ 9 + 618520697853444714624 * C ^ 24 * D ^ 8 +
      541682271317111835520 * C ^ 25 * D ^ 7 + 277740743982821619968 * C ^ 26 * D ^ 6 +
      81269972826381422080 * C ^ 27 * D ^ 5 + 14225752221690802176 * C ^ 28 * D ^ 4 +
      1405459624775362560 * C ^ 29 * D ^ 3 + 60950251340550144 * C ^ 30 * D ^ 2 +
      158590353973248 * C ^ 31 * D + 2394460569600 * C ^ 32 := by
    unfold P_F9 Q_F; ring
  rw [hid]; positivity

theorem phiF9_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiF9 (2 * C) D + phiF9 (2 * C) (C + D) ≤ rhoEO9 * phiF9 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  unfold phiF9 rhoEO9
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  set M := 6250 * 10000 * 32 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 *
      Q_F C D * Q_F (2 * C) D * Q_F (2 * C) (C + D)
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((409 / 6250 : ℝ) * (P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)) -
      (P_F9 (2 * C) D / (10000 * (2 * C) ^ 5 * D ^ 5 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F9 (2 * C) (C + D) / (10000 * (2 * C) ^ 5 * (C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((409 / 6250 : ℝ) * (P_F9 C D / (10000 * C ^ 5 * D ^ 5 * (C + D) ^ 5 * Q_F C D)) -
      (P_F9 (2 * C) D / (10000 * (2 * C) ^ 5 * D ^ 5 * (2 * C + D) ^ 5 * Q_F (2 * C) D) +
       P_F9 (2 * C) (C + D) / (10000 * (2 * C) ^ 5 * (C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) (C + D)))) =
      (
        409 * 32 * (2 * C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F (2 * C) D * Q_F (2 * C) (C + D) * P_F9 C D
        - 6250 * ((C + D) ^ 5 * (3 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) (C + D) * P_F9 (2 * C) D
                + D ^ 5 * (2 * C + D) ^ 5 * Q_F C D * Q_F (2 * C) D * P_F9 (2 * C) (C + D))) := by
    dsimp only [M]
    generalize Q_F C D = q0 at hQ0 ⊢
    generalize Q_F (2 * C) D = qe at hQE ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 ⊢
    field_simp
    ring
  rw [hclear]
  set t := C - D
  have ht : 0 ≤ t := sub_nonneg.mpr hCD
  have hCeq : C = t + D := by dsimp [t]; ring
  rw [hCeq]
  have hid : (
        409 * 32 * (2 * (t + D) + D) ^ 5 * (3 * (t + D) + D) ^ 5 *
          Q_F (2 * (t + D)) D * Q_F (2 * (t + D)) (t + D + D) * P_F9 (t + D) D
        - 6250 * ((t + D + D) ^ 5 * (3 * (t + D) + D) ^ 5 * Q_F (t + D) D * Q_F (2 * (t + D)) (t + D + D) * P_F9 (2 * (t + D)) D
                + D ^ 5 * (2 * (t + D) + D) ^ 5 * Q_F (t + D) D * Q_F (2 * (t + D)) D * P_F9 (2 * (t + D)) (t + D + D))) =
      13505470976102400 * D ^ 22 + 4791248972650303488 * t * D ^ 21 +
      65660845494765788160 * t ^ 2 * D ^ 20 + 431472323500440299520 * t ^ 3 * D ^ 19 +
      1788375702160415330560 * t ^ 4 * D ^ 18 + 5230609662753497637632 * t ^ 5 * D ^ 17 +
      11462440185029164930240 * t ^ 6 * D ^ 16 + 19514280875255876233664 * t ^ 7 * D ^ 15 +
      26413982480157866078576 * t ^ 8 * D ^ 14 + 28856488404935713615568 * t ^ 9 * D ^ 13 +
      25683867508034937051124 * t ^ 10 * D ^ 12 + 18720000906754109346344 * t ^ 11 * D ^ 11 +
      11190451386547198643104 * t ^ 12 * D ^ 10 + 5476721590803288758696 * t ^ 13 * D ^ 9 +
      2183223584555222410708 * t ^ 14 * D ^ 8 + 702592441241924908288 * t ^ 15 * D ^ 7 +
      180054286472901606464 * t ^ 16 * D ^ 6 + 36011327401522070272 * t ^ 17 * D ^ 5 +
      5454521388722945088 * t ^ 18 * D ^ 4 + 597059694348171264 * t ^ 19 * D ^ 3 +
      43629608105289216 * t ^ 20 * D ^ 2 + 1822707683149824 * t ^ 21 * D + 29100784204800 * t ^ 22 := by
    unfold P_F9 Q_F; ring
  rw [hid]; positivity

theorem phiF9_11_le : phiF9 1 1 ≤ 4320337 / 640000 := by
  unfold phiF9 P_F9 Q_F; norm_num

theorem phiF9_21_le : phiF9 2 1 ≤ 416512637 / 972000000 := by
  unfold phiF9 P_F9 Q_F; norm_num

def P_B6 (u v : ℝ) : ℝ :=
  871122860188725468572005071199325400941335674881 * u ^ 0 * v ^ 35 +
  114199851343148683639901883712121897041682378451320833 * u ^ 1 * v ^ 34 +
  5394853537005009669676274171757257458650842092055442751489 * u ^ 2 * v ^ 33 +
  116711970580044451953708457570814286190713972263725230708490241 * u ^ 3 * v ^ 32 +
  1115253245275664016995151045975876474166724801169643886501815123969 * u ^ 4 * v ^ 31 +
  5280217179917679792073851579883518548141468878841171729621980207382529 * u ^ 5 * v ^ 30 +
  12112964315966795650110248555620204937759927050477731222075395797631893505 * u ^ 6 * v ^ 29 +
  13992512677940892309540608677587387656703372635082198683911180202211031384065 * u ^ 7 * v ^ 28 +
  8048893950575714873466748677266873852074275719801948366931917727419718317375489 * u ^ 8 * v ^ 27 +
  2367328825777900289554160828473477951134936796860656585662110427288949498186825729 * u ^ 9 * v ^ 26 +
  356687693590636867513677507178002854121179319201774644905311069178851279478294839297 * u ^ 10 * v ^ 25 +
  28576228276440234835484422193077622341016333939776723580091797975253275527086851751937 * u ^ 11 * v ^ 24 +
  1240714243656273503625217121623570502880003367351505572857748292130233268821143337304065 * u ^ 12 * v ^ 23 +
  30473220500380816579827868576735406430936184586844180755023050570697121647784504841994241 * u ^ 13 * v ^ 22 +
  423629052189095299046010293153977475090008825910554192041902867420150544537330449840603137 * u ^ 14 * v ^ 21 +
  3357131936020529077889214838487935703774168719161883116977670004777467632830535172767088641 * u ^ 15 * v ^ 20 +
  14744886193830092631518737806748932755383523101701052499185676000465069549192814519065247745 * u ^ 16 * v ^ 19 +
  35651937518572145459562632484294113112299203825355996800519741174597811167160615654165315585 * u ^ 17 * v ^ 18 +
  44816927152986793413050602666891291349578384408109278555203783991501514905457682376600584193 * u ^ 18 * v ^ 17 +
  26155580860001879585120567114197544660505504657629347678823797181022242337159659710144577537 * u ^ 19 * v ^ 16 +
  7742473758344452621829298975751808385223430546186348222521226952907489848259009207961911297 * u ^ 20 * v ^ 15 +
  1215186670629439010974458045973171381827751668665084657275742647249715258680707069260070913 * u ^ 21 * v ^ 14 +
  105791896858597193596876330721891966181789969267056630636177941646109137501667471654912001 * u ^ 22 * v ^ 13 +
  5075101108323530537925904488390149444066072737166456493484766768846791263679638264610817 * u ^ 23 * v ^ 12 +
  132039085960614212331714932481805343854061661331375559367156245072021969493812781776897 * u ^ 24 * v ^ 11 +
  1808764103068790844587225914445738246649909850486312263881788050696920555826876252161 * u ^ 25 * v ^ 10 +
  12811516036593973050756486620442336924448974025429215573118182032878938555294941185 * u ^ 26 * v ^ 9 +
  46274678208352629678128459637231827612340429389594638462965069756194097503141889 * u ^ 27 * v ^ 8 +
  84603253703205223495079569411228784431962122717690313557057434087525378424833 * u ^ 28 * v ^ 7 +
  77923815970986116657184791965557970186823721655103063961781814276535615489 * u ^ 29 * v ^ 6 +
  35923644951764375568229072586780514468435015287628945127930381752860673 * u ^ 30 * v ^ 5 +
  8234135649064607914336635656729921065367756900048922874645189754881 * u ^ 31 * v ^ 4 +
  920036825382259005485763357359441861033529131980514061386252289 * u ^ 32 * v ^ 3 +
  48614066270935785820701906309298702673945715229204433338369 * u ^ 33 * v ^ 2 +
  1109821382823819051812018227339366577433763526270255105 * u ^ 34 * v ^ 1 +
  8466654097594186934760189749412357419516754395137 * u ^ 35 * v ^ 0


def psiB6 (u v : ℝ) : ℝ :=
  P_B6 u v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v)

def rhoB6 : ℝ := 19500 / 100000

theorem psiB6_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB6 u v := by
  have := DR_B6_pos hu hv
  unfold psiB6 P_B6 Q_B; positivity

namespace HPoly
def bpB0 : List (Nat × Nat) := [(1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (1, 0)]

def pB6n : List Nat := [871122860188725468572005071199325400941335674881, 114199851343148683639901883712121897041682378451320833, 5394853537005009669676274171757257458650842092055442751489, 116711970580044451953708457570814286190713972263725230708490241, 1115253245275664016995151045975876474166724801169643886501815123969, 5280217179917679792073851579883518548141468878841171729621980207382529, 12112964315966795650110248555620204937759927050477731222075395797631893505, 13992512677940892309540608677587387656703372635082198683911180202211031384065, 8048893950575714873466748677266873852074275719801948366931917727419718317375489, 2367328825777900289554160828473477951134936796860656585662110427288949498186825729, 356687693590636867513677507178002854121179319201774644905311069178851279478294839297, 28576228276440234835484422193077622341016333939776723580091797975253275527086851751937, 1240714243656273503625217121623570502880003367351505572857748292130233268821143337304065, 30473220500380816579827868576735406430936184586844180755023050570697121647784504841994241, 423629052189095299046010293153977475090008825910554192041902867420150544537330449840603137, 3357131936020529077889214838487935703774168719161883116977670004777467632830535172767088641, 14744886193830092631518737806748932755383523101701052499185676000465069549192814519065247745, 35651937518572145459562632484294113112299203825355996800519741174597811167160615654165315585, 44816927152986793413050602666891291349578384408109278555203783991501514905457682376600584193, 26155580860001879585120567114197544660505504657629347678823797181022242337159659710144577537, 7742473758344452621829298975751808385223430546186348222521226952907489848259009207961911297, 1215186670629439010974458045973171381827751668665084657275742647249715258680707069260070913, 105791896858597193596876330721891966181789969267056630636177941646109137501667471654912001, 5075101108323530537925904488390149444066072737166456493484766768846791263679638264610817, 132039085960614212331714932481805343854061661331375559367156245072021969493812781776897, 1808764103068790844587225914445738246649909850486312263881788050696920555826876252161, 12811516036593973050756486620442336924448974025429215573118182032878938555294941185, 46274678208352629678128459637231827612340429389594638462965069756194097503141889, 84603253703205223495079569411228784431962122717690313557057434087525378424833, 77923815970986116657184791965557970186823721655103063961781814276535615489, 35923644951764375568229072586780514468435015287628945127930381752860673, 8234135649064607914336635656729921065367756900048922874645189754881, 920036825382259005485763357359441861033529131980514061386252289, 48614066270935785820701906309298702673945715229204433338369, 1109821382823819051812018227339366577433763526270255105, 8466654097594186934760189749412357419516754395137]

theorem evalH_pB6n (X Y : ℝ) : evalH (pB6n.map Int.ofNat) X Y = P_B6 X Y := by
  simp only [pB6n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B6; push_cast; ring
theorem evalH_b21 (X Y : ℝ) : evalH [1, 2] X Y = 2 * X + Y := by simp [evalH]; ring
theorem evalH_b11 (X Y : ℝ) : evalH [1, 1] X Y = X + Y := by simp [evalH]; ring
theorem evalH_b41 (X Y : ℝ) : evalH [1, 4] X Y = 4 * X + Y := by simp [evalH]; ring
theorem evalH_tBn (X Y : ℝ) : evalH [9, 118, 141] X Y = 9 * Y ^ 2 + 118 * X * Y + 141 * X ^ 2 := by simp [evalH]; ring
theorem evalH_wBn (X Y : ℝ) : evalH [81, 4624, 31462, 63276, 39881] X Y = 2500 * X * (2 * X + Y) ^ 3 + (9 * Y ^ 2 + 118 * X * Y + 141 * X ^ 2) ^ 2 := by
  simp [evalH]; ring
theorem evalH_uu (X Y : ℝ) : evalH [0, 0, 1] X Y = X ^ 2 := by simp [evalH]; ring
theorem evalH_qBn (X Y : ℝ) : evalH [1, 20, 2] X Y = Q_B X Y := by simp [evalH]; unfold Q_B; ring


def cB6A : FPoly := [(873600000, [⟨pB6n, 1, 0, 0, 1, 1⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 2 1 0 1 dB6r ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩] ++ [⟨[1, 20, 2], 2, 1, 0, 1, 1⟩] ++ [⟨[1, 20, 2], 0, 1, 2, 1, 1⟩] ++ [⟨[9, 118, 141], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 4⟩])]
def cB6B : FPoly := [(792000000, [⟨pB6n, 2, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 1 0 0 1 dB6r ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 2 1 0 1 dB6r ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 20, 2], 2, 1, 0, 1, 1⟩] ++ [⟨[1, 20, 2], 0, 1, 2, 1, 1⟩] ++ [⟨[9, 118, 141], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 4⟩]),
  (11200000, [⟨[81, 4624, 31462, 63276, 39881], 1, 0, 0, 1, 1⟩] ++ [⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ [⟨pB6n, 2, 1, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 1 0 0 1 dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩] ++ [⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (11200000, [⟨[81, 4624, 31462, 63276, 39881], 1, 0, 0, 1, 1⟩] ++ [⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ [⟨pB6n, 0, 1, 2, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 1 0 0 1 dB6r ++ [⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 2 1 0 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩] ++ [⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB6_ident (u v : ℝ) : fEvR cB6A u v - fEvR cB6B u v =
    (19500 * 2800 * 16 : ℝ) * P_B6 u v * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) * ((u + v) ^ 2 * DR_B6 (2 * u + v) v) *
        ((u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) *
        (9 * v ^ 2 + 118 * u * v + 141 * u ^ 2) * (2 * u + v) ^ 4
      - ((100000 * 495 * 16 : ℝ) * P_B6 (2 * u) v * ((u + v) ^ 2 * DR_B6 u v) * ((u + v) ^ 2 * DR_B6 (2 * u + v) v) *
          ((u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v) *
          (9 * v ^ 2 + 118 * u * v + 141 * u ^ 2) * (2 * u + v) ^ 4
        + (2800000 * 4 : ℝ) * (2500 * u * (2 * u + v) ^ 3 + (9 * v ^ 2 + 118 * u * v + 141 * u ^ 2) ^ 2) * u ^ 2 *
          P_B6 (2 * u + v) v * ((u + v) ^ 2 * DR_B6 u v) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) *
          ((u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
        + (2800000 * 4 : ℝ) * (2500 * u * (2 * u + v) ^ 3 + (9 * v ^ 2 + 118 * u * v + 141 * u ^ 2) ^ 2) * u ^ 2 *
          P_B6 v (2 * u + v) * ((u + v) ^ 2 * DR_B6 u v) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) *
          ((u + v) ^ 2 * DR_B6 (2 * u + v) v) * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB6A, cB6B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB6n, evalH_qBn, evalH_b21, evalH_b11, evalH_tBn, evalH_wBn, evalH_uu]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0
  generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0
  generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB6_cert : checkPiecesF cB6A cB6B 149 2012 ((0, 1) :: bpB0) = true := by
  decide +kernel

def lB6A : FPoly := [(1, [⟨pB6n, 1, 0, 0, 1, 1⟩])]
def lB6B : FPoly := [(10000000, [⟨[1, 4], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem lB6_ident (u v : ℝ) : fEvR lB6A u v - fEvR lB6B u v =
    P_B6 u v - 10000000 * (4 * u + v) * DR_B6 u v * Q_B u v := by
  simp only [lB6A, lB6B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB6n, evalH_qBn, evalH_b41]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem lB6_cert : checkPiecesF lB6A lB6B 35 458 ((0, 1) :: bpB0) = true := by
  decide +kernel
end HPoly

theorem psiB6_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB6 (2 * u) v + psiB6 (2 * u + v) v + psiB6 v (2 * u + v) ≤ rhoB6 * psiB6 u v := by
  unfold psiB6 rhoB6
  have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
  have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
  have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
  have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
  have hP0 : 0 < P_B6 u v := by unfold P_B6; positivity
  have hPE : 0 < P_B6 (2 * u) v := by unfold P_B6; positivity
  have hP1 : 0 < P_B6 (2 * u + v) v := by unfold P_B6; positivity
  have hP2 : 0 < P_B6 v (2 * u + v) := by unfold P_B6; positivity
  have hR0 : 0 < DR_B6 u v := DR_B6_pos hu hv
  have hRE : 0 < DR_B6 (2 * u) v := DR_B6_pos (by positivity) hv
  have hRO0 : 0 < DR_B6 (2 * u + v) v := DR_B6_pos (by positivity) hv
  have hRO1 : 0 < DR_B6 v (2 * u + v) := DR_B6_pos hv (by positivity)
  set TB : ℝ := 9 * v ^ 2 + 118 * u * v + 141 * u ^ 2
  have hTB : 0 < TB := by dsimp [TB]; positivity
  have hsuv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2uv1 : (2 * u + v + v) ^ 2 = 4 * (u + v) ^ 2 := by ring
  have h2uv2 : (v + (2 * u + v)) ^ 2 = 4 * (u + v) ^ 2 := by ring
  rw [h2uv1, h2uv2]
  -- atoms for the four denominators
  set d0 : ℝ := (u + v) ^ 2 * DR_B6 u v with hd0
  set dE : ℝ := (2 * u + v) ^ 2 * DR_B6 (2 * u) v with hdE
  set dO0 : ℝ := 4 * (u + v) ^ 2 * DR_B6 (2 * u + v) v with hdO0
  set dO1 : ℝ := 4 * (u + v) ^ 2 * DR_B6 v (2 * u + v) with hdO1
  have hd0p : 0 < d0 := by positivity
  have hdEp : 0 < dE := by positivity
  have hdO0p : 0 < dO0 := by positivity
  have hdO1p : 0 < dO1 := by positivity
  have hE_le : P_B6 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * Real.sqrt (2 * u * v) * dE * Q_B (2 * u) v) ≤
      (495 / 2800 : ℝ) * (P_B6 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * dE * Q_B (2 * u) v)) := by
    have hsr : Real.sqrt (2 * u * v) = Real.sqrt 2 * Real.sqrt (u * v) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [hsr]
    have hlhs : P_B6 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * (Real.sqrt 2 * Real.sqrt (u * v)) * dE * Q_B (2 * u) v) =
        (1 / Real.sqrt 2 / 4) * (P_B6 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * dE * Q_B (2 * u) v)) := by
      clear_value dE d0 dO0 dO1
      field_simp [hs2.ne', hsuv.ne', hu.ne', hv.ne', hQE.ne', hdEp.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_sqrt_two_le]) (by positivity)
  have hsrO : Real.sqrt ((2 * u + v) * v) = Real.sqrt (u * v) / Real.sqrt (u / (2 * u + v)) := by
    rw [Real.sqrt_div hu.le, Real.sqrt_mul hu.le, Real.sqrt_mul (by positivity)]
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsS : Real.sqrt (2 * u + v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsu, hsv, hsS]
  have ham := sqrt_div_le_amgm hu (by positivity : 0 < 2 * u + v) hTB
  have hO0_le : P_B6 (2 * u + v) v / (10000000 * (2 * u + v) ^ 2 * v ^ 2 * Real.sqrt ((2 * u + v) * v) * dO0 * Q_B (2 * u + v) v) ≤
      (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 (2 * u + v) v /
        (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * dO0 * Q_B (2 * u + v) v)) := by
    rw [hsrO]
    have hlhs : P_B6 (2 * u + v) v / (10000000 * (2 * u + v) ^ 2 * v ^ 2 * (Real.sqrt (u * v) / Real.sqrt (u / (2 * u + v))) * dO0 * Q_B (2 * u + v) v) =
        Real.sqrt (u / (2 * u + v)) * (u ^ 2 * P_B6 (2 * u + v) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 2 * dO0 * Q_B (2 * u + v) v)) := by
      have hsR : Real.sqrt (u / (2 * u + v)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      clear_value dE d0 dO0 dO1
      field_simp [hsuv.ne', hsR, hu.ne', hv.ne', hQO0.ne', hdO0p.ne']
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right ham (by positivity)).trans_eq ?_
    clear_value dE d0 dO0 dO1
    field_simp [hu.ne', hv.ne', hsuv.ne', hTB.ne', hQO0.ne', hdO0p.ne']; ring
  have hO1_le : P_B6 v (2 * u + v) / (10000000 * v ^ 2 * (2 * u + v) ^ 2 * Real.sqrt (v * (2 * u + v)) * dO1 * Q_B v (2 * u + v)) ≤
      (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 v (2 * u + v) /
        (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * dO1 * Q_B v (2 * u + v))) := by
    rw [mul_comm v (2 * u + v), hsrO]
    have hlhs : P_B6 v (2 * u + v) / (10000000 * v ^ 2 * (2 * u + v) ^ 2 * (Real.sqrt (u * v) / Real.sqrt (u / (2 * u + v))) * dO1 * Q_B v (2 * u + v)) =
        Real.sqrt (u / (2 * u + v)) * (u ^ 2 * P_B6 v (2 * u + v) / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 2 * dO1 * Q_B v (2 * u + v))) := by
      have hsR : Real.sqrt (u / (2 * u + v)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      clear_value dE d0 dO0 dO1
      field_simp [hsuv.ne', hsR, hu.ne', hv.ne', hQO1.ne', hdO1p.ne']
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right ham (by positivity)).trans_eq ?_
    clear_value dE d0 dO0 dO1
    field_simp [hu.ne', hv.ne', hsuv.ne', hTB.ne', hQO1.ne', hdO1p.ne']; ring
  have hshape0 : 10000000 * (2 * u) ^ 2 * v ^ 2 * Real.sqrt (2 * u * v) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) * Q_B (2 * u) v =
      10000000 * (2 * u) ^ 2 * v ^ 2 * Real.sqrt (2 * u * v) * dE * Q_B (2 * u) v := rfl
  have hshape1 : 10000000 * (2 * u + v) ^ 2 * v ^ 2 * Real.sqrt ((2 * u + v) * v) * (4 * (u + v) ^ 2 * DR_B6 (2 * u + v) v) * Q_B (2 * u + v) v =
      10000000 * (2 * u + v) ^ 2 * v ^ 2 * Real.sqrt ((2 * u + v) * v) * dO0 * Q_B (2 * u + v) v := rfl
  have hshape2 : 10000000 * v ^ 2 * (2 * u + v) ^ 2 * Real.sqrt (v * (2 * u + v)) * (4 * (u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B v (2 * u + v) =
      10000000 * v ^ 2 * (2 * u + v) ^ 2 * Real.sqrt (v * (2 * u + v)) * dO1 * Q_B v (2 * u + v) := rfl
  try rw [hshape0, hshape1, hshape2]
  refine (add_le_add (add_le_add hE_le hO0_le) hO1_le).trans ?_
  set M := 100000 * 2800 * 10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * d0 * dE * dO0 * dO1 *
      Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * TB * (2 * u + v) ^ 4
  have hM : 0 < M := by dsimp [M]; positivity
  suffices hsub : 0 ≤ M * ((19500 / 100000 : ℝ) * (P_B6 u v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * d0 * Q_B u v)) -
      ((495 / 2800 : ℝ) * (P_B6 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * dE * Q_B (2 * u) v)) +
       (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 (2 * u + v) v /
         (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * dO0 * Q_B (2 * u + v) v)) +
       (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 v (2 * u + v) /
         (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * dO1 * Q_B v (2 * u + v))))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    have hshapeL : 10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v =
        10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * d0 * Q_B u v := rfl
    try rw [hshapeL]
    linarith
  have hclear : M * ((19500 / 100000 : ℝ) * (P_B6 u v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * d0 * Q_B u v)) -
      ((495 / 2800 : ℝ) * (P_B6 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * dE * Q_B (2 * u) v)) +
       (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 (2 * u + v) v /
         (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * dO0 * Q_B (2 * u + v) v)) +
       (28 / 2800 : ℝ) * (u ^ 2 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * P_B6 v (2 * u + v) /
         (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (2 * u + v) ^ 4 * TB * dO1 * Q_B v (2 * u + v))))) =
      19500 * 2800 * P_B6 u v * dE * dO0 * dO1 * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * TB * (2 * u + v) ^ 4
        - (100000 * 495 * P_B6 (2 * u) v * d0 * dO0 * dO1 * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v) * TB * (2 * u + v) ^ 4
          + 2800000 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * u ^ 2 * P_B6 (2 * u + v) v * d0 * dE * dO1 * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
          + 2800000 * (2500 * u * (2 * u + v) ^ 3 + TB ^ 2) * u ^ 2 * P_B6 v (2 * u + v) * d0 * dE * dO0 * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
    dsimp only [M]
    clear_value dE d0 dO0 dO1 TB
    generalize Q_B u v = q0 at hQ0 ⊢
    generalize Q_B (2 * u) v = qe at hQE ⊢
    generalize Q_B (2 * u + v) v = qo0 at hQO0 ⊢
    generalize Q_B v (2 * u + v) = qo1 at hQO1 ⊢
    generalize Real.sqrt (u * v) = suv at hsuv ⊢
    field_simp
    ring
  rw [hclear]
  have h := HPoly.le_of_piecesF HPoly.cB6A HPoly.cB6B 149 2012 HPoly.bpB0 1 HPoly.cB6_cert (by decide) u v hu hv
  have h2 : 0 ≤ HPoly.fEvR HPoly.cB6A u v - HPoly.fEvR HPoly.cB6B u v := by linarith
  rw [HPoly.cB6_ident] at h2
  dsimp only [d0, dE, dO0, dO1, TB]
  nlinarith [h2]

theorem psiB6_11_le : psiB6 1 1 ≤ 33828741075 / 10000000000 := by
  unfold psiB6 P_B6 Q_B
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num


/-! #### `P_B55` (4th-root backward potential `twoA = 7`, `rhoB55 = 2344/10000`, `lo = 44`) -/

def P_B55 (u v : ℝ) : ℝ :=
  871122859317602466466238995025326621327360000000 * v ^ 35 + 130506304965675941277868654765225976777527427296395264 * u * v ^ 34 + 7713840321362951653305506763121872524134643901754213662720 * u ^ 2 * v ^ 33 + 137440470530364805797065930679109860543611442435387945222406144 * u ^ 3 * v ^ 32 +
  1582011018481218164232630546044717332488279551525567470105157173248 * u ^ 4 * v ^ 31 + 6552008308889213720125999582877035579514405574941430585640699402649600 * u ^ 5 * v ^ 30 + 17043591954291633153142691045574172273006593432915851635543518922395353088 * u ^ 6 * v ^ 29 + 18150714208173659029138552020371090161215977539880992788478615105287732854784 * u ^ 7 * v ^ 28 +
  11312607537449527604407527125410669032604422803697291148195047670842523958378496 * u ^ 8 * v ^ 27 + 3181592268094568120657358458270649279186291834544605280727517028872171652877647872 * u ^ 9 * v ^ 26 + 503632272978259976965644649062458739044499966948036455431431032912224607600591765504 * u ^ 10 * v ^ 25 + 39505234197143894101419873936393625620293911851198969469819313209228360303189930016768 * u ^ 11 * v ^ 24 +
  1766208436844600367519168029163466608333248972527200624026038628306507357602908900974592 * u ^ 12 * v ^ 23 + 42968672855609394194684015306824082670700824954427651517644421486413949400066477223744128 * u ^ 13 * v ^ 22 + 609757081439661650574178746203339571817457827243332863968126612998290132281935693405618336 * u ^ 14 * v ^ 21 + 4771297882744904858048219590781777433029956755133401622090527984094335001496298009467971348 * u ^ 15 * v ^ 20 +
  21257114219730116276468177336632954284936343219460634583606882374889095448335691269784163900 * u ^ 16 * v ^ 19 + 49686772843108854290431557338240550922491380656280544325911950111113196164618494188147746370 * u ^ 17 * v ^ 18 + 61522584516052180922752227366984433938278997008450583390804247691578071810835336045165348000 * u ^ 18 * v ^ 17 + 33902186654250041629383511573866908546159209339763792777453670189798590617666502218754720400 * u ^ 19 * v ^ 16 +
  10054088418055809541687332704336259491421476132072590291278850900830865776770808813061220916 * u ^ 20 * v ^ 15 + 1506446203510033618826642787414010147359528833795719507724790552509909225963292771890938400 * u ^ 21 * v ^ 14 + 131467011986994340769660134535389190509247617314455654086780343827416754172204381367108352 * u ^ 22 * v ^ 13 + 6136077674707776404439070124715684560342596944802177096200611207393679691597798423869440 * u ^ 23 * v ^ 12 +
  156097771770788021154288400095011642685996234530638547569894989909462146134295331143680 * u ^ 24 * v ^ 11 + 2136788168587702720269897010919045820232952822148679800771802122223282470283244470272 * u ^ 25 * v ^ 10 + 14343207074906376853740968352280117621810937953616831552061730187676042855394050048 * u ^ 26 * v ^ 9 + 52937954234135731550487927158256847732352138131810234524203651765902618694516736 * u ^ 27 * v ^ 8 +
  89752102568332033559828057212796603476973708582731194883300658068657010638848 * u ^ 28 * v ^ 7 + 85079459522806673397393582772486204977706456211819215523646075745882603520 * u ^ 29 * v ^ 6 + 36357921144182748549126958367175284010520892469421842733530034173116416 * u ^ 30 * v ^ 5 + 8431950255818455605908312738320657593317308327206432443518257463296 * u ^ 31 * v ^ 4 +
  893649828093212465606052569695375672013187437763932972572999680 * u ^ 32 * v ^ 3 + 46279547819358493285767198027428726809876860724466180685824 * u ^ 33 * v ^ 2 + 1016980420514070759346896908422757644831647923515162624 * u ^ 34 * v + 7675189283971282150777588213132518887694975107072 * u ^ 35

def psiB55 (u v : ℝ) : ℝ :=
  P_B55 u v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v)

def rhoB55 : ℝ := 2344 / 10000

theorem psiB55_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB55 u v := by
  have hR := DR_B6_pos hu hv; unfold psiB55 P_B55 Q_B; positivity

namespace HPoly
def pB55n : List Nat := [871122859317602466466238995025326621327360000000, 130506304965675941277868654765225976777527427296395264, 7713840321362951653305506763121872524134643901754213662720, 137440470530364805797065930679109860543611442435387945222406144, 1582011018481218164232630546044717332488279551525567470105157173248, 6552008308889213720125999582877035579514405574941430585640699402649600, 17043591954291633153142691045574172273006593432915851635543518922395353088, 18150714208173659029138552020371090161215977539880992788478615105287732854784, 11312607537449527604407527125410669032604422803697291148195047670842523958378496, 3181592268094568120657358458270649279186291834544605280727517028872171652877647872, 503632272978259976965644649062458739044499966948036455431431032912224607600591765504, 39505234197143894101419873936393625620293911851198969469819313209228360303189930016768, 1766208436844600367519168029163466608333248972527200624026038628306507357602908900974592, 42968672855609394194684015306824082670700824954427651517644421486413949400066477223744128, 609757081439661650574178746203339571817457827243332863968126612998290132281935693405618336, 4771297882744904858048219590781777433029956755133401622090527984094335001496298009467971348, 21257114219730116276468177336632954284936343219460634583606882374889095448335691269784163900, 49686772843108854290431557338240550922491380656280544325911950111113196164618494188147746370, 61522584516052180922752227366984433938278997008450583390804247691578071810835336045165348000, 33902186654250041629383511573866908546159209339763792777453670189798590617666502218754720400, 10054088418055809541687332704336259491421476132072590291278850900830865776770808813061220916, 1506446203510033618826642787414010147359528833795719507724790552509909225963292771890938400, 131467011986994340769660134535389190509247617314455654086780343827416754172204381367108352, 6136077674707776404439070124715684560342596944802177096200611207393679691597798423869440, 156097771770788021154288400095011642685996234530638547569894989909462146134295331143680, 2136788168587702720269897010919045820232952822148679800771802122223282470283244470272, 14343207074906376853740968352280117621810937953616831552061730187676042855394050048, 52937954234135731550487927158256847732352138131810234524203651765902618694516736, 89752102568332033559828057212796603476973708582731194883300658068657010638848, 85079459522806673397393582772486204977706456211819215523646075745882603520, 36357921144182748549126958367175284010520892469421842733530034173116416, 8431950255818455605908312738320657593317308327206432443518257463296, 893649828093212465606052569695375672013187437763932972572999680, 46279547819358493285767198027428726809876860724466180685824, 1016980420514070759346896908422757644831647923515162624, 7675189283971282150777588213132518887694975107072]

set_option maxRecDepth 100000 in
theorem evalH_pB55n (X Y : ℝ) : evalH (pB55n.map Int.ofNat) X Y = P_B55 X Y := by
  simp only [pB55n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B55; push_cast; ring
theorem evalH_b1044 (X Y : ℝ) : evalH [10, 44] X Y = 44 * X + 10 * Y := by simp [evalH]; ring
theorem evalH_b1058 (X Y : ℝ) : evalH [10, 58] X Y = 58 * X + 10 * Y := by simp [evalH]; ring
theorem evalH_tb55 (X Y : ℝ) : evalH [6, 17] X Y = 17 * X + 6 * Y := by simp [evalH]; ring
theorem evalH_wb55 (X Y : ℝ) : evalH [3888, 54064, 247272, 473736, 330563] X Y = 10000 * X * (2 * X + Y) ^ 3 + 3 * (17 * X + 6 * Y) ^ 4 := by simp [evalH]; ring
theorem evalH_u3 (X Y : ℝ) : evalH [0, 0, 0, 1] X Y = X ^ 3 := by simp [evalH]; ring

def cB55A : FPoly := [(9376, [⟨pB55n, 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 3⟩, ⟨[6, 17], 1, 0, 0, 1, 3⟩] ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]
def cB55B : FPoly := [
  (8410, [⟨pB55n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[6, 17], 1, 0, 0, 1, 3⟩] ++ dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (250, [⟨pB55n, 2, 1, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩, ⟨[3888, 54064, 247272, 473736, 330563], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (250, [⟨pB55n, 0, 1, 2, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩, ⟨[3888, 54064, 247272, 473736, 330563], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB55_ident (u v : ℝ) : fEvR cB55A u v - fEvR cB55B u v =
    (9376 : ℝ) * P_B55 u v * (2 * u + v) ^ 3 * (17 * u + 6 * v) ^ 3 *
      DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
    - (8410 * P_B55 (2 * u) v * (u + v) ^ 2 * (2 * u + v) * (17 * u + 6 * v) ^ 3 *
        DR_B6 u v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      + 250 * P_B55 (2 * u + v) v * u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * (17 * u + 6 * v) ^ 4) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
      + 250 * P_B55 v (2 * u + v) * u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * (17 * u + 6 * v) ^ 4) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB55A, cB55B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB55n, evalH_b21, evalH_b11, evalH_uu, evalH_qBn, evalH_tb55, evalH_wb55]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0; generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0; generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB55_cert : checkPiecesF cB55A cB55B 143 3186 ((0, 1) :: bpB_ext) = true := by decide +kernel

def loB55A : FPoly := [(1, [⟨pB55n, 1, 0, 0, 1, 1⟩])]
def loB55B : FPoly := [(1000000, [⟨[10, 44], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB55_ident (u v : ℝ) : fEvR loB55A u v - fEvR loB55B u v =
    P_B55 u v - 1000000 * (44 * u + 10 * v) * DR_B6 u v * Q_B u v := by
  simp only [loB55A, loB55B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB55n, evalH_b1044, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB55_cert : checkPiecesF loB55A loB55B 35 459 ((0, 1) :: bpB0) = true := by decide +kernel
end HPoly

theorem psiB55_lower2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (44 * u + 10 * v) / (10 * (u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2)) ≤ psiB55 u v := by
  unfold psiB55
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hs : 0 < Real.sqrt (Real.sqrt (u * v)) := by positivity
  have hden : 0 < 10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B55 u v - 1000000 * (44 * u + 10 * v) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB55A HPoly.loB55B 35 459 HPoly.bpB0 1 HPoly.loB55_cert (by decide) u v hu hv
    have hid := HPoly.loB55_ident u v; linarith
  have hm : 0 ≤ 10 * (u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2) := by positivity
  have hid : P_B55 u v * (10 * (u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2)) -
      (44 * u + 10 * v) * (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v) =
      (10 * (u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2)) * (P_B55 u v - 1000000 * (44 * u + 10 * v) * DR_B6 u v * Q_B u v) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem psiB55_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB55 (2 * u) v + psiB55 (2 * u + v) v + psiB55 v (2 * u + v) ≤ rhoB55 * psiB55 u v := by
  unfold psiB55 rhoB55
  have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
  have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
  have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
  have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
  have hR0 := DR_B6_pos hu hv
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u) hv
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u + v) hv
  have hRO1 := DR_B6_pos hv (by positivity : (0 : ℝ) < 2 * u + v)
  have hPE : 0 < P_B55 (2 * u) v := by unfold P_B55; positivity
  have hP1 : 0 < P_B55 (2 * u + v) v := by unfold P_B55; positivity
  have hP2 : 0 < P_B55 v (2 * u + v) := by unfold P_B55; positivity
  set TB : ℝ := 17 * u + 6 * v
  have hTB : 0 < TB := by dsimp [TB]; positivity
  have hquv : 0 < Real.sqrt (Real.sqrt (u * v)) := by positivity
  have hq2 : 0 < Real.sqrt (Real.sqrt 2) := by positivity
  have h2uv1 : (2 * u + v + v) ^ 2 = 4 * (u + v) ^ 2 := by ring
  have h2uv2 : (v + (2 * u + v)) ^ 2 = 4 * (u + v) ^ 2 := by ring
  rw [h2uv1, h2uv2]
  have hE_le : P_B55 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (2 * u * v)) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) * Q_B (2 * u) v) ≤
      (841 / 4000 : ℝ) * (P_B55 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) * Q_B (2 * u) v)) := by
    rw [qsqrt_2CD]
    have hlhs : P_B55 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * (Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.sqrt (u * v))) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) * Q_B (2 * u) v) =
        (1 / Real.sqrt (Real.sqrt 2) / 4) * (P_B55 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) * Q_B (2 * u) v)) := by
      field_simp [hq2.ne', hquv.ne', hu.ne', hv.ne', hRE.ne', hQE.ne']; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (by linarith [inv_qsqrt_two_le]) (by positivity)
  have ham := qsqrt_div_le_amgm10 hu (by positivity : 0 < 2 * u + v) hTB
  have hO0_le : P_B55 (2 * u + v) v / (10000000 * (2 * u + v) ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt ((2 * u + v) * v)) * (4 * (u + v) ^ 2 * DR_B6 (2 * u + v) v) * Q_B (2 * u + v) v) ≤
      (1 / 160 : ℝ) * (u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * TB ^ 4) * P_B55 (2 * u + v) v /
        (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2 * (2 * u + v) ^ 3 * TB ^ 3 * DR_B6 (2 * u + v) v * Q_B (2 * u + v) v)) := by
    rw [qsqrt_2uv_v hu hv]
    have hlhs : P_B55 (2 * u + v) v / (10000000 * (2 * u + v) ^ 2 * v ^ 2 * (Real.sqrt (Real.sqrt (u * v)) / Real.sqrt (Real.sqrt (u / (2 * u + v)))) * (4 * (u + v) ^ 2 * DR_B6 (2 * u + v) v) * Q_B (2 * u + v) v) =
        Real.sqrt (Real.sqrt (u / (2 * u + v))) * (u ^ 2 * P_B55 (2 * u + v) v / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * (2 * u + v) ^ 2 * (4 * (u + v) ^ 2 * DR_B6 (2 * u + v) v) * Q_B (2 * u + v) v)) := by
      have hqR : Real.sqrt (Real.sqrt (u / (2 * u + v))) ≠ 0 := by positivity
      field_simp [hquv.ne', hqR, hu.ne', hv.ne', hRO0.ne', hQO0.ne']
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right ham (by positivity)).trans_eq ?_
    field_simp [hu.ne', hv.ne', hquv.ne', hTB.ne', hRO0.ne', hQO0.ne']; ring
  have hO1_le : P_B55 v (2 * u + v) / (10000000 * v ^ 2 * (2 * u + v) ^ 2 * Real.sqrt (Real.sqrt (v * (2 * u + v))) * (4 * (u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B v (2 * u + v)) ≤
      (1 / 160 : ℝ) * (u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * TB ^ 4) * P_B55 v (2 * u + v) /
        (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2 * (2 * u + v) ^ 3 * TB ^ 3 * DR_B6 v (2 * u + v) * Q_B v (2 * u + v))) := by
    rw [mul_comm v (2 * u + v), qsqrt_2uv_v hu hv]
    have hlhs : P_B55 v (2 * u + v) / (10000000 * v ^ 2 * (2 * u + v) ^ 2 * (Real.sqrt (Real.sqrt (u * v)) / Real.sqrt (Real.sqrt (u / (2 * u + v)))) * (4 * (u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B v (2 * u + v)) =
        Real.sqrt (Real.sqrt (u / (2 * u + v))) * (u ^ 2 * P_B55 v (2 * u + v) / (10000000 * u ^ 2 * v ^ 2 * Real.sqrt (Real.sqrt (u * v)) * (2 * u + v) ^ 2 * (4 * (u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B v (2 * u + v))) := by
      have hqR : Real.sqrt (Real.sqrt (u / (2 * u + v))) ≠ 0 := by positivity
      field_simp [hquv.ne', hqR, hu.ne', hv.ne', hRO1.ne', hQO1.ne']
    rw [hlhs]
    refine (mul_le_mul_of_nonneg_right ham (by positivity)).trans_eq ?_
    field_simp [hu.ne', hv.ne', hquv.ne', hTB.ne', hRO1.ne', hQO1.ne']; ring
  refine (add_le_add (add_le_add hE_le hO0_le) hO1_le).trans ?_
  have hcert := HPoly.le_of_piecesF HPoly.cB55A HPoly.cB55B 143 3186 HPoly.bpB_ext 1 HPoly.cB55_cert (by decide) u v hu hv
  have h2 : 0 ≤ HPoly.fEvR HPoly.cB55A u v - HPoly.fEvR HPoly.cB55B u v := by linarith
  rw [HPoly.cB55_ident] at h2
  generalize DR_B6 u v = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * u) v = dE at hRE h2 ⊢
  generalize DR_B6 (2 * u + v) v = dO0 at hRO0 h2 ⊢; generalize DR_B6 v (2 * u + v) = dO1 at hRO1 h2 ⊢
  generalize Q_B u v = q0 at hQ0 h2 ⊢; generalize Q_B (2 * u) v = qe at hQE h2 ⊢
  generalize Q_B (2 * u + v) v = qo0 at hQO0 h2 ⊢; generalize Q_B v (2 * u + v) = qo1 at hQO1 h2 ⊢
  generalize Real.sqrt (Real.sqrt (u * v)) = suv at hquv ⊢
  set M := (40000 * 10000000 : ℝ) * u ^ 2 * v ^ 2 * suv * (u + v) ^ 2 * (2 * u + v) ^ 3 * TB ^ 3 *
      d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((2344 / 10000 : ℝ) * (P_B55 u v / (10000000 * u ^ 2 * v ^ 2 * suv * ((u + v) ^ 2 * d0) * q0)) -
      ((841 / 4000 : ℝ) * (P_B55 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * suv * ((2 * u + v) ^ 2 * dE) * qe)) +
       (1 / 160 : ℝ) * (u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * TB ^ 4) * P_B55 (2 * u + v) v /
         (10000000 * u ^ 2 * v ^ 2 * suv * (u + v) ^ 2 * (2 * u + v) ^ 3 * TB ^ 3 * dO0 * qo0)) +
       (1 / 160 : ℝ) * (u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * TB ^ 4) * P_B55 v (2 * u + v) /
         (10000000 * u ^ 2 * v ^ 2 * suv * (u + v) ^ 2 * (2 * u + v) ^ 3 * TB ^ 3 * dO1 * qo1)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((2344 / 10000 : ℝ) * (P_B55 u v / (10000000 * u ^ 2 * v ^ 2 * suv * ((u + v) ^ 2 * d0) * q0)) -
      ((841 / 4000 : ℝ) * (P_B55 (2 * u) v / (10000000 * u ^ 2 * v ^ 2 * suv * ((2 * u + v) ^ 2 * dE) * qe)) +
       (1 / 160 : ℝ) * (u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * TB ^ 4) * P_B55 (2 * u + v) v /
         (10000000 * u ^ 2 * v ^ 2 * suv * (u + v) ^ 2 * (2 * u + v) ^ 3 * TB ^ 3 * dO0 * qo0)) +
       (1 / 160 : ℝ) * (u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * TB ^ 4) * P_B55 v (2 * u + v) /
         (10000000 * u ^ 2 * v ^ 2 * suv * (u + v) ^ 2 * (2 * u + v) ^ 3 * TB ^ 3 * dO1 * qo1)))) =
      (9376 : ℝ) * P_B55 u v * (2 * u + v) ^ 3 * TB ^ 3 * dE * dO0 * dO1 * qe * qo0 * qo1
      - (8410 * P_B55 (2 * u) v * (u + v) ^ 2 * (2 * u + v) * TB ^ 3 * d0 * dO0 * dO1 * q0 * qo0 * qo1
        + 250 * P_B55 (2 * u + v) v * u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * TB ^ 4) * d0 * dE * dO1 * q0 * qe * qo1
        + 250 * P_B55 v (2 * u + v) * u ^ 2 * (10000 * u * (2 * u + v) ^ 3 + 3 * TB ^ 4) * d0 * dE * dO0 * q0 * qe * qo0) := by
    rw [hMdef]; clear_value TB; field_simp; ring
  rw [hclear]; exact h2

theorem psiB55_11_le : psiB55 1 1 ≤ 4623692297 / 1000000000 := by
  unfold psiB55 P_B55 Q_B
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

/-! #### `P_B7` (DR_B6-certified backward potential `twoA = 10`, `rhoB7 = 1358/10000`, `lo = 58`) -/

def P_B7 (u v : ℝ) : ℝ :=
  871122859317602466466238995025326621327360000 * v ^ 35 + 114208657584156899662400657911182729044926855643136 * u * v ^ 34 + 6643853933824146104141102630530595112559415369624715264 * u ^ 2 * v ^ 33 + 120794957218696581012256055495670029834635913300908374491136 * u ^ 3 * v ^ 32 +
  1189503866548768937630402238196263762101896399577003052425543680 * u ^ 4 * v ^ 31 + 5593639794770607722727129011729901445350063081587969798120799207424 * u ^ 5 * v ^ 30 + 12331362369725005858547734681928414983716895407605891887278319451766784 * u ^ 6 * v ^ 29 + 14081885507579473317304858014397938125272859193280720974366505361618239488 * u ^ 7 * v ^ 28 +
  8035767155824314910773164163044447416206136054855826969513871517824671809536 * u ^ 8 * v ^ 27 + 2297418902555073781724770844324293856561839763562188879225949674777120344113152 * u ^ 9 * v ^ 26 + 343026503014777037052631373210627050677693762905668671560758494569982876662628352 * u ^ 10 * v ^ 25 + 27012039262934965767440282605889924598310760651014075521707351117399539054484684800 * u ^ 11 * v ^ 24 +
  1157970404529262937011708931256062440772413674277701224216166198198853392165580167168 * u ^ 12 * v ^ 23 + 28003185920682255623867539682607792567132723304932877763191542741631796651107468424064 * u ^ 13 * v ^ 22 + 385314249991894411115339885873887022385352076387828679414713608076345615402896213661448 * u ^ 14 * v ^ 21 + 3018107643045698958943231668946464259403749338111378927282523055062614570948576885500574 * u ^ 15 * v ^ 20 +
  13220510958742237689929195774170905290352084711391020568355813873751036589206244180661185 * u ^ 16 * v ^ 19 + 32235779739371105965693523552274313598945780758862856042691191516365408899432042034646785 * u ^ 17 * v ^ 18 + 43290007186738542772512709915922948436279620640418530578678180123765857445881298337041640 * u ^ 18 * v ^ 17 + 26855829679651891794925421560769195193377345352022030582495616195656598889563705286681870 * u ^ 19 * v ^ 16 +
  8309848860545349732053006000946194801642761602510273039469717931584819083837509828591388 * u ^ 20 * v ^ 15 + 1343169588620109512068483745941073436361272203154543511209592534107473706315128105369232 * u ^ 21 * v ^ 14 + 119379281980215427141947807959994465066069019842454019177089935971653443691452808278400 * u ^ 22 * v ^ 13 + 5853261308370723892712133371652140903936297654408747531085477546732298675752957591552 * u ^ 23 * v ^ 12 +
  154493221615373577880373305496576050994077528260219741459835748262772703911129645056 * u ^ 24 * v ^ 11 + 2148956013610650222189237336431419607715728592827685316893180520727952135183925248 * u ^ 25 * v ^ 10 + 15409196144004006178657724726465819491897319640798380773657380199346169861636096 * u ^ 26 * v ^ 9 + 56294590649321709216248727149270216684178257468376049691398438862654315429888 * u ^ 27 * v ^ 8 +
  103765470518001520401336205358871002900877304698932271889924744032651575296 * u ^ 28 * v ^ 7 + 95920193024893444986512221878978385638988884290665480918793260948783104 * u ^ 29 * v ^ 6 + 44495030118293256580897870168783759468469343364137703698128208658432 * u ^ 30 * v ^ 5 + 10173763004950507268518937507836768981017855183819793619478380544 * u ^ 31 * v ^ 4 +
  1129173304327566577237623566522235819236023625673918602280960 * u ^ 32 * v ^ 3 + 59312968679335425802696773071669461820765949712620584960 * u ^ 33 * v ^ 2 + 1325865820426897074086525779985341769546772001062912 * u ^ 34 * v + 10114781744108545758632794219038072465556242432 * u ^ 35

def psiB7 (u v : ℝ) : ℝ :=
  P_B7 u v / (10000 * u ^ 3 * v ^ 3 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v)

def rhoB7 : ℝ := 1358 / 10000

theorem psiB7_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB7 u v := by
  have hR := DR_B6_pos hu hv; unfold psiB7 P_B7 Q_B; positivity

namespace HPoly
def pB7n : List Nat := [871122859317602466466238995025326621327360000, 114208657584156899662400657911182729044926855643136, 6643853933824146104141102630530595112559415369624715264, 120794957218696581012256055495670029834635913300908374491136, 1189503866548768937630402238196263762101896399577003052425543680, 5593639794770607722727129011729901445350063081587969798120799207424, 12331362369725005858547734681928414983716895407605891887278319451766784, 14081885507579473317304858014397938125272859193280720974366505361618239488, 8035767155824314910773164163044447416206136054855826969513871517824671809536, 2297418902555073781724770844324293856561839763562188879225949674777120344113152, 343026503014777037052631373210627050677693762905668671560758494569982876662628352, 27012039262934965767440282605889924598310760651014075521707351117399539054484684800, 1157970404529262937011708931256062440772413674277701224216166198198853392165580167168, 28003185920682255623867539682607792567132723304932877763191542741631796651107468424064, 385314249991894411115339885873887022385352076387828679414713608076345615402896213661448, 3018107643045698958943231668946464259403749338111378927282523055062614570948576885500574, 13220510958742237689929195774170905290352084711391020568355813873751036589206244180661185, 32235779739371105965693523552274313598945780758862856042691191516365408899432042034646785, 43290007186738542772512709915922948436279620640418530578678180123765857445881298337041640, 26855829679651891794925421560769195193377345352022030582495616195656598889563705286681870, 8309848860545349732053006000946194801642761602510273039469717931584819083837509828591388, 1343169588620109512068483745941073436361272203154543511209592534107473706315128105369232, 119379281980215427141947807959994465066069019842454019177089935971653443691452808278400, 5853261308370723892712133371652140903936297654408747531085477546732298675752957591552, 154493221615373577880373305496576050994077528260219741459835748262772703911129645056, 2148956013610650222189237336431419607715728592827685316893180520727952135183925248, 15409196144004006178657724726465819491897319640798380773657380199346169861636096, 56294590649321709216248727149270216684178257468376049691398438862654315429888, 103765470518001520401336205358871002900877304698932271889924744032651575296, 95920193024893444986512221878978385638988884290665480918793260948783104, 44495030118293256580897870168783759468469343364137703698128208658432, 10173763004950507268518937507836768981017855183819793619478380544, 1129173304327566577237623566522235819236023625673918602280960, 59312968679335425802696773071669461820765949712620584960, 1325865820426897074086525779985341769546772001062912, 10114781744108545758632794219038072465556242432]

set_option maxRecDepth 100000 in
theorem evalH_pB7n (X Y : ℝ) : evalH (pB7n.map Int.ofNat) X Y = P_B7 X Y := by
  simp only [pB7n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B7; push_cast; ring

def cB7A : FPoly := [(10864, [⟨pB7n, 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 3⟩] ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]
def cB7B : FPoly := [
  (10000, [⟨pB7n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (20000, [⟨pB7n, 2, 1, 0, 1, 1⟩, ⟨[0, 0, 0, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (20000, [⟨pB7n, 0, 1, 2, 1, 1⟩, ⟨[0, 0, 0, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB7_ident (u v : ℝ) : fEvR cB7A u v - fEvR cB7B u v =
    (10864 : ℝ) * P_B7 u v * (2 * u + v) ^ 3 *
      DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
    - (10000 * P_B7 (2 * u) v * (u + v) ^ 2 * (2 * u + v) *
        DR_B6 u v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      + 20000 * P_B7 (2 * u + v) v * u ^ 3 *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
      + 20000 * P_B7 v (2 * u + v) * u ^ 3 *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB7A, cB7B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB7n, evalH_b21, evalH_b11, evalH_u3, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0; generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0; generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB7_cert : checkPiecesF cB7A cB7B 140 3120 ((0, 1) :: bpB_ext) = true := by decide +kernel

def loB7A : FPoly := [(1, [⟨pB7n, 1, 0, 0, 1, 1⟩])]
def loB7B : FPoly := [(1000, [⟨[10, 58], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB7_ident (u v : ℝ) : fEvR loB7A u v - fEvR loB7B u v =
    P_B7 u v - 1000 * (58 * u + 10 * v) * DR_B6 u v * Q_B u v := by
  simp only [loB7A, loB7B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB7n, evalH_b1058, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB7_cert : checkPiecesF loB7A loB7B 35 449 ((0, 1) :: bpB0) = true := by decide +kernel
end HPoly

theorem psiB7_lower2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (58 * u + 10 * v) / (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2)) ≤ psiB7 u v := by
  unfold psiB7
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hden : 0 < 10000 * u ^ 3 * v ^ 3 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B7 u v - 1000 * (58 * u + 10 * v) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB7A HPoly.loB7B 35 449 HPoly.bpB0 1 HPoly.loB7_cert (by decide) u v hu hv
    have hid := HPoly.loB7_ident u v; linarith
  have hm : 0 ≤ 10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2) := by positivity
  have hid : P_B7 u v * (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2)) - (58 * u + 10 * v) * (10000 * u ^ 3 * v ^ 3 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v) =
      (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2)) * (P_B7 u v - 1000 * (58 * u + 10 * v) * DR_B6 u v * Q_B u v) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem psiB7_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB7 (2 * u) v + psiB7 (2 * u + v) v + psiB7 v (2 * u + v) ≤ rhoB7 * psiB7 u v := by
  have h := HPoly.le_of_piecesF HPoly.cB7A HPoly.cB7B 140 3120 HPoly.bpB_ext 1 HPoly.cB7_cert (by decide) u v hu hv
  have h2 : 0 ≤ HPoly.fEvR HPoly.cB7A u v - HPoly.fEvR HPoly.cB7B u v := by linarith
  rw [HPoly.cB7_ident] at h2
  unfold psiB7 rhoB7
  have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
  have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
  have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
  have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
  have hR0 := DR_B6_pos hu hv
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u) hv
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u + v) hv
  have hRO1 := DR_B6_pos hv (by positivity : (0 : ℝ) < 2 * u + v)
  have h2uv1 : (2 * u + v + v) ^ 2 = 4 * (u + v) ^ 2 := by ring
  have h2uv2 : (v + (2 * u + v)) ^ 2 = 4 * (u + v) ^ 2 := by ring
  rw [h2uv1, h2uv2]
  generalize DR_B6 u v = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * u) v = dE at hRE h2 ⊢
  generalize DR_B6 (2 * u + v) v = dO0 at hRO0 h2 ⊢; generalize DR_B6 v (2 * u + v) = dO1 at hRO1 h2 ⊢
  generalize Q_B u v = q0 at hQ0 h2 ⊢; generalize Q_B (2 * u) v = qe at hQE h2 ⊢
  generalize Q_B (2 * u + v) v = qo0 at hQO0 h2 ⊢; generalize Q_B v (2 * u + v) = qo1 at hQO1 h2 ⊢
  set M := (80000 * 10000 : ℝ) * u ^ 3 * v ^ 3 * (u + v) ^ 2 * (2 * u + v) ^ 3 *
      d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((1358 / 10000 : ℝ) * (P_B7 u v / (10000 * u ^ 3 * v ^ 3 * ((u + v) ^ 2 * d0) * q0)) -
      (P_B7 (2 * u) v / (10000 * (2 * u) ^ 3 * v ^ 3 * ((2 * u + v) ^ 2 * dE) * qe) +
       P_B7 (2 * u + v) v / (10000 * (2 * u + v) ^ 3 * v ^ 3 * (4 * (u + v) ^ 2 * dO0) * qo0) +
       P_B7 v (2 * u + v) / (10000 * v ^ 3 * (2 * u + v) ^ 3 * (4 * (u + v) ^ 2 * dO1) * qo1))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((1358 / 10000 : ℝ) * (P_B7 u v / (10000 * u ^ 3 * v ^ 3 * ((u + v) ^ 2 * d0) * q0)) -
      (P_B7 (2 * u) v / (10000 * (2 * u) ^ 3 * v ^ 3 * ((2 * u + v) ^ 2 * dE) * qe) +
       P_B7 (2 * u + v) v / (10000 * (2 * u + v) ^ 3 * v ^ 3 * (4 * (u + v) ^ 2 * dO0) * qo0) +
       P_B7 v (2 * u + v) / (10000 * v ^ 3 * (2 * u + v) ^ 3 * (4 * (u + v) ^ 2 * dO1) * qo1))) =
      (10864 : ℝ) * P_B7 u v * (2 * u + v) ^ 3 * dE * dO0 * dO1 * qe * qo0 * qo1
      - (10000 * P_B7 (2 * u) v * (u + v) ^ 2 * (2 * u + v) * d0 * dO0 * dO1 * q0 * qo0 * qo1
        + 20000 * P_B7 (2 * u + v) v * u ^ 3 * d0 * dE * dO1 * q0 * qe * qo1
        + 20000 * P_B7 v (2 * u + v) * u ^ 3 * d0 * dE * dO0 * q0 * qe * qo0) := by
    rw [hMdef]; field_simp; ring
  rw [hclear]; linarith [h2]

theorem psiB7_11_le : psiB7 1 1 ≤ 1622931257 / 500000000 := by
  unfold psiB7 P_B7 Q_B
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

def P_B9 (u v : ℝ) : ℝ :=
  871131570546195674182168663121011912011153408 * v ^ 35 + 115694594105690868866576841018213661333118552899584 * u * v ^ 34 + 5684351962567458355102436615953467385655906847378374656 * u ^ 2 * v ^ 33 + 113088490971731783120956482216319775573501966973217462550528 * u ^ 3 * v ^ 32 +
  1065172913816785896446067435700393073199494658499869517912473600 * u ^ 4 * v ^ 31 + 4800093393654426202012039326875433450099364350803933683449138774016 * u ^ 5 * v ^ 30 + 10733370645926394311766017300030159438945614298144168541132725677981696 * u ^ 6 * v ^ 29 + 11886788296504843230961385000935759799254006065070752199098904165396512768 * u ^ 7 * v ^ 28 +
  6651915791858879262593860100903590752793125875429386882371501119411438223360 * u ^ 8 * v ^ 27 + 1879622168333882802578749450867566215926553710671807665821594283835638138535936 * u ^ 9 * v ^ 26 + 276037670862285804630779783062058714058598007852422889754807767301296668853403648 * u ^ 10 * v ^ 25 + 21269764199921884692093062733454334555173818491345055848247422268559161290569809920 * u ^ 11 * v ^ 24 +
  905187065776646534703220591859863791285590710765250935639969598851890667035964735488 * u ^ 12 * v ^ 23 + 21379824057169923682974471702843919384832149792048430394724735776951691663176030486528 * u ^ 13 * v ^ 22 + 293173561698633639534221326052581926437161961027271427324475831326085435978800896671744 * u ^ 14 * v ^ 21 + 2230447129448612928530020743308032253383181132556445238411695220633855119124351837798400 * u ^ 15 * v ^ 20 +
  9825931614117062553915581819967203794336570059949446371648443998395862333024672040353792 * u ^ 16 * v ^ 19 + 23537997542041028402883451959318149936174869429591661109818339591490356032603400406302720 * u ^ 17 * v ^ 18 + 33697354382010177103589996622099627071631182477408106084680910491324217771290789098291200 * u ^ 18 * v ^ 17 + 24036985690768749507556449642882733293951763784131843232816579304835843396920565485797376 * u ^ 19 * v ^ 16 +
  7941563737240798347233688292917276106673946647217828130843616269013517045977373512564736 * u ^ 20 * v ^ 15 + 1361109524078777421854836550932886717676982359353106560105081518278204881330903028072448 * u ^ 21 * v ^ 14 + 125153678104763956882741506907063391992521104148123712770292905221070375435339542036480 * u ^ 22 * v ^ 13 + 6322805389307019982583196266427679249426406984417008461135813962093287522504177352704 * u ^ 23 * v ^ 12 +
  171145394333856314744171396308616474713391036513263574133475928547669370286102282240 * u ^ 24 * v ^ 11 + 2437309697548603729602287613583382051316964279303806456019834329646897197651853312 * u ^ 25 * v ^ 10 + 17847039781938484187769650088646300524650814702559994196241393801463384252612608 * u ^ 26 * v ^ 9 + 66489760784220387812278869342342875505400873562579594963279145998536941764608 * u ^ 27 * v ^ 8 +
  124907817080874522881769430346086788993843074601826771189205430576282075136 * u ^ 28 * v ^ 7 + 117726191552392111590759009750100325150589130744292341368079475214909440 * u ^ 29 * v ^ 6 + 55343797602537225515882768244387763773585457129274870357246198415360 * u ^ 30 * v ^ 5 + 12857468745025321616814013513835870541095738816120764611082321920 * u ^ 31 * v ^ 4 +
  1451920543211450292391147848445855725779993404755116151537664 * u ^ 32 * v ^ 3 + 76760023153122317133890547029387796938024778873335447552 * u ^ 33 * v ^ 2 + 1750531630991970012472765259075758174554261152595968 * u ^ 34 * v + 13344539989984613478119428859943776263291797504 * u ^ 35

def psiB9 (u v : ℝ) : ℝ :=
  P_B9 u v / (10000 * u ^ 4 * v ^ 4 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v)

def rhoB9 : ℝ := 666 / 10000

theorem psiB9_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB9 u v := by
  have := DR_B6_pos hu hv
  unfold psiB9 P_B9 Q_B; positivity

namespace HPoly
def pB9n : List Nat := [871131570546195674182168663121011912011153408, 115694594105690868866576841018213661333118552899584, 5684351962567458355102436615953467385655906847378374656, 113088490971731783120956482216319775573501966973217462550528, 1065172913816785896446067435700393073199494658499869517912473600, 4800093393654426202012039326875433450099364350803933683449138774016, 10733370645926394311766017300030159438945614298144168541132725677981696, 11886788296504843230961385000935759799254006065070752199098904165396512768, 6651915791858879262593860100903590752793125875429386882371501119411438223360, 1879622168333882802578749450867566215926553710671807665821594283835638138535936, 276037670862285804630779783062058714058598007852422889754807767301296668853403648, 21269764199921884692093062733454334555173818491345055848247422268559161290569809920, 905187065776646534703220591859863791285590710765250935639969598851890667035964735488, 21379824057169923682974471702843919384832149792048430394724735776951691663176030486528, 293173561698633639534221326052581926437161961027271427324475831326085435978800896671744, 2230447129448612928530020743308032253383181132556445238411695220633855119124351837798400, 9825931614117062553915581819967203794336570059949446371648443998395862333024672040353792, 23537997542041028402883451959318149936174869429591661109818339591490356032603400406302720, 33697354382010177103589996622099627071631182477408106084680910491324217771290789098291200, 24036985690768749507556449642882733293951763784131843232816579304835843396920565485797376, 7941563737240798347233688292917276106673946647217828130843616269013517045977373512564736, 1361109524078777421854836550932886717676982359353106560105081518278204881330903028072448, 125153678104763956882741506907063391992521104148123712770292905221070375435339542036480, 6322805389307019982583196266427679249426406984417008461135813962093287522504177352704, 171145394333856314744171396308616474713391036513263574133475928547669370286102282240, 2437309697548603729602287613583382051316964279303806456019834329646897197651853312, 17847039781938484187769650088646300524650814702559994196241393801463384252612608, 66489760784220387812278869342342875505400873562579594963279145998536941764608, 124907817080874522881769430346086788993843074601826771189205430576282075136, 117726191552392111590759009750100325150589130744292341368079475214909440, 55343797602537225515882768244387763773585457129274870357246198415360, 12857468745025321616814013513835870541095738816120764611082321920, 1451920543211450292391147848445855725779993404755116151537664, 76760023153122317133890547029387796938024778873335447552, 1750531630991970012472765259075758174554261152595968, 13344539989984613478119428859943776263291797504]

set_option maxRecDepth 100000 in
theorem evalH_pB9n (X Y : ℝ) : evalH (pB9n.map Int.ofNat) X Y = P_B9 X Y := by
  simp only [pB9n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B9; push_cast; ring
theorem evalH_k4510 (X Y : ℝ) : evalH [10, 45] X Y = 45 * X + 10 * Y := by simp [evalH]; ring
theorem evalH_kU4 (X Y : ℝ) : evalH [0, 0, 0, 0, 1] X Y = X ^ 4 := by simp [evalH]; ring

def cB9A : FPoly := [(170496, [⟨pB9n, 1, 0, 0, 1, 1⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 6⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 1], 1, 0, 0, 1, 4⟩] ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]
def cB9B : FPoly := [(160000, [⟨pB9n, 2, 0, 0, 1, 1⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 4⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 6⟩] ++ dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (640000, [⟨pB9n, 2, 1, 0, 1, 1⟩] ++ [⟨[0, 0, 0, 0, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 4⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (640000, [⟨pB9n, 0, 1, 2, 1, 1⟩] ++ [⟨[0, 0, 0, 0, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1, 1], 1, 0, 0, 1, 4⟩] ++ [⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB9_ident (u v : ℝ) : fEvR cB9A u v - fEvR cB9B u v =
    (10656 : ℝ) * P_B9 u v * (2 * u + v) ^ 4 * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) * (4 * (u + v) ^ 2 * DR_B6 (2 * u + v) v) *
        (4 * (u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      - (10000 * P_B9 (2 * u) v * (2 * u + v) ^ 4 * ((u + v) ^ 2 * DR_B6 u v) * (4 * (u + v) ^ 2 * DR_B6 (2 * u + v) v) *
            (4 * (u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
        + 160000 * P_B9 (2 * u + v) v * u ^ 4 * ((u + v) ^ 2 * DR_B6 u v) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) *
            (4 * (u + v) ^ 2 * DR_B6 v (2 * u + v)) * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
        + 160000 * P_B9 v (2 * u + v) * u ^ 4 * ((u + v) ^ 2 * DR_B6 u v) * ((2 * u + v) ^ 2 * DR_B6 (2 * u) v) *
            (4 * (u + v) ^ 2 * DR_B6 (2 * u + v) v) * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB9A, cB9B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB9n, evalH_qBn, evalH_b21, evalH_b11, evalH_kU4]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0
  generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0
  generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB9_cert : checkPiecesF cB9A cB9B 147 1972 ((0, 1) :: bpB0) = true := by
  decide +kernel

def loB9A : FPoly := [(1, [⟨pB9n, 1, 0, 0, 1, 1⟩])]
def loB9B : FPoly := [(1000, [⟨[10, 45], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB9_ident (u v : ℝ) : fEvR loB9A u v - fEvR loB9B u v =
    P_B9 u v - 1000 * (45 * u + 10 * v) * DR_B6 u v * Q_B u v := by
  simp only [loB9A, loB9B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB9n, evalH_qBn, evalH_k4510]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB9_cert : checkPiecesF loB9A loB9B 35 449 ((0, 1) :: bpB0) = true := by
  decide +kernel
end HPoly

theorem psiB9_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB9 (2 * u) v + psiB9 (2 * u + v) v + psiB9 v (2 * u + v) ≤ rhoB9 * psiB9 u v := by
  have h := HPoly.le_of_piecesF HPoly.cB9A HPoly.cB9B 147 1972 HPoly.bpB0 1 HPoly.cB9_cert (by decide) u v hu hv
  have h2 : 0 ≤ HPoly.fEvR HPoly.cB9A u v - HPoly.fEvR HPoly.cB9B u v := by linarith
  rw [HPoly.cB9_ident] at h2
  unfold psiB9 rhoB9
  have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
  have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
  have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
  have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
  have hR0 := DR_B6_pos hu hv
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u) hv
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u + v) hv
  have hRO1 := DR_B6_pos hv (by positivity : (0 : ℝ) < 2 * u + v)
  have h2uv1 : (2 * u + v + v) ^ 2 = 4 * (u + v) ^ 2 := by ring
  have h2uv2 : (v + (2 * u + v)) ^ 2 = 4 * (u + v) ^ 2 := by ring
  rw [h2uv1, h2uv2]
  generalize DR_B6 u v = d0 at hR0 h2 ⊢
  generalize DR_B6 (2 * u) v = dE at hRE h2 ⊢
  generalize DR_B6 (2 * u + v) v = dO0 at hRO0 h2 ⊢
  generalize DR_B6 v (2 * u + v) = dO1 at hRO1 h2 ⊢
  generalize Q_B u v = q0 at hQ0 h2 ⊢
  generalize Q_B (2 * u) v = qe at hQE h2 ⊢
  generalize Q_B (2 * u + v) v = qo0 at hQO0 h2 ⊢
  generalize Q_B v (2 * u + v) = qo1 at hQO1 h2 ⊢
  set M := (10000 * 10000 * 16 : ℝ) * u ^ 4 * v ^ 4 * (2 * u + v) ^ 4 * ((u + v) ^ 2 * d0) * ((2 * u + v) ^ 2 * dE) *
      (4 * (u + v) ^ 2 * dO0) * (4 * (u + v) ^ 2 * dO1) * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((666 / 10000 : ℝ) * (P_B9 u v / (10000 * u ^ 4 * v ^ 4 * ((u + v) ^ 2 * d0) * q0)) -
      (P_B9 (2 * u) v / (10000 * (2 * u) ^ 4 * v ^ 4 * ((2 * u + v) ^ 2 * dE) * qe) +
       P_B9 (2 * u + v) v / (10000 * (2 * u + v) ^ 4 * v ^ 4 * (4 * (u + v) ^ 2 * dO0) * qo0) +
       P_B9 v (2 * u + v) / (10000 * v ^ 4 * (2 * u + v) ^ 4 * (4 * (u + v) ^ 2 * dO1) * qo1))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((666 / 10000 : ℝ) * (P_B9 u v / (10000 * u ^ 4 * v ^ 4 * ((u + v) ^ 2 * d0) * q0)) -
      (P_B9 (2 * u) v / (10000 * (2 * u) ^ 4 * v ^ 4 * ((2 * u + v) ^ 2 * dE) * qe) +
       P_B9 (2 * u + v) v / (10000 * (2 * u + v) ^ 4 * v ^ 4 * (4 * (u + v) ^ 2 * dO0) * qo0) +
       P_B9 v (2 * u + v) / (10000 * v ^ 4 * (2 * u + v) ^ 4 * (4 * (u + v) ^ 2 * dO1) * qo1))) =
      (10656 : ℝ) * P_B9 u v * (2 * u + v) ^ 4 * ((2 * u + v) ^ 2 * dE) * (4 * (u + v) ^ 2 * dO0) *
        (4 * (u + v) ^ 2 * dO1) * qe * qo0 * qo1
      - (10000 * P_B9 (2 * u) v * (2 * u + v) ^ 4 * ((u + v) ^ 2 * d0) * (4 * (u + v) ^ 2 * dO0) *
            (4 * (u + v) ^ 2 * dO1) * q0 * qo0 * qo1
        + 160000 * P_B9 (2 * u + v) v * u ^ 4 * ((u + v) ^ 2 * d0) * ((2 * u + v) ^ 2 * dE) *
            (4 * (u + v) ^ 2 * dO1) * q0 * qe * qo1
        + 160000 * P_B9 v (2 * u + v) * u ^ 4 * ((u + v) ^ 2 * d0) * ((2 * u + v) ^ 2 * dE) *
            (4 * (u + v) ^ 2 * dO0) * q0 * qe * qo0) := by
    rw [hMdef]
    field_simp
    ring
  rw [hclear]
  linarith [h2]

theorem psiB9_11_le : psiB9 1 1 ≤ 2597395643743 / 1000000000000 := by
  unfold psiB9 P_B9 Q_B
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

/-! ### 5. Inverse-product, coupling, and unified `FwdSpec`/`BackSpec` interfaces (`twoA : Nat`) -/

theorem inv_prod_le_phiF35 {C D M Mq : ℝ} (hC : 0 < C) (hD : 0 < D) (_hM : 0 < M) (hMq : 0 < Mq)
    (hCD : C * D ≤ M) (hq4 : M ^ 3 ≤ Mq ^ 4) :
    1 / (C * D) ≤ (Mq / 2) * phiF35 C D := by
  have hpow : (C * D) ^ 3 ≤ Mq ^ 4 := (pow_le_pow_left₀ (by positivity) hCD 3).trans hq4
  have h4 : 4 * (C * D) ≤ (C + D) ^ 2 := by nlinarith [sq_nonneg (C - D)]
  have h16 : 16 * (C * D) ^ 2 ≤ (C + D) ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity) h4 2
    linarith [show (4 * (C * D)) ^ 2 = 16 * (C * D) ^ 2 by ring, show ((C + D) ^ 2) ^ 2 = (C + D) ^ 4 by ring]
  have hmul : 16 * (C * D) ^ 5 ≤ Mq ^ 4 * (C + D) ^ 4 := by
    have h := mul_le_mul hpow h16 (by positivity) (by positivity)
    linarith [show (C * D) ^ 3 * (16 * (C * D) ^ 2) = 16 * (C * D) ^ 5 by ring]
  have hq : 0 < Real.sqrt (Real.sqrt (C * D)) := by positivity
  have hq4_eq : Real.sqrt (Real.sqrt (C * D)) ^ 4 = C * D := by
    calc Real.sqrt (Real.sqrt (C * D)) ^ 4 = (Real.sqrt (Real.sqrt (C * D)) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (C * D) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = C * D := Real.sq_sqrt (by positivity)
  have hle4 : (2 * C * D * Real.sqrt (Real.sqrt (C * D))) ^ 4 ≤ (Mq * (C + D)) ^ 4 := by
    rw [mul_pow, mul_pow, mul_pow, hq4_eq, mul_pow]
    linarith [show (2 : ℝ) ^ 4 * C ^ 4 * D ^ 4 * (C * D) = 16 * (C * D) ^ 5 by ring]
  have hle : 2 * C * D * Real.sqrt (Real.sqrt (C * D)) ≤ Mq * (C + D) :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hle4
  have h1 : 1 / (C * D) ≤ (Mq / 2) * ((C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)))) := by
    have hrhs : (Mq / 2) * ((C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)))) =
        Mq * (C + D) / (2 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D))) := by ring
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hl : 1 * (2 * C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D))) =
        (2 * C * D * Real.sqrt (Real.sqrt (C * D))) * (C * D) := by ring
    rw [hl]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left (phiF35_lower hC hD) (by positivity))

theorem inv_prod_le_phiF4 {C D M Mq : ℝ} (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hMq : 0 < Mq)
    (hCD : C * D ≤ M) (hq4 : M ^ 4 ≤ Mq ^ 4) :
    1 / (C * D) ≤ (Mq / 2) * phiF4 C D := by
  have hMle : M ≤ Mq := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hMq.le hq4
  have hfl := phiF4_lower hC hD
  have h4 : 2 * Real.sqrt (C * D) ≤ C + D := by
    have hsq' : (2 * Real.sqrt (C * D)) ^ 2 ≤ (C + D) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (C - D)]
    exact le_of_sq_le_sq hsq' (by positivity)
  have h2 : 2 / (C * D) ^ 2 ≤ (C + D) / (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) := by
    have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hlhs : 2 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) = (2 * Real.sqrt (C * D)) * (C * D) ^ 2 := by ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h1 : 1 / (C * D) ≤ (Mq / 2) * (2 / (C * D) ^ 2) := by
    have hrhs : (Mq / 2) * (2 / (C * D) ^ 2) = Mq / (C * D) ^ 2 := by ring
    rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hCD.trans hMle, mul_pos hC hD]
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (mul_le_mul_of_nonneg_left hfl (by positivity)))

theorem inv_prod_le_odd_aux {C D M Mq Phi : ℝ} (k : Nat)
    (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hMq : 0 < Mq)
    (hCD : C * D ≤ M) (hq4 : M ^ (2 * (2 * k - 3)) ≤ Mq ^ 4)
    (hk : 2 ≤ k) (hfl : (C + D) / (C ^ k * D ^ k) ≤ Phi) :
    1 / (C * D) ≤ (Mq / 2) * Phi := by
  have hsq : M ^ (2 * k - 3) ≤ Mq ^ 2 := by
    have h1 : (M ^ (2 * k - 3)) ^ 2 ≤ (Mq ^ 2) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm (2 * k - 3) 2]; exact hq4
    exact le_of_sq_le_sq h1 (by positivity)
  have hpow : (C * D) ^ (2 * k - 3) ≤ Mq ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hCD (2 * k - 3)).trans hsq
  have h4 : 4 * (C * D) ≤ (C + D) ^ 2 := by nlinarith [sq_nonneg (C - D)]
  have hnum : 4 * (C * D) ^ (2 * k - 2) ≤ Mq ^ 2 * (C + D) ^ 2 := by
    have h1 := mul_le_mul hpow h4 (by positivity) (by positivity)
    have he : (C * D) ^ (2 * k - 3) * (C * D) = (C * D) ^ (2 * k - 2) := by
      rw [← pow_succ, show 2 * k - 3 + 1 = 2 * k - 2 by omega]
    linarith [show 4 * (C * D) ^ (2 * k - 2) = (C * D) ^ (2 * k - 3) * (4 * (C * D)) by rw [← he]; ring]
  have h2k : 4 * (C * D) ^ (2 * k) ≤ Mq ^ 2 * (C + D) ^ 2 * (C * D) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hnum (sq_nonneg (C * D))
    have he : (C * D) ^ (2 * k - 2) * (C * D) ^ 2 = (C * D) ^ (2 * k) := by
      rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
    linarith [show 4 * (C * D) ^ (2 * k - 2) * (C * D) ^ 2 = 4 * (C * D) ^ (2 * k) by rw [mul_assoc, he]]
  have hsq_le : (1 / (C * D)) ^ 2 ≤ ((Mq / 2) * ((C + D) / (C ^ k * D ^ k))) ^ 2 := by
    have hrhs : ((Mq / 2) * ((C + D) / (C ^ k * D ^ k))) ^ 2 =
        Mq ^ 2 * (C + D) ^ 2 / (4 * (C * D) ^ (2 * k)) := by
      have hp : (C ^ k * D ^ k) ^ 2 = (C * D) ^ (2 * k) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, mul_comm k 2]
      field_simp [hC.ne', hD.ne']; rw [← hp]; ring
    rw [hrhs, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h1 : 1 / (C * D) ≤ (Mq / 2) * ((C + D) / (C ^ k * D ^ k)) := le_of_sq_le_sq hsq_le (by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left hfl (by positivity))

theorem psiB6_lower2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (4 * u + v) / (u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 2) ≤ psiB6 u v := by
  unfold psiB6
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR : 0 < DR_B6 u v := DR_B6_pos hu hv
  have hs : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * u ^ 2 * v ^ 2 * Real.sqrt (u * v) * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B6 u v - 10000000 * (4 * u + v) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.lB6A HPoly.lB6B 35 458 HPoly.bpB0 1 HPoly.lB6_cert (by decide) u v hu hv
    have hid := HPoly.lB6_ident u v; linarith
  have hm : 0 ≤ u ^ 2 * v ^ 2 * Real.sqrt (u * v) * (u + v) ^ 2 := by positivity
  nlinarith [mul_nonneg hpol hm]

theorem psiB9_lower2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (45 * u + 10 * v) / (10 * (u ^ 4 * v ^ 4 * (u + v) ^ 2)) ≤ psiB9 u v := by
  unfold psiB9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hden : 0 < 10000 * u ^ 4 * v ^ 4 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B9 u v - 1000 * (45 * u + 10 * v) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB9A HPoly.loB9B 35 449 HPoly.bpB0 1 HPoly.loB9_cert (by decide) u v hu hv
    have hid := HPoly.loB9_ident u v; linarith
  have hm : 0 ≤ 10 * (u ^ 4 * v ^ 4 * (u + v) ^ 2) := by positivity
  have hid : P_B9 u v * (10 * (u ^ 4 * v ^ 4 * (u + v) ^ 2)) - (45 * u + 10 * v) * (10000 * u ^ 4 * v ^ 4 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v) =
      (10 * (u ^ 4 * v ^ 4 * (u + v) ^ 2)) * (P_B9 u v - 1000 * (45 * u + 10 * v) * DR_B6 u v * Q_B u v) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem coupling_lower_35b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (2251217 / 100000 : ℝ) ≤ phiF35 C D * ((u * v) * psiB55 u v) * powHalf (C * u + D * v) 7 := by
  have hf := phiF35_lower2 hC hD
  have hqCD : 0 < Real.sqrt (Real.sqrt (C * D)) := by positivity
  have hquv : 0 < Real.sqrt (Real.sqrt (u * v)) := by positivity
  have hb : (44 * u + 10 * v) / (10 * (u * v * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2)) ≤ (u * v) * psiB55 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB55_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    field_simp [hu.ne', hv.ne', hquv.ne', (show (0 : ℝ) < u + v by positivity).ne']
  have hfb := mul_le_mul hf hb (by positivity) (phiF35_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (powHalf_nonneg (by positivity) 7))
  have hpoly (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
      (97879 / 10000 : ℝ) * X * Y ^ 2 * Real.sqrt (Real.sqrt (X * Y)) ≤ powHalf (X + Y) 7 := by
    have h14 : (14 : ℝ) ^ 14 * X ^ 5 * Y ^ 9 ≤ (5 : ℝ) ^ 5 * (9 : ℝ) ^ 9 * (X + Y) ^ 14 := by
      have h : (5 : ℝ) ^ 5 * (9 : ℝ) ^ 9 * (X + Y) ^ 14 - (14 : ℝ) ^ 14 * X ^ 5 * Y ^ 9 =
          (9 * X - 5 * Y) ^ 2 * (
            48427561125 * Y ^ 12 + 852325075800 * X * Y ^ 11 + 7318373037210 * X ^ 2 * Y ^ 10 +
            41212241937864 * X ^ 3 * Y ^ 9 + 173128531021875 * X ^ 4 * Y ^ 8 + 142206752150000 * X ^ 5 * Y ^ 7 +
            96435833287500 * X ^ 6 * Y ^ 6 + 52622512650000 * X ^ 7 * Y ^ 5 + 22416911746875 * X ^ 8 * Y ^ 4 +
            7155918675000 * X ^ 9 * Y ^ 3 + 1606501856250 * X ^ 10 * Y ^ 2 + 225862425000 * X ^ 11 * Y +
            14946778125 * X ^ 12) := by ring
      have hnn : 0 ≤ (5 : ℝ) ^ 5 * (9 : ℝ) ^ 9 * (X + Y) ^ 14 - (14 : ℝ) ^ 14 * X ^ 5 * Y ^ 9 := by rw [h]; positivity
      linarith
    have h4 : ((97879 / 10000 : ℝ) * X * Y ^ 2 * Real.sqrt (Real.sqrt (X * Y))) ^ 4 ≤ (powHalf (X + Y) 7) ^ 4 := by
      have hrhs : (powHalf (X + Y) 7) ^ 4 = (X + Y) ^ 14 := by
        calc (powHalf (X + Y) 7) ^ 4 = ((powHalf (X + Y) 7) ^ 2) ^ 2 := by ring
          _ = ((X + Y) ^ 7) ^ 2 := by rw [powHalf_sq (by positivity)]
          _ = (X + Y) ^ 14 := by ring
      have hq4 : Real.sqrt (Real.sqrt (X * Y)) ^ 4 = X * Y := by
        calc Real.sqrt (Real.sqrt (X * Y)) ^ 4 = (Real.sqrt (Real.sqrt (X * Y)) ^ 2) ^ 2 := by ring
          _ = Real.sqrt (X * Y) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = X * Y := Real.sq_sqrt (by positivity)
      rw [hrhs, mul_pow, mul_pow, mul_pow, hq4]
      have hc : (97879 / 10000 : ℝ) ^ 4 * ((5 : ℝ) ^ 5 * (9 : ℝ) ^ 9) ≤ (14 : ℝ) ^ 14 := by norm_num
      have hxy : 0 ≤ X ^ 5 * Y ^ 9 := by positivity
      have h1 : (97879 / 10000 : ℝ) ^ 4 * ((5 : ℝ) ^ 5 * (9 : ℝ) ^ 9) * (X ^ 5 * Y ^ 9) ≤ (14 : ℝ) ^ 14 * (X ^ 5 * Y ^ 9) :=
        mul_le_mul_of_nonneg_right hc hxy
      have hl : (97879 / 10000 : ℝ) ^ 4 * X ^ 4 * (Y ^ 2) ^ 4 * (X * Y) = (97879 / 10000 : ℝ) ^ 4 * (X ^ 5 * Y ^ 9) := by ring
      rw [hl]; nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (powHalf_nonneg (by positivity) 7) h4
  have h1 := mul_le_mul_of_nonneg_left (hpoly (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hq_eq : Real.sqrt (Real.sqrt (C * u * (D * v))) = Real.sqrt (Real.sqrt (C * D)) * Real.sqrt (Real.sqrt (u * v)) := by
    rw [show C * u * (D * v) = (C * D) * (u * v) by ring, qsqrt_mul (by positivity)]
  have hq_eq2 : Real.sqrt (Real.sqrt (D * v * (C * u))) = Real.sqrt (Real.sqrt (C * D)) * Real.sqrt (Real.sqrt (u * v)) := by
    rw [mul_comm (D * v) (C * u), hq_eq]
  rw [hq_eq] at h1; rw [hq_eq2] at h2
  set S : ℝ := Real.sqrt (Real.sqrt (C * D)) * Real.sqrt (Real.sqrt (u * v)) with hS
  have hw : (97879 / 10000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * (23 * v + 10 * u) ≤
      (23 * C + 10 * D) * powHalf (C * u + D * v) 7 := by
    have e1 : C * ((97879 / 10000 : ℝ) * (C * u) * (D * v) ^ 2 * S) = (97879 / 10000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * v := by ring
    have e2 : D * ((97879 / 10000 : ℝ) * (D * v) * (C * u) ^ 2 * S) = (97879 / 10000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * u := by ring
    have e3 : D * powHalf (D * v + C * u) 7 = D * powHalf (C * u + D * v) 7 := by rw [add_comm (D * v) (C * u)]
    rw [e1] at h1; rw [e2, e3] at h2; nlinarith
  have hquad : 230 * (u + v) ^ 2 ≤ (23 * v + 10 * u) * (44 * u + 10 * v) := by nlinarith [mul_pos hu hv, sq_nonneg u]
  have hA : 0 ≤ (97879 / 10000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) := by positivity
  have hchain : (97879 / 10000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * (230 * (u + v) ^ 2) ≤
      (23 * C + 10 * D) * (44 * u + 10 * v) * powHalf (C * u + D * v) 7 := by
    have := mul_le_mul_of_nonneg_left hquad hA
    have h4 : 0 ≤ 44 * u + 10 * v := by positivity
    have := mul_le_mul_of_nonneg_right hw h4; nlinarith
  have hden : 0 < 10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D))) * (10 * (u * v * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2)) := by positivity
  have hlhs : (23 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D)))) *
      ((44 * u + 10 * v) / (10 * (u * v * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2))) * powHalf (C * u + D * v) 7 =
      (23 * C + 10 * D) * (44 * u + 10 * v) * powHalf (C * u + D * v) 7 /
        (10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D))) * (10 * (u * v * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2))) := by
    field_simp
  rw [hlhs, le_div_iff₀ hden]
  have hSdef : 10 * (C ^ 2 * D ^ 2 * Real.sqrt (Real.sqrt (C * D))) * (10 * (u * v * Real.sqrt (Real.sqrt (u * v)) * (u + v) ^ 2)) =
      100 * (C ^ 2 * D ^ 2 * u * v * S) * (u + v) ^ 2 := by rw [hS]; ring
  rw [hSdef]; nlinarith

theorem coupling_lower_4b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (98707 / 2500 : ℝ) ≤ phiF4 C D * ((u * v) * psiB6 u v) * powHalf (C * u + D * v) 8 := by
  rw [show (8 : Nat) = 2 * 4 from rfl, powHalf_even]
  have hf := phiF4_lower2 hC hD
  have hsuv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hsCD : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hb : (4 * u + v) / (u * v * Real.sqrt (u * v) * (u + v) ^ 2) ≤ (u * v) * psiB6 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB6_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    field_simp [hu.ne', hv.ne', hsuv.ne', (show (0 : ℝ) < u + v by positivity).ne']
  have hfb := mul_le_mul hf hb (by positivity) (phiF4_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 4))
  have hpoly8 (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 16777216 * X ^ 3 * Y ^ 5 ≤ 84375 * (X + Y) ^ 8 := by
    have h : 84375 * (X + Y) ^ 8 - 16777216 * X ^ 3 * Y ^ 5 =
        (5 * X - 3 * Y) ^ 2 * (
          9375 * Y ^ 6 + 106250 * X * Y ^ 5 + 590625 * X ^ 2 * Y ^ 4 + 334476 * X ^ 3 * Y ^ 3 +
          130545 * X ^ 4 * Y ^ 2 + 31050 * X ^ 5 * Y + 3375 * X ^ 6) := by ring
    have hnn : 0 ≤ 84375 * (X + Y) ^ 8 - 16777216 * X ^ 3 * Y ^ 5 := by rw [h]; positivity
    linarith
  have hpoly4 (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
      (14101 / 1000 : ℝ) * X * Y ^ 2 * Real.sqrt (X * Y) ≤ (X + Y) ^ 4 := by
    have hsq : ((14101 / 1000 : ℝ) * X * Y ^ 2 * Real.sqrt (X * Y)) ^ 2 ≤ ((X + Y) ^ 4) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
      have h8 := hpoly8 X Y hX hY
      have hc : (14101 / 1000 : ℝ) ^ 2 * 84375 ≤ 16777216 := by norm_num
      have hxy : 0 ≤ X ^ 3 * Y ^ 5 := by positivity
      have h1 : (14101 / 1000 : ℝ) ^ 2 * (84375 * (X ^ 3 * Y ^ 5)) ≤ 16777216 * X ^ 3 * Y ^ 5 := by nlinarith
      have hl : (14101 / 1000 : ℝ) ^ 2 * X ^ 2 * (Y ^ 2) ^ 2 * (X * Y) = (14101 / 1000 : ℝ) ^ 2 * (X ^ 3 * Y ^ 5) := by ring
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (hpoly4 (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly4 (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hsqrt_eq : Real.sqrt (C * u * (D * v)) = Real.sqrt (C * D) * Real.sqrt (u * v) := by
    rw [show C * u * (D * v) = (C * D) * (u * v) by ring, Real.sqrt_mul (by positivity)]
  have hsqrt_eq2 : Real.sqrt (D * v * (C * u)) = Real.sqrt (C * D) * Real.sqrt (u * v) := by
    rw [mul_comm (D * v) (C * u), hsqrt_eq]
  rw [hsqrt_eq] at h1; rw [hsqrt_eq2] at h2
  set S : ℝ := Real.sqrt (C * D) * Real.sqrt (u * v) with hS
  have hw : (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * (28 * v + 10 * u) ≤
      (28 * C + 10 * D) * (C * u + D * v) ^ 4 := by
    have e1 : C * ((14101 / 1000 : ℝ) * (C * u) * (D * v) ^ 2 * S) = (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * v := by ring
    have e2 : D * ((14101 / 1000 : ℝ) * (D * v) * (C * u) ^ 2 * S) = (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * u := by ring
    have e3 : D * (D * v + C * u) ^ 4 = D * (C * u + D * v) ^ 4 := by ring
    rw [e1] at h1; rw [e2, e3] at h2; nlinarith
  have hquad : 28 * (u + v) ^ 2 ≤ (28 * v + 10 * u) * (4 * u + v) := by nlinarith [mul_pos hu hv, sq_nonneg u]
  have hA : 0 ≤ (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) := by positivity
  have hchain : (14101 / 1000 : ℝ) * (C ^ 2 * D ^ 2 * u * v * S) * (28 * (u + v) ^ 2) ≤
      (28 * C + 10 * D) * (4 * u + v) * (C * u + D * v) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hquad hA
    have h4 : 0 ≤ 4 * u + v := by positivity
    have := mul_le_mul_of_nonneg_right hw h4; nlinarith
  have hden : 0 < 10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) * (u * v * Real.sqrt (u * v) * (u + v) ^ 2) := by positivity
  have hlhs : (28 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D))) *
      ((4 * u + v) / (u * v * Real.sqrt (u * v) * (u + v) ^ 2)) * (C * u + D * v) ^ 4 =
      (28 * C + 10 * D) * (4 * u + v) * (C * u + D * v) ^ 4 /
        (10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) * (u * v * Real.sqrt (u * v) * (u + v) ^ 2)) := by
    field_simp
  rw [hlhs, le_div_iff₀ hden]
  have hSdef : 10 * (C ^ 2 * D ^ 2 * Real.sqrt (C * D)) * (u * v * Real.sqrt (u * v) * (u + v) ^ 2) =
      10 * (C ^ 2 * D ^ 2 * u * v * S) * (u + v) ^ 2 := by rw [hS]; ring
  rw [hSdef]; nlinarith

theorem coupling_lower_5b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (11875 / 108 : ℝ) ≤ phiF5 C D * ((u * v) * psiB7 u v) * powHalf (C * u + D * v) 10 := by
  rw [show (10 : Nat) = 2 * 5 from rfl, powHalf_even]
  have hf := phiF5_lower2 hC hD
  have hb : (58 * u + 10 * v) / (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2)) ≤ (u * v) * psiB7 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB7_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1; field_simp
  have hfb := mul_le_mul hf hb (by positivity) (phiF5_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 5))
  have hpoly (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 3125 * X ^ 2 * Y ^ 3 ≤ 108 * (X + Y) ^ 5 := by
    have h : 108 * (X + Y) ^ 5 - 3125 * X ^ 2 * Y ^ 3 =
        (3 * X - 2 * Y) ^ 2 * (27 * Y ^ 3 + 216 * X * Y ^ 2 + 76 * X ^ 2 * Y + 12 * X ^ 3) := by ring
    have hnn : 0 ≤ 108 * (X + Y) ^ 5 - 3125 * X ^ 2 * Y ^ 3 := by rw [h]; positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hpoly (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hw : 3125 * (C ^ 3 * D ^ 3 * u ^ 2 * v ^ 2) * (38 * v + 10 * u) ≤
      108 * (38 * C + 10 * D) * (C * u + D * v) ^ 5 := by
    have e3 : D * (108 * (D * v + C * u) ^ 5) = D * (108 * (C * u + D * v) ^ 5) := by ring
    rw [e3] at h2; nlinarith
  have hquad : (38 * 10 : ℝ) * (u + v) ^ 2 ≤ (38 * v + 10 * u) * (58 * u + 10 * v) := by
    nlinarith [mul_pos hu hv, sq_nonneg u, sq_nonneg v]
  have hA : 0 ≤ (3125 : ℝ) * (C ^ 3 * D ^ 3 * u ^ 2 * v ^ 2) := by positivity
  have hchain : (3125 : ℝ) * (C ^ 3 * D ^ 3 * u ^ 2 * v ^ 2) * ((38 * 10 : ℝ) * (u + v) ^ 2) ≤
      108 * (38 * C + 10 * D) * (58 * u + 10 * v) * (C * u + D * v) ^ 5 := by
    have h5 := mul_le_mul_of_nonneg_left hquad hA
    have h4 : 0 ≤ 58 * u + 10 * v := by positivity
    have h6 := mul_le_mul_of_nonneg_right hw h4; nlinarith
  have hden : 0 < 10 * (C ^ 3 * D ^ 3) * (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2)) := by positivity
  have hlhs : (38 * C + 10 * D) / (10 * (C ^ 3 * D ^ 3)) *
      ((58 * u + 10 * v) / (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2))) * (C * u + D * v) ^ 5 =
      (38 * C + 10 * D) * (58 * u + 10 * v) * (C * u + D * v) ^ 5 /
        (10 * (C ^ 3 * D ^ 3) * (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2))) := by field_simp
  rw [hlhs, le_div_iff₀ hden]; nlinarith

theorem coupling_lower_7b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (823543 / 1536 : ℝ) ≤ phiF7 C D * ((u * v) * psiB9 u v) * powHalf (C * u + D * v) 14 := by
  rw [show (14 : Nat) = 2 * 7 from rfl, powHalf_even]
  have hf := phiF7_lower2 hC hD
  have hb : (45 * u + 10 * v) / (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2)) ≤ (u * v) * psiB9 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB9_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1; field_simp
  have hfb := mul_le_mul hf hb (by positivity) (phiF7_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 7))
  have hpoly (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : 823543 * X ^ 3 * Y ^ 4 ≤ 6912 * (X + Y) ^ 7 := by
    have h : 6912 * (X + Y) ^ 7 - 823543 * X ^ 3 * Y ^ 4 =
        (4 * X - 3 * Y) ^ 2 * (768 * Y ^ 5 + 7424 * X * Y ^ 4 + 34560 * X ^ 2 * Y ^ 3 + 14337 * X ^ 3 * Y ^ 2 + 3672 * X ^ 4 * Y +
432 * X ^ 5) := by ring
    have hnn : 0 ≤ 6912 * (X + Y) ^ 7 - 823543 * X ^ 3 * Y ^ 4 := by rw [h]; positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hpoly (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hw : 823543 * (C ^ 4 * D ^ 4 * u ^ 3 * v ^ 3) * (45 * v + 10 * u) ≤
      6912 * (45 * C + 10 * D) * (C * u + D * v) ^ 7 := by
    have e3 : D * (6912 * (D * v + C * u) ^ 7) = D * (6912 * (C * u + D * v) ^ 7) := by ring
    rw [e3] at h2; nlinarith
  have hquad : (45 * 10 : ℝ) * (u + v) ^ 2 ≤ (45 * v + 10 * u) * (45 * u + 10 * v) := by
    nlinarith [mul_pos hu hv, sq_nonneg u, sq_nonneg v]
  have hA : 0 ≤ (823543 : ℝ) * (C ^ 4 * D ^ 4 * u ^ 3 * v ^ 3) := by positivity
  have hchain : (823543 : ℝ) * (C ^ 4 * D ^ 4 * u ^ 3 * v ^ 3) * ((45 * 10 : ℝ) * (u + v) ^ 2) ≤
      6912 * (45 * C + 10 * D) * (45 * u + 10 * v) * (C * u + D * v) ^ 7 := by
    have h5 := mul_le_mul_of_nonneg_left hquad hA
    have h4 : 0 ≤ 45 * u + 10 * v := by positivity
    have h6 := mul_le_mul_of_nonneg_right hw h4; nlinarith
  have hden : 0 < 10 * (C ^ 4 * D ^ 4) * (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2)) := by positivity
  have hlhs : (45 * C + 10 * D) / (10 * (C ^ 4 * D ^ 4)) *
      ((45 * u + 10 * v) / (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2))) * (C * u + D * v) ^ 7 =
      (45 * C + 10 * D) * (45 * u + 10 * v) * (C * u + D * v) ^ 7 /
        (10 * (C ^ 4 * D ^ 4) * (10 * (u ^ 3 * v ^ 3 * (u + v) ^ 2))) := by field_simp
  rw [hlhs, le_div_iff₀ hden]; nlinarith

structure FwdSpec where
  twoA : Nat
  htwoA : 7 ≤ twoA
  phi : ℝ → ℝ → ℝ
  rho : ℝ
  rhoEO : ℝ
  hrho_nn : 0 ≤ rho
  hrhoEO_nn : 0 ≤ rhoEO
  hpos : ∀ C D : ℝ, 0 < C → 0 < D → 0 < phi C D
  hcontract : ∀ C D : ℝ, 0 < C → 0 < D → phi (2 * C) D + phi (2 * C) (C + D) + phi (2 * D) (C + D) ≤ rho * phi C D
  heo0 : ∀ C D : ℝ, 0 < D → D ≤ C → phi (2 * C) D + phi (2 * C) (C + D) ≤ rhoEO * phi C D
  hinv : ∀ C D M Mq : ℝ, 0 < C → 0 < D → 0 < M → 0 < Mq → C * D ≤ M → M ^ (twoA - 4) ≤ Mq ^ 4 →
    1 / (C * D) ≤ (Mq / 2) * phi C D

def fwdSpec35 : FwdSpec where
  twoA := 7; htwoA := by decide
  phi := phiF35; rho := rhoF35; rhoEO := rhoEO35
  hrho_nn := by unfold rhoF35; norm_num
  hrhoEO_nn := by unfold rhoEO35; norm_num
  hpos := fun _ _ hC hD => phiF35_pos hC hD
  hcontract := fun _ _ hC hD => phiF35_contract hC hD
  heo0 := fun _ _ hD hCD => phiF35_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMq hCD hq4 => inv_prod_le_phiF35 hC hD hM hMq hCD hq4

def fwdSpec4 : FwdSpec where
  twoA := 8; htwoA := by decide
  phi := phiF4; rho := rhoF4; rhoEO := rhoEO4
  hrho_nn := by unfold rhoF4; norm_num
  hrhoEO_nn := by unfold rhoEO4; norm_num
  hpos := fun _ _ hC hD => phiF4_pos hC hD
  hcontract := fun _ _ hC hD => phiF4_contract hC hD
  heo0 := fun _ _ hD hCD => phiF4_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMq hCD hq4 => inv_prod_le_phiF4 hC hD hM hMq hCD hq4

def fwdSpec5 : FwdSpec where
  twoA := 10; htwoA := by decide
  phi := phiF5; rho := rhoF5; rhoEO := rhoEO5
  hrho_nn := by unfold rhoF5; norm_num
  hrhoEO_nn := by unfold rhoEO5; norm_num
  hpos := fun _ _ hC hD => phiF5_pos hC hD
  hcontract := fun _ _ hC hD => phiF5_contract hC hD
  heo0 := fun _ _ hD hCD => phiF5_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMq hCD hq4 => inv_prod_le_odd_aux 3 hC hD hM hMq hCD hq4 (by decide) (phiF5_lower hC hD)

def fwdSpec7 : FwdSpec where
  twoA := 14; htwoA := by decide
  phi := phiF7; rho := rhoF7; rhoEO := rhoEO7
  hrho_nn := by unfold rhoF7; norm_num
  hrhoEO_nn := by unfold rhoEO7; norm_num
  hpos := fun _ _ hC hD => phiF7_pos hC hD
  hcontract := fun _ _ hC hD => phiF7_contract hC hD
  heo0 := fun _ _ hD hCD => phiF7_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMq hCD hq4 => inv_prod_le_odd_aux 4 hC hD hM hMq hCD hq4 (by decide) (phiF7_lower hC hD)

def fwdSpec9 : FwdSpec where
  twoA := 18; htwoA := by decide
  phi := phiF9; rho := rhoF9; rhoEO := rhoEO9
  hrho_nn := by unfold rhoF9; norm_num
  hrhoEO_nn := by unfold rhoEO9; norm_num
  hpos := fun _ _ hC hD => phiF9_pos hC hD
  hcontract := fun _ _ hC hD => phiF9_contract hC hD
  heo0 := fun _ _ hD hCD => phiF9_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMq hCD hq4 => inv_prod_le_odd_aux 5 hC hD hM hMq hCD hq4 (by decide) (phiF9_lower hC hD)

structure BackSpec where
  fwd : FwdSpec
  psiB : ℝ → ℝ → ℝ
  rhoB : ℝ
  qL : ℝ
  K : ℝ
  hrhoB_nn : 0 ≤ rhoB
  hqL_pos : 0 < qL
  hqL_lt1 : qL < 1
  hrhoB_lt_qL : rhoB < qL
  hK_pos : 0 < K
  hpsi_pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < psiB u v
  hpsi_contract : ∀ u v : ℝ, 0 < u → 0 < v → psiB (2 * u) v + psiB (2 * u + v) v + psiB v (2 * u + v) ≤ rhoB * psiB u v
  hcoup : ∀ C D u v : ℝ, 0 < C → 0 < D → 0 < u → 0 < v →
    K ≤ fwd.phi C D * ((u * v) * psiB u v) * powHalf (C * u + D * v) fwd.twoA

def backSpec35 : BackSpec where
  fwd := fwdSpec35; psiB := psiB55; rhoB := rhoB55; qL := 50 / 100; K := 2251217 / 100000
  hrhoB_nn := by unfold rhoB55; norm_num
  hqL_pos := by norm_num
  hqL_lt1 := by norm_num
  hrhoB_lt_qL := by unfold rhoB55; norm_num
  hK_pos := by norm_num
  hpsi_pos := fun _ _ hu hv => psiB55_pos hu hv
  hpsi_contract := fun _ _ hu hv => psiB55_contract hu hv
  hcoup := fun _ _ _ _ hC hD hu hv => coupling_lower_35b hC hD hu hv

def backSpec4 : BackSpec where
  fwd := fwdSpec4; psiB := psiB6; rhoB := rhoB6; qL := 45 / 100; K := 98707 / 2500
  hrhoB_nn := by unfold rhoB6; norm_num
  hqL_pos := by norm_num
  hqL_lt1 := by norm_num
  hrhoB_lt_qL := by unfold rhoB6; norm_num
  hK_pos := by norm_num
  hpsi_pos := fun _ _ hu hv => psiB6_pos hu hv
  hpsi_contract := fun _ _ hu hv => psiB6_contract hu hv
  hcoup := fun _ _ _ _ hC hD hu hv => coupling_lower_4b hC hD hu hv

def backSpec5 : BackSpec where
  fwd := fwdSpec5; psiB := psiB7; rhoB := rhoB7; qL := 37 / 100; K := 11875 / 108
  hrhoB_nn := by unfold rhoB7; norm_num
  hqL_pos := by norm_num
  hqL_lt1 := by norm_num
  hrhoB_lt_qL := by unfold rhoB7; norm_num
  hK_pos := by norm_num
  hpsi_pos := fun _ _ hu hv => psiB7_pos hu hv
  hpsi_contract := fun _ _ hu hv => psiB7_contract hu hv
  hcoup := fun _ _ _ _ hC hD hu hv => coupling_lower_5b hC hD hu hv

def backSpec7 : BackSpec where
  fwd := fwdSpec7; psiB := psiB9; rhoB := rhoB9; qL := 26 / 100; K := 823543 / 1536
  hrhoB_nn := by unfold rhoB9; norm_num
  hqL_pos := by norm_num
  hqL_lt1 := by norm_num
  hrhoB_lt_qL := by unfold rhoB9; norm_num
  hK_pos := by norm_num
  hpsi_pos := fun _ _ hu hv => psiB9_pos hu hv
  hpsi_contract := fun _ _ hu hv => psiB9_contract hu hv
  hcoup := fun _ _ _ _ hC hD hu hv => coupling_lower_7b hC hD hu hv

/-! ### 6. Trajectory decomposition, Option 1 & Option 2 fibers, `BadS_k0`, and `BadDrop` -/

theorem p_pos : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
theorem p_odd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
theorem p_lt_256 : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
theorem p_gt_255 : 2 ^ 255 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]

attribute [local irreducible] Nat.iterate pathsOf
  phiF3 phiF4 phiF5 phiF7 phiF9 psiB6 psiB7 psiB9
  P_F3 P_F4 P_F5 P_F7 P_F9 P_B6 P_B7 P_B9 Q_F Q_B

theorem canonical_coprime_p {x : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) : x.Coprime ECDSAAdd.p :=
  (ECDSAAdd.Secp256k1.p_prime.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.not_le_of_lt hxp) (Nat.le_of_dvd hx0 hd))).symm

theorem exists_term_time (S : Nat) (hS : S ≤ 512) {x : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p)
    (hbad : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0) :
    ∃ L : Nat, S + 1 ≤ L ∧ L ≤ 512 ∧
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
      (SkywalkNat.step^[L] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
  have h512 := (SkywalkNat.terminates_2n ECDSAAdd.p x 256 p_pos hx0 p_odd p_lt_256 (hxp.trans p_lt_256)
    (canonical_coprime_p hx0 hxp)).1
  let P : Nat → Prop := fun n => (SkywalkNat.step^[n] (SkywalkNat.init x ECDSAAdd.p)).u = 0
  have hex : ∃ n, P n := ⟨512, h512⟩
  let L := Nat.find hex
  have hPL : (SkywalkNat.step^[L] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := Nat.find_spec hex
  have hL_le : L ≤ 512 := Nat.find_min' hex h512
  have hL_gt : S < L := by
    by_contra hle
    have hSt : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
      have hrew : S = (S - L) + L := by omega
      rw [hrew, Function.iterate_add_apply]; exact iter_of_u_zero hPL (S - L)
    exact hbad hSt
  have hprev_ne : (SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0 := Nat.find_min hex (by omega)
  set z := SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p)
  have hvalid := SkywalkNat.iter_valid (L - 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have hg : z.u.gcd z.v = 1 := hvalid.2.2.trans (canonical_coprime_p hx0 hxp)
  have hstep_z : (SkywalkNat.step z).u = 0 := by
    rw [show L = (L - 1) + 1 by omega, Function.iterate_succ_apply'] at hPL; exact hPL
  have huv : z.u = z.v := by
    change z.u ≠ 0 at hprev_ne
    have hvodd : z.v % 2 = 1 := hvalid.2.1
    unfold SkywalkNat.step at hstep_z; rw [if_neg hprev_ne] at hstep_z
    split_ifs at hstep_z with he hle <;> (dsimp at hstep_z; omega)
  have hv1 : z.v = 1 := by rw [huv, Nat.gcd_self] at hg; exact hg
  exact ⟨L, by omega, hL_le, SkywalkNat.State.ext (huv.trans hv1) hv1, hPL⟩

theorem finset_toFinset_sum_le_list_sum {β : Type} [DecidableEq β]
    (bs : List β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ bs.toFinset, g b ≤ (bs.map g).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hm : b ∈ bs.toFinset
    · rw [Finset.insert_eq_of_mem hm]; linarith [hg b]
    · rw [Finset.sum_insert hm]; linarith

theorem card_le_list_sum_fiber {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (bs : List β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ bs) :
    (S.card : ℝ) ≤ (bs.map (fun b => ((S.filter (fun a => f a = b)).card : ℝ))).sum := by
  have h1 : S.card = ∑ b ∈ bs.toFinset, (S.filter (fun a => f a = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
      exact ⟨fun ha => ⟨f a, hf a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  rw [h1, Nat.cast_sum]
  exact finset_toFinset_sum_le_list_sum bs _ (fun _ => Nat.cast_nonneg _)

theorem forward_prefix_fiber_card (S : Finset Nat) (hS_sub : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p)
    (t : Nat) (γ : List StepKind)
    (hγ_eq : ∀ x ∈ S, traceKinds (SkywalkNat.init x ECDSAAdd.p) t = γ ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hC : 0 < (runF (0, 1) γ).1) (hD : 0 < (runF (0, 1) γ).2)
    (hcop : (runF (0, 1) γ).1.Coprime (runF (0, 1) γ).2) :
    S.card ≤ ECDSAAdd.p / ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) + 1 := by
  set C := (runF (0, 1) γ).1
  set D := (runF (0, 1) γ).2
  let f : Nat → Nat := fun x => (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
  let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun v => ∃ u > 0, C * u + D * v = ECDSAAdd.p)
  have hmem : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    obtain ⟨htr, hu_pos⟩ := hγ_eq x hx
    have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
      iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu_pos)
    have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
    rw [htr] at hB
    have hdot := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (f x)
    rw [hB] at hdot
    simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
    have hv_lt : f x < ECDSAAdd.p := by
      have h1 : 1 ≤ C * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := Nat.mul_pos hC hu_pos
      have h2 : f x ≤ D * f x := Nat.le_mul_of_pos_left _ hD
      change C * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u + D * f x = ECDSAAdd.p at hdot; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hval.1, hv_lt⟩,
      (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u, hu_pos, hdot⟩
  have hinj : Set.InjOn f (S : Set Nat) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    obtain ⟨htr₁, hu₁⟩ := hγ_eq x₁ (Finset.mem_coe.mp hx₁)
    obtain ⟨htr₂, hu₂⟩ := hγ_eq x₂ (Finset.mem_coe.mp hx₂)
    have hB₁ := runB_traceKinds (SkywalkNat.init x₁ ECDSAAdd.p) t p_pos p_odd
      (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₁))
    have hB₂ := runB_traceKinds (SkywalkNat.init x₂ ECDSAAdd.p) t p_pos p_odd
      (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₂))
    rw [htr₁] at hB₁; rw [htr₂] at hB₂
    have hd₁ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u (f x₁)
    have hd₂ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u (f x₂)
    rw [hB₁] at hd₁; rw [hB₂] at hd₂
    simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hd₁ hd₂
    have hueq : (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u =
        (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u := by
      have : C * (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u =
          C * (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u := by
        change C * (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u + D * f x₁ = ECDSAAdd.p at hd₁
        change C * (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u + D * f x₂ = ECDSAAdd.p at hd₂
        rw [hfeq] at hd₁; omega
      exact Nat.eq_of_mul_eq_mul_left hC this
    have h0 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, f x₁) γ).1 = (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, f x₂) γ).1 := by rw [hueq, hfeq]
    have h1 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, f x₁) γ).1 = x₁ := by
      change (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v) γ).1 = x₁
      rw [hB₁]; rfl
    have h2 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, f x₂) γ).1 = x₂ := by
      change (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v) γ).1 = x₂
      rw [hB₂]; rfl
    rw [h1, h2] at h0; exact h0
  exact (Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj).trans
    (linear_diophantine_card C D ECDSAAdd.p hC hD hcop)

theorem forward_opt2_fiber_card (S : Finset Nat) (k0 m : Nat) (hk0 : 1 ≤ k0)
    (γ1 γ2 : List StepKind) (hγ1_len : γ1.length = k0 - 1) (hγ2_len : γ2.length = m)
    (hC1 : (runF (2, 1) γ1).1 = 2 ^ k0) (hD1_lt : (runF (2, 1) γ1).2 < 2 ^ k0)
    (hγ_eq : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0 + m) = (List.replicate k0 .E ++ [.O1]) ++ γ1 ++ γ2 ∧
      0 < (SkywalkNat.step^[2 * k0 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
       (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p) :
    let D0 := (runF (2, 1) γ1).2
    let C' := (runF (1, 1) γ2).1
    let D' := (runF (1, 1) γ2).2
    (S.card : ℝ) ≤ (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * (D0 : ℝ) * (C' : ℝ) * (D' : ℝ)) + 1 := by
  dsimp only
  set t := 2 * k0 + m
  set pref : List StepKind := List.replicate k0 StepKind.E ++ [StepKind.O1]
  set γ := pref ++ γ1 ++ γ2
  set D0 := (runF (2, 1) γ1).2
  set C' := (runF (1, 1) γ2).1
  set D' := (runF (1, 1) γ2).2
  have hD0_pos : 0 < D0 := (runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)).2
  have hCD'_pos := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hF_eq : runF (0, 1) γ = runF (2 ^ k0, D0) γ2 := by
    rw [show γ = pref ++ γ1 ++ γ2 from rfl, runF_append, runF_append, hrunF_pref,
        show runF (2, 1) γ1 = (2 ^ k0, D0) from Prod.ext hC1 rfl]
  set C := (runF (0, 1) γ).1
  set D := (runF (0, 1) γ).2
  have hCD_pos : 0 < C ∧ 0 < D := by
    rw [show C = (runF (2 ^ k0, D0) γ2).1 by rw [← hF_eq], show D = (runF (2 ^ k0, D0) γ2).2 by rw [← hF_eq]]
    exact runF_pos γ2 (Nat.two_pow_pos k0) hD0_pos
  have hD_ge : D0 * D' ≤ D := by
    have h1 := (runF_mono_2 γ2 (C₁ := D0 * 1) (C₂ := 2 ^ k0) (D₁ := D0 * 1) (D₂ := D0) (by omega) (by omega)).2
    rw [runF_mul] at h1
    simpa only [D, hF_eq] using h1
  have hcop : C.Coprime D := by
    have h1 := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
    have h2 : runF (0, 1) γ = runF (2, 1) (γ1 ++ γ2) := by
      rw [show γ = pref ++ γ1 ++ γ2 from rfl, List.append_assoc, runF_append, hrunF_pref]
    simpa only [C, D, h2] using h1
  -- Set `B := (2 * p - 1) / (2^k0 * C') + 1` so `u_t < B` and `(B - 1) / D ≤ 2 * p / (2^k0 * D0 * C' * D')`!
  -- Even simpler: use `B := (2 * p + 2^k0 * C' - 1) / (2^k0 * C')`? Wait: if `u_t * (2^k0 * C') < 2 * p`, then
  -- `u_t ≤ (2 * p - 1) / (2^k0 * C') < (2 * p - 1) / (2^k0 * C') + 1`!
  -- Wait: in `linear_diophantine_bounded_card`, if `B = 2 * p / (2^k0 * C') + 1`, wait:
  -- if `2^k0 * C' ∣ 2 * p`, `u_t * (2^k0 * C') < 2 * p` implies `u_t < 2 * p / (2^k0 * C')`!
  -- Even cleaner: let `B := (2 * ECDSAAdd.p - 1) / (2 ^ k0 * C') + 1`!
  -- Check: `u_t * (2^k0 * C') < 2 * p` ↔ `u_t * (2^k0 * C') ≤ 2 * p - 1` ↔ `u_t ≤ (2 * p - 1) / (2^k0 * C')` ↔ `u_t < B`!
  -- And `B / D = ((2 * p - 1) / (2^k0 * C') + 1) / D`: wait, `+1` inside `/ D` could add `1` if `D = 1`!
  -- Better: `linear_diophantine_bounded_card` with `u ≤ M` directly? Look at `linear_diophantine_bounded_card`:
  -- In `linear_diophantine_bounded_card`: `(u - u0) / D * D ≤ u - u0 < u` (since `u0 ≥ 1`!!)!
  -- WAIT A SECOND! `u0 ∈ Ioo 0 N` means `1 ≤ u0`, so `u - u0 < u ≤ (2 * p - 1) / (2^k0 * C')`!
  -- Even simpler: `(u - u0) * (2^k0 * C') < u * (2^k0 * C') < 2 * p`, so `(u - u0) / D * (2^k0 * C' * D) < 2 * p`!
  -- Let's prove `S.card ≤ (2 * ECDSAAdd.p) / (2 ^ k0 * D0 * C' * D') + 1` DIRECTLY in 15 lines!
  set M_den : Nat := 2 ^ k0 * D0 * C' * D'
  have hM_pos : 0 < M_den := by dsimp [M_den]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos k0) hD0_pos) hCD'_pos.1) hCD'_pos.2
  have hcard_nat : S.card ≤ 2 * ECDSAAdd.p / M_den + 1 := by
    let f : Nat → Nat := fun x => (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
    let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun u => u * (2 ^ k0 * C') < 2 * ECDSAAdd.p ∧ ∃ v > 0, C * u + D * v = ECDSAAdd.p)
    have hmem : ∀ x ∈ S, f x ∈ T := by
      intro x hx
      obtain ⟨_, _, htr, hu_pos, hsum_lt⟩ := hγ_eq x hx
      have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
        iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu_pos)
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
      rw [htr] at hB
      have hdot := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      change runB _ γ = _ at hB
      rw [hB] at hdot
      rw [show (SkywalkNat.init x ECDSAAdd.p).v = ECDSAAdd.p from rfl] at hdot
      simp only [zero_mul, one_mul, zero_add] at hdot
      -- Also `C' * u_t + D' * v_t = u_{2k0} + v_{2k0}`!
      have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have htr_m : traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m = γ2 := by
        have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m
        rw [htr] at h1
        have hl1 : (traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0)).length = (pref ++ γ1).length := by
          rw [traceKinds_length, List.length_append, show pref.length = k0 + 1 by simp [pref], hγ1_len]; omega
        exact (List.append_inj h1 hl1.symm).2.symm
      have halive2 : ∀ i < m, 0 < (SkywalkNat.step^[i] (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p))).u := fun i hi => by
        rw [← Function.iterate_add_apply]
        exact iter_alive_of_u_ne_zero _ (show i + 2 * k0 ≤ t by omega) (Nat.ne_of_gt hu_pos)
      have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m hval2.1 hval2.2.1 halive2
      rw [htr_m, ← Function.iterate_add_apply, show m + 2 * k0 = t by omega] at hB2
      have hdot2 := runF_runB_dot γ2 1 1 (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      rw [hB2] at hdot2; simp only [one_mul] at hdot2
      have hu_lt_p : f x < ECDSAAdd.p := by
        have h1 : 1 ≤ D * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v := Nat.mul_pos hCD_pos.2 hval.1
        have h2 : f x ≤ C * f x := Nat.le_mul_of_pos_left _ hCD_pos.1
        change C * f x + D * _ = ECDSAAdd.p at hdot; omega
      have hu_bound : f x * (2 ^ k0 * C') < 2 * ECDSAAdd.p := by
        have hle : C' * f x ≤ (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
            (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v := by
          change C' * f x + D' * _ = _ at hdot2; omega
        have hm := Nat.mul_le_mul_right (2 ^ k0) hle
        nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hu_pos, hu_lt_p⟩, hu_bound,
        (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v, hval.1, hdot⟩
    have hinj : Set.InjOn f (S : Set Nat) := by
      intro x₁ hx₁ x₂ hx₂ hfeq
      obtain ⟨_, _, htr₁, hu₁, _⟩ := hγ_eq x₁ (Finset.mem_coe.mp hx₁)
      obtain ⟨_, _, htr₂, hu₂, _⟩ := hγ_eq x₂ (Finset.mem_coe.mp hx₂)
      have hB₁ := runB_traceKinds (SkywalkNat.init x₁ ECDSAAdd.p) t p_pos p_odd
        (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₁))
      have hB₂ := runB_traceKinds (SkywalkNat.init x₂ ECDSAAdd.p) t p_pos p_odd
        (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₂))
      rw [htr₁] at hB₁; rw [htr₂] at hB₂
      change runB _ γ = _ at hB₁; change runB _ γ = _ at hB₂
      have hd₁ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v
      have hd₂ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v
      rw [hB₁] at hd₁; rw [hB₂] at hd₂
      rw [show (SkywalkNat.init x₁ ECDSAAdd.p).v = ECDSAAdd.p from rfl] at hd₁
      rw [show (SkywalkNat.init x₂ ECDSAAdd.p).v = ECDSAAdd.p from rfl] at hd₂
      simp only [zero_mul, one_mul, zero_add] at hd₁ hd₂
      have hveq : (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v =
          (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v := by
        have : D * (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v =
            D * (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v := by
          change C * f x₁ + D * _ = ECDSAAdd.p at hd₁
          change C * f x₂ + D * _ = ECDSAAdd.p at hd₂
          rw [hfeq] at hd₁; omega
        exact Nat.eq_of_mul_eq_mul_left hCD_pos.2 this
      have h0 : (runB (f x₁, (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v) γ).1 = (runB (f x₂, (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v) γ).1 := by rw [hfeq, hveq]
      have h1 : (runB (f x₁, (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v) γ).1 = x₁ := by rw [hB₁]; rfl
      have h2 : (runB (f x₂, (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v) γ).1 = x₂ := by rw [hB₂]; rfl
      rw [h1, h2] at h0; exact h0
    have hT_card : T.card ≤ 2 * ECDSAAdd.p / M_den + 1 := by
      by_cases hne : T.Nonempty
      · let u0 := T.min' hne
        have hu0_mem : u0 ∈ T := Finset.min'_mem T hne
        obtain ⟨_, v0, _, heq0⟩ := (Finset.mem_filter.mp hu0_mem).2
        have hinjT : Set.InjOn (fun u => (u - u0) / D) (T : Set Nat) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ T := Finset.mem_coe.mp hu₁
          have hu₂' : u₂ ∈ T := Finset.mem_coe.mp hu₂
          have hle₁ : u0 ≤ u₁ := Finset.min'_le T u₁ hu₁'
          have hle₂ : u0 ≤ u₂ := Finset.min'_le T u₂ hu₂'
          obtain ⟨_, v₁, _, heq₁⟩ := (Finset.mem_filter.mp hu₁').2
          obtain ⟨_, v₂, _, heq₂⟩ := (Finset.mem_filter.mp hu₂').2
          have hdvd₁ : D ∣ (u₁ - u0) := by
            have hm : (u₁ - u0) * C = (v0 - v₁) * D := by
              have : C * u0 ≤ C * u₁ := Nat.mul_le_mul_left C hle₁
              have : D * v₁ ≤ D * v0 := by omega
              have : v₁ ≤ v0 := Nat.le_of_mul_le_mul_left this hCD_pos.2
              zify [hle₁, this] at heq0 heq₁ ⊢; linarith
            exact hcop.symm.dvd_of_dvd_mul_right ⟨v0 - v₁, by linarith⟩
          have hdvd₂ : D ∣ (u₂ - u0) := by
            have hm : (u₂ - u0) * C = (v0 - v₂) * D := by
              have : C * u0 ≤ C * u₂ := Nat.mul_le_mul_left C hle₂
              have : D * v₂ ≤ D * v0 := by omega
              have : v₂ ≤ v0 := Nat.le_of_mul_le_mul_left this hCD_pos.2
              zify [hle₂, this] at heq0 heq₂ ⊢; linarith
            exact hcop.symm.dvd_of_dvd_mul_right ⟨v0 - v₂, by linarith⟩
          have h1 := Nat.mul_div_cancel' hdvd₁
          have h2 := Nat.mul_div_cancel' hdvd₂
          dsimp only at heq; rw [heq] at h1; omega
        have hmapT : Set.MapsTo (fun u => (u - u0) / D) (T : Set Nat) (Finset.range (2 * ECDSAAdd.p / M_den + 1) : Set Nat) := by
          intro u hu
          have hu' : u ∈ T := Finset.mem_coe.mp hu
          rw [Finset.mem_coe, Finset.mem_range]
          have hub := (Finset.mem_filter.mp hu').2.1
          have hmul : (u - u0) / D * M_den < 2 * ECDSAAdd.p := by
            have h1 : (u - u0) / D * (D0 * D') ≤ (u - u0) / D * D := Nat.mul_le_mul_left _ hD_ge
            have h2 : (u - u0) / D * D ≤ u - u0 := Nat.div_mul_le_self _ _
            have h3 : (u - u0) / D * (D0 * D') ≤ u := (h1.trans h2).trans (Nat.sub_le u u0)
            have h4 : (u - u0) / D * M_den = ((u - u0) / D * (D0 * D')) * (2 ^ k0 * C') := by dsimp [M_den]; ring
            rw [h4]
            exact (Nat.mul_le_mul_right (2 ^ k0 * C') h3).trans_lt hub
          exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hM_pos).mpr hmul.le)
        simpa only [Finset.card_range] using Finset.card_le_card_of_injOn (fun u => (u - u0) / D) hmapT hinjT
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    exact (Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj).trans hT_card
  have hcast : (S.card : ℝ) ≤ ((2 * ECDSAAdd.p / M_den : Nat) : ℝ) + 1 := by exact_mod_cast hcard_nat
  have hdiv : ((2 * ECDSAAdd.p / M_den : Nat) : ℝ) ≤ (2 * ECDSAAdd.p : ℝ) / (M_den : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 2 * ECDSAAdd.p) (n := M_den))
  have hM_eq : (M_den : ℝ) = (2 : ℝ) ^ k0 * (D0 : ℝ) * (C' : ℝ) * (D' : ℝ) := by dsimp [M_den]; push_cast; ring
  rw [hM_eq] at hdiv; linarith

theorem backward_state_fiber_card (S : Finset Nat) (hS_sub : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p)
    (t u v : Nat) (hu : 0 < u) (hv : 0 < v) (hcop : u.Coprime v)
    (hreach : ∀ x ∈ S, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨u, v⟩ ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1) :
    S.card ≤ 2 * (ECDSAAdd.p / (u * v) + 1) := by
  letI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun D => ∃ C > 0, u * C + v * D = ECDSAAdd.p)
  let g : Nat → Nat × Bool := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    let D := (runF (0, 1) γ).2
    let sgn := decide (((runF (1, 0) γ).1 : ℤ) * D - ((runF (1, 0) γ).2 : ℤ) * (runF (0, 1) γ).1 = (2 : ℤ) ^ t)
    (D, sgn)
  have hD_pres : ∀ (l : List StepKind) (C0 D0 : Nat), 0 < D0 → 0 < (runF (C0, D0) l).2 := by
    intro l; induction l with
    | nil => intro _ _ h0; exact h0
    | cons k l ih => intro C0 D0 h0; rw [runF_cons]; apply ih; cases k <;> dsimp [stepF] <;> omega
  have hmem : ∀ x ∈ S, g x ∈ T ×ˢ (Finset.univ : Finset Bool) := by
    intro x hx
    obtain ⟨hstate, hCpos⟩ := hreach x hx
    set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
      iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
    have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
    rw [hstate] at hB
    have hdot := runF_runB_dot γ 0 1 u v
    rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
    have hDpos : 0 < (runF (0, 1) γ).2 := hD_pres γ 0 1 (by omega)
    have hDlt : (runF (0, 1) γ).2 < ECDSAAdd.p := by
      have h1 : 1 ≤ (runF (0, 1) γ).1 * u := Nat.mul_pos hCpos hu
      have h2 : (runF (0, 1) γ).2 ≤ (runF (0, 1) γ).2 * v := Nat.le_mul_of_pos_right _ hv
      linarith
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hDpos, hDlt⟩,
      (runF (0, 1) γ).1, hCpos, by linarith⟩, Finset.mem_univ _⟩
  have hinj : Set.InjOn g (S : Set Nat) := by
    intro x₁ hx₁ x₂ hx₂ hgeq
    obtain ⟨_, hx₁p⟩ := hS_sub x₁ hx₁
    obtain ⟨_, hx₂p⟩ := hS_sub x₂ hx₂
    have hcong : ∀ x ∈ S,
        let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
        (((runF (0, 1) γ).2 : ECDSAAdd.Fp) * (x : ECDSAAdd.Fp) =
          (if (g x).2 then (1 : ECDSAAdd.Fp) else -1) * ((2 : ECDSAAdd.Fp) ^ t * (u : ECDSAAdd.Fp))) ∧
        ((runF (0, 1) γ).2 : ECDSAAdd.Fp) ≠ 0 := by
      intro x hx
      obtain ⟨hstate, _⟩ := hreach x hx
      set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
      have hlen : γ.length = t := traceKinds_length _ _
      have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
        iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
      rw [hstate] at hB
      have hdotC := runF_runB_dot γ 0 1 u v
      have hdotA := runF_runB_dot γ 1 0 u v
      rw [hB] at hdotC hdotA
      simp only [SkywalkNat.init, zero_mul, one_mul, zero_add, add_zero] at hdotC hdotA
      obtain ⟨sgn, hdet⟩ := runF_det_abs γ 1 0 0 1
      rw [hlen] at hdet; simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero] at hdet
      have hsgn_eq : (g x).2 = sgn := by
        dsimp only [g]
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hdet
          rw [hdet, decide_eq_false_iff_not]
          have h2pos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
          omega
        · simp only [↓reduceIte, one_mul] at hdet; rw [hdet]; simp
      have helim : ((runF (0, 1) γ).2 : ℤ) * x - ((runF (1, 0) γ).2 : ℤ) * ECDSAAdd.p =
          (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ t * u := by
        have h1 : ((runF (1, 0) γ).1 : ℤ) * u + ((runF (1, 0) γ).2 : ℤ) * v = x := by exact_mod_cast hdotA
        have h2 : ((runF (0, 1) γ).1 : ℤ) * u + ((runF (0, 1) γ).2 : ℤ) * v = ECDSAAdd.p := by exact_mod_cast hdotC
        calc ((runF (0, 1) γ).2 : ℤ) * x - ((runF (1, 0) γ).2 : ℤ) * ECDSAAdd.p
            = ((runF (0, 1) γ).2 : ℤ) * (((runF (1, 0) γ).1 : ℤ) * u + ((runF (1, 0) γ).2 : ℤ) * v) -
              ((runF (1, 0) γ).2 : ℤ) * (((runF (0, 1) γ).1 : ℤ) * u + ((runF (0, 1) γ).2 : ℤ) * v) := by rw [h1, h2]
          _ = (((runF (1, 0) γ).1 : ℤ) * (runF (0, 1) γ).2 - ((runF (1, 0) γ).2 : ℤ) * (runF (0, 1) γ).1) * u := by ring
          _ = (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ t * u := by rw [hdet]
      have hcast := congrArg (Int.cast (R := ECDSAAdd.Fp)) helim
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
        ZMod.natCast_self, mul_zero, sub_zero] at hcast
      have hif : (Int.cast (if sgn then (1 : ℤ) else -1) : ECDSAAdd.Fp) = (if (g x).2 then (1 : ECDSAAdd.Fp) else -1) := by
        rw [hsgn_eq]; cases sgn <;> simp
      rw [hif, mul_assoc] at hcast
      have hD_mem := (Finset.mem_filter.mp (Finset.mem_product.mp (hmem x hx)).1).1
      obtain ⟨hDpos, hDlt⟩ := Finset.mem_Ioo.mp hD_mem
      have hDne : ((runF (0, 1) γ).2 : ECDSAAdd.Fp) ≠ 0 := by
        intro hz
        exact (Nat.not_le_of_lt hDlt) (Nat.le_of_dvd hDpos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
      exact ⟨hcast, hDne⟩
    obtain ⟨hc1, hne1⟩ := hcong x₁ (Finset.mem_coe.mp hx₁)
    obtain ⟨hc2, _⟩ := hcong x₂ (Finset.mem_coe.mp hx₂)
    have hD_eq : (runF (0, 1) (traceKinds (SkywalkNat.init x₁ ECDSAAdd.p) t)).2 =
        (runF (0, 1) (traceKinds (SkywalkNat.init x₂ ECDSAAdd.p) t)).2 := congrArg Prod.fst hgeq
    have hs_eq : (g x₁).2 = (g x₂).2 := congrArg Prod.snd hgeq
    rw [← hD_eq, ← hs_eq] at hc2
    have hx_fp : (x₁ : ECDSAAdd.Fp) = (x₂ : ECDSAAdd.Fp) := mul_left_cancel₀ hne1 (hc1.trans hc2.symm)
    have hv1 : (x₁ : ECDSAAdd.Fp).val = x₁ := ZMod.val_natCast_of_lt hx₁p
    have hv2 : (x₂ : ECDSAAdd.Fp).val = x₂ := ZMod.val_natCast_of_lt hx₂p
    rw [← hv1, ← hv2, hx_fp]
  have hc := Finset.card_le_card_of_injOn g (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at hc
  exact hc.trans (Nat.mul_le_mul_left 2 (linear_diophantine_card u v ECDSAAdd.p hu hv hcop))


theorem backward_state_fiber_card_sharp (S : Finset Nat) (hS_sub : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p)
    (hpar : ∃ b, ∀ x ∈ S, x % 2 = b)
    (t u v : Nat) (hu : 0 < u) (hv : 0 < v) (hv_odd : v % 2 = 1) (hcop : u.Coprime v)
    (hreach : ∀ x ∈ S, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨u, v⟩ ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0) :
    S.card ≤ ECDSAAdd.p / (2 * u * v) + 1 := by
  letI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  obtain ⟨b, hb⟩ := hpar
  let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun D => ∃ C' > 0, (2 * u) * C' + v * D = ECDSAAdd.p)
  let g : Nat → Nat := fun x => (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2
  have hD_pres : ∀ (l : List StepKind) (C0 D0 : Nat), 0 < D0 → 0 < (runF (C0, D0) l).2 := by
    intro l; induction l with
    | nil => intro _ _ h0; exact h0
    | cons k l ih => intro C0 D0 h0; rw [runF_cons]; apply ih; cases k <;> dsimp [stepF] <;> omega
  have hmem : ∀ x ∈ S, g x ∈ T := by
    intro x hx
    obtain ⟨hstate, hCpos, hCeven⟩ := hreach x hx
    set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
      iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
    have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
    rw [hstate] at hB
    have hdot := runF_runB_dot γ 0 1 u v
    rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
    have hDpos : 0 < (runF (0, 1) γ).2 := hD_pres γ 0 1 (by omega)
    have hDlt : (runF (0, 1) γ).2 < ECDSAAdd.p := by
      have h1 : 1 ≤ (runF (0, 1) γ).1 * u := Nat.mul_pos hCpos hu
      have h2 : (runF (0, 1) γ).2 ≤ (runF (0, 1) γ).2 * v := Nat.le_mul_of_pos_right _ hv
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hDpos, hDlt⟩,
      (runF (0, 1) γ).1 / 2, by omega, by
        have hC2 : 2 * ((runF (0, 1) γ).1 / 2) = (runF (0, 1) γ).1 := by omega
        calc (2 * u) * ((runF (0, 1) γ).1 / 2) + v * g x
            = (2 * ((runF (0, 1) γ).1 / 2)) * u + (runF (0, 1) γ).2 * v := by dsimp only [g]; ring
          _ = (runF (0, 1) γ).1 * u + (runF (0, 1) γ).2 * v := by rw [hC2]
          _ = ECDSAAdd.p := hdot⟩
  have hinj : Set.InjOn g (S : Set Nat) := by
    intro x₁ hx₁ x₂ hx₂ hgeq
    have hx₁S := Finset.mem_coe.mp hx₁
    have hx₂S := Finset.mem_coe.mp hx₂
    obtain ⟨hx₁0, hx₁p⟩ := hS_sub x₁ hx₁S
    obtain ⟨hx₂0, hx₂p⟩ := hS_sub x₂ hx₂S
    have hcong : ∀ x ∈ S, ∃ sgn : Bool,
        ((g x : ECDSAAdd.Fp) * (x : ECDSAAdd.Fp) =
          (if sgn then (1 : ECDSAAdd.Fp) else -1) * ((2 : ECDSAAdd.Fp) ^ t * (u : ECDSAAdd.Fp))) ∧
        (g x : ECDSAAdd.Fp) ≠ 0 := by
      intro x hx
      obtain ⟨hstate, _, _⟩ := hreach x hx
      set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
      have hlen : γ.length = t := traceKinds_length _ _
      have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
        iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
      rw [hstate] at hB
      have hdotC := runF_runB_dot γ 0 1 u v
      have hdotA := runF_runB_dot γ 1 0 u v
      rw [hB] at hdotC hdotA
      simp only [SkywalkNat.init, zero_mul, one_mul, zero_add, add_zero] at hdotC hdotA
      obtain ⟨sgn, hdet⟩ := runF_det_abs γ 1 0 0 1
      rw [hlen] at hdet; simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero] at hdet
      have helim : ((runF (0, 1) γ).2 : ℤ) * x - ((runF (1, 0) γ).2 : ℤ) * ECDSAAdd.p =
          (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ t * u := by
        have h1 : ((runF (1, 0) γ).1 : ℤ) * u + ((runF (1, 0) γ).2 : ℤ) * v = x := by exact_mod_cast hdotA
        have h2 : ((runF (0, 1) γ).1 : ℤ) * u + ((runF (0, 1) γ).2 : ℤ) * v = ECDSAAdd.p := by exact_mod_cast hdotC
        calc ((runF (0, 1) γ).2 : ℤ) * x - ((runF (1, 0) γ).2 : ℤ) * ECDSAAdd.p
            = ((runF (0, 1) γ).2 : ℤ) * (((runF (1, 0) γ).1 : ℤ) * u + ((runF (1, 0) γ).2 : ℤ) * v) -
              ((runF (1, 0) γ).2 : ℤ) * (((runF (0, 1) γ).1 : ℤ) * u + ((runF (0, 1) γ).2 : ℤ) * v) := by rw [h1, h2]
          _ = (((runF (1, 0) γ).1 : ℤ) * (runF (0, 1) γ).2 - ((runF (1, 0) γ).2 : ℤ) * (runF (0, 1) γ).1) * u := by ring
          _ = (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ t * u := by rw [hdet]
      have hcast := congrArg (Int.cast (R := ECDSAAdd.Fp)) helim
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
        ZMod.natCast_self, mul_zero, sub_zero] at hcast
      have hif : (Int.cast (if sgn then (1 : ℤ) else -1) : ECDSAAdd.Fp) = (if sgn then (1 : ECDSAAdd.Fp) else -1) := by
        cases sgn <;> simp
      rw [hif, mul_assoc] at hcast
      obtain ⟨hDpos, hDlt⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hmem x hx)).1
      have hDne : (g x : ECDSAAdd.Fp) ≠ 0 := by
        intro hz
        exact (Nat.not_le_of_lt hDlt) (Nat.le_of_dvd hDpos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
      exact ⟨sgn, hcast, hDne⟩
    obtain ⟨s1, hc1, hne1⟩ := hcong x₁ hx₁S
    obtain ⟨s2, hc2, _⟩ := hcong x₂ hx₂S
    rw [← hgeq] at hc2
    by_cases hs : s1 = s2
    · rw [← hs] at hc2
      have hx_fp : (x₁ : ECDSAAdd.Fp) = (x₂ : ECDSAAdd.Fp) := mul_left_cancel₀ hne1 (hc1.trans hc2.symm)
      have hv1 : (x₁ : ECDSAAdd.Fp).val = x₁ := ZMod.val_natCast_of_lt hx₁p
      have hv2 : (x₂ : ECDSAAdd.Fp).val = x₂ := ZMod.val_natCast_of_lt hx₂p
      rw [← hv1, ← hv2, hx_fp]
    · have hsum_fp : (g x₁ : ECDSAAdd.Fp) * ((x₁ : ECDSAAdd.Fp) + (x₂ : ECDSAAdd.Fp)) = 0 := by
        rw [mul_add, hc1, hc2]
        cases s1 <;> cases s2 <;> simp_all
      have h0 : ((x₁ + x₂ : Nat) : ECDSAAdd.Fp) = 0 := by
        push_cast; exact (mul_eq_zero.mp hsum_fp).resolve_left hne1
      have hdvd : ECDSAAdd.p ∣ (x₁ + x₂) := (ZMod.natCast_eq_zero_iff _ _).mp h0
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : q = 1 := by nlinarith [p_pos]
      have hsum_eq : x₁ + x₂ = ECDSAAdd.p := by rw [hq, hq1, mul_one]
      have hp1 := hb x₁ hx₁S; have hp2 := hb x₂ hx₂S; have hpo := p_odd
      omega
  have hc := Finset.card_le_card_of_injOn g (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj
  have h2cop : (2 : Nat).Coprime v := by
    rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hv_odd
  have hcop2 : (2 * u).Coprime v := h2cop.mul_left hcop
  exact hc.trans (linear_diophantine_card (2 * u) v ECDSAAdd.p (by omega) hv hcop2)

theorem leading_E_steps (x k0 : Nat) (hdiv : 2 ^ k0 ∣ x) (hodd : (x / 2 ^ k0) % 2 = 1)
    (hxp : x < ECDSAAdd.p) :
    SkywalkNat.step^[k0] (SkywalkNat.init x ECDSAAdd.p) = ⟨x / 2 ^ k0, ECDSAAdd.p⟩ ∧
    SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨(ECDSAAdd.p - x / 2 ^ k0) / 2, x / 2 ^ k0⟩ ∧
    traceKinds (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) = List.replicate k0 .E ++ [.O1] ∧
    runF (0, 1) (List.replicate k0 .E ++ [.O1]) = (2, 1) := by
  have hx_pos : 0 < x := by
    by_contra h0; have hx0 : x = 0 := by omega
    rw [hx0] at hodd; simp at hodd
  have hk0_step : ∀ j ≤ k0, SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p) = ⟨x / 2 ^ j, ECDSAAdd.p⟩ ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) j = List.replicate j .E := by
    intro j hj
    induction j with
    | zero => simp [SkywalkNat.init, traceKinds]
    | succ j ih =>
      obtain ⟨hst, htr⟩ := ih (by omega)
      have h2j : 2 ^ (j + 1) ∣ x := dvd_trans (Nat.pow_dvd_pow 2 hj) hdiv
      have hdivj : (x / 2 ^ j) % 2 = 0 := by
        obtain ⟨q, rfl⟩ := h2j; rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]; omega
      have hne : x / 2 ^ j ≠ 0 := by
        obtain ⟨q, hq⟩ := h2j
        have hq0 : 0 < q := by
          by_contra h
          have hqz : q = 0 := by omega
          rw [hqz] at hq; simp at hq; omega
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]; omega
      have hstep : SkywalkNat.step ⟨x / 2 ^ j, ECDSAAdd.p⟩ = ⟨x / 2 ^ (j + 1), ECDSAAdd.p⟩ := by
        unfold SkywalkNat.step; rw [if_neg hne, if_pos hdivj, Nat.div_div_eq_div_mul, ← pow_succ]
      have hkd : stepKind ⟨x / 2 ^ j, ECDSAAdd.p⟩ = .E := by unfold stepKind; rw [if_pos hdivj]
      refine ⟨by rw [Function.iterate_succ_apply', hst, hstep], ?_⟩
      rw [traceKinds_add _ j 1, htr, hst]; simp only [traceKinds, hkd, List.replicate_succ']
  obtain ⟨hst_k, htr_k⟩ := hk0_step k0 (le_refl k0)
  have hlt_p : x / 2 ^ k0 < ECDSAAdd.p := (Nat.div_le_self x _).trans_lt hxp
  have hne_k : x / 2 ^ k0 ≠ 0 := by omega
  have hnot_even : (x / 2 ^ k0) % 2 ≠ 0 := by omega
  have hnot_le : ¬ ECDSAAdd.p ≤ x / 2 ^ k0 := by omega
  have hstep_o1 : SkywalkNat.step ⟨x / 2 ^ k0, ECDSAAdd.p⟩ = ⟨(ECDSAAdd.p - x / 2 ^ k0) / 2, x / 2 ^ k0⟩ := by
    unfold SkywalkNat.step; rw [if_neg hne_k, if_neg hnot_even, if_neg hnot_le]
  have hkd_o1 : stepKind ⟨x / 2 ^ k0, ECDSAAdd.p⟩ = .O1 := by
    unfold stepKind; rw [if_neg hnot_even, if_neg hnot_le]
  have hrunF_rep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
    intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
  refine ⟨hst_k, by rw [Function.iterate_succ_apply', hst_k, hstep_o1],
    by rw [traceKinds_add _ k0 1, htr_k, hst_k]; simp [traceKinds, hkd_o1],
    by rw [runF_append, hrunF_rep k0]; rfl⟩

theorem forced_eo0_step (x k0 : Nat) (hk0 : 1 ≤ k0) (hdiv : 2 ^ k0 ∣ x)
    (hodd : (x / 2 ^ k0) % 2 = 1) (hxp : x < ECDSAAdd.p) (j : Nat) (hj : j ≤ k0 - 1) :
    let zj := SkywalkNat.step^[j] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))
    let γj := traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) j
    (∀ k ∈ γj, k ∈ eo0Kinds) ∧
    zj.v = x / 2 ^ k0 ∧
    (runF (2, 1) γj).1 = 2 ^ (j + 1) ∧
    (runF (2, 1) γj).2 < 2 ^ (j + 1) ∧
    2 ^ (j + 1) * zj.u + (runF (2, 1) γj).2 * (x / 2 ^ k0) = ECDSAAdd.p := by
  obtain ⟨_, hz1_eq, _, _⟩ := leading_E_steps x k0 hdiv hodd hxp
  set v0 := x / 2 ^ k0
  have hv0_lt : 2 ^ k0 * v0 < ECDSAAdd.p := by have : 2 ^ k0 * v0 = x := Nat.mul_div_cancel' hdiv; omega
  have hv0_pos : 0 < v0 := Nat.pos_of_ne_zero (fun h0 => by have : v0 % 2 = 1 := hodd; rw [h0] at this; simp at this)
  induction j with
  | zero =>
    refine ⟨fun _ h => by simp [traceKinds] at h, by simp [hz1_eq], by simp [traceKinds, runF], by simp [traceKinds, runF], ?_⟩
    simp only [Function.iterate_zero_apply, hz1_eq, traceKinds, runF, List.foldl_nil, Nat.zero_add, pow_one, one_mul]
    have hpo := p_odd
    have hltp : v0 < ECDSAAdd.p := (Nat.div_le_self x _).trans_lt hxp
    have hv0_odd : v0 % 2 = 1 := hodd
    omega
  | succ j ih =>
    obtain ⟨hEO, hvj, hCj, hDj, hlin⟩ := ih (by omega)
    set zj := SkywalkNat.step^[j] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))
    set γj := traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) j
    have hgt : v0 < zj.u := by
      have hpow_le : 2 ^ (j + 2) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
      have hsum_lt : (2 ^ (j + 1) + (runF (2, 1) γj).2) * v0 < ECDSAAdd.p := by
        have h1 : 2 ^ (j + 1) + (runF (2, 1) γj).2 ≤ 2 ^ (j + 2) := by
          rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]; omega
        linarith [Nat.mul_le_mul_right v0 (h1.trans hpow_le)]
      nlinarith
    have hkd_in : stepKind zj ∈ eo0Kinds := by
      unfold stepKind eo0Kinds; split_ifs with he hle
      · simp
      · simp
      · exfalso; rw [hvj] at hle; omega
    have htr_succ : traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (j + 1) = γj ++ [stepKind zj] := by
      rw [traceKinds_add _ j 1]; rfl
    have hstep_v : (SkywalkNat.step zj).v = v0 := by
      unfold SkywalkNat.step; rw [if_neg (by omega)]
      split_ifs with he hle
      · exact hvj
      · exact hvj
      · exfalso; rw [hvj] at hle; omega
    have hB_one := stepB_step zj (by omega) (by rw [hvj]; exact hodd)
    have hdot_one := stepF_dot (stepKind zj) (runF (2, 1) γj).1 (runF (2, 1) γj).2 (SkywalkNat.step zj).u (SkywalkNat.step zj).v
    rw [hB_one, hvj] at hdot_one
    have hF_succ : runF (2, 1) (γj ++ [stepKind zj]) = stepF (stepKind zj) (runF (2, 1) γj) := by rw [runF_append]; rfl
    have hC_succ : (stepF (stepKind zj) (runF (2, 1) γj)).1 = 2 ^ (j + 2) := by
      simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hkd_in
      rcases hkd_in with hk | hk <;> rw [hk] <;> simp [stepF, hCj, pow_succ']
    have hD_succ : (stepF (stepKind zj) (runF (2, 1) γj)).2 < 2 ^ (j + 2) := by
      simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hkd_in
      rcases hkd_in with hk | hk <;> rw [hk] <;> simp [stepF, hCj, pow_succ'] <;> omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [htr_succ]; intro k hk; rcases List.mem_append.mp hk with h1 | h2
      · exact hEO k h1
      · simp at h2; rw [h2]; exact hkd_in
    · rw [Function.iterate_succ_apply']; exact hstep_v
    · rw [htr_succ, hF_succ]; exact hC_succ
    · rw [htr_succ, hF_succ]; exact hD_succ
    · rw [htr_succ, hF_succ, Function.iterate_succ_apply', ← hstep_v]
      have hlin' : (runF (2, 1) γj).1 * zj.u + (runF (2, 1) γj).2 * v0 = ECDSAAdd.p := by rw [hCj]; exact hlin
      rw [show j + 1 + 1 = j + 2 from rfl, ← hC_succ, hdot_one, hlin']

theorem forced_eo0_phase (x k0 : Nat) (hk0 : 1 ≤ k0) (hdiv : 2 ^ k0 ∣ x)
    (hodd : (x / 2 ^ k0) % 2 = 1) (hxp : x < ECDSAAdd.p) :
    let z1 := SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)
    let γ1 := traceKinds z1 (k0 - 1)
    let z2 := SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)
    let D0 := (runF (2, 1) γ1).2
    (∀ k ∈ γ1, k ∈ eo0Kinds) ∧
    (runF (2, 1) γ1).1 = 2 ^ k0 ∧ D0 < 2 ^ k0 ∧
    (z2.u + z2.v) * 2 ^ k0 < 2 * ECDSAAdd.p ∧
    ((z2.u : ℝ) + (z2.v : ℝ)) ≤ (2 - (D0 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
  have h := forced_eo0_step x k0 hk0 hdiv hodd hxp (k0 - 1) (le_refl _)
  have h2k : (k0 - 1) + (k0 + 1) = 2 * k0 := by omega
  have hsub1 : (k0 - 1) + 1 = k0 := by omega
  rw [← Function.iterate_add_apply, h2k, hsub1] at h
  obtain ⟨hEO, hv2, hC2, hD2, hlin⟩ := h
  set v0 := x / 2 ^ k0
  set D0 := (runF (2, 1) (traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1))).2
  have hv0_lt : 2 ^ k0 * v0 < ECDSAAdd.p := by have : 2 ^ k0 * v0 = x := Nat.mul_div_cancel' hdiv; omega
  have hnat_lt : ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
      (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p := by
    rw [hv2]; nlinarith
  have hreal_le : ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤
      (2 - (D0 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
    rw [hv2]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k0 := by positivity
    have hlinR : (2 : ℝ) ^ k0 * ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        (D0 : ℝ) * (v0 : ℝ) = (ECDSAAdd.p : ℝ) := by exact_mod_cast hlin
    have hv0R : (2 : ℝ) ^ k0 * (v0 : ℝ) ≤ (ECDSAAdd.p : ℝ) := by exact_mod_cast hv0_lt.le
    have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
    have hD0_le : (D0 : ℝ) ≤ (2 : ℝ) ^ k0 := by exact_mod_cast hD2.le
    have h2k_mul : (2 : ℝ) ^ k0 * (((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) + (v0 : ℝ)) ≤
        (2 - (D0 : ℝ) / (2 : ℝ) ^ k0) * (ECDSAAdd.p : ℝ) := by
      have h1 : (2 : ℝ) ^ k0 * (((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) + (v0 : ℝ)) =
          (ECDSAAdd.p : ℝ) + ((2 : ℝ) ^ k0 - (D0 : ℝ)) * (v0 : ℝ) := by linarith
      have h2 : ((2 : ℝ) ^ k0 - (D0 : ℝ)) * (v0 : ℝ) ≤ ((2 : ℝ) ^ k0 - (D0 : ℝ)) * ((ECDSAAdd.p : ℝ) / (2 : ℝ) ^ k0) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact (le_div_iff₀ h2k_pos).mpr (by linarith)
      have h3 : (ECDSAAdd.p : ℝ) + ((2 : ℝ) ^ k0 - (D0 : ℝ)) * ((ECDSAAdd.p : ℝ) / (2 : ℝ) ^ k0) =
          (2 - (D0 : ℝ) / (2 : ℝ) ^ k0) * (ECDSAAdd.p : ℝ) := by field_simp [h2k_pos.ne']; ring
      linarith
    have hcoeff_nn : 0 ≤ 2 - (D0 : ℝ) / (2 : ℝ) ^ k0 := by
      have : (D0 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one h2k_pos).mpr hD0_le; linarith
    have h4 := h2k_mul.trans (mul_le_mul_of_nonneg_left hpR hcoeff_nn)
    exact (le_div_iff₀ h2k_pos).mpr (by linarith)
  exact ⟨hEO, hC2, hD2, hnat_lt, hreal_le⟩

/-! ### 7. Unified `BadS_k0` bounds (`k0 = 0`, `k0 = 1` reduction, Option 1 Way A/B, Option 2) -/

def BadS (S : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0)

def BadS_k0 (S k0 : Nat) : Finset Nat :=
  (BadS S).filter (fun x => 2 ^ k0 ∣ x ∧ (x / 2 ^ k0) % 2 = 1)

theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : Nat) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have h1 : (1 - r) * ∑ j ∈ Finset.range N, r ^ j = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h2 : (1 - r) * ∑ j ∈ Finset.range N, r ^ j ≤ 1 := by rw [h1]; linarith [pow_nonneg hr0 N]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem case3_card_bound_gen (B : BackSpec) (S_step : Nat) (hS_le : S_step ≤ 512)
    (S : Finset Nat) (hS_sub : S ⊆ BadS S_step) (t : Nat) (ht : t ≤ S_step)
    (T0 cfac : ℝ) (hT0 : 0 < T0) (hcfac : 0 < cfac)
    (hpar : ∃ b, ∀ x ∈ S, x % 2 = b)
    (hC_pos : ∀ x ∈ S, 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1)
    (hC_even : ∀ x ∈ S, (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0)
    (huv_fac : ∀ x ∈ S,
      let u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      let v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) + 1 ≤ cfac * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)))
    (hPsiB : ∀ x ∈ S, ∀ L, S_step + 1 ≤ L → L ≤ 512 →
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ →
      T0 * B.qL ^ (L - (S_step + 1)) <
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
               ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ ((2 : ℝ) ^ 256 / T0) *
      (cfac * B.psiB 1 1 * B.rhoB ^ (S_step - t) / (1 - B.rhoB / B.qL)) := by
  let SL : Nat → Finset Nat := fun j =>
    S.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩)
  have hcov : S ⊆ (Finset.range (512 - S_step)).biUnion SL := by
    intro x hx
    have hbad := Finset.mem_filter.mp (hS_sub hx)
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨L, hL1, hL2, hterm, _⟩ := exists_term_time S_step hS_le hx0 hxp hbad.2
    refine Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega]
  have hcard_sum : (S.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hper_j : ∀ j ∈ Finset.range (512 - S_step),
      ((SL j).card : ℝ) ≤ ((2 : ℝ) ^ 256 / T0) *
        (cfac * B.psiB 1 1 * B.rhoB ^ (S_step - t) * (B.rhoB / B.qL) ^ j) := by
    intro j hj
    have hjlt : j < 512 - S_step := Finset.mem_range.mp hj
    set Lb := (S_step - t) + j
    let fB : Nat → List StepKind := fun x =>
      (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb).reverse
    have hfib := card_le_list_sum_fiber (SL j) (pathsOf allKinds Lb) fB
      (fun x _ => mem_pathsOf_all (by simp [fB, traceKinds_length]))
    have hper_γ : ∀ γ ∈ pathsOf allKinds Lb,
        (((SL j).filter (fun x => fB x = γ)).card : ℝ) ≤
          (cfac * (2 : ℝ) ^ 256 / (T0 * B.qL ^ j)) *
            B.psiB ((runBL (1, 1) γ).1 : ℝ) ((runBL (1, 1) γ).2 : ℝ) := by
      intro γ _
      set F := (SL j).filter (fun x => fB x = γ)
      have huv_pos := runBL_pos γ (by omega : 0 < 1) (by omega : 0 < 1)
      have huR : (0 : ℝ) < ((runBL (1, 1) γ).1 : ℝ) := by exact_mod_cast huv_pos.1
      have hvR : (0 : ℝ) < ((runBL (1, 1) γ).2 : ℝ) := by exact_mod_cast huv_pos.2
      by_cases hFne : F.Nonempty
      · obtain ⟨x0, hx0F⟩ := hFne
        have hx0SL : x0 ∈ SL j := (Finset.mem_filter.mp hx0F).1
        have hx0S : x0 ∈ S := (Finset.mem_filter.mp hx0SL).1
        obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub hx0S)).1
        set uv := runBL (1, 1) γ
        have hstate_all : ∀ x ∈ F, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨uv.1, uv.2⟩ := by
          intro x hxF
          have hxSL := (Finset.mem_filter.mp hxF).1
          have hfx : fB x = γ := (Finset.mem_filter.mp hxF).2
          have hterm := (Finset.mem_filter.mp hxSL).2
          have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
          have halive : ∀ i < Lb, 0 < (SkywalkNat.step^[i] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
            intro i hi; rw [← Function.iterate_add_apply]
            exact iter_alive_of_u_ne_zero _ (show i + t ≤ S_step + j by omega) (by rw [hterm]; decide)
          have hB := runB_traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb hval.1 hval.2.1 halive
          rw [← Function.iterate_add_apply, show Lb + t = S_step + j by omega, hterm] at hB
          have hrev : runB (1, 1) (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb) = uv := by
            dsimp only [uv]; rw [← hfx]; exact (runBL_reverse (1, 1) _).symm
          rw [hrev] at hB
          exact SkywalkNat.State.ext (congrArg Prod.fst hB).symm (congrArg Prod.snd hB).symm
        have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
        have hcop_uv : uv.1.Coprime uv.2 := by
          have hg0 := hval0.2.2.trans (canonical_coprime_p hx0_0 hx0_p)
          rw [hstate_all x0 hx0F] at hg0; exact hg0
        have hv_odd : uv.2 % 2 = 1 := by
          have ho := hval0.2.1; rw [hstate_all x0 hx0F] at ho; exact ho
        obtain ⟨bp, hbp⟩ := hpar
        have hcardF := backward_state_fiber_card_sharp F
          (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
          ⟨bp, fun x hx => hbp x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1⟩
          t uv.1 uv.2 huv_pos.1 huv_pos.2 hv_odd hcop_uv
          (fun x hx => ⟨hstate_all x hx,
            hC_pos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
            hC_even x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1⟩)
        have hfac0 := huv_fac x0 hx0S
        rw [hstate_all x0 hx0F] at hfac0
        have hcardF_real : (F.card : ℝ) ≤ cfac * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ)) := by
          have hcR : (F.card : ℝ) ≤ ((ECDSAAdd.p / (2 * uv.1 * uv.2) + 1 : Nat) : ℝ) := by exact_mod_cast hcardF
          have hdiv : ((ECDSAAdd.p / (2 * uv.1 * uv.2) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / (2 * ((uv.1 : ℝ) * (uv.2 : ℝ))) := by
            have h := Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := 2 * uv.1 * uv.2)
            push_cast at h; exact h.trans_eq (by congr 1; ring)
          have hcR2 : (F.card : ℝ) ≤ (ECDSAAdd.p : ℝ) / (2 * ((uv.1 : ℝ) * (uv.2 : ℝ))) + 1 := by
            push_cast at hcR; linarith
          exact hcR2.trans hfac0
        have hpsi_gt : T0 * B.qL ^ j < (uv.1 : ℝ) * (uv.2 : ℝ) * B.psiB (uv.1 : ℝ) (uv.2 : ℝ) := by
          have h1 := hPsiB x0 hx0S (S_step + 1 + j) (by omega) (by omega) (by
            simpa only [show S_step + 1 + j - 1 = S_step + j by omega] using (Finset.mem_filter.mp hx0SL).2)
          rw [hstate_all x0 hx0F, show S_step + 1 + j - (S_step + 1) = j by omega] at h1; exact h1
        have hqpos : 0 < T0 * B.qL ^ j := mul_pos hT0 (pow_pos B.hqL_pos j)
        have h1le : 1 / ((uv.1 : ℝ) * (uv.2 : ℝ)) ≤ B.psiB (uv.1 : ℝ) (uv.2 : ℝ) / (T0 * B.qL ^ j) := by
          rw [div_le_div_iff₀ (by positivity) hqpos]; linarith
        refine hcardF_real.trans ?_
        calc cfac * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ))
            = (cfac * (2 : ℝ) ^ 256) * (1 / ((uv.1 : ℝ) * (uv.2 : ℝ))) := by ring
          _ ≤ (cfac * (2 : ℝ) ^ 256) * (B.psiB (uv.1 : ℝ) (uv.2 : ℝ) / (T0 * B.qL ^ j)) :=
              mul_le_mul_of_nonneg_left h1le (by positivity)
          _ = (cfac * (2 : ℝ) ^ 256 / (T0 * B.qL ^ j)) * B.psiB (uv.1 : ℝ) (uv.2 : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]
        have h1 := B.hpsi_pos _ _ huR hvR
        have hq := B.hqL_pos; positivity
    have hsum1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at hsum1
    have htree := sum_pathsAll_B B.psiB B.rhoB B.hrhoB_nn B.hpsi_contract Lb 1 1 (by omega) (by omega)
    have hq := B.hqL_pos
    have hsum2 := hsum1.trans (mul_le_mul_of_nonneg_left htree (by positivity))
    refine hsum2.trans_eq ?_
    dsimp only [Lb]; rw [pow_add B.rhoB]; simp only [Nat.cast_one, div_pow]
    field_simp [hT0.ne', hq.ne']
  have hsum_all := hcard_sum.trans (Finset.sum_le_sum hper_j)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hg := geom_sum_le_inv (div_nonneg B.hrhoB_nn B.hqL_pos.le) ((div_lt_one B.hqL_pos).mpr B.hrhoB_lt_qL) (512 - S_step)
  have hpsi11 : 0 ≤ B.psiB 1 1 := (B.hpsi_pos 1 1 (by norm_num) (by norm_num)).le
  have hrp : 0 ≤ B.rhoB ^ (S_step - t) := pow_nonneg B.hrhoB_nn _
  have hcomb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ cfac * B.psiB 1 1 * B.rhoB ^ (S_step - t))) (by positivity : 0 ≤ (2 : ℝ) ^ 256 / T0)
  exact (hsum_all.trans hcomb).trans_eq (by ring)

theorem badS_k0_zero_gen (F1 : FwdSpec) (B2 : BackSpec) (S_step m e : Nat)
    (hS_le : S_step ≤ 512) (hm : 1 + m ≤ S_step) :
    ((BadS_k0 S_step 0).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi 2 1 * F1.rho ^ m +
      (1 / B2.K) * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) * B2.fwd.phi 2 1 * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e +
      (3 / 4 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (1 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
  set S0 := BadS_k0 S_step 0
  set t : Nat := 1 + m
  set T0 : ℝ := 1 / (2 : ℝ) ^ e
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    (runF (0, 1) γ).1 * (runF (0, 1) γ).2 ≤ ECDSAAdd.p
  let c3Pred : Nat → Prop := fun x =>
    ∀ L, S_step + 1 ≤ L → L ≤ 512 →
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ →
      T0 * B2.qL ^ (L - (S_step + 1)) <
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)
  set S1 := S0.filter c1Pred
  set S2 := S0.filter (fun x => ¬ c1Pred x ∧ ¬ c3Pred x)
  set S3 := S0.filter (fun x => ¬ c1Pred x ∧ c3Pred x)
  have hsplit : (S0.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have hsub : S0 ⊆ S1 ∪ (S2 ∪ S3) := by
      intro x hx
      by_cases h1 : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · by_cases h3 : c3Pred x
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le S2 S3
    have hnat : S0.card ≤ S1.card + S2.card + S3.card := by omega
    exact_mod_cast hnat
  have hx_facts : ∀ x ∈ S0,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 ∧
      x % 2 = 1 := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) hmem.2.2 hxp
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := iter_alive_of_u_ne_zero _ hm hbad.2
    have htr_t : traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m := by
      simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append] using traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 m
    have hCpos : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
      rw [htr_t, runF_cons]; exact (runF_pos _ (by omega : 0 < 2) (by omega : 0 < 1)).1
    have hCeven : (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 := by
      rw [htr_t, runF_cons]
      exact (runF_coprime_even_odd _ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).2.1
    have hxodd : x % 2 = 1 := by simpa using hmem.2.2
    exact ⟨hx0, hxp, hu_t, htr_t, hCpos, hCeven, hxodd⟩
  -- S1
  have hS1 : (S1.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi 2 1 * F1.rho ^ m) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S1 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper : ∀ γ ∈ pathsOf allKinds m,
        ((S1.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
      intro γ _
      set F := S1.filter (fun x => f1 x = γ)
      have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
      have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_S1 := (Finset.mem_filter.mp hx0).1
        have hx0_S0 := (Finset.mem_filter.mp hx0_S1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0_S1).2
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
        dsimp only [f1] at hfx0
        have htr0 := (hx_facts x0 hx0_S0).2.2.2.1; rw [hfx0] at htr0
        have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
        have hCD_le : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [htr0, hF_eq] at hc1_0
        have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          t (.O1 :: γ)
          (fun x hx => by
            have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2; dsimp only [f1] at hfx
            have hf := hx_facts x hxS0; exact ⟨by rw [hf.2.2.2.1, hfx], hf.2.2.1⟩)
          hpos.1 hpos.2 hcop
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) + 1 : Nat) : ℝ) ≤
            2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          have h1 : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) : Nat) : ℝ) ≤
              (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (2, 1) γ).1 * (runF (2, 1) γ).2))
          have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
            (one_le_div (by positivity)).mpr (by exact_mod_cast hCD_le)
          have h3 : (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) ≤
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          push_cast; linarith [show (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) +
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
              2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) by ring]
        have hq4M : ((2 : ℝ) ^ 256) ^ (F1.twoA - 4) ≤ ((2 : ℝ) ^ (64 * (F1.twoA - 4))) ^ 4 := by
          rw [← pow_mul, ← pow_mul]; apply le_of_eq; congr 1; omega
        have hinv := F1.hinv _ _ ((2 : ℝ) ^ 256) ((2 : ℝ) ^ (64 * (F1.twoA - 4))) hC_R hD_R (by positivity) (by positivity)
          (by exact_mod_cast hCD_le.trans p_lt_256.le) hq4M
        have hcardR : (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
          (Nat.cast_le.mpr hcF).trans hdiv
        calc (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 * (1 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by linarith [show 2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) = 2 * (2 : ℝ) ^ 256 * (1 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) by ring]
          _ ≤ 2 * (2 : ℝ) ^ 256 * (((2 : ℝ) ^ (64 * (F1.twoA - 4)) / 2) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := F1.hpos _ _ hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_pathsAll_F F1.phi F1.rho F1.hrho_nn F1.hcontract m 2 1 (by omega) (by omega)) (by positivity))
    refine h2.trans_eq ?_; simp only [Nat.cast_ofNat, Nat.cast_one]; ring
  -- S2
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((1 / B2.K) * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) * B2.fwd.phi 2 1 * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e) := by
    let SL2 : Nat → Finset Nat := fun j =>
      S2.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ T0 * B2.qL ^ j)
    have hcov2 : S2 ⊆ (Finset.range (512 - S_step)).biUnion SL2 := by
      intro x hx
      have hnc3 : ¬ c3Pred x := (Finset.mem_filter.mp hx).2.2
      dsimp only [c3Pred] at hnc3; push_neg at hnc3
      obtain ⟨L, hL1, hL2, hterm, hle⟩ := hnc3
      exact Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hx, by rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega], hle⟩⟩
    have hsum2 : (S2.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL2 j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have hper_j : ∀ j ∈ Finset.range (512 - S_step),
        ((SL2 j).card : ℝ) ≤ (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * (T0 * B2.qL ^ j) * (B2.fwd.phi 2 1 * B2.fwd.rho ^ m) := by
      intro j _
      let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
      have hfib := card_le_list_sum_fiber (SL2 j) (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
      have hper_γ : ∀ γ ∈ pathsOf allKinds m,
          (((SL2 j).filter (fun x => f1 x = γ)).card : ℝ) ≤
            (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * (T0 * B2.qL ^ j) * B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        intro γ _
        set F := (SL2 j).filter (fun x => f1 x = γ)
        have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
        have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
        have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0_SL2 := (Finset.mem_filter.mp hx0).1
          have hx0_S2 := (Finset.mem_filter.mp hx0_SL2).1
          have hx0_S0 := (Finset.mem_filter.mp hx0_S2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0_S2).2.1
          have hpsi_le := (Finset.mem_filter.mp hx0_SL2).2.2
          have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2; dsimp only [f1] at hfx0
          have hf0 := hx_facts x0 hx0_S0
          have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = .O1 :: γ := by rw [hf0.2.2.2.1, hfx0]
          have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
          have hCD_gt : ECDSAAdd.p < (runF (2, 1) γ).1 * (runF (2, 1) γ).2 := by
            dsimp only [c1Pred] at hnc1; rw [htr0, hF_eq] at hnc1; omega
          have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
          have hcF := forward_prefix_fiber_card F
            (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1; ⟨hf.1, hf.2.1⟩)
            t (.O1 :: γ)
            (fun x hx => by
              have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
              have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2; dsimp only [f1] at hfx
              have hf := hx_facts x hxS0; exact ⟨by rw [hf.2.2.2.1, hfx], hf.2.2.1⟩)
            hpos.1 hpos.2 hcop
          rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
          have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
          have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
            (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf0.2.2.1))
          rw [htr0] at hB0
          have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
            (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
          rw [hB0, hF_eq] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
          have hcoup := B2.hcoup _ _ _ _ hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval0.1)
          have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
              ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
            exact_mod_cast hdot0.le.trans p_lt_256.le
          have hpowa : powHalf (((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
              ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) B2.fwd.twoA ≤
              (2 : ℝ) ^ (128 * B2.fwd.twoA) := by
            rw [← powHalf_two_256 B2.fwd.twoA]
            exact powHalf_mono (by positivity) hlinR B2.fwd.twoA
          have hphiF_pos := B2.fwd.hpos _ _ hC_R hD_R; have hqpos := B2.hqL_pos
          have h1 : B2.K ≤ B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 * (T0 * B2.qL ^ j) * (2 : ℝ) ^ (128 * B2.fwd.twoA) :=
            hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le) hpowa (powHalf_nonneg (by positivity) _) (by positivity))
          have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
          have hKpos := B2.hK_pos
          have h2 : (1 : ℝ) ≤ (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * (T0 * B2.qL ^ j) * B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
            have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
            rw [one_div_mul_cancel hKpos.ne'] at hm; exact hm.trans_eq (by ring)
          exact hcard1.trans h2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          have := B2.fwd.hpos _ _ hC_R hD_R; have := B2.hK_pos; have := B2.hqL_pos; positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
      rw [list_sum_mul_left] at h1
      have := B2.hK_pos; have := B2.hqL_pos
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m 2 1 (by omega) (by omega))
        (by positivity))
    have h1 := hsum2.trans (Finset.sum_le_sum hper_j)
    have hfact : ∑ j ∈ Finset.range (512 - S_step),
        (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * (T0 * B2.qL ^ j) * (B2.fwd.phi 2 1 * B2.fwd.rho ^ m) =
        ((1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * T0 * (B2.fwd.phi 2 1 * B2.fwd.rho ^ m)) *
          ∑ j ∈ Finset.range (512 - S_step), B2.qL ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfact] at h1
    have hg := geom_sum_le_inv B2.hqL_pos.le B2.hqL_lt1 (512 - S_step)
    have hphi21 := (B2.fwd.hpos 2 1 (by norm_num) (by norm_num)).le
    have hrF := pow_nonneg B2.fwd.hrho_nn m; have hK := B2.hK_pos
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine h2.trans_eq ?_
    dsimp only [T0]
    have hpow : (2 : ℝ) ^ (128 * B2.fwd.twoA) = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) := by
      rw [← pow_add]; congr 1; have := B2.fwd.htwoA; omega
    rw [hpow]; ring
  -- S3: sharp fiber (p / (2*u*v) + 1) + 4*u*v < p => (3/4) * 2^256 / (u*v)!
  have hS3 := case3_card_bound_gen B2 S_step hS_le S3 (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) t hm T0 (3 / 4) hT0 (by norm_num)
    ⟨1, fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2⟩
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.1)
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.1)
    (fun x hx => by
      have hxS0 := (Finset.mem_filter.mp hx).1
      have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2.1
      have hf := hx_facts x hxS0
      set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
      set u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      set v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd
        (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf.2.2.1))
      have hdot := runF_runB_dot γ 0 1 u v; rw [hB] at hdot
      simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
      have hCD_gt : ECDSAAdd.p < (runF (0, 1) γ).1 * (runF (0, 1) γ).2 := by change ¬ (runF (0, 1) γ).1 * (runF (0, 1) γ).2 ≤ ECDSAAdd.p at hnc1; omega
      have h4uv : 4 * (u * v) < ECDSAAdd.p := by
        have h1 : 4 * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) * (u * v) ≤ ECDSAAdd.p * ECDSAAdd.p := by
          have hsq : 4 * ((runF (0, 1) γ).1 * u) * ((runF (0, 1) γ).2 * v) ≤ ((runF (0, 1) γ).1 * u + (runF (0, 1) γ).2 * v) ^ 2 := by
            zify; nlinarith [sq_nonneg (((runF (0, 1) γ).1 * u : ℤ) - ((runF (0, 1) γ).2 * v : ℤ))]
          rw [hdot] at hsq; nlinarith
        nlinarith [p_pos, Nat.mul_pos hf.2.2.1 hval.1]
      have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := mul_pos (Nat.cast_pos.mpr hf.2.2.1) (Nat.cast_pos.mpr hval.1)
      have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / (4 * ((u : ℝ) * (v : ℝ))) := by
        rw [one_le_div (by positivity)]; exact_mod_cast h4uv.le
      have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
      have h3 : (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) ≤ (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) :=
        div_le_div_of_nonneg_right hpR huv_pos.le
      have h4 : (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) = (1 / 2 : ℝ) * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ))) := by ring
      have h5 : (ECDSAAdd.p : ℝ) / (4 * ((u : ℝ) * (v : ℝ))) = (1 / 4 : ℝ) * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ))) := by ring
      linarith [show (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) = (3 / 4 : ℝ) * ((2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ))) by ring])
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have hS3' : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((3 / 4 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (1 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
    refine hS3.trans_eq ?_; dsimp only [T0, t]; field_simp
  have hadd := add_le_add (add_le_add hS1 hS2) hS3'
  rw [← mul_add, ← mul_add] at hadd
  exact hsplit.trans hadd

theorem badS_k0_one_reduce (S_step : Nat) (hS : 1 ≤ S_step) :
    (BadS_k0 S_step 1).card ≤ (BadS_k0 (S_step - 1) 0).card := by
  have hinj : Set.InjOn (fun x => x / 2) (BadS_k0 S_step 1 : Set Nat) := by
    intro a ha b hb heq
    have ha2 : 2 ∣ a := by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb2 : 2 ∣ b := by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    dsimp only at heq; omega
  have hmap : Set.MapsTo (fun x => x / 2) (BadS_k0 S_step 1 : Set Nat) (BadS_k0 (S_step - 1) 0 : Set Nat) := by
    intro x hx
    have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    have h2dvd : 2 ∣ x := by simpa using hmem.2.1
    have h2mod : x % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    have hxge2 : 2 ≤ x := Nat.le_of_dvd hx0 h2dvd
    have hodd : (x / 2) % 2 = 1 := by simpa using hmem.2.2
    have hstep1 : SkywalkNat.step (SkywalkNat.init x ECDSAAdd.p) = SkywalkNat.init (x / 2) ECDSAAdd.p := by
      unfold SkywalkNat.step SkywalkNat.init; dsimp only
      rw [if_neg (by omega), if_pos (by omega)]
    have hiter : SkywalkNat.step^[S_step - 1] (SkywalkNat.init (x / 2) ECDSAAdd.p) =
        SkywalkNat.step^[S_step] (SkywalkNat.init x ECDSAAdd.p) := by
      rw [← hstep1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hS]
    rw [Finset.mem_coe]; dsimp only
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by rw [hiter]; exact hbad.2⟩,
      by simp, by simpa using hodd⟩
  exact Finset.card_le_card_of_injOn (fun x => x / 2) hmap hinj

def H_odd (k0 : Nat) : ℝ := ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (1 : ℝ) / ((2 * j + 1 : Nat) : ℝ)

def opt1Sum (k0 a2 : Nat) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2

def opt2Sum (k0 a2 : Nat) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (k0 - 1)),
    ((2 : ℝ) ^ k0 / ((2 * j + 1 : Nat) : ℝ) + 1) * (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2

theorem H_odd_nonneg (k0 : Nat) : 0 ≤ H_odd k0 := Finset.sum_nonneg (fun _ _ => by positivity)

theorem H_odd_step {k0 : Nat} (hk : 2 ≤ k0) : H_odd (k0 + 1) ≤ H_odd k0 + 5 / 12 := by
  unfold H_odd
  have h1 : 2 ^ ((k0 + 1) - 1) = 2 ^ (k0 - 1) + 2 ^ (k0 - 1) := by
    rw [show (k0 + 1) - 1 = (k0 - 1) + 1 by omega, pow_succ', two_mul]
  rw [h1, Finset.sum_range_add]
  have hsplit : 2 ^ (k0 - 1) = 2 ^ (k0 - 2) + 2 ^ (k0 - 2) := by
    rw [show k0 - 1 = (k0 - 2) + 1 by omega, pow_succ', two_mul]
  have h2sum : ∑ x ∈ Finset.range (2 ^ (k0 - 1)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + x) + 1 : Nat) : ℝ) =
      (∑ x ∈ Finset.range (2 ^ (k0 - 2)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + x) + 1 : Nat) : ℝ)) +
      (∑ x ∈ Finset.range (2 ^ (k0 - 2)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + (2 ^ (k0 - 2) + x)) + 1 : Nat) : ℝ)) := by
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_range_add]
  rw [h2sum]
  have hA : ∑ x ∈ Finset.range (2 ^ (k0 - 2)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + x) + 1 : Nat) : ℝ) ≤ 1 / 4 := by
    have hper : ∀ x ∈ Finset.range (2 ^ (k0 - 2)),
        (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + x) + 1 : Nat) : ℝ) ≤ 1 / (2 : ℝ) ^ k0 := by
      intro x _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hpow : 2 ^ k0 ≤ 2 * (2 ^ (k0 - 1) + x) + 1 := by
        rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
      exact_mod_cast hpow
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp : (2 : ℝ) ^ k0 = 4 * (2 : ℝ) ^ (k0 - 2) := by
      conv_lhs => rw [show k0 = (k0 - 2) + 2 by omega]
      rw [pow_add]; ring
    rw [hp]; field_simp; norm_num
  have hB : ∑ x ∈ Finset.range (2 ^ (k0 - 2)), (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + (2 ^ (k0 - 2) + x)) + 1 : Nat) : ℝ) ≤ 1 / 6 := by
    have hper : ∀ x ∈ Finset.range (2 ^ (k0 - 2)),
        (1 : ℝ) / ((2 * (2 ^ (k0 - 1) + (2 ^ (k0 - 2) + x)) + 1 : Nat) : ℝ) ≤ 1 / (6 * (2 : ℝ) ^ (k0 - 2)) := by
      intro x _
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hpow : 6 * 2 ^ (k0 - 2) ≤ 2 * (2 ^ (k0 - 1) + (2 ^ (k0 - 2) + x)) + 1 := by
        rw [show 2 ^ (k0 - 1) = 2 * 2 ^ (k0 - 2) by rw [← pow_succ', show k0 - 2 + 1 = k0 - 1 by omega]]; omega
      exact_mod_cast hpow
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp; norm_num
  linarith

/-- `(1 + x)(2 - x)^a ≤ 2^a + (2 - 2^a) x` on `[0, 1]` for `a ≥ 4` (chord bound). -/
theorem opt2_chord (a : Nat) (ha : 4 ≤ a) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) * (2 - x) ^ a ≤ (2 : ℝ) ^ a + (2 - (2 : ℝ) ^ a) * x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction d with
  | zero =>
    have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx0 (by linarith)
    have h2 : 0 ≤ x * (1 - x) * x := mul_nonneg h1 hx0
    have h3 : 0 ≤ x * (1 - x) * x * x := mul_nonneg h2 hx0
    norm_num
    nlinarith [h1, h2, h3]
  | succ d ih =>
    have hA : (0 : ℝ) ≤ 2 - x := by linarith
    have hP : (2 : ℝ) ≤ (2 : ℝ) ^ (4 + d) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (4 + d) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) hA
    have hx : 0 ≤ ((2 : ℝ) ^ (4 + d) - 2) * (x * (1 - x)) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (by linarith))
    rw [show 4 + (d + 1) = (4 + d) + 1 by omega, pow_succ, pow_succ]
    nlinarith [h1, hx]

/-- Tighter `opt2Sum` bound: the `2^a2 · 2^k0 / n` singular part plus the chord bound of the rest. -/
theorem opt2Sum_chord (k0 a2 : Nat) (hk : 1 ≤ k0) (ha : 4 ≤ a2) :
    opt2Sum k0 a2 ≤ (2 : ℝ) ^ a2 * (2 : ℝ) ^ k0 * H_odd k0 +
      (2 : ℝ) ^ (k0 - 1) * (2 - (2 : ℝ) ^ a2) := by
  unfold opt2Sum H_odd
  rw [Finset.mul_sum]
  have hc : (2 : ℝ) ^ (k0 - 1) * (2 - (2 : ℝ) ^ a2) =
      ∑ _j ∈ Finset.range (2 ^ (k0 - 1)), (2 - (2 : ℝ) ^ a2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hc, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hjlt := Finset.mem_range.mp hj
  have hK : (0 : ℝ) < (2 : ℝ) ^ k0 := by positivity
  have hn : (0 : ℝ) < ((2 * j + 1 : Nat) : ℝ) := by positivity
  have hle : ((2 * j + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ k0 := by
    have : 2 * j + 1 ≤ 2 ^ k0 := by
      rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]; omega
    exact_mod_cast this
  set n : ℝ := ((2 * j + 1 : Nat) : ℝ)
  set K : ℝ := (2 : ℝ) ^ k0
  set x : ℝ := n / K with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hK).mpr hle
  have hxpos : 0 < x := by positivity
  have hch := opt2_chord a2 ha x hx0 hx1
  have hKn : K / n = 1 / x := by rw [hxdef, one_div_div]
  rw [hKn]
  have e1 : (1 / x + 1) * (2 - x) ^ a2 = ((1 + x) * (2 - x) ^ a2) / x := by field_simp
  have e2 : (2 : ℝ) ^ a2 * (1 / n * K) = (2 : ℝ) ^ a2 / x := by rw [hxdef]; field_simp
  rw [e1, show (2 : ℝ) ^ a2 * K * (1 / n) = (2 : ℝ) ^ a2 * (1 / n * K) by ring, e2]
  rw [div_add' _ _ _ (ne_of_gt hxpos), div_le_div_iff_of_pos_right hxpos]
  linarith

/-- The `H_odd` increment `Σ_{j < 2^(k-1)} 1 / (2 (2^(k-1) + j) + 1)`. -/
noncomputable def DdH (k : Nat) : ℝ := ∑ j ∈ Finset.range (2 ^ (k - 1)), (1 : ℝ) / ((2 * (2 ^ (k - 1) + j) + 1 : Nat) : ℝ)

theorem H_odd_succ_eq (k : Nat) (hk : 1 ≤ k) : H_odd (k + 1) = H_odd k + DdH k := by
  unfold H_odd DdH
  rw [show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ, mul_two, Finset.sum_range_add]

theorem sum_range_two_mul (f : Nat → ℝ) (m : Nat) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem pair_le (m y : ℝ) (hm : 1 ≤ m) (hy : m ≤ y) :
    1 / (4 * y + 1) + 1 / (4 * y + 3) ≤ 1 / (2 * y + 1) + 1 / (32 * m ^ 3) := by
  have hy0 : 0 < y := by linarith
  have e : 1 / (4 * y + 1) + 1 / (4 * y + 3) = 1 / (2 * y + 1) + 1 / ((4 * y + 1) * (4 * y + 3) * (2 * y + 1)) := by
    field_simp; ring
  rw [e]
  have hm3 : 32 * m ^ 3 ≤ (4 * y + 1) * (4 * y + 3) * (2 * y + 1) := by
    have : m ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by linarith) hy 3
    nlinarith [sq_nonneg y, mul_pos hy0 hy0]
  have : 1 / ((4 * y + 1) * (4 * y + 3) * (2 * y + 1)) ≤ 1 / (32 * m ^ 3) :=
    one_div_le_one_div_of_le (by positivity) hm3
  linarith

theorem DdH_succ_le (k : Nat) (hk : 1 ≤ k) : DdH (k + 1) ≤ DdH k + 1 / (8 * 4 ^ k) := by
  unfold DdH
  set m := 2 ^ (k - 1) with hmdef
  have hm1 : 1 ≤ m := Nat.one_le_two_pow
  have hkm : 2 ^ ((k + 1) - 1) = 2 * m := by
    rw [hmdef, show (k + 1) - 1 = (k - 1) + 1 by omega, pow_succ]; ring
  rw [hkm, sum_range_two_mul]
  have hper : ∀ i ∈ Finset.range m,
      (1 : ℝ) / ((2 * (2 * m + 2 * i) + 1 : Nat) : ℝ) + 1 / ((2 * (2 * m + (2 * i + 1)) + 1 : Nat) : ℝ) ≤
        1 / ((2 * (m + i) + 1 : Nat) : ℝ) + 1 / (32 * (m : ℝ) ^ 3) := by
    intro i _
    have := pair_le (m : ℝ) ((m : ℝ) + i) (by exact_mod_cast hm1) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    push_cast
    convert this using 2 <;> ring
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply add_le_add le_rfl
  have h4 : (4 : ℝ) ^ k = 4 * (m : ℝ) ^ 2 := by
    rw [hmdef]; push_cast
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [show (2 : ℝ) ^ 2 * (2 : ℝ) ^ ((k - 1) * 2) = 2 ^ (2 + (k - 1) * 2) by rw [pow_add]]
    congr 1; omega
  rw [h4]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  field_simp
  ring_nf
  nlinarith [hmpos]

theorem DdH_le (d : Nat) : DdH (8 + d) ≤ DdH 8 + 1 / (6 * 4 ^ 8) - 1 / (6 * 4 ^ (8 + d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := DdH_succ_le (8 + d) (by omega)
    rw [show 8 + (d + 1) = 8 + d + 1 by omega]
    have e : (1 : ℝ) / (6 * 4 ^ (8 + d + 1)) = 1 / (6 * 4 ^ (8 + d)) - 1 / (8 * 4 ^ (8 + d)) := by
      rw [pow_succ]; field_simp; ring
    rw [e]; linarith

theorem H_odd_ge8_c (c : ℝ) (hc : DdH 8 + 1 / (6 * 4 ^ 8) ≤ c) (k0 : Nat) (hk : 8 ≤ k0) :
    H_odd k0 ≤ H_odd 8 + ((k0 - 8 : Nat) : ℝ) * c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 8 + d - 8 = d by omega] at ih
    rw [show 8 + (d + 1) - 8 = d + 1 by omega, show 8 + (d + 1) = 8 + d + 1 by omega,
      H_odd_succ_eq _ (by omega)]
    have h1 := DdH_le d
    have h2 : (0 : ℝ) ≤ 1 / (6 * 4 ^ (8 + d)) := by positivity
    push_cast; linarith



theorem opt1Sum_ge3 (k0 a2 : Nat) (hk : 3 ≤ k0) :
    opt1Sum k0 a2 ≤ (2 : ℝ) ^ (k0 - 3) * ((2 : ℝ) ^ a2 + (7 / 4 : ℝ) ^ a2 + (3 / 2 : ℝ) ^ a2 + (5 / 4 : ℝ) ^ a2) := by
  unfold opt1Sum
  set q := 2 ^ (k0 - 3)
  have hlen : 2 ^ (k0 - 1) = q + q + q + q := by
    dsimp [q]; rw [show k0 - 1 = (k0 - 3) + 2 by omega, pow_add]; ring
  rw [hlen, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h2k : (2 : ℝ) ^ k0 = 8 * (q : ℝ) := by
    dsimp [q]; rw [show k0 = (k0 - 3) + 3 by omega, pow_add]; push_cast; ring
  have hq_nat : 0 < q := Nat.two_pow_pos _
  have hqpos : (0 : ℝ) < (q : ℝ) := by dsimp [q]; positivity
  have hblk (off : Nat) (hoff : off + q ≤ 2 ^ (k0 - 1)) (B : ℝ)
      (hbound : ∀ x < q, 2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ B) :
      ∑ x ∈ Finset.range q, (2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2 ≤ (q : ℝ) * B ^ a2 := by
    refine (Finset.sum_le_sum (fun x hx => ?_)).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hxlt := Finset.mem_range.mp hx
    have hnn : 0 ≤ 2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 := by
      have hlt : 2 * (off + x) + 1 ≤ 2 ^ k0 := by
        rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
      have hdiv : ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
      linarith
    exact pow_le_pow_left₀ hnn (hbound x hxlt) a2
  have hb0 := hblk 0 (by omega) 2 (fun x _ => by
    have : (0 : ℝ) ≤ ((2 * (0 + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 := by positivity
    linarith)
  have hb1 := hblk q (by omega) (7 / 4) (fun x _ => by
    rw [h2k]
    have h1 : (2 * (q : ℝ)) ≤ ((2 * (q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (1 / 4 : ℝ) ≤ ((2 * (q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have hb2 := hblk (q + q) (by omega) (3 / 2) (fun x _ => by
    rw [h2k]
    have h1 : (4 * (q : ℝ)) ≤ ((2 * (q + q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (1 / 2 : ℝ) ≤ ((2 * (q + q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have hb3 := hblk (q + q + q) (by omega) (5 / 4) (fun x _ => by
    rw [h2k]
    have h1 : (6 * (q : ℝ)) ≤ ((2 * (q + q + q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (3 / 4 : ℝ) ≤ ((2 * (q + q + q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have h0' : ∑ x ∈ Finset.range q, (2 - ((2 * x + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) ^ a2 ≤ (q : ℝ) * (2 : ℝ) ^ a2 := by
    simpa only [Nat.zero_add] using hb0
  have hqR : (q : ℝ) = (2 : ℝ) ^ (k0 - 3) := by dsimp [q]; norm_cast
  rw [← hqR]; linarith

def opt1SumHalf (k0 twoA : Nat) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (k0 - 1)), powHalf (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) twoA

def opt2SumHalf (k0 twoA : Nat) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ (k0 - 1)),
    ((2 : ℝ) ^ k0 / ((2 * j + 1 : Nat) : ℝ) + 1) * powHalf (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) twoA

theorem opt1SumHalf_even (k0 a2 : Nat) : opt1SumHalf k0 (2 * a2) = opt1Sum k0 a2 := by
  unfold opt1SumHalf opt1Sum; apply Finset.sum_congr rfl; intro _ _; exact powHalf_even _ _

theorem opt2SumHalf_even (k0 a2 : Nat) : opt2SumHalf k0 (2 * a2) = opt2Sum k0 a2 := by
  unfold opt2SumHalf opt2Sum; apply Finset.sum_congr rfl; intro _ _; rw [powHalf_even]

theorem opt2_chord_7 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) * powHalf (2 - x) 7 ≤ 8 * Real.sqrt 2 * (1 - 3 / 4 * x) := by
  have hsq : ((1 + x) * powHalf (2 - x) 7) ^ 2 ≤ (8 * Real.sqrt 2 * (1 - 3 / 4 * x)) ^ 2 := by
    rw [mul_pow, powHalf_sq (by linarith), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have hid : 64 * 2 * (1 - 3 / 4 * x) ^ 2 - (1 + x) ^ 2 * (2 - x) ^ 7 =
        x ^ 2 * (168 * (1 - x) ^ 7 + 840 * x * (1 - x) ^ 6 + 1680 * x ^ 2 * (1 - x) ^ 5 +
          1764 * x ^ 3 * (1 - x) ^ 4 + 1050 * x ^ 4 * (1 - x) ^ 3 + 351 * x ^ 5 * (1 - x) ^ 2 +
          60 * x ^ 6 * (1 - x) + 4 * x ^ 7) := by ring
    have h1x : 0 ≤ 1 - x := by linarith
    have hnn : 0 ≤ 64 * 2 * (1 - 3 / 4 * x) ^ 2 - (1 + x) ^ 2 * (2 - x) ^ 7 := by rw [hid]; positivity
    linarith
  have h1 : 0 ≤ 1 - 3 / 4 * x := by linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) h1)

theorem opt2SumHalf_tangent_7 (k0 : Nat) (hk : 1 ≤ k0) :
    opt2SumHalf k0 7 ≤ 8 * Real.sqrt 2 * (2 : ℝ) ^ k0 * (H_odd k0 - 3 / 8) := by
  unfold opt2SumHalf H_odd
  have hrew : 8 * Real.sqrt 2 * (2 : ℝ) ^ k0 * ((∑ j ∈ Finset.range (2 ^ (k0 - 1)), (1 : ℝ) / ((2 * j + 1 : Nat) : ℝ)) - 3 / 8) =
      ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (8 * Real.sqrt 2 * (2 : ℝ) ^ k0 * (1 / ((2 * j + 1 : Nat) : ℝ)) + (-6 * Real.sqrt 2)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2k : (2 : ℝ) ^ k0 = 2 * ((2 ^ (k0 - 1) : Nat) : ℝ) := by
      push_cast; rw [← pow_succ', Nat.sub_add_cancel hk]
    rw [h2k]; ring
  rw [hrew]
  apply Finset.sum_le_sum; intro j hj
  have hjlt := Finset.mem_range.mp hj
  have hK : (0 : ℝ) < (2 : ℝ) ^ k0 := by positivity
  have hn : (0 : ℝ) < ((2 * j + 1 : Nat) : ℝ) := by positivity
  have hle : ((2 * j + 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ k0 := by
    have : 2 * j + 1 ≤ 2 ^ k0 := by rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]; omega
    exact_mod_cast this
  set n : ℝ := ((2 * j + 1 : Nat) : ℝ); set K : ℝ := (2 : ℝ) ^ k0; set x : ℝ := n / K with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hK).mpr hle
  have hxpos : 0 < x := by positivity
  have hch := opt2_chord_7 x hx0 hx1
  have hKn : K / n = 1 / x := by rw [hxdef, one_div_div]
  rw [hKn]
  have e1 : (1 / x + 1) * powHalf (2 - x) 7 = ((1 + x) * powHalf (2 - x) 7) / x := by field_simp
  have e2 : 8 * Real.sqrt 2 * K * (1 / n) = 8 * Real.sqrt 2 / x := by rw [hxdef]; field_simp
  rw [e1, e2, div_add' _ _ _ (ne_of_gt hxpos), div_le_div_iff_of_pos_right hxpos]
  linarith

theorem opt1SumHalf_ge3 (k0 twoA : Nat) (hk : 3 ≤ k0) :
    opt1SumHalf k0 twoA ≤ (2 : ℝ) ^ (k0 - 3) * (powHalf 2 twoA + powHalf (7 / 4) twoA + powHalf (3 / 2) twoA + powHalf (5 / 4) twoA) := by
  unfold opt1SumHalf
  set q := 2 ^ (k0 - 3)
  have hlen : 2 ^ (k0 - 1) = q + q + q + q := by dsimp [q]; rw [show k0 - 1 = (k0 - 3) + 2 by omega, pow_add]; ring
  rw [hlen, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h2k : (2 : ℝ) ^ k0 = 8 * (q : ℝ) := by dsimp [q]; rw [show k0 = (k0 - 3) + 3 by omega, pow_add]; push_cast; ring
  have hqpos : (0 : ℝ) < (q : ℝ) := by dsimp [q]; positivity
  have hblk (off : Nat) (hoff : off + q ≤ 2 ^ (k0 - 1)) (B : ℝ)
      (hbound : ∀ x < q, 2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ B) :
      ∑ x ∈ Finset.range q, powHalf (2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) twoA ≤ (q : ℝ) * powHalf B twoA := by
    refine (Finset.sum_le_sum (fun x hx => ?_)).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hxlt := Finset.mem_range.mp hx
    have hnn : 0 ≤ 2 - ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 := by
      have hlt : 2 * (off + x) + 1 ≤ 2 ^ k0 := by
        rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
      have hdiv : ((2 * (off + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
      linarith
    exact powHalf_mono hnn (hbound x hxlt) twoA
  have hb0 := hblk 0 (by rw [hlen]; generalize q = m; omega) 2 (fun x _ => by
    have hnn0 : (0 : ℝ) ≤ ((2 * (0 + x) + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 := by positivity
    linarith)
  have hb1 := hblk q (by rw [hlen]; generalize q = m; omega) (7 / 4) (fun x _ => by
    rw [h2k]; have h1 : (2 * (q : ℝ)) ≤ ((2 * (q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (1 / 4 : ℝ) ≤ ((2 * (q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have hb2 := hblk (q + q) (by rw [hlen]; generalize q = m; omega) (3 / 2) (fun x _ => by
    rw [h2k]; have h1 : (4 * (q : ℝ)) ≤ ((2 * (q + q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (1 / 2 : ℝ) ≤ ((2 * (q + q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have hb3 := hblk (q + q + q) (by rw [hlen]) (5 / 4) (fun x _ => by
    rw [h2k]; have h1 : (6 * (q : ℝ)) ≤ ((2 * (q + q + q + x) + 1 : Nat) : ℝ) := by push_cast; linarith
    have h2 : (3 / 4 : ℝ) ≤ ((2 * (q + q + q + x) + 1 : Nat) : ℝ) / (8 * (q : ℝ)) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith)
  have h0' : ∑ x ∈ Finset.range q, powHalf (2 - ((2 * x + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) twoA ≤ (q : ℝ) * powHalf 2 twoA := by
    simpa only [Nat.zero_add] using hb0
  have hqR : (q : ℝ) = (2 : ℝ) ^ (k0 - 3) := by dsimp [q]; norm_cast
  rw [← hqR]; linarith

theorem badS_k0_opt1_gen (F1 : FwdSpec) (B2 : BackSpec) (S_step k0 m e : Nat) (wb : Bool)
    (hS_le : S_step ≤ 512) (hk0 : 1 ≤ k0) (ht : 2 * k0 + m ≤ S_step) :
    ((BadS_k0 S_step k0).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (2 : ℝ) ^ (64 * (F1.twoA - 4)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * F1.rho ^ m +
      (1 / B2.K) * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) *
        (if wb then B2.fwd.phi 1 1 * opt1SumHalf k0 B2.fwd.twoA / powHalf (2 : ℝ) (B2.fwd.twoA * k0)
         else B2.fwd.phi 2 1 * B2.fwd.rhoEO ^ (k0 - 1)) * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e +
      (3 / 4 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (2 * k0 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
  set Sk := BadS_k0 S_step k0
  set t : Nat := 2 * k0 + m
  set T0 : ℝ := 1 / (2 : ℝ) ^ e
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    (runF (0, 1) γ).1 * (runF (0, 1) γ).2 ≤ ECDSAAdd.p
  let c3Pred : Nat → Prop := fun x =>
    ∀ L, S_step + 1 ≤ L → L ≤ 512 →
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ →
      T0 * B2.qL ^ (L - (S_step + 1)) <
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)
  set S1 := Sk.filter c1Pred
  set S2 := Sk.filter (fun x => ¬ c1Pred x ∧ ¬ c3Pred x)
  set S3 := Sk.filter (fun x => ¬ c1Pred x ∧ c3Pred x)
  have hsplit : (Sk.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have hsub : Sk ⊆ S1 ∪ (S2 ∪ S3) := by
      intro x hx
      by_cases h1 : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · by_cases h3 : c3Pred x
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le S2 S3
    have hnat : Sk.card ≤ S1.card + S2.card + S3.card := by omega
    exact_mod_cast hnat
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤
          (2 - ((runF (2, 1) (g1 x)).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 ∧
      x % 2 = 0 := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2 hxp
    obtain ⟨hEO, _, _, _, hsumR⟩ := forced_eo0_phase x k0 hk0 hmem.2.1 hmem.2.2 hxp
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := iter_alive_of_u_ne_zero _ ht hbad.2
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_t : traceKinds (SkywalkNat.init x ECDSAAdd.p) t = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m; rw [htr_2k] at h1; exact h1
    have hCpos : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
      rw [htr_t, runF_append, runF_append, hrunF_pref]
      have h1 := runF_pos (g1 x) (by omega : 0 < 2) (by omega : 0 < 1)
      exact (runF_pos (g2 x) h1.1 h1.2).1
    have hCeven : (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 := by
      rw [htr_t, runF_append, runF_append, hrunF_pref, ← runF_append]
      exact (runF_coprime_even_odd (g1 x ++ g2 x) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).2.1
    have hxeven : x % 2 = 0 := by
      have h2dvd : 2 ∣ x := dvd_trans (dvd_pow_self 2 (by omega : k0 ≠ 0)) hmem.2.1
      exact Nat.dvd_iff_mod_eq_zero.mp h2dvd
    exact ⟨hx0, hxp, hu_t, htr_t, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩,
      mem_pathsOf_all (traceKinds_length _ _), hsumR, hCpos, hCeven, hxeven⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2.1, rfl⟩⟩
  -- S1
  have hS1 : (S1.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ (64 * (F1.twoA - 4)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * F1.rho ^ m) := by
    have hfib := card_le_list_sum_fiber S1 pairList (fun x => (g1 x, g2 x)) (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
    have hper : ∀ p12 ∈ pairList,
        ((S1.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * (F1.twoA - 4)) *
            F1.phi (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 := by
      rintro ⟨γ1, γ2⟩ _
      set F := S1.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hpos := runF_pos γ2 hpos1.1 hpos1.2
      set C := (runF (runF (2, 1) γ1) γ2).1; set D := (runF (runF (2, 1) γ1) γ2).2
      have hC_R : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_S1 := (Finset.mem_filter.mp hx0).1
        have hx0_Sk := (Finset.mem_filter.mp hx0_S1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0_S1).2
        have hp0 := (Finset.mem_filter.mp hx0).2
        have htr0 := (hx_facts x0 hx0_Sk).2.2.2.1
        rw [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at htr0
        have hF_eq : runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by rw [runF_append, runF_append, hrunF_pref]
        have hCD_le : C * D ≤ ECDSAAdd.p := by dsimp only [c1Pred] at hc1_0; rwa [htr0, hF_eq] at hc1_0
        have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        rw [runF_append] at hcop
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          t (pref ++ γ1 ++ γ2)
          (fun x hx => by
            have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
            exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
          (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / (C * D) + 1 : Nat) : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((C : ℝ) * D) := by
          have h1 : ((ECDSAAdd.p / (C * D) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((C : ℝ) * D) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := C * D))
          have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((C : ℝ) * D) := (one_le_div (by positivity)).mpr (by exact_mod_cast hCD_le)
          have h3 : (ECDSAAdd.p : ℝ) / ((C : ℝ) * D) ≤ (2 : ℝ) ^ 256 / ((C : ℝ) * D) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          push_cast; linarith [show (2 : ℝ) ^ 256 / ((C : ℝ) * D) + (2 : ℝ) ^ 256 / ((C : ℝ) * D) = 2 * (2 : ℝ) ^ 256 / ((C : ℝ) * D) by ring]
        have hq4M : ((2 : ℝ) ^ 256) ^ (F1.twoA - 4) ≤ ((2 : ℝ) ^ (64 * (F1.twoA - 4))) ^ 4 := by
          rw [← pow_mul, ← pow_mul]; apply le_of_eq; congr 1; omega
        have hinv := F1.hinv _ _ ((2 : ℝ) ^ 256) ((2 : ℝ) ^ (64 * (F1.twoA - 4))) hC_R hD_R (by positivity) (by positivity)
          (by exact_mod_cast hCD_le.trans p_lt_256.le) hq4M
        have hcardR : (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((C : ℝ) * D) := (Nat.cast_le.mpr hcF).trans hdiv
        calc (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 * (1 / ((C : ℝ) * D)) := by linarith [show 2 * (2 : ℝ) ^ 256 / ((C : ℝ) * D) = 2 * (2 : ℝ) ^ 256 * (1 / ((C : ℝ) * D)) by ring]
          _ ≤ 2 * (2 : ℝ) ^ 256 * (((2 : ℝ) ^ (64 * (F1.twoA - 4)) / 2) * F1.phi C D) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi C D := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := F1.hpos _ _ hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
    have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
        (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
          (fun p12 => F1.phi (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2)).sum ≤
        F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * F1.rho ^ m := fun γ1 _ => by
      simp only [List.map_map, Function.comp_def]
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      simpa only [Prod.mk.eta] using sum_pathsAll_F F1.phi F1.rho F1.hrho_nn F1.hcontract m (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 hpos1.1 hpos1.2
    have h2 := list_sum_map_le _ _ _ hinner
    have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * F1.rho ^ m)).sum =
        F1.rho ^ m * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => F1.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
      rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
    rw [hpull] at h2
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine h4.trans_eq ?_; ring
  -- S2
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((1 / B2.K) * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) *
        (if wb then B2.fwd.phi 1 1 * opt1SumHalf k0 B2.fwd.twoA / powHalf (2 : ℝ) (B2.fwd.twoA * k0)
         else B2.fwd.phi 2 1 * B2.fwd.rhoEO ^ (k0 - 1)) * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e) := by
    let SL2 : Nat → Finset Nat := fun j =>
      S2.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ T0 * B2.qL ^ j)
    have hcov2 : S2 ⊆ (Finset.range (512 - S_step)).biUnion SL2 := by
      intro x hx
      have hnc3 : ¬ c3Pred x := (Finset.mem_filter.mp hx).2.2
      dsimp only [c3Pred] at hnc3; push_neg at hnc3
      obtain ⟨L, hL1, hL2, hterm, hle⟩ := hnc3
      exact Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hx, by rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega], hle⟩⟩
    have hsum2 : (S2.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL2 j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    set pref2 : ℝ := if wb then B2.fwd.phi 1 1 * opt1SumHalf k0 B2.fwd.twoA / powHalf (2 : ℝ) (B2.fwd.twoA * k0)
                     else B2.fwd.phi 2 1 * B2.fwd.rhoEO ^ (k0 - 1)
    have hper_j : ∀ j ∈ Finset.range (512 - S_step),
        ((SL2 j).card : ℝ) ≤ (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * (T0 * B2.qL ^ j) * (pref2 * B2.fwd.rho ^ m) := by
      intro j _
      have hfib := card_le_list_sum_fiber (SL2 j) pairList (fun x => (g1 x, g2 x))
        (fun x hx => hpair_mem x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      cases wb with
      | false =>
        have hper_p : ∀ p12 ∈ pairList,
            (((SL2 j).filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
              (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * (T0 * B2.qL ^ j) *
                B2.fwd.phi (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 := by
          rintro ⟨γ1, γ2⟩ _
          set F := (SL2 j).filter (fun x => (g1 x, g2 x) = (γ1, γ2))
          have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
          have hpos := runF_pos γ2 hpos1.1 hpos1.2
          set C := (runF (runF (2, 1) γ1) γ2).1; set D := (runF (runF (2, 1) γ1) γ2).2
          have hC_R : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hpos.1
          have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hpos.2
          by_cases hne : F.Nonempty
          · obtain ⟨x0, hx0⟩ := hne
            have hx0_SL2 := (Finset.mem_filter.mp hx0).1
            have hx0_S2 := (Finset.mem_filter.mp hx0_SL2).1
            have hx0_Sk := (Finset.mem_filter.mp hx0_S2).1
            have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0_S2).2.1
            have hpsi_le := (Finset.mem_filter.mp hx0_SL2).2.2
            have hp0 := (Finset.mem_filter.mp hx0).2
            have hf0 := hx_facts x0 hx0_Sk
            have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = pref ++ γ1 ++ γ2 := by
              rw [hf0.2.2.2.1, (Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2]
            have hF_eq : runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by rw [runF_append, runF_append, hrunF_pref]
            have hCD_gt : ECDSAAdd.p < C * D := by dsimp only [c1Pred] at hnc1; rw [htr0, hF_eq] at hnc1; change ¬ C * D ≤ ECDSAAdd.p at hnc1; omega
            have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
            rw [runF_append] at hcop
            have hcF := forward_prefix_fiber_card F
              (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1; ⟨hf.1, hf.2.1⟩)
              t (pref ++ γ1 ++ γ2)
              (fun x hx => by
                have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
                have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
                exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
              (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
            rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
            have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
            have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
              (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf0.2.2.1))
            rw [htr0] at hB0
            have hdot0 := runF_runB_dot (pref ++ γ1 ++ γ2) 0 1
              (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
            rw [hB0, hF_eq] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
            have hcoup := B2.hcoup _ _ _ _ hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval0.1)
            have hlinR : (C : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                (D : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
              exact_mod_cast hdot0.le.trans p_lt_256.le
            have hpowa : powHalf ((C : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                (D : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) B2.fwd.twoA ≤
                (2 : ℝ) ^ (128 * B2.fwd.twoA) := by
              rw [← powHalf_two_256 B2.fwd.twoA]; exact powHalf_mono (by positivity) hlinR B2.fwd.twoA
            have hphiF_pos := B2.fwd.hpos _ _ hC_R hD_R; have hqpos := B2.hqL_pos; have hKpos := B2.hK_pos
            have h1 := hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le) hpowa (powHalf_nonneg (by positivity) _) (by positivity))
            have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
            rw [one_div_mul_cancel hKpos.ne'] at h2
            exact hcard1.trans (h2.trans_eq (by ring))
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
            have := B2.fwd.hpos _ _ hC_R hD_R; have := B2.hK_pos; have := B2.hqL_pos; positivity
        have h1 := hfib.trans (list_sum_map_le _ _ _ hper_p)
        rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
        have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
            (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
              (fun p12 => B2.fwd.phi (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2)).sum ≤
            B2.fwd.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * B2.fwd.rho ^ m := fun γ1 _ => by
          simp only [List.map_map, Function.comp_def]
          have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
          simpa only [Prod.mk.eta] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 hpos1.1 hpos1.2
        have h2 := list_sum_map_le _ _ _ hinner
        have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => B2.fwd.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * B2.fwd.rho ^ m)).sum =
            B2.fwd.rho ^ m * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => B2.fwd.phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
          rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
        rw [hpull] at h2
        have h3 := h2.trans (mul_le_mul_of_nonneg_left (sum_pathsEO0_F B2.fwd.phi B2.fwd.rhoEO B2.fwd.hrhoEO_nn B2.fwd.heo0 (k0 - 1) 2 1 (by omega) (by omega)) (pow_nonneg B2.fwd.hrho_nn m))
        have := B2.hK_pos; have := B2.hqL_pos
        refine (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq ?_
        simp only [pref2, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]; ring
      | true =>
        have hper_p : ∀ p12 ∈ pairList,
            (((SL2 j).filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
              ((1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) / powHalf (2 : ℝ) (B2.fwd.twoA * k0) * (T0 * B2.qL ^ j)) *
                (powHalf (2 - ((runF (2, 1) p12.1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA *
                  B2.fwd.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2) := by
          rintro ⟨γ1, γ2⟩ hp12
          set F := (SL2 j).filter (fun x => (g1 x, g2 x) = (γ1, γ2))
          have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
          have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
          have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
          have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := by
            obtain ⟨γ1', h1', h2'⟩ := List.mem_flatMap.mp hp12
            obtain ⟨_, _, heq⟩ := List.mem_map.mp h2'; rwa [(Prod.mk.inj heq).1.symm]
          have hD0_le : (runF (2, 1) γ1).2 < 2 ^ k0 := by
            have hlen1 := (mem_pathsOf.mp hγ1_mem).1; have hEO1 := (mem_pathsOf.mp hγ1_mem).2
            have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
                (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
              intro l hl
              induction l using List.reverseRecOn with
              | nil => simp [runF]
              | append_singleton l k ih =>
                obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
                have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
                rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
                simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
            have h := (hind γ1 hEO1).2; rwa [hlen1, Nat.sub_add_cancel hk0] at h
          have h2sub_nn : 0 ≤ 2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 := by
            have : ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD0_le.le)
            linarith
          by_cases hne : F.Nonempty
          · obtain ⟨x0, hx0⟩ := hne
            have hx0_SL2 := (Finset.mem_filter.mp hx0).1
            have hx0_S2 := (Finset.mem_filter.mp hx0_SL2).1
            have hx0_Sk := (Finset.mem_filter.mp hx0_S2).1
            have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0_S2).2.1
            have hpsi_le := (Finset.mem_filter.mp hx0_SL2).2.2
            have hp0 := (Finset.mem_filter.mp hx0).2
            have hf0 := hx_facts x0 hx0_Sk
            have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = pref ++ γ1 ++ γ2 := by
              rw [hf0.2.2.2.1, (Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2]
            have hF_eq : runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by rw [runF_append, runF_append, hrunF_pref]
            have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
            have hpos := runF_pos γ2 hpos1.1 hpos1.2
            have hCD_gt : ECDSAAdd.p < (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 := by
              dsimp only [c1Pred] at hnc1; rw [htr0, hF_eq] at hnc1; omega
            have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
            rw [runF_append] at hcop
            have hcF := forward_prefix_fiber_card F
              (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1; ⟨hf.1, hf.2.1⟩)
              t (pref ++ γ1 ++ γ2)
              (fun x hx => by
                have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
                have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
                exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
              (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
            rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
            have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
            have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
            have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m hval2.1 hval2.2.1
              (fun i hi => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show i + 2 * k0 ≤ t by omega) (Nat.ne_of_gt hf0.2.2.1))
            have htr_g2 : traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m = γ2 := (Prod.mk.inj hp0).2
            rw [htr_g2, ← Function.iterate_add_apply, show m + 2 * k0 = t by omega] at hB2
            have hdot' := runF_runB_dot γ2 1 1 (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
            rw [hB2] at hdot'; simp only [one_mul] at hdot'
            have hlinR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤
                (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
              have heqR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                  ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) =
                  ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                  ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast hdot'
              rw [heqR, ← (Prod.mk.inj hp0).1]; exact hf0.2.2.2.2.2.2.1
            have hcoup := B2.hcoup _ _ _ _ hC'_R hD'_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval_t.1)
            have hphiF_pos := B2.fwd.hpos _ _ hC'_R hD'_R; have hqpos := B2.hqL_pos; have hKpos := B2.hK_pos
            have h1 := hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le)
              (powHalf_mono (by positivity) hlinR B2.fwd.twoA) (powHalf_nonneg (by positivity) _) (by positivity))
            have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
            rw [one_div_mul_cancel hKpos.ne'] at h2
            refine hcard1.trans (h2.trans_eq ?_)
            rw [powHalf_div (by positivity) (by positivity), powHalf_mul h2sub_nn (by positivity),
              powHalf_two_256, powHalf_two_pow_k]
            ring
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
            have := B2.fwd.hpos _ _ hC'_R hD'_R; have := B2.hK_pos; have := B2.hqL_pos
            have := powHalf_nonneg h2sub_nn B2.fwd.twoA
            have := powHalf_pos (show (0 : ℝ) < 2 by norm_num) (B2.fwd.twoA * k0); positivity
        have h1 := hfib.trans (list_sum_map_le _ _ _ hper_p)
        rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
        have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
            (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
              (fun p12 => powHalf (2 - ((runF (2, 1) p12.1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA *
                B2.fwd.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2)).sum ≤
            powHalf (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) := fun γ1 hγ1 => by
          simp only [List.map_map, Function.comp_def]; rw [list_sum_mul_left]
          have hlen1 := (mem_pathsOf.mp hγ1).1; have hEO1 := (mem_pathsOf.mp hγ1).2
          have hD0_le : (runF (2, 1) γ1).2 < 2 ^ k0 := by
            have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
                (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
              intro l hl
              induction l using List.reverseRecOn with
              | nil => simp [runF]
              | append_singleton l k ih =>
                obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
                have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
                rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
                simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
            have h := (hind γ1 hEO1).2; rwa [hlen1, Nat.sub_add_cancel hk0] at h
          have hnn : 0 ≤ 2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 := by
            have : ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD0_le.le); linarith
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Nat.cast_one] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m 1 1 (by omega) (by omega))
            (powHalf_nonneg hnn _)
        have h2 := list_sum_map_le _ _ _ hinner
        have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => powHalf (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m))).sum =
            (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => powHalf (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA)).sum := by
          rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
        rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => powHalf (2 - (d0 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA)] at h2
        have := B2.hK_pos; have := B2.hqL_pos; have := powHalf_pos (show (0 : ℝ) < 2 by norm_num) (B2.fwd.twoA * k0)
        refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
        simp only [pref2, ↓reduceIte, opt1SumHalf]; ring
    have h1 := hsum2.trans (Finset.sum_le_sum hper_j)
    have hfact : ∑ j ∈ Finset.range (512 - S_step),
        (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * (T0 * B2.qL ^ j) * (pref2 * B2.fwd.rho ^ m) =
        ((1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * T0 * (pref2 * B2.fwd.rho ^ m)) *
          ∑ j ∈ Finset.range (512 - S_step), B2.qL ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfact] at h1
    have hpref_nn : 0 ≤ pref2 := by
      dsimp only [pref2]; split_ifs
      · have h11 := (B2.fwd.hpos 1 1 (by norm_num) (by norm_num)).le
        have hph := powHalf_pos (show (0 : ℝ) < 2 by norm_num) (B2.fwd.twoA * k0)
        have hs : 0 ≤ opt1SumHalf k0 B2.fwd.twoA := Finset.sum_nonneg (fun j hj => by
          have hjlt := Finset.mem_range.mp hj
          have hlt : 2 * j + 1 ≤ 2 ^ k0 := by
            rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel hk0]]; omega
          have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
          exact powHalf_nonneg (by linarith) _)
        positivity
      · have h21 := (B2.fwd.hpos 2 1 (by norm_num) (by norm_num)).le
        have heo := pow_nonneg B2.fwd.hrhoEO_nn (k0 - 1); positivity
    have hg := geom_sum_le_inv B2.hqL_pos.le B2.hqL_lt1 (512 - S_step)
    have hrF := pow_nonneg B2.fwd.hrho_nn m; have hK := B2.hK_pos
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine h2.trans_eq ?_
    dsimp only [T0, pref2]
    have hpow : (2 : ℝ) ^ (128 * B2.fwd.twoA) = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) := by
      rw [← pow_add]; congr 1; have := B2.fwd.htwoA; omega
    rw [hpow]; ring
  -- S3: sharp fiber => 3/4
  have hS3 := case3_card_bound_gen B2 S_step hS_le S3 (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) t ht T0 (3 / 4) hT0 (by norm_num)
    ⟨0, fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.2.2⟩
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.1)
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.2.1)
    (fun x hx => by
      have hxSk := (Finset.mem_filter.mp hx).1
      have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2.1
      have hf := hx_facts x hxSk
      set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
      set u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      set v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd
        (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf.2.2.1))
      have hdot := runF_runB_dot γ 0 1 u v; rw [hB] at hdot
      simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
      have hCD_gt : ECDSAAdd.p < (runF (0, 1) γ).1 * (runF (0, 1) γ).2 := by change ¬ (runF (0, 1) γ).1 * (runF (0, 1) γ).2 ≤ ECDSAAdd.p at hnc1; omega
      have h4uv : 4 * (u * v) < ECDSAAdd.p := by
        have h1 : 4 * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) * (u * v) ≤ ECDSAAdd.p * ECDSAAdd.p := by
          have hsq : 4 * ((runF (0, 1) γ).1 * u) * ((runF (0, 1) γ).2 * v) ≤ ((runF (0, 1) γ).1 * u + (runF (0, 1) γ).2 * v) ^ 2 := by
            zify; nlinarith [sq_nonneg (((runF (0, 1) γ).1 * u : ℤ) - ((runF (0, 1) γ).2 * v : ℤ))]
          rw [hdot] at hsq; nlinarith
        nlinarith [p_pos, Nat.mul_pos hf.2.2.1 hval.1]
      have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := mul_pos (Nat.cast_pos.mpr hf.2.2.1) (Nat.cast_pos.mpr hval.1)
      have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / (4 * ((u : ℝ) * (v : ℝ))) := by
        rw [one_le_div (by positivity)]; exact_mod_cast h4uv.le
      have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
      have h3 : (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) ≤ (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) :=
        div_le_div_of_nonneg_right hpR huv_pos.le
      have h4 : (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) = (1 / 2 : ℝ) * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ))) := by ring
      have h5 : (ECDSAAdd.p : ℝ) / (4 * ((u : ℝ) * (v : ℝ))) = (1 / 4 : ℝ) * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ))) := by ring
      linarith [show (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) = (3 / 4 : ℝ) * ((2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ))) by ring])
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have hS3' : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((3 / 4 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (2 * k0 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
    refine hS3.trans_eq ?_; dsimp only [T0, t]; field_simp
  have hadd := add_le_add (add_le_add hS1 hS2) hS3'
  rw [← mul_add, ← mul_add] at hadd
  exact hsplit.trans hadd

theorem badS_k0_opt2_gen (F1 : FwdSpec) (B2 : BackSpec) (S_step k0 m e : Nat)
    (hS_le : S_step ≤ 512) (hk0 : 2 ≤ k0) (ht : 2 * k0 + m ≤ S_step) :
    ((BadS_k0 S_step k0).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (H_odd k0 + 1 / 2) * powQuartHi (F1.twoA - 4) * (2 : ℝ) ^ (64 * (F1.twoA - 4)) / powHalf (2 : ℝ) ((F1.twoA - 2) * k0) *
        F1.phi 1 1 * F1.rho ^ m +
      (1 / B2.K) * opt2SumHalf k0 B2.fwd.twoA * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) / powHalf (2 : ℝ) (B2.fwd.twoA * k0) *
        B2.fwd.phi 1 1 * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e +
      (1 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (2 * k0 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
  set Sk := BadS_k0 S_step k0
  set t : Nat := 2 * k0 + m
  set T0 : ℝ := 1 / (2 : ℝ) ^ e
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  let c1Pred : Nat → Prop := fun x =>
    4 ^ k0 * (runF (1, 1) (g2 x)).1 * (runF (1, 1) (g2 x)).2 ≤ 2 * ECDSAAdd.p
  let c3Pred : Nat → Prop := fun x =>
    ∀ L, S_step + 1 ≤ L → L ≤ 512 →
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ →
      T0 * B2.qL ^ (L - (S_step + 1)) <
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)
  set S1 := Sk.filter c1Pred
  set S2 := Sk.filter (fun x => ¬ c1Pred x ∧ ¬ c3Pred x)
  set S3 := Sk.filter (fun x => ¬ c1Pred x ∧ c3Pred x)
  have hsplit : (Sk.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    have hsub : Sk ⊆ S1 ∪ (S2 ∪ S3) := by
      intro x hx
      by_cases h1 : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
      · by_cases h3 : c3Pred x
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1, h3⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le S2 S3
    have hnat : Sk.card ≤ S1.card + S2.card + S3.card := by omega
    exact_mod_cast hnat
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hEO_props : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      γ1.length = k0 - 1 ∧ (runF (2, 1) γ1).1 = 2 ^ k0 ∧ (runF (2, 1) γ1).2 < 2 ^ k0 := by
    intro γ1 hγ1
    have hlen1 := (mem_pathsOf.mp hγ1).1; have hEO1 := (mem_pathsOf.mp hγ1).2
    have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
        (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => simp [runF]
      | append_singleton l k ih =>
        obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
        have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
        rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
        simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
    have h := hind γ1 hEO1; rw [hlen1, Nat.sub_add_cancel (by omega)] at h; exact ⟨hlen1, h.1, h.2⟩
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
       (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤
          (2 - ((runF (2, 1) (g1 x)).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 ∧
      x % 2 = 0 := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2 hxp
    obtain ⟨hEO, _, _, hnat_lt, hsumR⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2 hxp
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := iter_alive_of_u_ne_zero _ ht hbad.2
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_t : traceKinds (SkywalkNat.init x ECDSAAdd.p) t = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m; rw [htr_2k] at h1; exact h1
    have hCpos : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
      rw [htr_t, runF_append, runF_append, hrunF_pref]
      have h1 := runF_pos (g1 x) (by omega : 0 < 2) (by omega : 0 < 1)
      exact (runF_pos (g2 x) h1.1 h1.2).1
    have hCeven : (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 := by
      rw [htr_t, runF_append, runF_append, hrunF_pref, ← runF_append]
      exact (runF_coprime_even_odd (g1 x ++ g2 x) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).2.1
    have hxeven : x % 2 = 0 := by
      have h2dvd : 2 ∣ x := dvd_trans (dvd_pow_self 2 (by omega : k0 ≠ 0)) hmem.2.1
      exact Nat.dvd_iff_mod_eq_zero.mp h2dvd
    exact ⟨hx0, hxp, hu_t, htr_t, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩,
      mem_pathsOf_all (traceKinds_length _ _), hnat_lt, hsumR, hCpos, hCeven, hxeven⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2.1, rfl⟩⟩
  -- S1
  have hS1 : (S1.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((H_odd k0 + 1 / 2) * powQuartHi (F1.twoA - 4) * (2 : ℝ) ^ (64 * (F1.twoA - 4)) / powHalf (2 : ℝ) ((F1.twoA - 2) * k0) *
        F1.phi 1 1 * F1.rho ^ m) := by
    have hfib := card_le_list_sum_fiber S1 pairList (fun x => (g1 x, g2 x)) (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
    set Mq : ℝ := powQuartHi (F1.twoA - 4) * (2 : ℝ) ^ (64 * (F1.twoA - 4)) / powHalf (2 : ℝ) ((F1.twoA - 4) * k0)
    have hMq_pos : 0 < Mq := by
      dsimp [Mq]; have := powQuartHi_pos (F1.twoA - 4); have := powHalf_pos (show (0 : ℝ) < 2 by norm_num) ((F1.twoA - 4) * k0); positivity
    have hper : ∀ p12 ∈ pairList,
        ((S1.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
          ((2 : ℝ) ^ 256 * Mq) *
            ((1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) p12.1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) *
              F1.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2) := by
      rintro ⟨γ1, γ2⟩ hp12
      set F := S1.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
      have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
      have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
      have hD0_R : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := by exact_mod_cast hpos1.2
      obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
      obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
      have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
      have hγ2_len : γ2.length = m := (mem_pathsOf.mp ((Prod.mk.inj heqp).2 ▸ hγ2'')).1
      obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_S1 := (Finset.mem_filter.mp hx0).1
        have hx0_Sk := (Finset.mem_filter.mp hx0_S1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0_S1).2
        have hp0 := (Finset.mem_filter.mp hx0).2
        have hCD'_le : 4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 ≤ 2 * ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [(Prod.mk.inj hp0).2] at hc1_0
        have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len hγ2_len hC1 hD1_lt
          (fun x hx => by
            have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
            exact ⟨hf.1, hf.2.1, by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1, hf.2.2.2.2.2.2.1⟩)
        have hCD'_R : ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0 := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : (4 : ℝ) ^ k0 * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (ECDSAAdd.p : ℝ) := by exact_mod_cast hCD'_le
          have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
          linarith
        have h1_le : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((4 : ℝ) ^ k0 * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
          rw [one_le_div (by positivity)]
          have h1 : (4 : ℝ) ^ k0 * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (ECDSAAdd.p : ℝ) := by exact_mod_cast hCD'_le
          have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
          linarith
        have hq4M : (2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0) ^ (F1.twoA - 4) ≤ Mq ^ 4 := by
          dsimp only [Mq]
          rw [div_pow, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          have hph4 : (powHalf (2 : ℝ) ((F1.twoA - 4) * k0)) ^ 4 = (4 : ℝ) ^ (k0 * (F1.twoA - 4)) := by
            calc (powHalf (2 : ℝ) ((F1.twoA - 4) * k0)) ^ 4
                = ((powHalf (2 : ℝ) ((F1.twoA - 4) * k0)) ^ 2) ^ 2 := by ring
              _ = ((2 : ℝ) ^ ((F1.twoA - 4) * k0)) ^ 2 := by rw [powHalf_sq (by norm_num)]
              _ = ((2 : ℝ) ^ 2) ^ (k0 * (F1.twoA - 4)) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
              _ = (4 : ℝ) ^ (k0 * (F1.twoA - 4)) := by norm_num
          have h256 : 256 * (F1.twoA - 4) = 64 * (F1.twoA - 4) * 4 := by omega
          rw [hph4, h256]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_powQuartHi_pow4 (F1.twoA - 4)) (by positivity)) (by positivity)
        have hinv := F1.hinv _ _ (2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0) Mq hC'_R hD'_R (by positivity) hMq_pos hCD'_R hq4M
        have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
        have hF1 : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) ≤
            2 * (2 : ℝ) ^ 256 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by
          have h := div_le_div_of_nonneg_right (show 2 * (ECDSAAdd.p : ℝ) ≤ 2 * (2 : ℝ) ^ 256 by linarith)
            (by positivity : 0 ≤ (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))
          exact h.trans_eq (by ring)
        have hF2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0 * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) :=
          h1_le.trans_eq (by ring)
        have hcomb : (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 *
            (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) *
              (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by
          linarith [show 2 * (2 : ℝ) ^ 256 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) +
              2 * (2 : ℝ) ^ 256 / (4 : ℝ) ^ k0 * (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) =
              2 * (2 : ℝ) ^ 256 * (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) *
                (1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) by ring]
        refine hcomb.trans ((mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_); ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := F1.hpos _ _ hC'_R hD'_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
    have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
        (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
          (fun p12 => (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) p12.1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) *
            F1.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2)).sum ≤
        (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) * (F1.phi 1 1 * F1.rho ^ m) := fun γ1 _ => by
      simp only [List.map_map, Function.comp_def]; rw [list_sum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Nat.cast_one] using sum_pathsAll_F F1.phi F1.rho F1.hrho_nn F1.hcontract m 1 1 (by omega) (by omega))
        (by positivity)
    have h2 := list_sum_map_le _ _ _ hinner
    have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0) * (F1.phi 1 1 * F1.rho ^ m))).sum =
        (F1.phi 1 1 * F1.rho ^ m) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => 1 / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) + 1 / (4 : ℝ) ^ k0)).sum := by
      rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
    rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => 1 / ((2 : ℝ) ^ k0 * (d0 : ℝ)) + 1 / (4 : ℝ) ^ k0)] at h2
    have hsumD0 : ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (1 / ((2 : ℝ) ^ k0 * ((2 * j + 1 : Nat) : ℝ)) + 1 / (4 : ℝ) ^ k0) =
        (H_odd k0 + 1 / 2) / (2 : ℝ) ^ k0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hA : ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (1 : ℝ) / ((2 : ℝ) ^ k0 * ((2 * j + 1 : Nat) : ℝ)) = H_odd k0 / (2 : ℝ) ^ k0 := by
        unfold H_odd; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro _ _; ring
      have hB : ((2 ^ (k0 - 1) : Nat) : ℝ) * (1 / (4 : ℝ) ^ k0) = (1 / 2 : ℝ) / (2 : ℝ) ^ k0 := by
        have h4 : (4 : ℝ) ^ k0 = (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 := by rw [← mul_pow]; norm_num
        have h2k : (2 : ℝ) ^ k0 = 2 * ((2 ^ (k0 - 1) : Nat) : ℝ) := by push_cast; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [h4, h2k]; field_simp
      rw [hA, hB]; ring
    rw [hsumD0] at h2
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    dsimp only [Mq]
    have hpk : powHalf (2 : ℝ) ((F1.twoA - 2) * k0) = powHalf (2 : ℝ) ((F1.twoA - 4) * k0) * (2 : ℝ) ^ k0 := by
      have h2k : (2 : ℝ) ^ k0 = powHalf (2 : ℝ) (2 * k0) := (powHalf_even 2 k0).symm
      rw [h2k, ← powHalf_add (by norm_num)]
      congr 1; have := F1.htwoA; zify [show 2 ≤ F1.twoA by omega, show 4 ≤ F1.twoA by omega]; ring
    rw [hpk]; ring
  -- S2
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((1 / B2.K) * opt2SumHalf k0 B2.fwd.twoA * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) / powHalf (2 : ℝ) (B2.fwd.twoA * k0) *
        B2.fwd.phi 1 1 * B2.fwd.rho ^ m / (1 - B2.qL) / (2 : ℝ) ^ e) := by
    let SL2 : Nat → Finset Nat := fun j =>
      S2.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
        ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
        B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ T0 * B2.qL ^ j)
    have hcov2 : S2 ⊆ (Finset.range (512 - S_step)).biUnion SL2 := by
      intro x hx
      have hnc3 : ¬ c3Pred x := (Finset.mem_filter.mp hx).2.2
      dsimp only [c3Pred] at hnc3; push_neg at hnc3
      obtain ⟨L, hL1, hL2, hterm, hle⟩ := hnc3
      exact Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hx, by rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega], hle⟩⟩
    have hsum2 : (S2.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL2 j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have hper_j : ∀ j ∈ Finset.range (512 - S_step),
        ((SL2 j).card : ℝ) ≤ (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) / powHalf (2 : ℝ) (B2.fwd.twoA * k0) *
          (T0 * B2.qL ^ j) * opt2SumHalf k0 B2.fwd.twoA * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) := by
      intro j _
      have hfib := card_le_list_sum_fiber (SL2 j) pairList (fun x => (g1 x, g2 x))
        (fun x hx => hpair_mem x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
      have hper_p : ∀ p12 ∈ pairList,
          (((SL2 j).filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
            ((1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) / powHalf (2 : ℝ) (B2.fwd.twoA * k0) * (T0 * B2.qL ^ j)) *
              (((2 : ℝ) ^ k0 / ((runF (2, 1) p12.1).2 : ℝ) + 1) *
                powHalf (2 - ((runF (2, 1) p12.1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA *
                B2.fwd.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2) := by
        rintro ⟨γ1, γ2⟩ hp12
        set F := (SL2 j).filter (fun x => (g1 x, g2 x) = (γ1, γ2))
        have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
        have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
        have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
        have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
        have hD0_R : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := by exact_mod_cast hpos1.2
        obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
        obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
        have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
        have hγ2_len : γ2.length = m := (mem_pathsOf.mp ((Prod.mk.inj heqp).2 ▸ hγ2'')).1
        obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
        have h2sub_nn : 0 ≤ 2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 := by
          have : ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD1_lt.le)
          linarith
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0_SL2 := (Finset.mem_filter.mp hx0).1
          have hx0_S2 := (Finset.mem_filter.mp hx0_SL2).1
          have hx0_Sk := (Finset.mem_filter.mp hx0_S2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0_S2).2.1
          have hpsi_le := (Finset.mem_filter.mp hx0_SL2).2.2
          have hp0 := (Finset.mem_filter.mp hx0).2
          have hf0 := hx_facts x0 hx0_Sk
          have hCD'_gt : 2 * ECDSAAdd.p < 4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 := by
            dsimp only [c1Pred] at hnc1; rw [(Prod.mk.inj hp0).2] at hnc1; omega
          have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len hγ2_len hC1 hD1_lt
            (fun x hx => by
              have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
              have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
              exact ⟨hf.1, hf.2.1, by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1, hf.2.2.2.2.2.2.1⟩)
          have hF_le : (F.card : ℝ) ≤ (2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) + 1 := by
            have h1 : 2 * (ECDSAAdd.p : ℝ) ≤ (4 : ℝ) ^ k0 * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hCD'_gt.le
            have h2 : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) ≤
                (2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hD0_R]
              have h4 : (4 : ℝ) ^ k0 = (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 := by rw [← mul_pow]; norm_num
              have := mul_le_mul_of_nonneg_right h1 hD0_R.le; rw [h4] at this; linarith
            linarith
          have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
          have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
          have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m hval2.1 hval2.2.1
            (fun i hi => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show i + 2 * k0 ≤ t by omega) (Nat.ne_of_gt hf0.2.2.1))
          have htr_g2 : traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m = γ2 := (Prod.mk.inj hp0).2
          rw [htr_g2, ← Function.iterate_add_apply, show m + 2 * k0 = t by omega] at hB2
          have hdot' := runF_runB_dot γ2 1 1 (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
          rw [hB2] at hdot'; simp only [one_mul] at hdot'
          have hlinR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
              ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤
              (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
            have heqR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) =
                ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
                ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast hdot'
            rw [heqR, ← (Prod.mk.inj hp0).1]; exact hf0.2.2.2.2.2.2.2.1
          have hcoup := B2.hcoup _ _ _ _ hC'_R hD'_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval_t.1)
          have hphiF_pos := B2.fwd.hpos _ _ hC'_R hD'_R; have hqpos := B2.hqL_pos; have hKpos := B2.hK_pos
          have h1 := hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le)
            (powHalf_mono (by positivity) hlinR B2.fwd.twoA) (powHalf_nonneg (by positivity) _) (by positivity))
          have h2 : (1 : ℝ) ≤ (1 / B2.K) * (T0 * B2.qL ^ j) *
              powHalf ((2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0) B2.fwd.twoA *
              B2.fwd.phi (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 := by
            have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
            rw [one_div_mul_cancel hKpos.ne'] at hm; exact hm.trans_eq (by ring)
          have h3 := mul_le_mul hF_le h2 (by norm_num) (by positivity)
          rw [mul_one] at h3
          refine h3.trans_eq ?_
          rw [powHalf_div (by positivity) (by positivity), powHalf_mul h2sub_nn (by positivity),
            powHalf_two_256, powHalf_two_pow_k]
          ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          have := B2.fwd.hpos _ _ hC'_R hD'_R; have := B2.hK_pos; have := B2.hqL_pos
          have := powHalf_nonneg h2sub_nn B2.fwd.twoA; have := powHalf_pos (show (0 : ℝ) < 2 by norm_num) (B2.fwd.twoA * k0); positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper_p)
      rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
      have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
          (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
            (fun p12 => ((2 : ℝ) ^ k0 / ((runF (2, 1) p12.1).2 : ℝ) + 1) *
              powHalf (2 - ((runF (2, 1) p12.1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA *
              B2.fwd.phi (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2)).sum ≤
          (((2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) + 1) *
            powHalf (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA) * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) := fun γ1 hγ1 => by
        simp only [List.map_map, Function.comp_def]; rw [list_sum_mul_left]
        have hD1_lt := (hEO_props γ1 hγ1).2.2
        have hnn : 0 ≤ 2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 := by
          have : ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hD1_lt.le); linarith
        have := powHalf_nonneg hnn B2.fwd.twoA
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Nat.cast_one] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m 1 1 (by omega) (by omega))
          (by positivity)
      have h2 := list_sum_map_le _ _ _ hinner
      have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (((2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) + 1) *
          powHalf (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA) * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m))).sum =
          (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
            ((2 : ℝ) ^ k0 / ((runF (2, 1) γ1).2 : ℝ) + 1) * powHalf (2 - ((runF (2, 1) γ1).2 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA)).sum := by
        rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
      rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => ((2 : ℝ) ^ k0 / (d0 : ℝ) + 1) * powHalf (2 - (d0 : ℝ) / (2 : ℝ) ^ k0) B2.fwd.twoA)] at h2
      have := B2.hK_pos; have := B2.hqL_pos; have := powHalf_pos (show (0 : ℝ) < 2 by norm_num) (B2.fwd.twoA * k0)
      refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
      simp only [opt2SumHalf]; ring
    have h1 := hsum2.trans (Finset.sum_le_sum hper_j)
    have hfact : ∑ j ∈ Finset.range (512 - S_step),
        (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) / powHalf (2 : ℝ) (B2.fwd.twoA * k0) *
          (T0 * B2.qL ^ j) * opt2SumHalf k0 B2.fwd.twoA * (B2.fwd.phi 1 1 * B2.fwd.rho ^ m) =
        ((1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) / powHalf (2 : ℝ) (B2.fwd.twoA * k0) * T0 * opt2SumHalf k0 B2.fwd.twoA *
          (B2.fwd.phi 1 1 * B2.fwd.rho ^ m)) * ∑ j ∈ Finset.range (512 - S_step), B2.qL ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfact] at h1
    have ho2_nn : 0 ≤ opt2SumHalf k0 B2.fwd.twoA := Finset.sum_nonneg (fun j hj => by
      have hjlt := Finset.mem_range.mp hj
      have hlt : 2 * j + 1 ≤ 2 ^ k0 := by
        rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
      have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
      exact mul_nonneg (by positivity) (powHalf_nonneg (by linarith) _))
    have hg := geom_sum_le_inv B2.hqL_pos.le B2.hqL_lt1 (512 - S_step)
    have hphi11 := (B2.fwd.hpos 1 1 (by norm_num) (by norm_num)).le
    have hrF := pow_nonneg B2.fwd.hrho_nn m; have hK := B2.hK_pos
    have hph := powHalf_pos (show (0 : ℝ) < 2 by norm_num) (B2.fwd.twoA * k0)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    refine h2.trans_eq ?_
    dsimp only [T0]
    have hpow : (2 : ℝ) ^ (128 * B2.fwd.twoA) = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) := by
      rw [← pow_add]; congr 1; have := B2.fwd.htwoA; omega
    rw [hpow]; ring
  -- S3: sharp fiber (p/(2*u*v) + 1) + 2*u*v < p => 1 * 2^256 / (u*v)!
  have hS3 := case3_card_bound_gen B2 S_step hS_le S3 (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _)) t ht T0 1 hT0 (by norm_num)
    ⟨0, fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.2.2.2⟩
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.2.1)
    (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.2.2.1)
    (fun x hx => by
      have hxSk := (Finset.mem_filter.mp hx).1
      have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2.1
      have hf := hx_facts x hxSk
      set γ2 := g2 x
      set u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      set v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m hval2.1 hval2.2.1
        (fun i hi => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show i + 2 * k0 ≤ t by omega) (Nat.ne_of_gt hf.2.2.1))
      rw [← Function.iterate_add_apply, show m + 2 * k0 = t by omega] at hB2
      have hdot' := runF_runB_dot γ2 1 1 u v; rw [hB2] at hdot'; simp only [one_mul] at hdot'
      have hCD'_gt : 2 * ECDSAAdd.p < 4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 := by change ¬ 4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 ≤ 2 * ECDSAAdd.p at hnc1; omega
      have hsum_lt := hf.2.2.2.2.2.2.1
      have h2uv : 2 * (u * v) < ECDSAAdd.p := by
        have h4 : 4 ^ k0 = 2 ^ k0 * 2 ^ k0 := by rw [← mul_pow]; rfl
        have hsq : 4 * ((runF (1, 1) γ2).1 * u) * ((runF (1, 1) γ2).2 * v) ≤
            ((runF (1, 1) γ2).1 * u + (runF (1, 1) γ2).2 * v) ^ 2 := by
          zify; nlinarith [sq_nonneg (((runF (1, 1) γ2).1 * u : ℤ) - ((runF (1, 1) γ2).2 * v : ℤ))]
        rw [hdot'] at hsq
        have hmul : 4 * (4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2) * (u * v) < 4 * ECDSAAdd.p * ECDSAAdd.p := by
          have hlt2 : (((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
              (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0) ^ 2 < (2 * ECDSAAdd.p) ^ 2 :=
            Nat.pow_lt_pow_left hsum_lt (by decide)
          have h1 : 4 * (4 ^ k0 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2) * (u * v) =
              (4 * ((runF (1, 1) γ2).1 * u) * ((runF (1, 1) γ2).2 * v)) * (2 ^ k0 * 2 ^ k0) := by rw [h4]; ring
          have h2 : (((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
              (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0) ^ 2 =
              ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
                (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 * (2 ^ k0 * 2 ^ k0) := by ring
          have hm1 := Nat.mul_le_mul_right (2 ^ k0 * 2 ^ k0) hsq
          nlinarith
        nlinarith [p_pos, Nat.mul_pos hf.2.2.1 hval_t.1]
      have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := mul_pos (Nat.cast_pos.mpr hf.2.2.1) (Nat.cast_pos.mpr hval_t.1)
      have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) := by
        rw [one_le_div (by positivity)]; exact_mod_cast h2uv.le
      have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
      have h3 : (ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ)) ≤ (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) :=
        div_le_div_of_nonneg_right hpR huv_pos.le
      have h4 : (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) = (1 / 2 : ℝ) * ((ECDSAAdd.p : ℝ) / ((u : ℝ) * (v : ℝ))) := by ring
      linarith [show (1 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) = (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) by ring])
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
  have hS3' : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((1 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (2 * k0 + m)) / (1 - B2.rhoB / B2.qL) * (2 : ℝ) ^ e) := by
    refine hS3.trans_eq ?_; dsimp only [T0, t]; field_simp
  have hadd := add_le_add (add_le_add hS1 hS2) hS3'
  rw [← mul_add, ← mul_add] at hadd
  exact hsplit.trans hadd

/-! ### 8. Tight `BadDrop` bound (`129/128` factor for `i + d ≤ 248`, `D2 = 0` for `i + d ≤ 255`, exact martingale) -/

theorem tail_k0_ge (K : Nat) :
    (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ K ∣ x)).card : ℝ) ≤ (2 : ℝ) ^ 256 / (2 : ℝ) ^ K := by
  set S := (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ K ∣ x)
  by_cases hK : K ≤ 256
  · have hinj : Set.InjOn (fun x => x / 2 ^ K) (S : Set Nat) := by
      intro a ha b hb heq; dsimp only at heq
      have ha' := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      rw [← ha', ← hb', heq]
    have hpow : 2 ^ 256 = 2 ^ (256 - K) * 2 ^ K := by rw [← pow_add, show 256 - K + K = 256 by omega]
    have h2K : 0 < 2 ^ K := Nat.two_pow_pos K
    generalize hM : (2 ^ (256 - K) : Nat) = M at hpow
    have hmap : Set.MapsTo (fun x => x / 2 ^ K) (S : Set Nat) (Finset.range M : Set Nat) := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_range]
      have hxp : x < 2 ^ 256 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2.trans p_lt_256
      exact (Nat.div_lt_iff_lt_mul h2K).mpr (hpow ▸ hxp)
    have hc := Finset.card_le_card_of_injOn (fun x => x / 2 ^ K) hmap hinj
    rw [Finset.card_range, ← hM] at hc
    have hR : (S.card : ℝ) ≤ (2 : ℝ) ^ (256 - K) := by exact_mod_cast hc
    refine hR.trans_eq ?_
    rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ (256 - K) * (2 : ℝ) ^ K by rw [← pow_add, show 256 - K + K = 256 by omega]]
    field_simp
  · have hempty : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hmem := Finset.mem_filter.mp hx
      obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hmem.1
      have hle : 2 ^ K ≤ x := Nat.le_of_dvd hx0 hmem.2
      have h256 : 2 ^ 256 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      have := p_lt_256; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity

theorem skywalkNat_step_sum_le (z : SkywalkNat.State) (hv : z.v % 2 = 1) :
    (SkywalkNat.step z).u + (SkywalkNat.step z).v ≤ z.u + z.v := by
  unfold SkywalkNat.step; split_ifs with h0 h2 hge <;> (try dsimp only) <;> omega

theorem skywalkNat_iter_sum_le (x j i : Nat) (hji : j ≤ i) :
    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v ≤
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji; clear hji
  induction d with
  | zero => simp
  | succ d ih =>
    have hval := SkywalkNat.iter_valid (j + d) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    rw [show j + (d + 1) = (j + d) + 1 by omega, Function.iterate_succ_apply']
    exact (skywalkNat_step_sum_le _ hval.2.1).trans ih

def BadDrop (i d : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
    2 ^ (256 - d) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
                    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v)

def BadDropE (i d g : Nat) : Finset Nat :=
  (BadDrop i d).filter (fun x =>
    traceKinds (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E)

def BadDrop_k0 (i d g k0 : Nat) : Finset Nat :=
  (BadDrop i d).filter (fun x => 2 ^ k0 ∣ x ∧ (x / 2 ^ k0) % 2 = 1 ∧
    traceKinds (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E)

theorem inv_prod_le_phiF3_of_min {C D M : ℝ} (hC : 0 < C) (hD : 0 < D) (hm : min C D ≤ M) :
    1 / (C * D) ≤ M * phiF3 C D := by
  have hCD : C * D / (C + D) ≤ min C D := by
    rw [div_le_iff₀ (by positivity)]
    rcases le_total C D with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith
  have hfl := phiF3_lower hC hD
  have hid : 1 / (C * D) = (C * D / (C + D)) * ((C + D) / (C ^ 2 * D ^ 2)) := by
    field_simp [hC.ne', hD.ne', (show 0 < C + D by positivity).ne']
  rw [hid]
  exact (mul_le_mul_of_nonneg_right (hCD.trans hm) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hfl (le_trans (by positivity) (hCD.trans hm)))

theorem min_le_of_dot {C D u v S B : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v)
    (hS : 0 < S) (hsum : S ≤ u + v) (hdot : C * u + D * v ≤ B) : min C D ≤ B / S := by
  rw [le_div_iff₀ hS]
  have h1 : min C D * (u + v) ≤ C * u + D * v := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left C D) hu.le,
              mul_le_mul_of_nonneg_right (min_le_right C D) hv.le]
  exact (mul_le_mul_of_nonneg_left hsum (le_min hC.le hD.le)).trans (h1.trans hdot)

theorem badDrop_alive (i d : Nat) (hd : d ≤ 255) {x : Nat} (hx : x ∈ BadDrop i d) :
    0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
  have hmem := Finset.mem_filter.mp hx
  obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hmem.1
  by_contra hu0
  have hzu : (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by omega
  have hval := SkywalkNat.iter_valid i (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have hcop := hval.2.2.trans (canonical_coprime_p hx0 hxp)
  rw [hzu, Nat.gcd_zero_left] at hcop
  have hpow2 : 2 ≤ 2 ^ (256 - d) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ 256 - d by omega)
  have hsum := hmem.2; omega


/-! ### 8a. E-step halving of `phiF3` and E-suffix restricted path sums -/

theorem phiF3_E_half {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : phiF3 (2 * C) D ≤ (1 / 2) * phiF3 C D := by
  have key : 0 ≤ 2 * P_F3 C D * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D - P_F3 (2 * C) D * ((C + D) * DR_B6 C D) * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.eF3A HPoly.eF3B 71 918 HPoly.bpF30 1 HPoly.eF3_cert (by decide) C D hC hD
    have hid := HPoly.eF3_ident C D
    linarith
  have hQ1 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQ2 : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hR1 := DR_B6_pos hC hD
  have hR2 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  unfold phiF3
  rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hrw : P_F3 C D * (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D) -
      P_F3 (2 * C) D * (10000000 * C ^ 2 * D ^ 2 * ((C + D) * DR_B6 C D) * Q_F C D * 2) =
      (20000000 * C ^ 2 * D ^ 2) * (2 * P_F3 C D * ((2 * C + D) * DR_B6 (2 * C) D) * Q_F (2 * C) D - P_F3 (2 * C) D * ((C + D) * DR_B6 C D) * Q_F C D) := by ring
  have := mul_nonneg (show (0 : ℝ) ≤ 20000000 * C ^ 2 * D ^ 2 by positivity) key
  linarith

/-- `γ` ends with `g` copies of `E`. -/
def eSuf (g : Nat) (γ : List StepKind) : Prop := γ.drop (γ.length - g) = List.replicate g StepKind.E

theorem eSuf_cons {g : Nat} {k : StepKind} {γ : List StepKind} (hg : g ≤ γ.length) :
    eSuf g (k :: γ) ↔ eSuf g γ := by
  unfold eSuf
  rw [List.length_cons, show γ.length + 1 - g = (γ.length - g) + 1 by omega, List.drop_succ_cons]

theorem eSuf_cons_full {k : StepKind} {γ : List StepKind} :
    eSuf (γ.length + 1) (k :: γ) ↔ k = StepKind.E ∧ eSuf γ.length γ := by
  unfold eSuf
  simp [List.replicate_succ]

theorem eSuf_append {A R : List StepKind} (hR : R = List.replicate R.length StepKind.E) : eSuf R.length (A ++ R) := by
  unfold eSuf
  rw [List.length_append, Nat.add_sub_cancel, List.drop_left]; exact hR

theorem sum_pathsAll_F_suffix (Φ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ C D : ℝ, 0 < C → 0 < D → Φ (2 * C) D + Φ (2 * C) (C + D) + Φ (2 * D) (C + D) ≤ ρ * Φ C D)
    (hE : ∀ C D : ℝ, 0 < C → 0 < D → Φ (2 * C) D ≤ (1 / 2) * Φ C D)
    (n g C D : Nat) (hgn : g ≤ n) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then Φ (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      Φ C D * ρ ^ (n - g) / (2 : ℝ) ^ g := by
  induction n generalizing C D g with
  | zero =>
    have hg0 : g = 0 := by omega
    subst hg0; simp [pathsOf, runF, eSuf]
  | succ n ih =>
    rw [pathsOf, list_sum_flatMap_real]
    simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, runF_cons, stepF]
    by_cases hgle : g ≤ n
    · have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, g ≤ γ.length := fun γ hγ => by rw [(mem_pathsOf.mp hγ).1]; exact hgle
      have hrw : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g (k :: γ) then Φ (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g γ then Φ (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum := by
        intro k C' D'; congr 1; apply List.map_congr_left; intro γ hγ
        rw [if_congr (eSuf_cons (hlen γ hγ)) rfl rfl]
      rw [hrw, hrw, hrw]
      have hE' := ih g (2 * C) D hgle (by omega) hD
      have hO0 := ih g (2 * C) (C + D) hgle (by omega) (by omega)
      have hO1 := ih g (2 * D) (C + D) hgle (by omega) (by omega)
      have hc := hcontract (C : ℝ) (D : ℝ) (by exact_mod_cast hC) (by exact_mod_cast hD)
      have hpow : ρ ^ (n + 1 - g) = ρ * ρ ^ (n - g) := by rw [show n + 1 - g = (n - g) + 1 by omega, pow_succ']
      have h2g : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
      have hmul := mul_le_mul_of_nonneg_right hc (div_nonneg (pow_nonneg hρ (n - g)) h2g.le)
      calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ (n - g) / (2 : ℝ) ^ g +
              (Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ (n - g) / (2 : ℝ) ^ g +
               Φ ((2 * D : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ (n - g) / (2 : ℝ) ^ g) :=
            add_le_add hE' (add_le_add hO0 hO1)
        _ = (Φ (2 * (C : ℝ)) (D : ℝ) + Φ (2 * (C : ℝ)) ((C : ℝ) + (D : ℝ)) +
             Φ (2 * (D : ℝ)) ((C : ℝ) + (D : ℝ))) * (ρ ^ (n - g) / (2 : ℝ) ^ g) := by push_cast; ring
        _ ≤ (ρ * Φ C D) * (ρ ^ (n - g) / (2 : ℝ) ^ g) := hmul
        _ = Φ C D * ρ ^ (n + 1 - g) / (2 : ℝ) ^ g := by rw [hpow]; ring
    · have hg : g = n + 1 := by omega
      subst hg
      have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, γ.length = n := fun γ hγ => (mem_pathsOf.mp hγ).1
      have hrwE : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf (n + 1) (k :: γ) then Φ (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          if k = StepKind.E then ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf n γ then Φ (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum else 0 := by
        intro k C' D'
        split_ifs with hk
        · congr 1; apply List.map_congr_left; intro γ hγ
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_congr (h.trans (and_iff_right hk)) rfl rfl]
        · rw [List.sum_eq_zero]; intro y hy
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_neg (fun hh => hk (h.mp hh).1)]
      rw [hrwE, hrwE, hrwE]
      simp only [↓reduceIte, reduceCtorEq, add_zero]
      have h1 := ih n (2 * C) D le_rfl (by omega) hD
      rw [Nat.sub_self, pow_zero, mul_one] at h1
      have hh := hE (C : ℝ) (D : ℝ) (by exact_mod_cast hC) (by exact_mod_cast hD)
      rw [Nat.sub_self, pow_zero, mul_one]
      calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) / (2 : ℝ) ^ n := h1
        _ = Φ (2 * (C : ℝ)) (D : ℝ) / (2 : ℝ) ^ n := by push_cast; ring
        _ ≤ ((1 / 2) * Φ C D) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right hh (by positivity)
        _ = Φ C D / (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- The `g` Skywalk steps ending at step `i` are all `E` steps. -/
def sufE (i g x : Nat) : Prop :=
  traceKinds (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E

theorem eSuf_traceKinds (z : SkywalkNat.State) (n g : Nat) (hg : g ≤ n)
    (h : traceKinds (SkywalkNat.step^[n - g] z) g = List.replicate g StepKind.E) : eSuf g (traceKinds z n) := by
  have hsplit := traceKinds_add z (n - g) g
  rw [Nat.sub_add_cancel hg] at hsplit
  rw [hsplit]
  have := eSuf_append (A := traceKinds z (n - g)) (R := traceKinds (SkywalkNat.step^[n - g] z) g)
    (by rw [traceKinds_length, h])
  rwa [traceKinds_length] at this

theorem eSuf_of_sufE (x i g a : Nat) (ha : a + g ≤ i) (h : sufE i g x) :
    eSuf g (traceKinds (SkywalkNat.step^[a] (SkywalkNat.init x ECDSAAdd.p)) (i - a)) := by
  apply eSuf_traceKinds _ _ _ (by omega)
  rw [← Function.iterate_add_apply, show i - a - g + a = i - g by omega]; exact h

theorem skywalkNat_O_halves (z : SkywalkNat.State) (hu : z.u % 2 = 1) :
    2 * ((SkywalkNat.step z).u + (SkywalkNat.step z).v) ≤ z.u + z.v := by
  unfold SkywalkNat.step; split_ifs with h0 h2 hge <;> (try dsimp only) <;> omega

/-- Either the `g` steps after step `j` are all `E` steps, or the sum `u + v` at least halves over them. -/
theorem allE_or_halves (x j g : Nat) :
    traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E ∨
    2 * ((SkywalkNat.step^[j + g] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j + g] (SkywalkNat.init x ECDSAAdd.p)).v) ≤
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
  induction g generalizing j with
  | zero => left; rfl
  | succ g ih =>
    have htr : traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (g + 1) =
        stepKind (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) ::
          traceKinds (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)) g := by
      rw [traceKinds, Function.iterate_succ_apply']
    have hmono := skywalkNat_iter_sum_le x (j + 1) (j + 1 + g) (by omega)
    have hmono1 := skywalkNat_iter_sum_le x j (j + 1) (by omega)
    rw [htr, show j + (g + 1) = j + 1 + g by omega]
    by_cases hk : stepKind (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) = StepKind.E
    · rcases ih (j + 1) with h | h
      · left; rw [hk, h]; rfl
      · right; omega
    · right
      have hu : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 := by
        by_contra hc; apply hk; unfold stepKind; rw [if_pos (by omega)]
      have hh := skywalkNat_O_halves _ hu
      have e : SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p) =
          SkywalkNat.step (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) := Function.iterate_succ_apply' _ _ _
      rw [← e] at hh
      omega


theorem sum_paths_suffix_le (f : Nat → Nat → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hf : ∀ C D : Nat, f (2 * C) D ≤ lam * f C D)
    (n g C D : Nat) (hgn : g ≤ n) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then f (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      lam ^ g * ((pathsOf allKinds (n - g)).map (fun γ => f (runF (C, D) γ).1 (runF (C, D) γ).2)).sum := by
  induction n generalizing C D g with
  | zero =>
    have hg0 : g = 0 := by omega
    subst hg0; simp [pathsOf, runF, eSuf]
  | succ n ih =>
    by_cases hgle : g ≤ n
    · rw [show n + 1 - g = (n - g) + 1 by omega, pathsOf, pathsOf, list_sum_flatMap_real, list_sum_flatMap_real]
      simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_map, Function.comp_def, runF_cons, stepF]
      have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, g ≤ γ.length := fun γ hγ => by
        rw [(mem_pathsOf.mp hγ).1]; exact hgle
      have hrw : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g (k :: γ) then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g γ then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum := by
        intro k C' D'; congr 1; apply List.map_congr_left; intro γ hγ
        rw [if_congr (eSuf_cons (hlen γ hγ)) rfl rfl]
      rw [hrw, hrw, hrw]
      have h1 := ih g (2 * C) D hgle
      have h2 := ih g (2 * C) (C + D) hgle
      have h3 := ih g (2 * D) (C + D) hgle
      simp only [allKinds] at h1 h2 h3
      have := add_le_add h1 (add_le_add h2 h3)
      calc _ ≤ _ := this
        _ = _ := by ring
    · have hg : g = n + 1 := by omega
      subst hg
      rw [Nat.sub_self, show pathsOf allKinds (n + 1) = allKinds.flatMap (fun k => (pathsOf allKinds n).map (k :: ·)) from by rw [pathsOf],
        list_sum_flatMap_real]
      simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_map, Function.comp_def, runF_cons, stepF]
      have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, γ.length = n := fun γ hγ => (mem_pathsOf.mp hγ).1
      have hrwE : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf (n + 1) (k :: γ) then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          if k = StepKind.E then ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf n γ then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum else 0 := by
        intro k C' D'
        split_ifs with hk
        · congr 1; apply List.map_congr_left; intro γ hγ
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_congr (h.trans (and_iff_right hk)) rfl rfl]
        · rw [List.sum_eq_zero]; intro y hy
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_neg (fun hh => hk (h.mp hh).1)]
      rw [hrwE, hrwE, hrwE]
      simp only [↓reduceIte, reduceCtorEq, add_zero]
      have h1 := ih n (2 * C) D le_rfl
      rw [Nat.sub_self] at h1
      simp only [allKinds] at h1
      simp only [pathsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, runF] at h1 ⊢
      calc _ ≤ lam ^ n * f (2 * C) D := h1
        _ ≤ lam ^ n * (lam * f C D) := mul_le_mul_of_nonneg_left (hf C D) (pow_nonneg hlam n)
        _ = lam ^ (n + 1) * f C D := by ring

theorem sum_paths_suffix_invCSq (n g C D : Nat) (hgn : g ≤ n) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then 1 / ((runF (C, D) γ).1 : ℝ) ^ 2 else 0)).sum ≤
      (1 / 4 : ℝ) ^ g * (1 / (C : ℝ) ^ 2 + 1 / (2 * (D : ℝ) ^ 2) + ((n - g : Nat) : ℝ) / (4 * (C : ℝ) * (D : ℝ))) := by
  have h := sum_paths_suffix_le (fun C _ => 1 / (C : ℝ) ^ 2) (1 / 4) (by norm_num)
    (fun C _ => by push_cast; rw [mul_pow]; norm_num; ring_nf; exact le_refl _) n g C D hgn
  exact h.trans (mul_le_mul_of_nonneg_left (sum_pathsAll_invCSq (n - g) C D hC hD) (by positivity))

theorem sum_paths_suffix_invDSq (n g C D : Nat) (hgn : g ≤ n) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then 1 / ((runF (C, D) γ).2 : ℝ) ^ 2 else 0)).sum ≤
      1 / (D : ℝ) ^ 2 + ((n - g : Nat) : ℝ) / (2 * (C : ℝ) * (D : ℝ)) := by
  have h := sum_paths_suffix_le (fun _ D => 1 / (D : ℝ) ^ 2) 1 (by norm_num)
    (fun _ _ => by simp) n g C D hgn
  rw [one_pow, one_mul] at h
  exact h.trans (sum_pathsAll_invDSq (n - g) C D hC hD)


theorem runF_min_ge (γ : List StepKind) (C D : Nat) :
    min C D ≤ min (runF (C, D) γ).1 (runF (C, D) γ).2 := by
  induction γ generalizing C D with
  | nil => simp [runF]
  | cons k γ ih =>
    rw [runF_cons]
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 : min C D ≤ min (stepF k (C, D)).1 (stepF k (C, D)).2 := by
      cases k <;> simp only [stepF] <;> omega
    exact h2.trans h1

/-- Number of length-`n` forward paths from `(C, D)` whose final `min` is at most `X`. -/
noncomputable def cntMin (X : ℝ) (n C D : Nat) : ℝ :=
  ((pathsOf allKinds n).map (fun γ =>
    if min ((runF (C, D) γ).1 : ℝ) ((runF (C, D) γ).2 : ℝ) ≤ X then (1 : ℝ) else 0)).sum

theorem cntMin_succ (X : ℝ) (n C D : Nat) :
    cntMin X (n + 1) C D = cntMin X n (2 * C) D + cntMin X n (2 * C) (C + D) + cntMin X n (2 * D) (C + D) := by
  unfold cntMin
  rw [pathsOf_allKinds_succ]
  simp only [runF_cons, stepF]
  ring

theorem cntMin_zero (X : ℝ) (C D : Nat) :
    cntMin X 0 C D = if min (C : ℝ) (D : ℝ) ≤ X then 1 else 0 := by
  simp [cntMin, pathsOf, runF]

theorem cntMin_nonneg (X : ℝ) (n C D : Nat) : 0 ≤ cntMin X n C D := by
  unfold cntMin
  apply List.sum_nonneg
  intro y hy
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy
  split_ifs <;> norm_num

theorem cntMin_dead (X : ℝ) (n C D : Nat) (h : X < (C : ℝ)) (h' : X < (D : ℝ)) :
    cntMin X n C D = 0 := by
  unfold cntMin
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy
  have hm := runF_min_ge γ C D
  have hmR : (min (C : ℝ) (D : ℝ)) ≤ min ((runF (C, D) γ).1 : ℝ) ((runF (C, D) γ).2 : ℝ) := by
    have : ((min C D : Nat) : ℝ) ≤ ((min (runF (C, D) γ).1 (runF (C, D) γ).2 : Nat) : ℝ) := by exact_mod_cast hm
    simpa only [Nat.cast_min] using this
  rw [if_neg]
  intro hle
  have : X < min (C : ℝ) (D : ℝ) := lt_min h h'
  linarith

/-- Second coordinate already above `X`: only the first coordinate can stay small, and it doubles. -/
theorem cntMin_B (X : ℝ) (n C D : Nat) (hD : X < (D : ℝ)) :
    cntMin X n C D ≤ if (2 : ℝ) ^ n * (C : ℝ) ≤ X then (2 : ℝ) ^ n else 0 := by
  induction n generalizing C D with
  | zero =>
    rw [cntMin_zero]
    by_cases hC : (C : ℝ) ≤ X
    · rw [if_pos (min_le_of_left_le hC), if_pos (by rw [pow_zero, one_mul]; exact hC)]; norm_num
    · push_neg at hC
      rw [if_neg (not_le.mpr (lt_min hC hD))]
      split_ifs <;> norm_num
  | succ n ih =>
    rw [cntMin_succ]
    have hCD : X < ((C + D : Nat) : ℝ) := by push_cast; have : (0 : ℝ) ≤ C := Nat.cast_nonneg _; linarith
    have h1 := ih (2 * C) D hD
    have h2 := ih (2 * C) (C + D) hCD
    have h3 : cntMin X n (2 * D) (C + D) = 0 := by
      apply cntMin_dead X n _ _ _ hCD
      push_cast; have : (0 : ℝ) ≤ D := Nat.cast_nonneg _; linarith
    rw [h3, add_zero]
    have he : (2 : ℝ) ^ n * ((2 * C : Nat) : ℝ) = (2 : ℝ) ^ (n + 1) * (C : ℝ) := by push_cast; ring
    rw [he] at h1 h2
    split_ifs at h1 h2 ⊢ with hc
    · have : (2 : ℝ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      linarith
    · linarith

/-- First coordinate already above `X`. -/
theorem cntMin_A (X : ℝ) (hX : 0 ≤ X) (n C D : Nat) (hD : 0 < D) (hC : X < (C : ℝ)) :
    cntMin X n C D ≤ min ((2 : ℝ) ^ n) (X / (D : ℝ)) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  induction n generalizing C with
  | zero =>
    rw [cntMin_zero]
    split_ifs with h
    · have hDX : (D : ℝ) ≤ X := by
        rcases min_le_iff.mp h with h1 | h1
        · linarith
        · exact h1
      apply le_min (by norm_num)
      rw [le_div_iff₀ hDR]; linarith
    · exact le_min (by positivity) (div_nonneg hX hDR.le)
  | succ n ih =>
    rw [cntMin_succ]
    have hC2 : X < ((2 * C : Nat) : ℝ) := by push_cast; linarith
    have h1 := ih (2 * C) hC2
    have h2 : cntMin X n (2 * C) (C + D) = 0 := by
      apply cntMin_dead X n _ _ hC2
      push_cast; linarith
    have hCD : X < ((C + D : Nat) : ℝ) := by push_cast; linarith
    have h3 := cntMin_B X n (2 * D) (C + D) hCD
    rw [h2, add_zero]
    have he : (2 : ℝ) ^ n * ((2 * D : Nat) : ℝ) = (2 : ℝ) ^ (n + 1) * (D : ℝ) := by push_cast; ring
    rw [he] at h3
    have hm1 : min ((2 : ℝ) ^ n) (X / (D : ℝ)) ≤ (2 : ℝ) ^ n := min_le_left _ _
    have hm2 : min ((2 : ℝ) ^ n) (X / (D : ℝ)) ≤ X / (D : ℝ) := min_le_right _ _
    split_ifs at h3 with hc
    · have hle : (2 : ℝ) ^ (n + 1) ≤ X / (D : ℝ) := by rw [le_div_iff₀ hDR]; exact hc
      apply le_min
      · have : (2 : ℝ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        linarith
      · have : (2 : ℝ) ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
        linarith
    · apply le_min
      · have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · linarith

/-! ### Quadratic count potential: `cntMin X n C D ≤ Qc X C D / (C D) ≤ (58/37) X² / (C D)` in the box. -/

/-- Quadratic form found by an LP with degree-3 Handelman certificates (one per exit pattern). -/
noncomputable def Qc (X C D : ℝ) : ℝ := (58 * X ^ 2 - 9 * X * C - 6 * X * D + 9 * C ^ 2 + 6 * C * D - 10 * D ^ 2) / 37

/-- Value bound for a child state: in the box use `Qc`, outside use the exit bounds `X/C`, `X/D`, `0`. -/
noncomputable def Vc (X a b : ℝ) : ℝ :=
  if a ≤ X then (if b ≤ X then Qc X a b / (a * b) else X / a) else (if b ≤ X then X / b else 0)

theorem Qc_le_kappa (X C D : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    Qc X C D ≤ 58 / 37 * X ^ 2 := by
  have hXC : 0 ≤ X - C := by linarith
  have hXD : 0 ≤ X - D := by linarith
  unfold Qc; nlinarith [mul_nonneg (hC.le) hXC, mul_nonneg (hD.le) hD.le, mul_nonneg (hD.le) hXC]

theorem Qc_ge_CD (X C D : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    C * D ≤ Qc X C D := by
  have hXC : 0 ≤ X - C := by linarith
  have hXD : 0 ≤ X - D := by linarith
  unfold Qc; nlinarith [mul_nonneg (hC.le) hD.le, mul_nonneg (hC.le) hXC, mul_nonneg (hC.le) hXD, mul_nonneg (hD.le) hXD, mul_nonneg (hXC) hXC, mul_nonneg (hXC) hXD]

theorem Vc_step (X C D : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    Vc X (2 * C) D + Vc X (2 * C) (C + D) + Vc X (2 * D) (C + D) ≤ Qc X C D / (C * D) := by
  have hXC : 0 ≤ X - C := by linarith
  have hXD : 0 ≤ X - D := by linarith
  have hS : 0 < C + D := by linarith
  have hden : 0 < 2 * C * D * (C + D) := by positivity
  have hfin : Qc X C D / (C * D) = (2 * (C + D) * Qc X C D) / (2 * C * D * (C + D)) := by
    rw [div_eq_div_iff (by positivity) hden.ne']; ring
  rw [hfin]
  unfold Vc
  by_cases hc2 : 2 * C ≤ X
  · by_cases hd2 : 2 * D ≤ X
    · have hss : C + D ≤ X := by linarith
      simp only [hc2, hd2, hss, hDX, if_true, if_false]
      have h2c : 0 ≤ X - 2 * C := by linarith
      have h2d : 0 ≤ X - 2 * D := by linarith
      have hs : 0 ≤ X - C - D := by linarith
      have key : Qc X (2*C) D * (C+D) + Qc X (2*C) (C+D) * D + Qc X (2*D) (C+D) * C ≤ 2 * (C + D) * Qc X C D := by
        unfold Qc; nlinarith [mul_nonneg (mul_nonneg (hC.le) hC.le) h2c, mul_nonneg (mul_nonneg (hC.le) hC.le) h2d, mul_nonneg (mul_nonneg (hC.le) hD.le) h2c, mul_nonneg (mul_nonneg (hC.le) hD.le) hs]
      calc _ = (Qc X (2*C) D * (C+D) + Qc X (2*C) (C+D) * D + Qc X (2*D) (C+D) * C) / (2 * C * D * (C + D)) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right key hden.le
    · by_cases hss : C + D ≤ X
      · simp only [hc2, hd2, hss, hDX, if_true, if_false]
        have h2c : 0 ≤ X - 2 * C := by linarith
        have h2d : 0 ≤ 2 * D - X := by push_neg at hd2; linarith
        have hs : 0 ≤ X - C - D := by linarith
        have key : Qc X (2*C) D * (C+D) + Qc X (2*C) (C+D) * D + 2*C*D*X ≤ 2 * (C + D) * Qc X C D := by
          unfold Qc; nlinarith [mul_nonneg (mul_nonneg (hC.le) hC.le) hs, mul_nonneg (mul_nonneg (hC.le) hD.le) hs, mul_nonneg (mul_nonneg (hC.le) hXC) hXD, mul_nonneg (mul_nonneg (hC.le) hXC) hs, mul_nonneg (mul_nonneg (hC.le) hXD) hXD]
        calc _ = (Qc X (2*C) D * (C+D) + Qc X (2*C) (C+D) * D + 2*C*D*X) / (2 * C * D * (C + D)) := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_right key hden.le
      · simp only [hc2, hd2, hss, hDX, if_true, if_false]
        have h2c : 0 ≤ X - 2 * C := by linarith
        have h2d : 0 ≤ 2 * D - X := by push_neg at hd2; linarith
        have hs : 0 ≤ C + D - X := by push_neg at hss; linarith
        have key : Qc X (2*C) D * (C+D) + X*D*(C+D) + 0 ≤ 2 * (C + D) * Qc X C D := by
          unfold Qc; nlinarith [mul_nonneg (mul_nonneg (hC.le) hC.le) hXD, mul_nonneg (mul_nonneg (hC.le) hXC) hXD, mul_nonneg (mul_nonneg (hC.le) hXD) hXD, mul_nonneg (mul_nonneg (hC.le) h2c) hs, mul_nonneg (mul_nonneg (hD.le) hD.le) hXD, mul_nonneg (mul_nonneg (hD.le) hD.le) h2c, mul_nonneg (mul_nonneg (hD.le) hXC) hXC, mul_nonneg (mul_nonneg (hD.le) hXD) hXD, mul_nonneg (mul_nonneg (hD.le) h2c) hs]
        calc _ = (Qc X (2*C) D * (C+D) + X*D*(C+D) + 0) / (2 * C * D * (C + D)) := by field_simp; ring
          _ ≤ _ := div_le_div_of_nonneg_right key hden.le
  · by_cases hd2 : 2 * D ≤ X
    · by_cases hss : C + D ≤ X
      · simp only [hc2, hd2, hss, hDX, if_true, if_false]
        have h2c : 0 ≤ 2 * C - X := by push_neg at hc2; linarith
        have h2d : 0 ≤ X - 2 * D := by linarith
        have hs : 0 ≤ X - C - D := by linarith
        have key : 2*C*X*(C+D) + 2*C*D*X + Qc X (2*D) (C+D) * C ≤ 2 * (C + D) * Qc X C D := by
          unfold Qc; nlinarith [mul_nonneg (mul_nonneg (hC.le) hD.le) hs, mul_nonneg (mul_nonneg (hC.le) hXC) hXC, mul_nonneg (mul_nonneg (hC.le) hXC) hXD, mul_nonneg (mul_nonneg (hD.le) hD.le) hXD, mul_nonneg (mul_nonneg (hD.le) hD.le) h2d, mul_nonneg (mul_nonneg (hD.le) hXC) hXC, mul_nonneg (mul_nonneg (hD.le) hXC) hXD]
        calc _ = (2*C*X*(C+D) + 2*C*D*X + Qc X (2*D) (C+D) * C) / (2 * C * D * (C + D)) := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_right key hden.le
      · simp only [hc2, hd2, hss, hDX, if_true, if_false]
        have h2c : 0 ≤ 2 * C - X := by push_neg at hc2; linarith
        have h2d : 0 ≤ X - 2 * D := by linarith
        have hs : 0 ≤ C + D - X := by push_neg at hss; linarith
        have key : 2*C*X*(C+D) + 0 + X*C*(C+D) ≤ 2 * (C + D) * Qc X C D := by
          unfold Qc; nlinarith [mul_nonneg (mul_nonneg (hC.le) hC.le) hXC, mul_nonneg (mul_nonneg (hC.le) hC.le) h2d, mul_nonneg (mul_nonneg (hC.le) hD.le) hXC, mul_nonneg (mul_nonneg (hC.le) hXC) hXC, mul_nonneg (mul_nonneg (hC.le) h2d) hs, mul_nonneg (mul_nonneg (hD.le) hD.le) h2d, mul_nonneg (mul_nonneg (hD.le) hXC) hXC, mul_nonneg (mul_nonneg (hD.le) hXC) hXD]
        calc _ = (2*C*X*(C+D) + 0 + X*C*(C+D)) / (2 * C * D * (C + D)) := by field_simp; ring
          _ ≤ _ := div_le_div_of_nonneg_right key hden.le
    · have hss : ¬ C + D ≤ X := by intro h; push_neg at hc2 hd2; linarith
      simp only [hc2, hd2, hss, hDX, if_true, if_false]
      have h2c : 0 ≤ 2 * C - X := by push_neg at hc2; linarith
      have h2d : 0 ≤ 2 * D - X := by push_neg at hd2; linarith
      have hs : 0 ≤ C + D - X := by push_neg at hss; linarith
      have key : 2*C*X*(C+D) + 0 + 0 ≤ 2 * (C + D) * Qc X C D := by
        unfold Qc; nlinarith [mul_nonneg (mul_nonneg (hC.le) hC.le) hXC, mul_nonneg (mul_nonneg (hC.le) hC.le) hXD, mul_nonneg (mul_nonneg (hC.le) hXC) hXC, mul_nonneg (mul_nonneg (hC.le) hXC) hXD, mul_nonneg (mul_nonneg (hD.le) hD.le) hD.le, mul_nonneg (mul_nonneg (hD.le) hD.le) hXC, mul_nonneg (mul_nonneg (hD.le) hD.le) hXD, mul_nonneg (mul_nonneg (hD.le) hXC) hXC, mul_nonneg (mul_nonneg (hD.le) hXD) hXD]
      calc _ = (2*C*X*(C+D) + 0 + 0) / (2 * C * D * (C + D)) := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right key hden.le

theorem cntMin_le_Vc (X : ℝ) (hX : 0 ≤ X) (n C' D' : ℕ) (hC' : 0 < C') (hD' : 0 < D')
    (ih : ∀ C D : ℕ, 0 < C → 0 < D → (C : ℝ) ≤ X → (D : ℝ) ≤ X → cntMin X n C D ≤ Qc X C D / ((C : ℝ) * (D : ℝ))) :
    cntMin X n C' D' ≤ Vc X C' D' := by
  have hC'R : (0 : ℝ) < C' := by exact_mod_cast hC'
  unfold Vc
  split_ifs with hc hd hd
  · exact ih C' D' hC' hD' hc hd
  · push_neg at hd
    refine (cntMin_B X n C' D' hd).trans ?_
    split_ifs with h2
    · rw [le_div_iff₀ hC'R]; exact h2
    · positivity
  · push_neg at hc
    exact (cntMin_A X hX n C' D' hD' hc).trans (min_le_right _ _)
  · push_neg at hc hd
    exact (cntMin_dead X n C' D' hc hd).le

theorem cntMin_boxQ (X : ℝ) (n C D : Nat) (hC : 0 < C) (hD : 0 < D) (hCX : (C : ℝ) ≤ X) (hDX : (D : ℝ) ≤ X) :
    cntMin X n C D ≤ Qc X C D / ((C : ℝ) * (D : ℝ)) := by
  induction n generalizing C D with
  | zero =>
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    rw [cntMin_zero]
    have h1 : 1 ≤ Qc X C D / ((C : ℝ) * (D : ℝ)) := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact Qc_ge_CD X C D hCR hDR hCX hDX
    split_ifs <;> linarith
  | succ n ih =>
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hX0 : 0 ≤ X := by linarith
    rw [cntMin_succ]
    have h1 := cntMin_le_Vc X hX0 n (2 * C) D (by omega) hD ih
    have h2 := cntMin_le_Vc X hX0 n (2 * C) (C + D) (by omega) (by omega) ih
    have h3 := cntMin_le_Vc X hX0 n (2 * D) (C + D) (by omega) (by omega) ih
    push_cast at h1 h2 h3
    exact (add_le_add (add_le_add h1 h2) h3).trans (Vc_step X C D hCR hDR hCX hDX)

/-- Both coordinates at most `X`: `(58/37) X² / (C D)` via the quadratic potential `Qc` (was `2 X² / (C D)`). -/
theorem cntMin_box (X : ℝ) (n C D : Nat) (hC : 0 < C) (hD : 0 < D) (hCX : (C : ℝ) ≤ X) (hDX : (D : ℝ) ≤ X) :
    cntMin X n C D ≤ 58 / 37 * X ^ 2 / ((C : ℝ) * (D : ℝ)) := by
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  exact (cntMin_boxQ X n C D hC hD hCX hDX).trans
    (div_le_div_of_nonneg_right (Qc_le_kappa X C D hCR hDR hCX hDX) (by positivity))

theorem cntMin_21 (X : ℝ) (hX : 2 ≤ X) (n : Nat) : cntMin X n 2 1 ≤ 29 / 37 * X ^ 2 := by
  have := cntMin_box X n 2 1 (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  refine this.trans_eq ?_
  push_cast; ring

theorem cntMin_11 (X : ℝ) (hX : 0 ≤ X) (n : Nat) : cntMin X n 1 1 ≤ 58 / 37 * X ^ 2 := by
  by_cases h1 : (1 : ℝ) ≤ X
  · have := cntMin_box X n 1 1 (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    refine this.trans_eq ?_
    push_cast; ring
  · push_neg at h1
    rw [cntMin_dead X n 1 1 (by push_cast; linarith) (by push_cast; linarith)]
    positivity



/-! ### Wave 13: `√`-weighted drop potential `psiG` (degree −7/2) for the `[min ≤ X] / (C D)` path sums -/

def P_G (C D : ℝ) : ℝ :=
  1508886993343065550242947103031415502440973205504 * D ^ 36 + 197787924838371924270284568395157912939438321084399616 * C * D ^ 35 + 8642804779875110965268536134330959175617358686255310700544 * C ^ 2 * D ^ 34 + 161882191692710497868397054240816060846299384133593881703874560 * C ^ 3 * D ^ 33 +
  1415411091742606388963549381735607541581309274748180957681741201408 * C ^ 4 * D ^ 32 + 5991837840473127605283393364223896356367150873440474474429379109715968 * C ^ 5 * D ^ 31 + 12496430131515704101989149863656990337549590124496228863011844878231404544 * C ^ 6 * D ^ 30 + 13100230396633124838183294006351861091938129357358371119737463730499156443136 * C ^ 7 * D ^ 29 +
  6534205958797075664934217772229942330351635366730485694538759619028861916807168 * C ^ 8 * D ^ 28 + 1868144181503432409116498456094206289456748557836506407843605178993173073548541952 * C ^ 9 * D ^ 27 + 206071704729002269980353687579353584028771652593141848274130441491026387383021993984 * C ^ 10 * D ^ 26 + 19230972970661417972559541522041504560196651081912566943806498156621777018390117875712 * C ^ 11 * D ^ 25 +
  436075673117074086297943218315480575460435184586080434080959358374669042096795868463104 * C ^ 12 * D ^ 24 + 13771264231755140996768001250258484292971748503852198859125172944686324676732814442364928 * C ^ 13 * D ^ 23 + 128099836404443873222751074436463034468211888400787205077946547644761503872804356387504128 * C ^ 14 * D ^ 22 + 1008014174971919525760187588259709716084759595795479752965676787599448239221002924659310592 * C ^ 15 * D ^ 21 +
  3793457979438139151420614865516053709885193466038032791855372714183531693457020009364586496 * C ^ 16 * D ^ 20 + 9194548779610087741034506310474552914386695081612749217186631936012274382495885896223555584 * C ^ 17 * D ^ 19 + 12804136400673436356319778384167425119994288102649473457418306476350415426080806139896791040 * C ^ 18 * D ^ 18 + 10652746384595896152396370916097657807235004554394247003387660728913649387873206152898543616 * C ^ 19 * D ^ 17 +
  5159955516496343542212656952307364236915225304072440907767986191918638381957583428984504320 * C ^ 20 * D ^ 16 + 1358474633030589971612308823396263274489731845783431853676608384289155316535927534591672320 * C ^ 21 * D ^ 15 + 214923758290888108142979643052338433551558295713968791917414948907404577423122063308095488 * C ^ 22 * D ^ 14 + 18088519860858817960984027877879552349587535913579145656063841559168200036979860247150592 * C ^ 23 * D ^ 13 +
  949778516039475019301882947841042403912912361521195134731826159024822470988636283207680 * C ^ 24 * D ^ 12 + 24173429266517109100480361316427081150508477992424495041171111657235556110110486953984 * C ^ 25 * D ^ 11 + 385378305742060713189490499587961615685972266429471868630726313011301885323113398272 * C ^ 26 * D ^ 10 + 2748023463673824509613200306870064852553412213739196170471900136926417436920512512 * C ^ 27 * D ^ 9 +
  10834526127398044077556823118159258844633902705300659179506739829767804328869888 * C ^ 28 * D ^ 8 + 20646812512918182351674502146669333618256051167846962950742622566527159762944 * C ^ 29 * D ^ 7 + 19976212589215899393356073298948626756817722744590710219236838148518445056 * C ^ 30 * D ^ 6 + 9591626754729195908086082478187229816402538662521146464289478238273536 * C ^ 31 * D ^ 5 +
  2259168968936876773252597714474813110216889095724162873799775092736 * C ^ 32 * D ^ 4 + 258876069005410588627758058478009443241843198013285219260432384 * C ^ 33 * D ^ 3 + 13807042217076320032759981964078146451276884751481114198016 * C ^ 34 * D ^ 2 + 316127836790217774237897747873577978936488896237666304 * C ^ 35 * D +
  2411185256669508429044699340594871031832470618112 * C ^ 36

/-- `psiG0 C D = P_G / (10⁷ C² D² √(C+D) (C+D) DR_B6 Q_F)`. -/
noncomputable def psiG0 (C D : ℝ) : ℝ :=
  P_G C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D)

/-- The rational part `psiG0 = psiGr / √(C+D)`. -/
def psiGr (C D : ℝ) : ℝ :=
  P_G C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * DR_B6 C D) * Q_F C D)

def muG : ℝ := 5101 / 10000

namespace HPoly
def pGn : List Nat := [1508886993343065550242947103031415502440973205504, 197787924838371924270284568395157912939438321084399616, 8642804779875110965268536134330959175617358686255310700544, 161882191692710497868397054240816060846299384133593881703874560, 1415411091742606388963549381735607541581309274748180957681741201408, 5991837840473127605283393364223896356367150873440474474429379109715968, 12496430131515704101989149863656990337549590124496228863011844878231404544, 13100230396633124838183294006351861091938129357358371119737463730499156443136, 6534205958797075664934217772229942330351635366730485694538759619028861916807168, 1868144181503432409116498456094206289456748557836506407843605178993173073548541952, 206071704729002269980353687579353584028771652593141848274130441491026387383021993984, 19230972970661417972559541522041504560196651081912566943806498156621777018390117875712, 436075673117074086297943218315480575460435184586080434080959358374669042096795868463104, 13771264231755140996768001250258484292971748503852198859125172944686324676732814442364928, 128099836404443873222751074436463034468211888400787205077946547644761503872804356387504128, 1008014174971919525760187588259709716084759595795479752965676787599448239221002924659310592, 3793457979438139151420614865516053709885193466038032791855372714183531693457020009364586496, 9194548779610087741034506310474552914386695081612749217186631936012274382495885896223555584, 12804136400673436356319778384167425119994288102649473457418306476350415426080806139896791040, 10652746384595896152396370916097657807235004554394247003387660728913649387873206152898543616, 5159955516496343542212656952307364236915225304072440907767986191918638381957583428984504320, 1358474633030589971612308823396263274489731845783431853676608384289155316535927534591672320, 214923758290888108142979643052338433551558295713968791917414948907404577423122063308095488, 18088519860858817960984027877879552349587535913579145656063841559168200036979860247150592, 949778516039475019301882947841042403912912361521195134731826159024822470988636283207680, 24173429266517109100480361316427081150508477992424495041171111657235556110110486953984, 385378305742060713189490499587961615685972266429471868630726313011301885323113398272, 2748023463673824509613200306870064852553412213739196170471900136926417436920512512, 10834526127398044077556823118159258844633902705300659179506739829767804328869888, 20646812512918182351674502146669333618256051167846962950742622566527159762944, 19976212589215899393356073298948626756817722744590710219236838148518445056, 9591626754729195908086082478187229816402538662521146464289478238273536, 2259168968936876773252597714474813110216889095724162873799775092736, 258876069005410588627758058478009443241843198013285219260432384, 13807042217076320032759981964078146451276884751481114198016, 316127836790217774237897747873577978936488896237666304, 2411185256669508429044699340594871031832470618112]

set_option maxRecDepth 100000 in
theorem evalH_pGn (X Y : ℝ) : evalH (pGn.map Int.ofNat) X Y = P_G X Y := by
  simp only [pGn, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_G; push_cast; ring
theorem evalH_tE (X Y : ℝ) : evalH [1000, 1414] X Y = 1414 * X + 1000 * Y := by simp [evalH]; ring
theorem evalH_tO0 (X Y : ℝ) : evalH [1000, 1732] X Y = 1732 * X + 1000 * Y := by simp [evalH]; ring
theorem evalH_tO1 (X Y : ℝ) : evalH [1732, 1000] X Y = 1000 * X + 1732 * Y := by simp [evalH]; ring
theorem evalH_nE (X Y : ℝ) : evalH [2000000, 5828000, 3999396] X Y = (1414 * X + 1000 * Y) ^ 2 + 1000000 * ((X + Y) * (2 * X + Y)) := by simp [evalH]; ring
theorem evalH_nO0 (X Y : ℝ) : evalH [2000000, 7464000, 5999824] X Y = (1732 * X + 1000 * Y) ^ 2 + 1000000 * ((X + Y) * (3 * X + Y)) := by simp [evalH]; ring
theorem evalH_nO1 (X Y : ℝ) : evalH [5999824, 7464000, 2000000] X Y = (1000 * X + 1732 * Y) ^ 2 + 1000000 * ((X + Y) * (X + 3 * Y)) := by simp [evalH]; ring

def cGA : FPoly := [(40808000, [⟨pGn, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++ [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩] ++ [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩])]
def cGB : FPoly := [(10000, [⟨pGn, 2, 0, 0, 1, 1⟩, ⟨[2000000, 5828000, 3999396], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩] ++ [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pGn, 2, 0, 1, 1, 1⟩, ⟨[2000000, 7464000, 5999824], 1, 0, 0, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++ [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pGn, 0, 2, 1, 1, 1⟩, ⟨[5999824, 7464000, 2000000], 1, 0, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++ [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cG_ident (C D : ℝ) : fEvR cGA C D - fEvR cGB C D =
    (40808000 : ℝ) * P_G C D * (C + D) ^ 2 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * DR_B6 (2 * C) D * Q_F (2 * C) D) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      - (10000 * P_G (2 * C) D * ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) * (C + D) ^ 3 * DR_B6 C D * Q_F C D * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
        + 10000 * P_G (2 * C) (C + D) * ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) * D ^ 2 * (C + D) * DR_B6 C D * Q_F C D * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * DR_B6 (2 * C) D * Q_F (2 * C) D) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
        + 10000 * P_G (2 * D) (C + D) * ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) * C ^ 2 * (C + D) * DR_B6 C D * Q_F C D * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * DR_B6 (2 * C) D * Q_F (2 * C) D) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))) := by
  simp only [cGA, cGB, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pGn, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_gdd, evalH_gcc,
    evalH_tE, evalH_tO0, evalH_tO1, evalH_nE, evalH_nO0, evalH_nO1]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0
  generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0
  generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cG_cert : checkPiecesF cGA cGB 149 1999 ((0, 1) :: bpF30) = true := by
  decide +kernel

theorem evalH_c10 (X Y : ℝ) : evalH [0, 1] X Y = X := by simp [evalH]
theorem evalH_d01 (X Y : ℝ) : evalH [1, 0] X Y = Y := by simp [evalH]

def loGA : FPoly := [(1, [⟨pGn, 1, 0, 0, 1, 1⟩])]
def loGBc : FPoly := [(17321000, [⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]
def loGBd : FPoly := [(17321000, [⟨[1, 0], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loGc_ident (C D : ℝ) : fEvR loGA C D - fEvR loGBc C D =
    P_G C D - 17321000 * C * (C + D) * DR_B6 C D * Q_F C D := by
  simp only [loGA, loGBc, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pGn, evalH_qFn3, evalH_g11, evalH_c10]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loGd_ident (C D : ℝ) : fEvR loGA C D - fEvR loGBd C D =
    P_G C D - 17321000 * D * (C + D) * DR_B6 C D * Q_F C D := by
  simp only [loGA, loGBd, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pGn, evalH_qFn3, evalH_g11, evalH_d01]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loGc_cert : checkPiecesF loGA loGBc 36 462 ((0, 1) :: bpF30) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem loGd_cert : checkPiecesF loGA loGBd 36 462 ((0, 1) :: bpF30) = true := by
  decide +kernel
end HPoly

theorem P_G_nonneg {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) : 0 ≤ P_G C D := by
  unfold P_G; positivity

theorem psiGr_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ psiGr C D := by
  have := DR_B6_pos hC hD
  have := P_G_nonneg hC.le hD.le
  unfold psiGr Q_F; positivity

theorem psiG0_eq {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : psiG0 C D = (1 / Real.sqrt (C + D)) * psiGr C D := by
  unfold psiG0 psiGr
  have := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  field_simp

theorem psiG0_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ psiG0 C D := by
  rw [psiG0_eq hC hD]
  have := psiGr_nonneg hC hD
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem psiG0_lower {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (17321 / 10000 : ℝ) * max C D / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) ≤ psiG0 C D := by
  unfold psiG0
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpolC : 0 ≤ P_G C D - 17321000 * C * (C + D) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loGA HPoly.loGBc 36 462 HPoly.bpF30 1 HPoly.loGc_cert (by decide) C D hC hD
    have hid := HPoly.loGc_ident C D
    linarith
  have hpolD : 0 ≤ P_G C D - 17321000 * D * (C + D) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loGA HPoly.loGBd 36 462 HPoly.bpF30 1 HPoly.loGd_cert (by decide) C D hC hD
    have hid := HPoly.loGd_ident C D
    linarith
  have hmx : 17321000 * max C D * (C + D) * DR_B6 C D * Q_F C D ≤ P_G C D := by
    rcases le_total C D with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C + D) := by positivity
  have hid : (17321 / 10000 : ℝ) * max C D * (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D) =
      (17321000 * max C D * (C + D) * DR_B6 C D * Q_F C D) * (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hmx hm

theorem sqrt_ratio_amgm {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    Real.sqrt (a / b) ≤ (T ^ 2 + 1000000 * (a * b)) / (2000 * T * b) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : Real.sqrt (a / b) * (2000 * T * b) = 2 * (1000 * Real.sqrt (a * b)) * T := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hsb]; rw [Real.sq_sqrt hb.le]; ring
  rw [h1]
  have hsq : 0 ≤ (1000 * Real.sqrt (a * b) - T) ^ 2 := sq_nonneg _
  have hr : (1000 * Real.sqrt (a * b)) ^ 2 = 1000000 * (a * b) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith

theorem psiG0_child {x y a b T : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hT : 0 < T) (hb : x + y = b) :
    psiG0 x y ≤ (1 / Real.sqrt a) * ((T ^ 2 + 1000000 * (a * b)) / (2000 * T * b) * psiGr x y) := by
  have hb0 : 0 < b := by rw [← hb]; positivity
  rw [psiG0_eq hx hy, hb]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hre : 1 / Real.sqrt b = (1 / Real.sqrt a) * Real.sqrt (a / b) := by
    rw [Real.sqrt_div ha.le]; field_simp
  rw [hre, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (sqrt_ratio_amgm ha hb0 hT) (psiGr_nonneg hx hy)

theorem psiGr_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * psiGr (2 * C) D +
    ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * psiGr (2 * C) (C + D) +
    ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * psiGr (2 * D) (C + D) ≤
    muG * psiGr C D := by
  have h := HPoly.le_of_piecesF HPoly.cGA HPoly.cGB 149 1999 HPoly.bpF30 1 HPoly.cG_cert (by decide) C D hC hD
  have h2 : 0 ≤ HPoly.fEvR HPoly.cGA C D - HPoly.fEvR HPoly.cGB C D := by linarith
  rw [HPoly.cG_ident] at h2
  unfold psiGr muG
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  generalize DR_B6 C D = d0 at hR0 h2 ⊢
  generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢
  generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢
  generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢
  generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
  have hTE : 0 < 1414 * C + 1000 * D := by positivity
  have hTO0 : 0 < 1732 * C + 1000 * D := by positivity
  have hTO1 : 0 < 1000 * C + 1732 * D := by positivity
  set M := (10000 * 10000000 * 2000 * 4 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 2 * ((C + D) * d0) * q0 *
      ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * dO1 * qo1) with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((5101 / 10000 : ℝ) * (P_G C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * d0) * q0)) -
      (((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * (P_G (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * dE) * qe)) +
       ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * (P_G (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * ((3 * C + D) * dO0) * qo0)) +
       ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * (P_G (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * ((C + 3 * D) * dO1) * qo1)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM
    linarith
  have hclear : M * ((5101 / 10000 : ℝ) * (P_G C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * d0) * q0)) -
      (((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * (P_G (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * dE) * qe)) +
       ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * (P_G (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * ((3 * C + D) * dO0) * qo0)) +
       ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * (P_G (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * ((C + 3 * D) * dO1) * qo1)))) =
      (40808000 : ℝ) * P_G C D * (C + D) ^ 2 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * dO1 * qo1)
      - (10000 * P_G (2 * C) D * ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) * (C + D) ^ 3 * d0 * q0 * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * dO1 * qo1)
        + 10000 * P_G (2 * C) (C + D) * ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) * D ^ 2 * (C + D) * d0 * q0 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * dO1 * qo1)
        + 10000 * P_G (2 * D) (C + D) * ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) * C ^ 2 * (C + D) * d0 * q0 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0)) := by
    rw [hMdef]
    field_simp
    ring
  rw [hclear]
  exact h2

theorem psiG0_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    psiG0 (2 * C) D + psiG0 (2 * C) (C + D) + psiG0 (2 * D) (C + D) ≤ muG * psiG0 C D := by
  have hCD : 0 < C + D := by positivity
  have hE := psiG0_child (x := 2 * C) (y := D) (a := C + D) (b := 2 * C + D) (T := 1414 * C + 1000 * D)
    (by positivity) hD hCD (by positivity) rfl
  have hO0 := psiG0_child (x := 2 * C) (y := C + D) (a := C + D) (b := 3 * C + D) (T := 1732 * C + 1000 * D)
    (by positivity) hCD hCD (by positivity) (by ring)
  have hO1 := psiG0_child (x := 2 * D) (y := C + D) (a := C + D) (b := C + 3 * D) (T := 1000 * C + 1732 * D)
    (by positivity) hCD hCD (by positivity) (by ring)
  have hr := psiGr_contract hC hD
  have hs : 0 ≤ 1 / Real.sqrt (C + D) := by positivity
  rw [psiG0_eq hC hD]
  have := mul_le_mul_of_nonneg_left hr hs
  nlinarith

theorem psiG0_le_of_sqrt {C D s : ℝ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hss : s ^ 2 ≤ C + D) :
    psiG0 C D ≤ P_G C D / (10000000 * C ^ 2 * D ^ 2 * s * ((C + D) * DR_B6 C D) * Q_F C D) := by
  have hsq : s ≤ Real.sqrt (C + D) := by
    rw [show s = Real.sqrt (s ^ 2) from (Real.sqrt_sq hs.le).symm]; exact Real.sqrt_le_sqrt hss
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hP := P_G_nonneg hC.le hD.le
  unfold psiG0
  apply div_le_div_of_nonneg_left hP (by positivity)
  gcongr

theorem psiG0_21_le : psiG0 2 1 ≤ (252226317 / 250000000 : ℝ) := by
  refine (psiG0_le_of_sqrt (C := 2) (D := 1) (s := (692820323 / 400000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  unfold P_G Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem psiG0_11_le : psiG0 1 1 ≤ (12116079 / 4000000 : ℝ) := by
  refine (psiG0_le_of_sqrt (C := 1) (D := 1) (s := (14142135623 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  unfold P_G Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem SG20_le : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => psiG0 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    (96976053 / 250000000 : ℝ) := by
  have h0 : psiG0 4 1 ≤ (347099607 / 1000000000 : ℝ) := by
    refine (psiG0_le_of_sqrt (C := 4) (D := 1) (s := (11180339887 / 5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    unfold P_G Q_F
    simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero]
    norm_num
  have h1 : psiG0 4 3 ≤ (8160921 / 200000000 : ℝ) := by
    refine (psiG0_le_of_sqrt (C := 4) (D := 3) (s := (2645751311 / 1000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    unfold P_G Q_F
    simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero]
    norm_num
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num
  linarith

theorem SG30_le : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => psiG0 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    (35643049 / 250000000 : ℝ) := by
  have h0 : psiG0 8 1 ≤ (120943711 / 1000000000 : ℝ) := by
    refine (psiG0_le_of_sqrt (C := 8) (D := 1) (s := (3 / 1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    unfold P_G Q_F
    simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero]
    norm_num
  have h1 : psiG0 8 5 ≤ (2558617 / 500000000 : ℝ) := by
    refine (psiG0_le_of_sqrt (C := 8) (D := 5) (s := (18027756377 / 5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    unfold P_G Q_F
    simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero]
    norm_num
  have h2 : psiG0 8 3 ≤ (863811 / 62500000 : ℝ) := by
    refine (psiG0_le_of_sqrt (C := 8) (D := 3) (s := (33166247903 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    unfold P_G Q_F
    simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero]
    norm_num
  have h3 : psiG0 8 7 ≤ (107611 / 40000000 : ℝ) := by
    refine (psiG0_le_of_sqrt (C := 8) (D := 7) (s := (19364916731 / 5000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    unfold P_G Q_F
    simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
      Nat.cast_one, Nat.cast_zero]
    norm_num
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num
  linarith

/-! ### κ-scaled drop potential `psiG = (123/200) · psiG0`

`psiG0` is the contracting `√`-weighted potential above. Scaling by `κ = 123/200` keeps the contraction. The
induction in `wMin_boxK` also needs the base value `1/(C D)` and the out-of-box values from `wMin_out` to be
dominated, and the plain bound `√3 · max/(C²D²√(C+D))` cannot give that with κ < 1. These use the sharper linear
lower bound `(262 C + 164 D)/100 ≤ psiG0 · C² D² √(C+D)` together with the position of the box exit. -/

namespace HPoly
theorem evalH_l262 (X Y : ℝ) : evalH [164, 262] X Y = 164 * Y + 262 * X := by simp [evalH]; ring
def loGBl : FPoly := [(100000, [⟨[164, 262], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loGl_ident (C D : ℝ) : fEvR loGA C D - fEvR loGBl C D =
    P_G C D - 100000 * (164 * D + 262 * C) * (C + D) * DR_B6 C D * Q_F C D := by
  simp only [loGA, loGBl, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pGn, evalH_qFn3, evalH_g11, evalH_l262]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loGl_cert : checkPiecesF loGA loGBl 36 462 ((0, 1) :: bpF30) = true := by
  decide +kernel
end HPoly

theorem psiG0_lowerL {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) ≤ psiG0 C D := by
  unfold psiG0
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_G C D - 100000 * (164 * D + 262 * C) * (C + D) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loGA HPoly.loGBl 36 462 HPoly.bpF30 1 HPoly.loGl_cert (by decide) C D hC hD
    have hid := HPoly.loGl_ident C D
    linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C + D) := by positivity
  have hid : (262 * C + 164 * D) / 100 * (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D) =
      (100000 * (164 * D + 262 * C) * (C + D) * DR_B6 C D * Q_F C D) * (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm


/-! #### Reuse of `psiG0` as `phiG` (`twoA = 7`, `rho = 5101/10000`, `rhoEO = 4250/10000`) for `S1` -/

namespace HPoly
def eGA : FPoly := [(3400, [⟨pGn, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩, ⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩, ⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]
def eGB : FPoly := [
  (1, [⟨pGn, 2, 0, 0, 1, 1⟩, ⟨[2000000, 5828000, 3999396], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]),
  (1, [⟨pGn, 2, 0, 1, 1, 1⟩, ⟨[2000000, 7464000, 5999824], 1, 0, 0, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩, ⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem eG_ident (C D : ℝ) : fEvR eGA C D - fEvR eGB C D =
    (3400 : ℝ) * P_G C D * (C + D) ^ 2 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * DR_B6 (2 * C) D * Q_F (2 * C) D) *
      ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))
    - (P_G (2 * C) D * ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) * (C + D) ^ 3 * DR_B6 C D * Q_F C D *
        ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))
      + P_G (2 * C) (C + D) * ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) * D ^ 2 * (C + D) * DR_B6 C D * Q_F C D *
        ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * DR_B6 (2 * C) D * Q_F (2 * C) D)) := by
  simp only [eGA, eGB, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pGn, evalH_qFn3, evalH_g21, evalH_g31, evalH_g11, evalH_gdd, evalH_tE, evalH_tO0, evalH_nE, evalH_nO0]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE; generalize DR_B6 (2 * C) (C + D) = dO0
  ring

set_option maxRecDepth 100000 in
theorem eG_cert : checkPiecesF eGA eGB 112 1520 ((1, 1) :: bpFEO) = true := by decide +kernel
end HPoly

def rhoEOG : ℝ := 4250 / 10000

theorem psiGr_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * psiGr (2 * C) D +
    ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * psiGr (2 * C) (C + D) ≤
    rhoEOG * psiGr C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  have h := HPoly.checkPiecesF_sound HPoly.eGA HPoly.eGB 112 1520 HPoly.bpFEO 1 1 HPoly.eG_cert (by decide) C D hC hD (by simpa using hCD)
  have h2 : 0 ≤ HPoly.fEvR HPoly.eGA C D - HPoly.fEvR HPoly.eGB C D := by linarith
  rw [HPoly.eG_ident] at h2
  unfold psiGr rhoEOG
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  rw [h31]
  generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢
  have hTE : 0 < 1414 * C + 1000 * D := by positivity
  have hTO0 : 0 < 1732 * C + 1000 * D := by positivity
  set M := (10000000 * 2000 * 4 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 2 * ((C + D) * d0) * q0 *
      ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0) with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((4250 / 10000 : ℝ) * (P_G C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * d0) * q0)) -
      (((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * (P_G (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * dE) * qe)) +
       ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * (P_G (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * ((3 * C + D) * dO0) * qo0)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((4250 / 10000 : ℝ) * (P_G C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * d0) * q0)) -
      (((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * (P_G (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * dE) * qe)) +
       ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * (P_G (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * ((3 * C + D) * dO0) * qo0)))) =
      (3400 : ℝ) * P_G C D * (C + D) ^ 2 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0)
      - (P_G (2 * C) D * ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) * (C + D) ^ 3 * d0 * q0 * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0)
        + P_G (2 * C) (C + D) * ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) * D ^ 2 * (C + D) * d0 * q0 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe)) := by
    rw [hMdef]; field_simp; ring
  rw [hclear]; exact h2

theorem psiG0_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    psiG0 (2 * C) D + psiG0 (2 * C) (C + D) ≤ rhoEOG * psiG0 C D := by
  have hC : 0 < C := lt_of_lt_of_le hD hCD
  have hCDpos : 0 < C + D := by positivity
  have hE := psiG0_child (x := 2 * C) (y := D) (a := C + D) (b := 2 * C + D) (T := 1414 * C + 1000 * D) (by positivity) hD hCDpos (by positivity) rfl
  have hO0 := psiG0_child (x := 2 * C) (y := C + D) (a := C + D) (b := 3 * C + D) (T := 1732 * C + 1000 * D) (by positivity) hCDpos hCDpos (by positivity) (by ring)
  have hr := psiGr_eo0_contract hD hCD
  have hs : 0 ≤ 1 / Real.sqrt (C + D) := by positivity
  rw [psiG0_eq hC hD]
  have := mul_le_mul_of_nonneg_left hr hs
  nlinarith

noncomputable def phiG (C D : ℝ) : ℝ := (863 / 1000 : ℝ) * psiG0 C D

theorem phiG_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiG C D := by
  unfold phiG
  have hl := psiG0_lowerL hC hD
  have hpos : 0 < ((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) := by positivity
  have : 0 < psiG0 C D := lt_of_lt_of_le hpos hl
  positivity

theorem phiG_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiG (2 * C) D + phiG (2 * C) (C + D) + phiG (2 * D) (C + D) ≤ muG * phiG C D := by
  unfold phiG; have := psiG0_contract hC hD; nlinarith

theorem phiG_eo0_contract {C D : ℝ} (hD : 0 < D) (hCD : D ≤ C) :
    phiG (2 * C) D + phiG (2 * C) (C + D) ≤ rhoEOG * phiG C D := by
  unfold phiG; have := psiG0_eo0_contract hD hCD; nlinarith

theorem phiG_inv {C D M Mq : ℝ} (hC : 0 < C) (hD : 0 < D) (_hM : 0 < M) (hMq : 0 < Mq)
    (hCD : C * D ≤ M) (hq4 : M ^ 3 ≤ Mq ^ 4) :
    1 / (C * D) ≤ (Mq / 2) * phiG C D := by
  have hfl : (863 / 1000 : ℝ) * (((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D))) ≤ phiG C D :=
    mul_le_mul_of_nonneg_left (psiG0_lowerL hC hD) (by norm_num)
  have hpow : (C * D) ^ 3 ≤ Mq ^ 4 := (pow_le_pow_left₀ (by positivity) hCD 3).trans hq4
  have h4 : 4 * (C * D) ≤ (C + D) ^ 2 := by nlinarith [sq_nonneg (C - D)]
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hle4 : (200000 * C * D) ^ 4 ≤ (141532 * Mq * Real.sqrt (C + D)) ^ 4 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    have hs4 : Real.sqrt (C + D) ^ 4 = (C + D) ^ 2 := by
      calc Real.sqrt (C + D) ^ 4 = (Real.sqrt (C + D) ^ 2) ^ 2 := by ring
        _ = (C + D) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    rw [hs4]
    have hmul : 4 * (C * D) ^ 4 ≤ Mq ^ 4 * (C + D) ^ 2 := by
      have h := mul_le_mul hpow h4 (by positivity) (by positivity)
      linarith [show (C * D) ^ 3 * (4 * (C * D)) = 4 * (C * D) ^ 4 by ring]
    have hc : (200000 : ℝ) ^ 4 ≤ 4 * (141532 : ℝ) ^ 4 := by norm_num
    have h1 : (200000 : ℝ) ^ 4 * (C * D) ^ 4 ≤ (141532 : ℝ) ^ 4 * (4 * (C * D) ^ 4) := by
      have hcd4 : 0 ≤ (C * D) ^ 4 := by positivity
      nlinarith
    have h2 : (141532 : ℝ) ^ 4 * (4 * (C * D) ^ 4) ≤ (141532 : ℝ) ^ 4 * (Mq ^ 4 * (C + D) ^ 2) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    linarith [show (200000 : ℝ) ^ 4 * C ^ 4 * D ^ 4 = (200000 : ℝ) ^ 4 * (C * D) ^ 4 by ring,
      show (141532 : ℝ) ^ 4 * Mq ^ 4 * (C + D) ^ 2 = (141532 : ℝ) ^ 4 * (Mq ^ 4 * (C + D) ^ 2) by ring]
  have hle : 200000 * C * D ≤ 141532 * Mq * Real.sqrt (C + D) :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hle4
  have h1 : 1 / (C * D) ≤ (Mq / 2) * ((863 / 1000 : ℝ) * (((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)))) := by
    have hlin : 164 * (C + D) ≤ 262 * C + 164 * D := by linarith
    have hstep1 : (141532 / 200000 : ℝ) * Mq * Real.sqrt (C + D) / (C ^ 2 * D ^ 2) ≤
        (Mq / 2) * ((863 / 1000 : ℝ) * (((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)))) := by
      have heq : (141532 / 200000 : ℝ) * Mq * Real.sqrt (C + D) / (C ^ 2 * D ^ 2) =
          (Mq / 2) * ((863 / 1000 : ℝ) * (((164 * (C + D)) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)))) := by
        have hsq' : Real.sqrt (C + D) * Real.sqrt (C + D) = C + D := Real.mul_self_sqrt (by positivity)
        field_simp [hC.ne', hD.ne', hs.ne']; nlinarith [hsq']
      rw [heq]; gcongr
    have hstep0 : 1 / (C * D) ≤ (141532 / 200000 : ℝ) * Mq * Real.sqrt (C + D) / (C ^ 2 * D ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hl : 1 * (C ^ 2 * D ^ 2) = (C * D) * (C * D) := by ring
      rw [hl]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hstep0.trans hstep1
  exact h1.trans (mul_le_mul_of_nonneg_left hfl (by positivity))

theorem phiG_11_le : phiG 1 1 ≤ 2614044045 / 1000000000 := by unfold phiG; have := psiG0_11_le; linarith
theorem phiG_21_le : phiG 2 1 ≤ 870685247 / 1000000000 := by unfold phiG; have := psiG0_21_le; linarith

theorem SAG_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    334761336 / 1000000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil, phiG]
  norm_num
  have h0 := psiG0_le_of_sqrt (C := 4) (D := 1) (s := (22360679774 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := psiG0_le_of_sqrt (C := 4) (D := 3) (s := (26457513110 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_G Q_F at h0 h1
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero] at h0 h1
  norm_num at h0 h1
  linarith

theorem SAG_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    123039805 / 1000000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil, phiG]
  norm_num
  have h0 := psiG0_le_of_sqrt (C := 8) (D := 1) (s := (30000000000 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := psiG0_le_of_sqrt (C := 8) (D := 5) (s := (36055512754 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := psiG0_le_of_sqrt (C := 8) (D := 3) (s := (33166247903 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := psiG0_le_of_sqrt (C := 8) (D := 7) (s := (38729833462 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_G Q_F at h0 h1 h2 h3
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  linarith

theorem SAG_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    44237694 / 1000000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil, phiG]
  norm_num
  have h0 := psiG0_le_of_sqrt (C := 16) (D := 1) (s := (41231056256 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := psiG0_le_of_sqrt (C := 16) (D := 9) (s := (50000000000 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := psiG0_le_of_sqrt (C := 16) (D := 5) (s := (45825756949 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := psiG0_le_of_sqrt (C := 16) (D := 13) (s := (53851648071 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := psiG0_le_of_sqrt (C := 16) (D := 3) (s := (43588989435 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := psiG0_le_of_sqrt (C := 16) (D := 11) (s := (51961524227 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := psiG0_le_of_sqrt (C := 16) (D := 7) (s := (47958315233 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := psiG0_le_of_sqrt (C := 16) (D := 15) (s := (55677643628 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_G Q_F at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  linarith


def fwdSpecG : FwdSpec where
  twoA := 7; htwoA := by decide
  phi := phiG; rho := muG; rhoEO := rhoEOG
  hrho_nn := by unfold muG; norm_num
  hrhoEO_nn := by unfold rhoEOG; norm_num
  hpos := fun _ _ hC hD => phiG_pos hC hD
  hcontract := fun _ _ hC hD => phiG_contract hC hD
  heo0 := fun _ _ hD hCD => phiG_eo0_contract hD hCD
  hinv := fun _ _ _ _ hC hD hM hMq hCD hq4 => phiG_inv hC hD hM hMq hCD hq4

noncomputable def psiG (C D : ℝ) : ℝ := (123 / 200 : ℝ) * psiG0 C D

theorem psiG_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ psiG C D := by
  unfold psiG; have := psiG0_nonneg hC hD; positivity

theorem psiG_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    psiG (2 * C) D + psiG (2 * C) (C + D) + psiG (2 * D) (C + D) ≤ muG * psiG C D := by
  unfold psiG; have := psiG0_contract hC hD; nlinarith

theorem psiG_21_le : psiG 2 1 ≤ (31023837 / 50000000 : ℝ) := by
  unfold psiG; have := psiG0_21_le; linarith

theorem psiG_11_le : psiG 1 1 ≤ (1862847147 / 1000000000 : ℝ) := by
  unfold psiG; have := psiG0_11_le; linarith

theorem SG2_le : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    (238561091 / 1000000000 : ℝ) := by
  unfold psiG; rw [List.sum_map_mul_left]; have := SG20_le; linarith

theorem SG3_le : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    (87681901 / 1000000000 : ℝ) := by
  unfold psiG; rw [List.sum_map_mul_left]; have := SG30_le; linarith

/-! Polynomial inequalities behind the box exits (`κ² = 15129/40000`, `ℓ(a,b) = (262 a + 164 b)/100`). -/

theorem kap_exE {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) (_hout : X < 2 * C) :
    (2 * C) ^ 2 * (2 * C + D) ≤ 15129 / 40000 * X * ((262 * (2 * C) + 164 * D) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, sq_nonneg (C - D), mul_le_mul_of_nonneg_right hCX (sq_nonneg (262 * (2 * C) + 164 * D)),
    mul_le_mul_of_nonneg_right hDX (sq_nonneg (262 * (2 * C) + 164 * D))]

theorem kap_exO0a {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (_hDC : D ≤ C) (hX : C + D ≤ X) :
    (2 * C) ^ 2 * (2 * C + (C + D)) ≤ 15129 / 40000 * X * ((262 * (2 * C) + 164 * (C + D)) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, mul_le_mul_of_nonneg_right hX (sq_nonneg (262 * (2 * C) + 164 * (C + D)))]

theorem kap_exO0b {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (_hCD : C ≤ D) (hX1 : D ≤ X) (hX2 : 2 * C ≤ X) :
    (C + D) ^ 2 * (2 * C + (C + D)) ≤ 15129 / 40000 * X * ((262 * (2 * C) + 164 * (C + D)) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, mul_le_mul_of_nonneg_right hX1 (sq_nonneg (262 * (2 * C) + 164 * (C + D))),
    mul_le_mul_of_nonneg_right hX2 (sq_nonneg (262 * (2 * C) + 164 * (C + D)))]

theorem kap_exO1a {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (_hCD : C ≤ D) (hX : C + D ≤ X) :
    (2 * D) ^ 2 * (2 * D + (C + D)) ≤ 15129 / 40000 * X * ((262 * (2 * D) + 164 * (C + D)) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, mul_le_mul_of_nonneg_right hX (sq_nonneg (262 * (2 * D) + 164 * (C + D)))]

theorem kap_exO1b {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (_hDC : D ≤ C) (hX1 : C ≤ X) (hX2 : 2 * D ≤ X) :
    (C + D) ^ 2 * (2 * D + (C + D)) ≤ 15129 / 40000 * X * ((262 * (2 * D) + 164 * (C + D)) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, mul_le_mul_of_nonneg_right hX1 (sq_nonneg (262 * (2 * D) + 164 * (C + D))),
    mul_le_mul_of_nonneg_right hX2 (sq_nonneg (262 * (2 * D) + 164 * (C + D)))]

theorem kap_exBase {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    C ^ 2 * D ^ 2 * (C + D) ≤ 15129 / 40000 * X ^ 3 * ((262 * C + 164 * D) / 100) ^ 2 := by
  have hS : 0 < C + D := by linarith
  have h1 : C * D ≤ X * X := mul_le_mul hCX hDX hD.le (by linarith)
  have h2 : C * D ≤ X * (C + D) := by nlinarith
  have h3 : (C + D) ^ 2 ≤ 15129 / 40000 * ((262 * C + 164 * D) / 100) ^ 2 := by nlinarith
  have hCD : 0 < C * D := mul_pos hC hD
  calc C ^ 2 * D ^ 2 * (C + D) = (C * D) * ((C * D) * (C + D)) := by ring
    _ ≤ (X * X) * ((X * (C + D)) * (C + D)) := by
        apply mul_le_mul h1 _ (by positivity) (by nlinarith)
        exact mul_le_mul_of_nonneg_right h2 hS.le
    _ = X ^ 3 * (C + D) ^ 2 := by ring
    _ ≤ X ^ 3 * (15129 / 40000 * ((262 * C + 164 * D) / 100) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith) 3)
    _ = _ := by ring

theorem kap_sqrt_eq (X L : ℝ) (hX : 0 ≤ X) (hL : 0 ≤ L) :
    Real.sqrt (15129 / 40000 * X * L ^ 2) = (123 / 200) * Real.sqrt X * L := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hL]
  rw [show (15129 / 40000 : ℝ) = (123 / 200) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Exit values: a child of an in-box node that leaves the box is dominated by the scaled potential. -/
theorem psiG_exit (X C D a b : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X)
    (hform : (a = 2 * C ∧ b = D) ∨ (a = 2 * C ∧ b = C + D) ∨ (a = 2 * D ∧ b = C + D))
    (hout : X < a ∨ X < b) (hmin : min a b ≤ X) :
    X / (a * b * min a b) ≤ X * Real.sqrt X * psiG a b := by
  have hX0 : 0 < X := by linarith
  have ha : 0 < a := by rcases hform with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hb : 0 < b := by rcases hform with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> linarith
  have hkey : (max a b) ^ 2 * (a + b) ≤ 15129 / 40000 * X * ((262 * a + 164 * b) / 100) ^ 2 := by
    rcases hform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2C : X < 2 * C := by
        rcases hout with h | h
        · exact h
        · linarith
      rw [max_eq_left (by linarith)]
      exact kap_exE hC hD hCX hDX h2C
    · rcases le_total D C with hDC | hCD
      · rw [max_eq_left (by linarith)]
        have hm : C + D ≤ X := by rwa [min_eq_right (by linarith)] at hmin
        exact kap_exO0a hC hD hDC hm
      · rw [max_eq_right (by linarith)]
        have hm : 2 * C ≤ X := by rwa [min_eq_left (by linarith)] at hmin
        exact kap_exO0b hC hD hCD hDX hm
    · rcases le_total C D with hCD | hDC
      · rw [max_eq_left (by linarith)]
        have hm : C + D ≤ X := by rwa [min_eq_right (by linarith)] at hmin
        exact kap_exO1a hC hD hCD hm
      · rw [max_eq_right (by linarith)]
        have hm : 2 * D ≤ X := by rwa [min_eq_left (by linarith)] at hmin
        exact kap_exO1b hC hD hDC hCX hm
  have hmaxpos : 0 < max a b := lt_max_of_lt_left ha
  have hminpos : 0 < min a b := lt_min ha hb
  have hLpos : 0 ≤ (262 * a + 164 * b) / 100 := by positivity
  have hs : 0 < Real.sqrt (a + b) := Real.sqrt_pos.mpr (by positivity)
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hmono : max a b * Real.sqrt (a + b) ≤ (123 / 200) * Real.sqrt X * ((262 * a + 164 * b) / 100) := by
    rw [← kap_sqrt_eq X _ hX0.le hLpos,
      show max a b * Real.sqrt (a + b) = Real.sqrt ((max a b) ^ 2 * (a + b)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hmaxpos.le]]
    exact Real.sqrt_le_sqrt hkey
  have hab : a * b = min a b * max a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; ring
  have hstep : X / (a * b * min a b) ≤
      X * Real.sqrt X * ((123 / 200) * (((262 * a + 164 * b) / 100) / (a ^ 2 * b ^ 2 * Real.sqrt (a + b)))) := by
    rw [div_le_iff₀ (by positivity)]
    have e : X * Real.sqrt X * ((123 / 200) * (((262 * a + 164 * b) / 100) / (a ^ 2 * b ^ 2 * Real.sqrt (a + b)))) *
        (a * b * min a b) = X * ((123 / 200) * Real.sqrt X * ((262 * a + 164 * b) / 100)) / (max a b * Real.sqrt (a + b)) := by
      rw [show a ^ 2 * b ^ 2 = (a * b) * (a * b) by ring, hab]
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hmono hX0.le
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold psiG
  exact mul_le_mul_of_nonneg_left (psiG0_lowerL ha hb) (by norm_num)

/-- Base values: `1/(C D) ≤ X √X psiG(C, D)` inside the box. -/
theorem psiG_base (X C D : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    1 / (C * D) ≤ X * Real.sqrt X * psiG C D := by
  have hX0 : 0 < X := by linarith
  have hkey := kap_exBase hC hD hCX hDX
  have hLpos : 0 ≤ (262 * C + 164 * D) / 100 := by positivity
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hmono : C * D * Real.sqrt (C + D) ≤ X * ((123 / 200) * Real.sqrt X * ((262 * C + 164 * D) / 100)) := by
    have h1 : C * D * Real.sqrt (C + D) = Real.sqrt (C ^ 2 * D ^ 2 * (C + D)) := by
      rw [Real.sqrt_mul (by positivity), show C ^ 2 * D ^ 2 = (C * D) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h2 : X * ((123 / 200) * Real.sqrt X * ((262 * C + 164 * D) / 100)) =
        Real.sqrt (15129 / 40000 * X ^ 3 * ((262 * C + 164 * D) / 100) ^ 2) := by
      rw [show 15129 / 40000 * X ^ 3 * ((262 * C + 164 * D) / 100) ^ 2 =
          X ^ 2 * (15129 / 40000 * X * ((262 * C + 164 * D) / 100) ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hX0.le, kap_sqrt_eq X _ hX0.le hLpos]
    rw [h1, h2]; exact Real.sqrt_le_sqrt hkey
  have hstep : 1 / (C * D) ≤
      X * Real.sqrt X * ((123 / 200) * (((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)))) := by
    rw [div_le_iff₀ (by positivity)]
    have e : X * Real.sqrt X * ((123 / 200) * (((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)))) *
        (C * D) = X * ((123 / 200) * Real.sqrt X * ((262 * C + 164 * D) / 100)) / (C * D * Real.sqrt (C + D)) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]
    exact hmono
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold psiG
  exact mul_le_mul_of_nonneg_left (psiG0_lowerL hC hD) (by norm_num)

/-- `f_X(C, D) = [min(C, D) ≤ X] / (C D)`. -/
noncomputable def fMinInv (X : ℝ) (C D : Nat) : ℝ :=
  if min (C : ℝ) (D : ℝ) ≤ X then 1 / ((C : ℝ) * (D : ℝ)) else 0

/-- `Σ_{|γ| = n} [min(runF (C,D) γ) ≤ X] / (C_n D_n)`. -/
noncomputable def wMin (X : ℝ) (n C D : Nat) : ℝ :=
  ((pathsOf allKinds n).map (fun γ => fMinInv X (runF (C, D) γ).1 (runF (C, D) γ).2)).sum

theorem fMinInv_nonneg (X : ℝ) (C D : Nat) : 0 ≤ fMinInv X C D := by
  unfold fMinInv; split_ifs <;> positivity

theorem wMin_succ (X : ℝ) (n C D : Nat) :
    wMin X (n + 1) C D = wMin X n (2 * C) D + wMin X n (2 * C) (C + D) + wMin X n (2 * D) (C + D) := by
  unfold wMin
  rw [pathsOf_allKinds_succ]
  simp only [runF_cons, stepF]
  ring

theorem wMin_zero (X : ℝ) (C D : Nat) : wMin X 0 C D = fMinInv X C D := by
  simp [wMin, pathsOf, runF]

theorem wMin_nonneg (X : ℝ) (n C D : Nat) : 0 ≤ wMin X n C D := by
  unfold wMin
  apply List.sum_nonneg
  intro y hy
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy
  exact fMinInv_nonneg _ _ _

theorem wMin_dead (X : ℝ) (n C D : Nat) (h : X < (C : ℝ)) (h' : X < (D : ℝ)) :
    wMin X n C D = 0 := by
  unfold wMin
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy
  have hm := runF_min_ge γ C D
  have hmR : (min (C : ℝ) (D : ℝ)) ≤ min ((runF (C, D) γ).1 : ℝ) ((runF (C, D) γ).2 : ℝ) := by
    have : ((min C D : Nat) : ℝ) ≤ ((min (runF (C, D) γ).1 (runF (C, D) γ).2 : Nat) : ℝ) := by exact_mod_cast hm
    simpa only [Nat.cast_min] using this
  unfold fMinInv
  rw [if_neg]
  intro hle
  have : X < min (C : ℝ) (D : ℝ) := lt_min h h'
  linarith

theorem wMin_B (X : ℝ) (n C D : Nat) (hC : 0 < C) (hD0 : 0 < D) (hD : X < (D : ℝ)) :
    wMin X n C D ≤ if (2 : ℝ) ^ n * (C : ℝ) ≤ X then 1 / ((C : ℝ) * (D : ℝ)) else 0 := by
  induction n generalizing C D with
  | zero =>
    rw [wMin_zero]; unfold fMinInv
    by_cases hCX : (C : ℝ) ≤ X
    · rw [if_pos (min_le_of_left_le hCX), if_pos (by rw [pow_zero, one_mul]; exact hCX)]
    · push_neg at hCX
      rw [if_neg (not_le.mpr (lt_min hCX hD))]
      split_ifs <;> positivity
  | succ n ih =>
    rw [wMin_succ]
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hD0R : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hCD : X < ((C + D : Nat) : ℝ) := by push_cast; linarith
    have h1 := ih (2 * C) D (by omega) hD0 hD
    have h2 := ih (2 * C) (C + D) (by omega) (by omega) hCD
    have h3 : wMin X n (2 * D) (C + D) = 0 := by
      apply wMin_dead X n _ _ _ hCD
      push_cast; linarith [hD0R]
    rw [h3, add_zero]
    have he : (2 : ℝ) ^ n * ((2 * C : Nat) : ℝ) = (2 : ℝ) ^ (n + 1) * (C : ℝ) := by push_cast; ring
    rw [he] at h1 h2
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
    split_ifs at h1 h2 ⊢ with hc
    · have e1 : 1 / (((2 * C : Nat) : ℝ) * (D : ℝ)) = 1 / (2 * ((C : ℝ) * (D : ℝ))) := by push_cast; ring
      have e2 : 1 / (((2 * C : Nat) : ℝ) * ((C + D : Nat) : ℝ)) ≤ 1 / (2 * ((C : ℝ) * (D : ℝ))) := by
        push_cast
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      rw [e1] at h1
      have : 1 / (2 * ((C : ℝ) * (D : ℝ))) + 1 / (2 * ((C : ℝ) * (D : ℝ))) = 1 / ((C : ℝ) * (D : ℝ)) := by
        field_simp; ring
      linarith
    · linarith

theorem wMin_A (X : ℝ) (hX : 0 ≤ X) (n C D : Nat) (hD : 0 < D) (hC : X < (C : ℝ)) :
    wMin X n C D ≤ min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / ((C : ℝ) * (D : ℝ)) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  induction n generalizing C with
  | zero =>
    have hCR : (0 : ℝ) < C := by linarith
    rw [wMin_zero]; unfold fMinInv
    split_ifs with h
    · have hDX : (D : ℝ) ≤ X := by
        rcases min_le_iff.mp h with h1 | h1
        · linarith
        · exact h1
      have : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ 0)) = 1 := by
        apply min_eq_left; rw [pow_zero, mul_one, le_div_iff₀ hDR]; linarith
      rw [this]
    · positivity
  | succ n ih =>
    have hCR : (0 : ℝ) < C := by linarith
    rw [wMin_succ]
    have hC2 : X < ((2 * C : Nat) : ℝ) := by push_cast; linarith
    have h1 := ih (2 * C) hC2
    have h2 : wMin X n (2 * C) (C + D) = 0 := by
      apply wMin_dead X n _ _ hC2
      push_cast; linarith
    have hCD : X < ((C + D : Nat) : ℝ) := by push_cast; linarith
    have h3 := wMin_B X n (2 * D) (C + D) (by omega) (by omega) hCD
    rw [h2, add_zero]
    have he : (2 : ℝ) ^ n * ((2 * D : Nat) : ℝ) = (2 : ℝ) ^ (n + 1) * (D : ℝ) := by push_cast; ring
    rw [he] at h3
    have e1 : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / (((2 * C : Nat) : ℝ) * (D : ℝ)) =
        (min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / 2) / ((C : ℝ) * (D : ℝ)) := by
      push_cast; field_simp
    rw [e1] at h1
    have hm1 : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) ≤ 1 := min_le_left _ _
    have hm2 : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) ≤ X / ((D : ℝ) * (2 : ℝ) ^ n) := min_le_right _ _
    have hpos : (0 : ℝ) < (C : ℝ) * (D : ℝ) := by positivity
    split_ifs at h3 with hc
    · -- 2^(n+1) D ≤ X : target min = 1
      have hmin1 : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ (n + 1))) = 1 := by
        apply min_eq_left; rw [le_div_iff₀ (by positivity)]; linarith
      rw [hmin1]
      have e2 : 1 / (((2 * D : Nat) : ℝ) * ((C + D : Nat) : ℝ)) ≤ (1 / 2) / ((C : ℝ) * (D : ℝ)) := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) hpos]
        nlinarith
      have : (min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / 2) / ((C : ℝ) * (D : ℝ)) ≤ (1 / 2) / ((C : ℝ) * (D : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) hpos.le
      have h12 : (1 / 2 : ℝ) / ((C : ℝ) * (D : ℝ)) + (1 / 2) / ((C : ℝ) * (D : ℝ)) = 1 / ((C : ℝ) * (D : ℝ)) := by ring
      linarith
    · have key : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / 2 / ((C : ℝ) * (D : ℝ)) ≤
          min 1 (X / ((D : ℝ) * (2 : ℝ) ^ (n + 1))) / ((C : ℝ) * (D : ℝ)) := by
        apply div_le_div_of_nonneg_right _ hpos.le
        apply le_min
        · linarith
        · have : X / ((D : ℝ) * (2 : ℝ) ^ (n + 1)) = X / ((D : ℝ) * (2 : ℝ) ^ n) / 2 := by
            rw [pow_succ]; field_simp
          rw [this]; linarith
      linarith

/-- Outside the box (`X < max`): `wMin ≤ X / (2^n C D min(C,D))`. -/
theorem wMin_out (X : ℝ) (hX : 0 ≤ X) (n C D : Nat) (hC : 0 < C) (hD : 0 < D)
    (hout : X < (C : ℝ) ∨ X < (D : ℝ)) :
    wMin X n C D ≤ X / ((2 : ℝ) ^ n * ((C : ℝ) * (D : ℝ)) * min (C : ℝ) (D : ℝ)) := by
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hpos : 0 ≤ X / ((2 : ℝ) ^ n * ((C : ℝ) * (D : ℝ)) * min (C : ℝ) (D : ℝ)) := by positivity
  by_cases hboth : X < (C : ℝ) ∧ X < (D : ℝ)
  · rw [wMin_dead X n C D hboth.1 hboth.2]; exact hpos
  · rcases hout with h | h
    · have hDX : (D : ℝ) ≤ X := by by_contra hh; push_neg at hh; exact hboth ⟨h, hh⟩
      have hmin : min (C : ℝ) (D : ℝ) = D := min_eq_right (by linarith)
      rw [hmin]
      refine (wMin_A X hX n C D hD h).trans ?_
      have := min_le_right 1 (X / ((D : ℝ) * (2 : ℝ) ^ n))
      calc min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / ((C : ℝ) * (D : ℝ))
          ≤ (X / ((D : ℝ) * (2 : ℝ) ^ n)) / ((C : ℝ) * (D : ℝ)) := div_le_div_of_nonneg_right this (by positivity)
        _ = X / ((2 : ℝ) ^ n * ((C : ℝ) * (D : ℝ)) * (D : ℝ)) := by field_simp
    · have hCX : (C : ℝ) ≤ X := by by_contra hh; push_neg at hh; exact hboth ⟨hh, h⟩
      have hmin : min (C : ℝ) (D : ℝ) = C := min_eq_left (by linarith)
      rw [hmin]
      refine (wMin_B X n C D hC hD h).trans ?_
      split_ifs with hc
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 : ℝ) ^ n * C * (C * D) ≤ X * (C * D) := mul_le_mul_of_nonneg_right hc (by positivity)
        nlinarith
      · positivity

/-- Box-phase-limited decay factor `μ^min(n,m) · (1/2)^(n - min(n,m))`.  Inside the box
`C, D ≤ X` the product `C·D` at least doubles per step, so a path can stay in the box for at most
`m` steps once `X² < 2^m·C·D`; afterwards the weight halves exactly. -/
noncomputable def phM (μ : ℝ) (m n : Nat) : ℝ := μ ^ min n m * (1 / 2 : ℝ) ^ (n - min n m)

theorem phM_zero_n (μ : ℝ) (m : Nat) : phM μ m 0 = 1 := by simp [phM]

theorem phM_succ (μ : ℝ) (m n : Nat) : phM μ (m + 1) (n + 1) = μ * phM μ m n := by
  unfold phM
  rw [show min (n + 1) (m + 1) = min n m + 1 by omega, show n + 1 - (min n m + 1) = n - min n m by omega, pow_succ]
  ring

theorem phM_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (m n : Nat) : 0 ≤ phM μ m n := by unfold phM; positivity

theorem phM_shift (μ : ℝ) (m n j : Nat) (hjm : j ≤ m) (hjn : j ≤ n) :
    phM μ m n = μ ^ j * phM μ (m - j) (n - j) := by
  unfold phM
  rw [show min n m = min (n - j) (m - j) + j by omega,
    show n - (min (n - j) (m - j) + j) = n - j - min (n - j) (m - j) by omega, pow_add]
  ring

theorem phM_ratio_aux (μ : ℝ) (a k r : Nat) :
    μ ^ (a + k) * (1 / 2 : ℝ) ^ r = μ ^ a * (1 / 2 : ℝ) ^ (r + k) * (2 * μ) ^ k := by
  rw [pow_add, pow_add, mul_pow]
  have h : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(μ ^ a * μ ^ k * (1 / 2 : ℝ) ^ r)) * h

theorem phM_ratio (μ : ℝ) {m m' : Nat} (h : m ≤ m') (n : Nat) :
    phM μ m' n = phM μ m n * (2 * μ) ^ (min n m' - min n m) := by
  unfold phM
  have h1 : min n m ≤ min n m' := min_le_min_left n h
  have h2 : min n m' ≤ n := min_le_left _ _
  have e := phM_ratio_aux μ (min n m) (min n m' - min n m) (n - min n m')
  rw [show min n m + (min n m' - min n m) = min n m' by omega,
    show n - min n m' + (min n m' - min n m) = n - min n m by omega] at e
  exact e

theorem phM_mono {μ : ℝ} (hμ : 1 / 2 ≤ μ) {m m' : Nat} (h : m ≤ m') (n : Nat) :
    phM μ m n ≤ phM μ m' n := by
  rw [phM_ratio μ h n]
  exact le_mul_of_one_le_right (phM_nonneg (by linarith) m n) (one_le_pow₀ (by linarith))

theorem phM_le_succ {μ : ℝ} (hμ : 1 / 2 ≤ μ) (m n : Nat) : phM μ (m + 1) n ≤ 2 * μ * phM μ m n := by
  rw [phM_ratio μ (Nat.le_succ m) n]
  have h0 := phM_nonneg (show (0 : ℝ) ≤ μ by linarith) m n
  rcases (show min n (m + 1) - min n m = 0 ∨ min n (m + 1) - min n m = 1 by omega) with h | h <;> rw [h]
  · rw [pow_zero]; nlinarith
  · rw [pow_one]; nlinarith

theorem half_pow_le_phM {μ : ℝ} (hμ : 1 / 2 ≤ μ) (m n : Nat) : (1 / 2 : ℝ) ^ n ≤ phM μ m n := by
  have h0 : phM μ 0 n = (1 / 2 : ℝ) ^ n := by simp [phM]
  rw [← h0]; exact phM_mono hμ (Nat.zero_le m) n

theorem runF_prod_ge (γ : List StepKind) (C D : Nat) :
    2 ^ γ.length * (C * D) ≤ (runF (C, D) γ).1 * (runF (C, D) γ).2 := by
  induction γ generalizing C D with
  | nil => simp [runF]
  | cons k γ ih =>
    rw [runF_cons, List.length_cons, pow_succ]
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 : 2 * (C * D) ≤ (stepF k (C, D)).1 * (stepF k (C, D)).2 := by
      cases k <;> simp only [stepF] <;> nlinarith
    calc 2 ^ γ.length * 2 * (C * D) = 2 ^ γ.length * (2 * (C * D)) := by ring
      _ ≤ 2 ^ γ.length * ((stepF k (C, D)).1 * (stepF k (C, D)).2) := Nat.mul_le_mul_left _ h2
      _ ≤ _ := h1

section Box
variable (Ψ : ℝ → ℝ → ℝ) (μ : ℝ)

/-- Box bound: with a contracting potential `Ψ` (rate `μ ≥ 1/2`) bounded below by
`2 (C+D) / (C² D² √(C+D))`, `wMin X n C D ≤ X √X μ^n Ψ(C, D)` whenever `C, D ≤ X`. -/
theorem wMin_box (hμ : 1 / 2 ≤ μ)
    (hcon : ∀ C D : ℝ, 0 < C → 0 < D → Ψ (2 * C) D + Ψ (2 * C) (C + D) + Ψ (2 * D) (C + D) ≤ μ * Ψ C D)
    (hlow : ∀ C D : ℝ, 0 < C → 0 < D → (17321 / 10000 : ℝ) * max C D / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) ≤ Ψ C D)
    (X : ℝ) (n m C D : Nat) (hC : 0 < C) (hD : 0 < D) (hCX : (C : ℝ) ≤ X) (hDX : (D : ℝ) ≤ X)
    (hm : X ^ 2 < (2 : ℝ) ^ m * ((C : ℝ) * (D : ℝ))) :
    wMin X n C D ≤ X * Real.sqrt X * phM μ m n * Ψ C D := by
  have hμ0 : 0 < μ := by linarith
  -- lower bound used both at n = 0 and for children leaving the box
  have hPsi0 : ∀ C D : ℝ, 0 < C → 0 < D → 0 ≤ Ψ C D := fun C D hC hD =>
    le_trans (by positivity) (hlow C D hC hD)
  induction n generalizing m C D with
  | zero =>
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hX0 : 0 < X := by linarith
    rw [wMin_zero]; unfold fMinInv
    rw [phM_zero_n, mul_one]
    split_ifs
    · have hl := hlow C D hCR hDR
      have hs : 0 < Real.sqrt ((C : ℝ) + D) := Real.sqrt_pos.mpr (by positivity)
      have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
      have hsum : (C : ℝ) + D ≤ (17321 / 10000 : ℝ) ^ 2 * X := by nlinarith
      have hsq : Real.sqrt ((C : ℝ) + D) ≤ (17321 / 10000 : ℝ) * Real.sqrt X := by
        rw [show (17321 / 10000 : ℝ) * Real.sqrt X = Real.sqrt ((17321 / 10000 : ℝ) ^ 2 * X) by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hsum
      have hminX : min (C : ℝ) (D : ℝ) ≤ X := (min_le_left _ _).trans hCX
      have hCDeq : (C : ℝ) * D = min (C : ℝ) (D : ℝ) * max (C : ℝ) (D : ℝ) := by
        rcases le_total (C : ℝ) (D : ℝ) with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h]; ring
      have hmaxpos : 0 < max (C : ℝ) (D : ℝ) := lt_max_of_lt_left hCR
      have h1 := mul_le_mul hminX hsq hs.le hX0.le
      have h2 := mul_le_mul_of_nonneg_left h1 hmaxpos.le
      calc 1 / ((C : ℝ) * D) = (min (C : ℝ) (D : ℝ) * max (C : ℝ) (D : ℝ) * Real.sqrt ((C : ℝ) + D)) /
            ((C : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.sqrt ((C : ℝ) + D)) := by
            rw [← hCDeq, div_eq_div_iff (by positivity) (by positivity)]; ring
        _ ≤ (X * max (C : ℝ) (D : ℝ) * ((17321 / 10000 : ℝ) * Real.sqrt X)) /
            ((C : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.sqrt ((C : ℝ) + D)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith [h2]
        _ = X * Real.sqrt X * ((17321 / 10000 : ℝ) * max (C : ℝ) (D : ℝ) /
            ((C : ℝ) ^ 2 * (D : ℝ) ^ 2 * Real.sqrt ((C : ℝ) + D))) := by ring
        _ ≤ X * Real.sqrt X * Ψ C D := mul_le_mul_of_nonneg_left hl (by positivity)
    · exact mul_nonneg (by have := hPsi0 C D (by exact_mod_cast hC) (by exact_mod_cast hD); positivity) (hPsi0 _ _ (by exact_mod_cast hC) (by exact_mod_cast hD))
  | succ n ih =>
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hX0 : 0 < X := by linarith
    have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hm
      have hCD : (C : ℝ) * D ≤ X * X := mul_le_mul hCX hDX hDR.le (by linarith)
      nlinarith
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hchild : ∀ C' D' : Nat, 0 < C' → 0 < D' → (C' : ℝ) ≤ 2 * X → (D' : ℝ) ≤ 2 * X →
        2 * ((C : ℝ) * D) ≤ (C' : ℝ) * D' →
        wMin X n C' D' ≤ X * Real.sqrt X * phM μ m' n * Ψ C' D' := by
      intro C' D' hC' hD' hC'2 hD'2 hprod
      have hC'R : (0 : ℝ) < C' := by exact_mod_cast hC'
      have hD'R : (0 : ℝ) < D' := by exact_mod_cast hD'
      have hm' : X ^ 2 < (2 : ℝ) ^ m' * ((C' : ℝ) * D') := by
        have h2m : (0 : ℝ) < 2 ^ m' := by positivity
        calc X ^ 2 < (2 : ℝ) ^ (m' + 1) * ((C : ℝ) * D) := hm
          _ = (2 : ℝ) ^ m' * (2 * ((C : ℝ) * D)) := by rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ m' * ((C' : ℝ) * D') := mul_le_mul_of_nonneg_left hprod h2m.le
      by_cases hin : (C' : ℝ) ≤ X ∧ (D' : ℝ) ≤ X
      · exact ih m' C' D' hC' hD' hin.1 hin.2 hm'
      · have hout : X < (C' : ℝ) ∨ X < (D' : ℝ) := by
          by_contra hh; push_neg at hh; exact hin hh
        have hRHS0 : 0 ≤ X * Real.sqrt X * phM μ m' n * Ψ C' D' :=
          mul_nonneg (mul_nonneg (by positivity) (phM_nonneg hμ0.le _ _)) (hPsi0 _ _ hC'R hD'R)
        by_cases hboth : X < (C' : ℝ) ∧ X < (D' : ℝ)
        · rw [wMin_dead X n C' D' hboth.1 hboth.2]; exact hRHS0
        refine (wMin_out X hX0.le n C' D' hC' hD' hout).trans ?_
        have hl := hlow C' D' hC'R hD'R
        have hs : 0 < Real.sqrt ((C' : ℝ) + D') := Real.sqrt_pos.mpr (by positivity)
        have hminX : min (C' : ℝ) (D' : ℝ) ≤ X := by
          rw [min_le_iff]; by_contra hh; push_neg at hh; exact hboth hh
        have hmax2 : max (C' : ℝ) (D' : ℝ) ≤ 2 * X := max_le hC'2 hD'2
        have hsum : (C' : ℝ) + D' ≤ (17321 / 10000 : ℝ) ^ 2 * X := by
          have := min_add_max (C' : ℝ) (D' : ℝ)
          nlinarith
        have hsq : Real.sqrt ((C' : ℝ) + D') ≤ (17321 / 10000 : ℝ) * Real.sqrt X := by
          rw [show (17321 / 10000 : ℝ) * Real.sqrt X = Real.sqrt ((17321 / 10000 : ℝ) ^ 2 * X) by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt hsum
        have hCDeq : (C' : ℝ) * D' = min (C' : ℝ) (D' : ℝ) * max (C' : ℝ) (D' : ℝ) := by
          rcases le_total (C' : ℝ) (D' : ℝ) with h | h
          · rw [min_eq_left h, max_eq_right h]
          · rw [min_eq_right h, max_eq_left h]; ring
        have hminpos : 0 < min (C' : ℝ) (D' : ℝ) := lt_min hC'R hD'R
        have hmaxpos : 0 < max (C' : ℝ) (D' : ℝ) := lt_max_of_lt_left hC'R
        have hpow : (1 / 2 : ℝ) ^ n ≤ phM μ m' n := half_pow_le_phM hμ m' n
        have h2n : X / ((2 : ℝ) ^ n * ((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ)) =
            (1 / 2 : ℝ) ^ n * (X / (((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ))) := by
          rw [one_div_pow]; field_simp
        rw [h2n]
        have hbase : X / (((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ)) ≤ X * Real.sqrt X *
            ((17321 / 10000 : ℝ) * max (C' : ℝ) (D' : ℝ) / ((C' : ℝ) ^ 2 * (D' : ℝ) ^ 2 * Real.sqrt ((C' : ℝ) + D'))) := by
          calc X / (((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ))
              = (X * max (C' : ℝ) (D' : ℝ) / ((C' : ℝ) ^ 2 * (D' : ℝ) ^ 2 * Real.sqrt ((C' : ℝ) + D'))) *
                  Real.sqrt ((C' : ℝ) + D') := by
                rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
                rw [show (C' : ℝ) ^ 2 * (D' : ℝ) ^ 2 = ((C' : ℝ) * D') * ((C' : ℝ) * D') by ring, hCDeq]; ring
            _ ≤ (X * max (C' : ℝ) (D' : ℝ) / ((C' : ℝ) ^ 2 * (D' : ℝ) ^ 2 * Real.sqrt ((C' : ℝ) + D'))) *
                  ((17321 / 10000 : ℝ) * Real.sqrt X) := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = X * Real.sqrt X *
                ((17321 / 10000 : ℝ) * max (C' : ℝ) (D' : ℝ) / ((C' : ℝ) ^ 2 * (D' : ℝ) ^ 2 * Real.sqrt ((C' : ℝ) + D'))) := by ring
        calc (1 / 2 : ℝ) ^ n * (X / (((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ)))
            ≤ phM μ m' n * (X * Real.sqrt X * Ψ C' D') :=
              mul_le_mul hpow (hbase.trans (mul_le_mul_of_nonneg_left hl (by positivity))) (by positivity) (phM_nonneg hμ0.le _ _)
          _ = X * Real.sqrt X * phM μ m' n * Ψ C' D' := by ring
    rw [wMin_succ]
    have h1 := hchild (2 * C) D (by omega) hD (by push_cast; linarith) (by linarith) (by push_cast; nlinarith)
    have h2 := hchild (2 * C) (C + D) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; nlinarith)
    have h3 := hchild (2 * D) (C + D) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; nlinarith)
    have hc := hcon C D hCR hDR
    push_cast at h1 h2 h3
    have hK : 0 ≤ X * Real.sqrt X * phM μ m' n := mul_nonneg (by positivity) (phM_nonneg hμ0.le _ _)
    calc _ ≤ X * Real.sqrt X * phM μ m' n * Ψ (2 * C) D + X * Real.sqrt X * phM μ m' n * Ψ (2 * C) (C + D) +
          X * Real.sqrt X * phM μ m' n * Ψ (2 * D) (C + D) := by linarith
      _ = X * Real.sqrt X * phM μ m' n * (Ψ (2 * C) D + Ψ (2 * C) (C + D) + Ψ (2 * D) (C + D)) := by ring
      _ ≤ X * Real.sqrt X * phM μ m' n * (μ * Ψ C D) := mul_le_mul_of_nonneg_left hc hK
      _ = X * Real.sqrt X * phM μ (m' + 1) (n + 1) * Ψ C D := by rw [phM_succ]; ring

end Box

/-- Box bound with abstract base/exit hypotheses (used with the κ-scaled `psiG`). -/
theorem wMin_boxK (Ψ : ℝ → ℝ → ℝ) (μ : ℝ) (hμ : 1 / 2 ≤ μ)
    (hcon : ∀ C D : ℝ, 0 < C → 0 < D → Ψ (2 * C) D + Ψ (2 * C) (C + D) + Ψ (2 * D) (C + D) ≤ μ * Ψ C D)
    (hPsi0 : ∀ C D : ℝ, 0 < C → 0 < D → 0 ≤ Ψ C D)
    (hbase : ∀ X C D : ℝ, 0 < C → 0 < D → C ≤ X → D ≤ X → 1 / (C * D) ≤ X * Real.sqrt X * Ψ C D)
    (hexit : ∀ X C D a b : ℝ, 0 < C → 0 < D → C ≤ X → D ≤ X →
      ((a = 2 * C ∧ b = D) ∨ (a = 2 * C ∧ b = C + D) ∨ (a = 2 * D ∧ b = C + D)) →
      (X < a ∨ X < b) → min a b ≤ X → X / (a * b * min a b) ≤ X * Real.sqrt X * Ψ a b)
    (X : ℝ) (n m C D : Nat) (hC : 0 < C) (hD : 0 < D) (hCX : (C : ℝ) ≤ X) (hDX : (D : ℝ) ≤ X)
    (hm : X ^ 2 < (2 : ℝ) ^ m * ((C : ℝ) * (D : ℝ))) :
    wMin X n C D ≤ X * Real.sqrt X * phM μ m n * Ψ C D := by
  have hμ0 : 0 < μ := by linarith
  induction n generalizing m C D with
  | zero =>
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hX0 : 0 < X := by linarith
    rw [wMin_zero]; unfold fMinInv
    rw [phM_zero_n, mul_one]
    split_ifs
    · exact hbase X C D hCR hDR hCX hDX
    · exact mul_nonneg (mul_nonneg hX0.le (Real.sqrt_nonneg _)) (hPsi0 _ _ hCR hDR)
  | succ n ih =>
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hX0 : 0 < X := by linarith
    have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hm
      have hCD : (C : ℝ) * D ≤ X * X := mul_le_mul hCX hDX hDR.le (by linarith)
      nlinarith
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hchild : ∀ C' D' : Nat, 0 < C' → 0 < D' → (C' : ℝ) ≤ 2 * X → (D' : ℝ) ≤ 2 * X →
        2 * ((C : ℝ) * D) ≤ (C' : ℝ) * D' →
        (((C' : ℝ) = 2 * C ∧ (D' : ℝ) = D) ∨ ((C' : ℝ) = 2 * C ∧ (D' : ℝ) = C + D) ∨
          ((C' : ℝ) = 2 * D ∧ (D' : ℝ) = C + D)) →
        wMin X n C' D' ≤ X * Real.sqrt X * phM μ m' n * Ψ C' D' := by
      intro C' D' hC' hD' _hC'2 _hD'2 hprod hform
      have hC'R : (0 : ℝ) < C' := by exact_mod_cast hC'
      have hD'R : (0 : ℝ) < D' := by exact_mod_cast hD'
      have hm' : X ^ 2 < (2 : ℝ) ^ m' * ((C' : ℝ) * D') := by
        have h2m : (0 : ℝ) < 2 ^ m' := by positivity
        calc X ^ 2 < (2 : ℝ) ^ (m' + 1) * ((C : ℝ) * D) := hm
          _ = (2 : ℝ) ^ m' * (2 * ((C : ℝ) * D)) := by rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ m' * ((C' : ℝ) * D') := mul_le_mul_of_nonneg_left hprod h2m.le
      by_cases hin : (C' : ℝ) ≤ X ∧ (D' : ℝ) ≤ X
      · exact ih m' C' D' hC' hD' hin.1 hin.2 hm'
      · have hout : X < (C' : ℝ) ∨ X < (D' : ℝ) := by
          by_contra hh; push_neg at hh; exact hin hh
        have hRHS0 : 0 ≤ X * Real.sqrt X * phM μ m' n * Ψ C' D' :=
          mul_nonneg (mul_nonneg (by positivity) (phM_nonneg hμ0.le _ _)) (hPsi0 _ _ hC'R hD'R)
        by_cases hboth : X < (C' : ℝ) ∧ X < (D' : ℝ)
        · rw [wMin_dead X n C' D' hboth.1 hboth.2]; exact hRHS0
        refine (wMin_out X hX0.le n C' D' hC' hD' hout).trans ?_
        have hminX : min (C' : ℝ) (D' : ℝ) ≤ X := by
          rw [min_le_iff]; by_contra hh; push_neg at hh; exact hboth hh
        have hminpos : 0 < min (C' : ℝ) (D' : ℝ) := lt_min hC'R hD'R
        have hpow : (1 / 2 : ℝ) ^ n ≤ phM μ m' n := half_pow_le_phM hμ m' n
        have h2n : X / ((2 : ℝ) ^ n * ((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ)) =
            (1 / 2 : ℝ) ^ n * (X / (((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ))) := by
          rw [one_div_pow]; field_simp
        rw [h2n]
        have hb := hexit X C D C' D' hCR hDR hCX hDX hform hout hminX
        calc (1 / 2 : ℝ) ^ n * (X / (((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ)))
            ≤ phM μ m' n * (X * Real.sqrt X * Ψ C' D') :=
              mul_le_mul hpow hb (by positivity) (phM_nonneg hμ0.le _ _)
          _ = X * Real.sqrt X * phM μ m' n * Ψ C' D' := by ring
    rw [wMin_succ]
    have h1 := hchild (2 * C) D (by omega) hD (by push_cast; linarith) (by linarith) (by push_cast; nlinarith)
      (Or.inl ⟨by push_cast; ring, rfl⟩)
    have h2 := hchild (2 * C) (C + D) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; nlinarith)
      (Or.inr (Or.inl ⟨by push_cast; ring, by push_cast; ring⟩))
    have h3 := hchild (2 * D) (C + D) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; nlinarith)
      (Or.inr (Or.inr ⟨by push_cast; ring, by push_cast; ring⟩))
    have hc := hcon C D hCR hDR
    push_cast at h1 h2 h3
    have hK : 0 ≤ X * Real.sqrt X * phM μ m' n := mul_nonneg (by positivity) (phM_nonneg hμ0.le _ _)
    calc _ ≤ X * Real.sqrt X * phM μ m' n * Ψ (2 * C) D + X * Real.sqrt X * phM μ m' n * Ψ (2 * C) (C + D) +
          X * Real.sqrt X * phM μ m' n * Ψ (2 * D) (C + D) := by linarith
      _ = X * Real.sqrt X * phM μ m' n * (Ψ (2 * C) D + Ψ (2 * C) (C + D) + Ψ (2 * D) (C + D)) := by ring
      _ ≤ X * Real.sqrt X * phM μ m' n * (μ * Ψ C D) := mul_le_mul_of_nonneg_left hc hK
      _ = X * Real.sqrt X * phM μ (m' + 1) (n + 1) * Ψ C D := by rw [phM_succ]; ring

/-- E-suffix version: the last `g` steps are `E`, which halves `1/(C D)` each time. -/
theorem wMin_suffix (X : ℝ) (n g C D : Nat) (hgn : g ≤ n) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then fMinInv X (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      (1 / 2 : ℝ) ^ g * wMin X (n - g) C D := by
  have h := sum_paths_suffix_le (fMinInv X) (1 / 2) (by norm_num)
    (fun C D => by
      unfold fMinInv
      by_cases h1 : min ((2 * C : Nat) : ℝ) (D : ℝ) ≤ X
      · have h2 : min (C : ℝ) (D : ℝ) ≤ X := by
          refine le_trans ?_ h1
          push_cast
          apply min_le_min_right
          rcases Nat.eq_zero_or_pos C with hc | hc
          · subst hc; simp
          · have : (0 : ℝ) ≤ C := Nat.cast_nonneg _; linarith
        rw [if_pos h1, if_pos h2]
        push_cast
        rcases Nat.eq_zero_or_pos C with hc | hc
        · subst hc; simp
        · rcases Nat.eq_zero_or_pos D with hd | hd
          · subst hd; simp
          · have : (0 : ℝ) < C := by exact_mod_cast hc
            have : (0 : ℝ) < D := by exact_mod_cast hd
            rw [div_le_iff₀ (by positivity)]; field_simp; ring_nf; exact le_refl _
      · rw [if_neg h1]; split_ifs <;> positivity)
    n g C D hgn
  exact h



theorem sqrt_two_pow_eq (n : Nat) : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
  have h : (Real.sqrt 2 ^ n) ^ 2 = (2 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [← h, Real.sqrt_sq (by positivity)]

theorem sum_fMinInv_suffix_box (X : ℝ) (n g m C D : Nat) (hgn : g ≤ n) (hC : 0 < C) (hD : 0 < D)
    (hCX : (C : ℝ) ≤ X) (hDX : (D : ℝ) ≤ X) (hm : X ^ 2 < (2 : ℝ) ^ m * ((C : ℝ) * (D : ℝ))) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then fMinInv X (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      (1 / 2 : ℝ) ^ g * (X * Real.sqrt X * phM muG m (n - g) * psiG C D) := by
  refine (wMin_suffix X n g C D hgn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact wMin_boxK psiG muG (by unfold muG; norm_num) (fun C D hC hD => psiG_contract hC hD)
    (fun C D hC hD => psiG_nonneg hC hD) psiG_base psiG_exit X (n - g) m C D hC hD hCX hDX hm

theorem sqrt_two_pow_le_powHalfHi (n : Nat) : Real.sqrt 2 ^ n ≤ powHalfHi n := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsle : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [show (14143 / 10000 : ℝ) = Real.sqrt ((14143 / 10000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hn : Real.sqrt 2 ^ n = (2 : ℝ) ^ (n / 2) * Real.sqrt 2 ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hs]
  unfold powHalfHi; rw [hn]
  split_ifs with h
  · rw [h, pow_zero, mul_one]
  · have h1 : n % 2 = 1 := by omega
    rw [h1, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right hsle (by positivity)


theorem badDrop_k0_zero_bound (i d t g : Nat) (hi1 : 1 ≤ i) (hd : d ≤ 255) (hg : g + 1 ≤ i) (hd1 : 1 ≤ d) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG 2 1 * phM muG (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (29 / 37 : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) := by
  set S0 := BadDrop_k0 i d g 0
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (i - 1)
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) i
    2 ^ t * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) ≤ ECDSAAdd.p
  set D1 := S0.filter c1Pred
  set D2 := S0.filter (fun x => ¬ c1Pred x)
  have hsplit : (S0.card : ℝ) ≤ (D1.card : ℝ) + (D2.card : ℝ) := by
    have hsub : S0 ⊆ D1 ∪ D2 := fun x hx => by
      by_cases h : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htr_fact : ∀ x ∈ S0, traceKinds (SkywalkNat.init x ECDSAAdd.p) i = .O1 :: f1 x ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
    intro x hx
    have hxD := (Finset.mem_filter.mp hx).1
    obtain ⟨_, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (Finset.mem_filter.mp hx).2.2.1 hxp
    have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 (i - 1)
    rw [show 1 + (i - 1) = i by omega, htr1] at h1
    exact ⟨by simpa only [List.replicate_zero, List.nil_append, List.cons_append] using h1, badDrop_alive i d hd hxD⟩
  -- Shared geometric facts on a nonempty fiber `F ⊆ S0` with `f1 x = γ`
  have hgeom : ∀ (γ : List StepKind), γ.length = i - 1 → ∀ x0 ∈ S0, f1 x0 = γ →
      min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d ∧
      (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ 2 ^ (i + d) := by
    intro γ hγl x0 hx0 hfx0
    have hx0D := (Finset.mem_filter.mp hx0).1
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    have htf := htr_fact x0 hx0
    have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i = .O1 :: γ := by rw [htf.1, hfx0]
    have hval0 := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i p_pos p_odd
      (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt htf.2))
    rw [htr0] at hB0
    have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
      (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
    have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
    rw [hF_eq] at hdot0
    have hdotR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
      exact_mod_cast hdot0.le.trans p_lt_256.le
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx0D).2
    have hmin : min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d := by
      have h := min_le_of_dot (by exact_mod_cast hpos.1) (by exact_mod_cast hpos.2)
        (by exact_mod_cast htf.2) (by exact_mod_cast hval0.1) (by positivity) hsumR hdotR
      refine h.trans_eq ?_
      rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
      field_simp
    have hmin_nat : min (runF (2, 1) γ).1 (runF (2, 1) γ).2 ≤ 2 ^ d := by
      have : ((min (runF (2, 1) γ).1 (runF (2, 1) γ).2 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by simpa only [Nat.cast_min] using hmin
      exact_mod_cast this
    have hmax_nat : max (runF (2, 1) γ).1 (runF (2, 1) γ).2 ≤ 2 ^ i := by
      have h := runF_max_le γ 2 1
      rw [hγl, show max 2 1 = 2 by decide, ← pow_succ, Nat.sub_add_cancel hi1] at h; exact h
    have hprod : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ 2 ^ (i + d) := by
      have hm : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 = min (runF (2, 1) γ).1 (runF (2, 1) γ).2 * max (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        rcases le_total (runF (2, 1) γ).1 (runF (2, 1) γ).2 with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
      rw [hm, pow_add, mul_comm (2 ^ i) (2 ^ d)]
      exact Nat.mul_le_mul hmin_nat hmax_nat
    exact ⟨hmin, hprod⟩
  -- Bound D1
  have hD1 : (D1.card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG 2 1 * phM muG (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) := by
    have hfib := card_le_list_sum_fiber D1 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    set fac : ℝ := 1 + 1 / (2 : ℝ) ^ t
    have hfac_pos : 0 < fac := by dsimp [fac]; positivity
    have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
        ((D1.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * fac *
            (if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0) := by
      intro γ hγ
      set F := D1.filter (fun x => f1 x = γ)
      have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
      have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0D1 := (Finset.mem_filter.mp hx0).1
        have hx0S0 := (Finset.mem_filter.mp hx0D1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0D1).2
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
        have hsE : eSuf g γ := by
          rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
        rw [if_pos hsE]
        obtain ⟨hmin, hprod⟩ := hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0
        have hCD_le : 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) ≤ ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [(htr_fact x0 hx0S0).1, hfx0] at hc1_0
        have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        have hcF := forward_prefix_fiber_card F
          (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
          i (.O1 :: γ)
          (fun x hx => by
            have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
          hpos.1 hpos.2 hcop
        have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) + 1 : Nat) : ℝ) ≤
            fac * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          have h1 : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) : Nat) : ℝ) ≤
              (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (2, 1) γ).1 * (runF (2, 1) γ).2))
          have h3 : (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) ≤
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          have hCDR : (2 : ℝ) ^ t * (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) ≤ (ECDSAAdd.p : ℝ) := by
            exact_mod_cast hCD_le
          have h2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ t) * ((ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by
            rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; exact hCDR
          have h5 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t := by positivity
          have h6 := mul_le_mul_of_nonneg_left h3 h5
          dsimp only [fac]; push_cast
          have h4 : (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) +
                1 / (2 : ℝ) ^ t * ((2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by ring
          rw [h4]; linarith
        have hcardR : (F.card : ℝ) ≤ fac * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
          (Nat.cast_le.mpr hcF).trans hdiv
        have hfm : fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 =
            1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) := by
          unfold fMinInv; rw [if_pos hmin]
        rw [hfm]
        refine hcardR.trans_eq ?_; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := fMinInv_nonneg ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2
        split_ifs <;> positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1
    have hbox := sum_fMinInv_suffix_box ((2 : ℝ) ^ d) (i - 1) g (2 * d) 2 1 (by omega) (by norm_num) (by norm_num)
      (by have h21 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
          push_cast; linarith)
      (by push_cast; exact one_le_pow₀ (by norm_num))
      (by rw [← pow_mul, mul_comm d 2]; push_cast
          have := pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * d); nlinarith)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hbox (by positivity))
    refine h2.trans_eq ?_
    rw [sqrt_two_pow_eq d]; simp only [Nat.cast_ofNat, Nat.cast_one, one_div_pow]; ring
  -- Bound D2
  have hD2 : (D2.card : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (29 / 37 : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) := by
    split_ifs with h255
    · have hempty : D2 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxS0 := (Finset.mem_filter.mp hx).1
        have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2
        have hprod := (hgeom (f1 x) (traceKinds_length _ _) x hxS0 rfl).2
        have hle255 : 2 ^ t * 2 ^ (i + d) ≤ 2 ^ 255 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hp255 := p_gt_255
        apply hnc1; dsimp only [c1Pred]; rw [(htr_fact x hxS0).1]
        change 2 ^ t * ((runF (2, 1) (f1 x)).1 * (runF (2, 1) (f1 x)).2) ≤ ECDSAAdd.p
        exact (Nat.mul_le_mul_left (2 ^ t) hprod).trans (hle255.trans hp255.le)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · have hfib := card_le_list_sum_fiber D2 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
      have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
          ((D2.filter (fun x => f1 x = γ)).card : ℝ) ≤
            (2 : ℝ) ^ t * (if min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by
        intro γ hγ
        set F := D2.filter (fun x => f1 x = γ)
        have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0D2 := (Finset.mem_filter.mp hx0).1
          have hx0S0 := (Finset.mem_filter.mp hx0D2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0D2).2
          have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
          have hmin := (hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0).1
          have hCD_gt : ECDSAAdd.p < 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) := by
            dsimp only [c1Pred] at hnc1; rw [(htr_fact x0 hx0S0).1, hfx0] at hnc1
            change ¬ 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) ≤ ECDSAAdd.p at hnc1; omega
          have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
          have hcF := forward_prefix_fiber_card F
            (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
            i (.O1 :: γ)
            (fun x hx => by
              have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
              have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
            hpos.1 hpos.2 hcop
          have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
          rw [hF_eq] at hcF
          have hq : ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) < 2 ^ t :=
            (Nat.div_lt_iff_lt_mul (Nat.mul_pos hpos.1 hpos.2)).mpr hCD_gt
          have hc1 : (F.card : ℝ) ≤ (2 : ℝ) ^ t := by
            have : F.card ≤ 2 ^ t := by omega
            exact_mod_cast this
          rw [if_pos hmin, mul_one]; exact hc1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
      rw [list_sum_mul_left] at h1
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd1
      have hc := cntMin_21 ((2 : ℝ) ^ d) h2le (i - 1)
      unfold cntMin at hc
      have h2d : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
      rw [h2d] at hc
      exact (h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by ring)
  exact hsplit.trans (add_le_add hD1 hD2)

theorem badDrop_k0_one_reduce (i d g : Nat) (hi1 : 1 ≤ i) (hg : g + 1 ≤ i) :
    (BadDrop_k0 i d g 1).card ≤ (BadDrop_k0 (i - 1) d g 0).card := by
  have hinj : Set.InjOn (fun x => x / 2) (BadDrop_k0 i d g 1 : Set Nat) := by
    intro a ha b hb heq
    have ha2 : 2 ∣ a := by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb2 : 2 ∣ b := by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    dsimp only at heq; omega
  have hmap : Set.MapsTo (fun x => x / 2) (BadDrop_k0 i d g 1 : Set Nat) (BadDrop_k0 (i - 1) d g 0 : Set Nat) := by
    intro x hx
    have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    have h2dvd : 2 ∣ x := by simpa using hmem.2.1
    have h2mod : x % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
    have hxge2 : 2 ≤ x := Nat.le_of_dvd hx0 h2dvd
    have hodd : (x / 2) % 2 = 1 := by simpa using hmem.2.2.1
    have hstep1 : SkywalkNat.step (SkywalkNat.init x ECDSAAdd.p) = SkywalkNat.init (x / 2) ECDSAAdd.p := by
      unfold SkywalkNat.step SkywalkNat.init; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
    have hiter : SkywalkNat.step^[i - 1] (SkywalkNat.init (x / 2) ECDSAAdd.p) =
        SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p) := by
      rw [← hstep1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1]
    rw [Finset.mem_coe]; dsimp only
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by rw [hiter]; exact hbad.2⟩,
      by simp, by simpa using hodd, by
        have hs := hmem.2.2.2
        have hit : SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p) =
            SkywalkNat.step^[i - 1 - g] (SkywalkNat.init (x / 2) ECDSAAdd.p) := by
          rw [← hstep1, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, show i - 1 - g + 1 = i - g by omega]
        rw [← hit]; exact hs⟩
  exact Finset.card_le_card_of_injOn (fun x => x / 2) hmap hinj

theorem badDrop_k0_pos_bound (i d k0 t g : Nat) (hk0 : 2 ≤ k0) (h2k : 2 * k0 + g ≤ i) (hd : d ≤ 255) (hkd : k0 ≤ d) :
    ((BadDrop_k0 i d g k0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((2 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) *
        psiG 1 1 * phM muG (2 * (d + 1 - k0) + 1) (i - 2 * k0 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (29 / 37 : ℝ) * (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (4 / (2 : ℝ) ^ k0))) := by
  set Sk := BadDrop_k0 i d g k0
  set m : Nat := i - 2 * k0
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  let c1Pred : Nat → Prop := fun x =>
    2 ^ t * (2 ^ k0 * (runF (2, 1) (g1 x)).2 * (runF (1, 1) (g2 x)).1 * (runF (1, 1) (g2 x)).2) ≤ 2 * ECDSAAdd.p
  set D1 := Sk.filter c1Pred
  set D2 := Sk.filter (fun x => ¬ c1Pred x)
  have hsplit : (Sk.card : ℝ) ≤ (D1.card : ℝ) + (D2.card : ℝ) := by
    have hsub : Sk ⊆ D1 ∪ D2 := fun x hx => by
      by_cases h : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hEO_props : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      γ1.length = k0 - 1 ∧ (runF (2, 1) γ1).1 = 2 ^ k0 ∧ (runF (2, 1) γ1).2 < 2 ^ k0 := by
    intro γ1 hγ1
    have hlen1 := (mem_pathsOf.mp hγ1).1; have hEO1 := (mem_pathsOf.mp hγ1).2
    have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
        (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => simp [runF]
      | append_singleton l k ih =>
        obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
        have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
        rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
        simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
    have h := hind γ1 hEO1; rw [hlen1, Nat.sub_add_cancel (by omega)] at h; exact ⟨hlen1, h.1, h.2⟩
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
       (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hxD := hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2.1 hxp
    obtain ⟨hEO, _, _, hnat_lt, _⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2.1 hxp
    have hu_i := badDrop_alive i d hd hxD
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_i : traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m
      rw [show 2 * k0 + m = i by omega, htr_2k] at h1; exact h1
    exact ⟨hx0, hxp, hu_i, htr_i, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩, mem_pathsOf_all (traceKinds_length _ _), hnat_lt⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2.1, rfl⟩⟩
  have hgeom : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1), ∀ γ2 ∈ pathsOf allKinds m,
      ∀ x0 ∈ Sk, g1 x0 = γ1 → g2 x0 = γ2 →
      min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 ∧
      2 ^ k0 * (runF (2, 1) γ1).2 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 < 2 * 2 ^ (i + d - k0) := by
    intro γ1 hγ1 γ2 hγ2 x0 hx0 hg1 hg2
    have hf0 := hx_facts x0 hx0
    have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
    have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hval_i := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m hval2.1 hval2.2.1
      (fun j hj => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show j + 2 * k0 ≤ i by omega) (Nat.ne_of_gt hf0.2.2.1))
    rw [← Function.iterate_add_apply, show m + 2 * k0 = i by omega] at hB2
    have htr_g2 : traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m = γ2 := hg2
    rw [htr_g2] at hB2
    have hdot' := runF_runB_dot γ2 1 1 (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB2] at hdot'; simp only [one_mul] at hdot'
    have hdotR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤
        2 * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
      have h1 : (((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
          ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) * (2 : ℝ) ^ k0 ≤
          2 * (2 : ℝ) ^ 256 := by
        have hlt : ((runF (1, 1) γ2).1 * (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u +
            (runF (1, 1) γ2).2 * (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v) * 2 ^ k0 ≤ 2 * 2 ^ 256 := by
          rw [hdot']; have := p_lt_256; linarith [hf0.2.2.2.2.2.2]
        exact_mod_cast hlt
      exact (le_div_iff₀ (by positivity)).mpr h1
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).2
    have hmin : min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 := by
      have h := min_le_of_dot (by exact_mod_cast hpos'.1) (by exact_mod_cast hpos'.2)
        (by exact_mod_cast hf0.2.2.1) (by exact_mod_cast hval_i.1) (by positivity) hsumR hdotR
      refine h.trans_eq ?_
      rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
      field_simp
    have hD0_lt := (hEO_props γ1 hγ1).2.2
    have hmax_nat : max (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 ≤ 2 ^ m := by
      have h := runF_max_le γ2 1 1; rw [(mem_pathsOf.mp hγ2).1] at h; simpa using h
    have hprodR : ((2 ^ k0 * (runF (2, 1) γ1).2 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2 : Nat) : ℝ) <
        ((2 * 2 ^ (i + d - k0) : Nat) : ℝ) := by
      have hCD'_eq : ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) =
          min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) * max ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) := by
        rcases le_total ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) with h | h <;>
          simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
      have hmaxR : max ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ m := by
        have : ((max (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 : Nat) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hmax_nat
        simpa only [Nat.cast_max] using this
      have hD0R : ((runF (2, 1) γ1).2 : ℝ) < (2 : ℝ) ^ k0 := by exact_mod_cast hD0_lt
      have hCD'_le : ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) ≤ (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * (2 : ℝ) ^ m := by
        rw [hCD'_eq]; exact mul_le_mul hmin hmaxR (by positivity) (by positivity)
      have h1 : (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) <
          (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * ((2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * (2 : ℝ) ^ m) := by
        have hpos_cd : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) := mul_pos (Nat.cast_pos.mpr hpos'.1) (Nat.cast_pos.mpr hpos'.2)
        calc (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))
            < (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
              exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hD0R (by positivity)) hpos_cd
          _ ≤ (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * ((2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hCD'_le (by positivity)
      have h2 : (2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * ((2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) * (2 : ℝ) ^ m) =
          2 * (2 : ℝ) ^ (i + d - k0) := by
        have hpow : (2 : ℝ) ^ k0 * (2 : ℝ) ^ d * (2 : ℝ) ^ m = (2 : ℝ) ^ (i + d - k0) := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp [m]; omega
        rw [← hpow]; field_simp
      push_cast; linarith
    exact ⟨hmin, by exact_mod_cast hprodR⟩
  -- Bound D1
  have hD1 : (D1.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((2 * (1 + 1 / (2 : ℝ) ^ t)) * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * psiG 1 1 * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g) := by
    have hfib := card_le_list_sum_fiber D1 pairList (fun x => (g1 x, g2 x))
      (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
    set fac2 : ℝ := 1 + 1 / (2 : ℝ) ^ t
    have hfac2_pos : 0 < fac2 := by dsimp [fac2]; positivity
    have hper : ∀ p12 ∈ pairList,
        ((D1.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
          ((2 : ℝ) ^ 256 * (2 * fac2 / (2 : ℝ) ^ k0)) *
            ((1 / ((runF (2, 1) p12.1).2 : ℝ)) *
              (if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2 else 0)) := by
      rintro ⟨γ1, γ2⟩ hp12
      set F := D1.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
      have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
      have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
      have hD0_R : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := by exact_mod_cast hpos1.2
      obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
      obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
      have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
      have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
      obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0D1 := (Finset.mem_filter.mp hx0).1
        have hx0Sk := (Finset.mem_filter.mp hx0D1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0D1).2
        have hp0 := (Finset.mem_filter.mp hx0).2
        obtain ⟨hmin, hprod⟩ := hgeom γ1 hγ1_mem γ2 hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2
        have hsE : eSuf g γ2 := by
          rw [← (Prod.mk.inj hp0).2]
          exact eSuf_of_sufE x0 i g (2 * k0) (by omega) (Finset.mem_filter.mp hx0Sk).2.2.2
        rw [if_pos hsE]
        have hM_le : 2 ^ t * (2 ^ k0 * (runF (2, 1) γ1).2 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2) ≤ 2 * ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at hc1_0
        have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len (mem_pathsOf.mp hγ2_mem).1 hC1 hD1_lt
          (fun x hx => by
            have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
            have hi_eq : 2 * k0 + m = i := by omega
            exact ⟨hf.1, hf.2.1, by rw [hi_eq, hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], by rw [hi_eq]; exact hf.2.2.1, hf.2.2.2.2.2.2⟩)
        have hdiv : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) + 1 ≤
            fac2 * (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
          have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
          have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) := by positivity
          have hle256 : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) ≤
              (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
          have hMR : (2 : ℝ) ^ t * ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) ≤
              2 * (ECDSAAdd.p : ℝ) := by exact_mod_cast hM_le
          have h1le : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ t) * ((2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by
            rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; exact hMR
          have h5 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t := by positivity
          have h6 := mul_le_mul_of_nonneg_left hle256 h5
          dsimp only [fac2]
          have h4 : (1 + 1 / (2 : ℝ) ^ t) * (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) =
              (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) +
                1 / (2 : ℝ) ^ t * ((2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ))) := by ring
          rw [h4]; linarith
        have hcardR := hcF.trans hdiv
        have hXk : 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 = (2 : ℝ) ^ (d + 1 - k0) := by
          rw [pow_sub₀ _ (by norm_num) (by omega), pow_succ]; ring
        rw [hXk] at hmin
        have hfm : fMinInv ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 =
            1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
          unfold fMinInv; rw [if_pos hmin]
        rw [hfm]
        refine hcardR.trans_eq ?_
        ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := fMinInv_nonneg ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) γ2).1 (runF (1, 1) γ2).2
        split_ifs <;> positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
    have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
        (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
          (fun p12 => (1 / ((runF (2, 1) p12.1).2 : ℝ)) *
            (if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2 else 0))).sum ≤
        (1 / ((runF (2, 1) γ1).2 : ℝ)) * (psiG 1 1 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g) := fun γ1 _ => by
      simp only [List.map_map, Function.comp_def]; rw [list_sum_mul_left]
      have hb := sum_fMinInv_suffix_box ((2 : ℝ) ^ (d + 1 - k0)) m g (2 * (d + 1 - k0) + 1) 1 1 (by omega) (by norm_num) (by norm_num)
        (by push_cast; exact one_le_pow₀ (by norm_num)) (by push_cast; exact one_le_pow₀ (by norm_num))
        (by rw [← pow_mul, mul_comm (d + 1 - k0) 2]; push_cast; rw [pow_succ]
            have := pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * (d + 1 - k0)); nlinarith)
      rw [sqrt_two_pow_eq (d + 1 - k0)] at hb
      have hb2 : _ ≤ psiG 1 1 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g :=
        hb.trans_eq (by simp only [Nat.cast_one, one_div_pow]; ring)
      exact mul_le_mul_of_nonneg_left (by simpa only [] using hb2) (by positivity)
    have h2 := list_sum_map_le _ _ _ hinner
    have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (1 / ((runF (2, 1) γ1).2 : ℝ)) * (psiG 1 1 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g))).sum =
        (psiG 1 1 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => 1 / ((runF (2, 1) γ1).2 : ℝ))).sum := by
      rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
    rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => (1 : ℝ) / (d0 : ℝ))] at h2
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    simp only [H_odd]; ring
  -- Bound D2
  have hD2 : (D2.card : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (29 / 37 : ℝ) * (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) * (4 / (2 : ℝ) ^ k0))) := by
    split_ifs with h255
    · have hempty : D2 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxSk := (Finset.mem_filter.mp hx).1
        have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2
        have hf := hx_facts x hxSk
        have hprod := (hgeom (g1 x) hf.2.2.2.2.1 (g2 x) hf.2.2.2.2.2.1 x hxSk rfl rfl).2
        have hle253 : 2 ^ t * 2 ^ (i + d - k0) ≤ 2 ^ 255 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hp255 := p_gt_255
        have hm1 := Nat.mul_le_mul_left (2 ^ t) hprod.le
        have hm2 : 2 ^ t * (2 * 2 ^ (i + d - k0)) = 2 * (2 ^ t * 2 ^ (i + d - k0)) := by ring
        apply hnc1; dsimp only [c1Pred]; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · have hfib := card_le_list_sum_fiber D2 pairList (fun x => (g1 x, g2 x))
        (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
      have hper : ∀ p12 ∈ pairList,
          ((D2.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
            (2 : ℝ) ^ t * (if min ((runF (1, 1) p12.2).1 : ℝ) ((runF (1, 1) p12.2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 then (1 : ℝ) else 0) := by
        rintro ⟨γ1, γ2⟩ hp12
        set F := D2.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
        obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
        obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
        have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
        have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
        obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0D2 := (Finset.mem_filter.mp hx0).1
          have hx0Sk := (Finset.mem_filter.mp hx0D2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0D2).2
          have hp0 := (Finset.mem_filter.mp hx0).2
          have hmin := (hgeom γ1 hγ1_mem γ2 hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2).1
          have hM_gt : 2 * ECDSAAdd.p < 2 ^ t * (2 ^ k0 * (runF (2, 1) γ1).2 * (runF (1, 1) γ2).1 * (runF (1, 1) γ2).2) := by
            dsimp only [c1Pred] at hnc1; rw [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at hnc1; omega
          have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len (mem_pathsOf.mp hγ2_mem).1 hC1 hD1_lt
            (fun x hx => by
              have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
              have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
              have hi_eq : 2 * k0 + m = i := by omega
              exact ⟨hf.1, hf.2.1, by rw [hi_eq, hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], by rw [hi_eq]; exact hf.2.2.1, hf.2.2.2.2.2.2⟩)
          have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
          have hC'_R : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
          have hD'_R : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
          have hfrac_lt1 : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) < (2 : ℝ) ^ t := by
            have hD0_R : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := Nat.cast_pos.mpr (runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)).2
            rw [div_lt_iff₀ (by positivity)]
            have : (2 * (ECDSAAdd.p : ℝ)) < (2 : ℝ) ^ t * ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
              exact_mod_cast hM_gt
            exact this
          have hF_lt2 : (F.card : ℝ) < (2 : ℝ) ^ t + 1 := by linarith
          have hF_nat : F.card ≤ 2 ^ t := by
            have : F.card < 2 ^ t + 1 := by exact_mod_cast hF_lt2
            omega
          have hc1 : (F.card : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast hF_nat
          show (F.card : ℝ) ≤ (2 : ℝ) ^ t * (if min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 then (1 : ℝ) else 0)
          rw [if_pos hmin, mul_one]; exact hc1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
      rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
      have hX0 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 := by positivity
      have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
          (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
            (fun p12 => if min ((runF (1, 1) p12.2).1 : ℝ) ((runF (1, 1) p12.2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 then (1 : ℝ) else 0)).sum ≤
          58 / 37 * (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) ^ 2 := fun γ1 _ => by
        simp only [List.map_map, Function.comp_def]
        have hc := cntMin_11 (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) hX0 m
        unfold cntMin at hc
        exact hc
      have h2 := list_sum_map_le _ _ _ hinner
      have hconst : ((pathsOf eo0Kinds (k0 - 1)).map (fun _ => 58 / 37 * (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) ^ 2)).sum =
          (2 : ℝ) ^ (k0 - 1) * (58 / 37 * (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) ^ 2) := by
        rw [List.map_const', List.sum_replicate, nsmul_eq_mul, pathsOf_length]
        have hl : eo0Kinds.length = 2 := rfl; rw [hl]; norm_cast
      rw [hconst] at h2
      refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
      have h2k : (2 : ℝ) ^ k0 = 2 * (2 : ℝ) ^ (k0 - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2d : (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [h2d, h2k]; field_simp; ring
  exact hsplit.trans (add_le_add hD1 hD2)

theorem badDrop_k0_opt1_bound (i d t g k0 : Nat) (hk0 : 2 ≤ k0) (h2k : 2 * k0 + g ≤ i) (hd : d ≤ 255) (hkd : k0 ≤ d) :
    ((BadDrop_k0 i d g k0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum *
        phM muG (2 * d + 1 - k0) (i - 2 * k0 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (29 / 37 : ℝ) * (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
          2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)))).sum)) := by
  set Sk := BadDrop_k0 i d g k0
  set m : Nat := i - 2 * k0
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hxD := hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2.1 hxp
    obtain ⟨hEO, _, _, _, _⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2.1 hxp
    have hu_i := badDrop_alive i d hd hxD
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_i : traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m
      rw [show 2 * k0 + m = i by omega, htr_2k] at h1; exact h1
    exact ⟨hx0, hxp, hu_i, htr_i, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩, mem_pathsOf_all (traceKinds_length _ _)⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2, rfl⟩⟩
  have hF_eq : ∀ γ1 γ2 : List StepKind, runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by
    intro γ1 γ2; rw [runF_append, runF_append, hrunF_pref]
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) i
    2 ^ t * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) ≤ ECDSAAdd.p
  set D1 := Sk.filter c1Pred
  set D2 := Sk.filter (fun x => ¬ c1Pred x)
  have hsplit : (Sk.card : ℝ) ≤ (D1.card : ℝ) + (D2.card : ℝ) := by
    have hsub : Sk ⊆ D1 ∪ D2 := fun x hx => by
      by_cases h : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hgeom : ∀ (γ1 γ2 : List StepKind), γ1 ∈ pathsOf eo0Kinds (k0 - 1) → γ2 ∈ pathsOf allKinds m →
      ∀ x0 ∈ Sk, g1 x0 = γ1 → g2 x0 = γ2 →
      min ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ d ∧
      (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 ≤ 2 ^ (i + d) := by
    intro γ1 γ2 hγ1 hγ2 x0 hx0 hg1 hg2
    have hf := hx_facts x0 hx0
    have hx0D := (Finset.mem_filter.mp hx0).1
    have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
    have hpos := runF_pos γ2 hpos1.1 hpos1.2
    have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i = pref ++ γ1 ++ γ2 := by rw [hf.2.2.2.1, hg1, hg2]
    have hval0 := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i p_pos p_odd
      (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hf.2.2.1))
    rw [htr0] at hB0
    have hdot0 := runF_runB_dot (pref ++ γ1 ++ γ2) 0 1
      (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
    rw [hF_eq] at hdot0
    have hdotR : ((runF (runF (2, 1) γ1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (runF (2, 1) γ1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
      exact_mod_cast hdot0.le.trans p_lt_256.le
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx0D).2
    have hmin : min ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ d := by
      have h := min_le_of_dot (by exact_mod_cast hpos.1) (by exact_mod_cast hpos.2)
        (by exact_mod_cast hf.2.2.1) (by exact_mod_cast hval0.1) (by positivity) hsumR hdotR
      refine h.trans_eq ?_
      rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
      field_simp
    have hmin_nat : min (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 ≤ 2 ^ d := by
      have : ((min (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by
        simpa only [Nat.cast_min] using hmin
      exact_mod_cast this
    have hmax_nat : max (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 ≤ 2 ^ i := by
      have h := runF_max_le (γ1 ++ γ2) 2 1
      rw [runF_append, List.length_append, (mem_pathsOf.mp hγ1).1, (mem_pathsOf.mp hγ2).1, show max 2 1 = 2 by decide,
        ← pow_succ] at h
      exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hprod : (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 ≤ 2 ^ (i + d) := by
      have hm : (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 =
          min (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 *
            max (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 := by
        rcases le_total (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 with h | h <;>
          simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
      rw [hm, pow_add, mul_comm (2 ^ i) (2 ^ d)]
      exact Nat.mul_le_mul hmin_nat hmax_nat
    exact ⟨hmin, hprod⟩
  -- Bound D1
  have hD1 : (D1.card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum *
        phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g) := by
    have hfib := card_le_list_sum_fiber D1 pairList (fun x => (g1 x, g2 x))
      (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
    set fac : ℝ := 1 + 1 / (2 : ℝ) ^ t
    have hper : ∀ p12 ∈ pairList,
        ((D1.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * fac *
            (if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ d) (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 else 0) := by
      rintro ⟨γ1, γ2⟩ hp12
      obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
      obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
      have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
      have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
      set F := D1.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hpos := runF_pos γ2 hpos1.1 hpos1.2
      have hC_R : (0 : ℝ) < ((runF (runF (2, 1) γ1) γ2).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (runF (2, 1) γ1) γ2).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0D1 := (Finset.mem_filter.mp hx0).1
        have hx0Sk := (Finset.mem_filter.mp hx0D1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0D1).2
        have hp0 := (Finset.mem_filter.mp hx0).2
        have hsE : eSuf g γ2 := by
          rw [← (Prod.mk.inj hp0).2]
          exact eSuf_of_sufE x0 i g (2 * k0) (by omega) (Finset.mem_filter.mp hx0Sk).2.2.2
        rw [if_pos hsE]
        obtain ⟨hmin, hprod⟩ := hgeom γ1 γ2 hγ1_mem hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2
        have htr0 := (hx_facts x0 hx0Sk).2.2.2.1
        rw [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at htr0
        have hCD_le : 2 ^ t * ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) ≤ ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [htr0, hF_eq] at hc1_0
        have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        rw [runF_append] at hcop
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          i (pref ++ γ1 ++ γ2)
          (fun x hx => by
            have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
            exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
          (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) + 1 : Nat) : ℝ) ≤
            fac * (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) := by
          have h1 : ((ECDSAAdd.p / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) : Nat) : ℝ) ≤
              (ECDSAAdd.p : ℝ) / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p)
              (n := (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2))
          have h3 : (ECDSAAdd.p : ℝ) / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤
              (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          have hCDR : (2 : ℝ) ^ t * (((runF (runF (2, 1) γ1) γ2).1 : ℝ) * ((runF (runF (2, 1) γ1) γ2).2 : ℝ)) ≤
              (ECDSAAdd.p : ℝ) := by exact_mod_cast hCD_le
          have h2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ t) *
              ((ECDSAAdd.p : ℝ) / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ)) := by
            rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; exact hCDR
          have h5 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t := by positivity
          have h6 := mul_le_mul_of_nonneg_left h3 h5
          dsimp only [fac]; push_cast
          have h4 : (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) =
              (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) +
                1 / (2 : ℝ) ^ t * ((2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ)) := by ring
          rw [h4]; linarith
        have hcardR : (F.card : ℝ) ≤ fac * (2 : ℝ) ^ 256 /
            ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) := (Nat.cast_le.mpr hcF).trans hdiv
        have hfm : fMinInv ((2 : ℝ) ^ d) (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 =
            1 / (((runF (runF (2, 1) γ1) γ2).1 : ℝ) * ((runF (runF (2, 1) γ1) γ2).2 : ℝ)) := by
          unfold fMinInv; rw [if_pos hmin]
        rw [hfm]
        refine hcardR.trans_eq ?_; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := fMinInv_nonneg ((2 : ℝ) ^ d) (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2
        have : 0 < fac := by dsimp [fac]; positivity
        split_ifs <;> positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
    have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
        (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
          (fun p12 => if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ d) (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 else 0)).sum ≤
        psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g) := fun γ1 hγ1 => by
      simp only [List.map_map, Function.comp_def]
      have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
      have hmax := runF_max_le γ1 2 1
      rw [(mem_pathsOf.mp hγ1).1, show max 2 1 = 2 by decide, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k0)] at hmax
      have hkX : ((2 ^ k0 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by push_cast; exact pow_le_pow_right₀ (by norm_num) hkd
      have hC1 : ((runF (2, 1) γ1).1 : ℝ) ≤ (2 : ℝ) ^ d := le_trans (by exact_mod_cast (le_max_left _ _).trans hmax) hkX
      have hD1 : ((runF (2, 1) γ1).2 : ℝ) ≤ (2 : ℝ) ^ d := le_trans (by exact_mod_cast (le_max_right _ _).trans hmax) hkX
      have hprodN : 2 ^ k0 ≤ (runF (2, 1) γ1).1 * (runF (2, 1) γ1).2 := by
        have h := runF_prod_ge γ1 2 1
        rw [(mem_pathsOf.mp hγ1).1] at h
        calc 2 ^ k0 = 2 ^ (k0 - 1) * (2 * 1) := by rw [mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k0)]
          _ ≤ _ := h
      have hmN : 2 ^ (2 * d) < 2 ^ (2 * d + 1 - k0) * ((runF (2, 1) γ1).1 * (runF (2, 1) γ1).2) := by
        calc 2 ^ (2 * d) < 2 ^ (2 * d + 1 - k0) * 2 ^ k0 := by
              rw [← pow_add, show 2 * d + 1 - k0 + k0 = 2 * d + 1 by omega]
              exact Nat.pow_lt_pow_right (by norm_num) (by omega)
          _ ≤ _ := Nat.mul_le_mul_left _ hprodN
      have hmR : ((2 : ℝ) ^ d) ^ 2 < (2 : ℝ) ^ (2 * d + 1 - k0) * (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)) := by
        rw [← pow_mul, mul_comm d 2]; exact_mod_cast hmN
      have hb := sum_fMinInv_suffix_box ((2 : ℝ) ^ d) m g (2 * d + 1 - k0) (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 (by omega) hpos1.1 hpos1.2 hC1 hD1 hmR
      rw [sqrt_two_pow_eq d] at hb
      have hb2 : _ ≤ psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g) :=
        hb.trans_eq (by rw [one_div_pow]; ring)
      simpa only [Prod.mk.eta] using hb2
    have h2 := list_sum_map_le _ _ _ hinner
    have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g))).sum =
        (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
      rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
    rw [hpull] at h2
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    ring
  -- Bound D2
  have hD2 : (D2.card : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (29 / 37 : ℝ) * (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
          2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)))).sum)) := by
    split_ifs with h255
    · have hempty : D2 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxSk := (Finset.mem_filter.mp hx).1
        have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2
        have hf := hx_facts x hxSk
        have hprod := (hgeom (g1 x) (g2 x) hf.2.2.2.2.1 hf.2.2.2.2.2 x hxSk rfl rfl).2
        have hle255 : 2 ^ t * 2 ^ (i + d) ≤ 2 ^ 255 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hp255 := p_gt_255
        apply hnc1; dsimp only [c1Pred]; rw [hf.2.2.2.1, hF_eq]
        exact (Nat.mul_le_mul_left (2 ^ t) hprod).trans (hle255.trans hp255.le)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · have hfib := card_le_list_sum_fiber D2 pairList (fun x => (g1 x, g2 x))
        (fun x hx => hpair_mem x (Finset.mem_filter.mp hx).1)
      have hper : ∀ p12 ∈ pairList,
          ((D2.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
            (2 : ℝ) ^ t * (if min ((runF (runF (2, 1) p12.1) p12.2).1 : ℝ) ((runF (runF (2, 1) p12.1) p12.2).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by
        rintro ⟨γ1, γ2⟩ hp12
        obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
        obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
        have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
        have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
        set F := D2.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
        have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
        have hpos := runF_pos γ2 hpos1.1 hpos1.2
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0D2 := (Finset.mem_filter.mp hx0).1
          have hx0Sk := (Finset.mem_filter.mp hx0D2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0D2).2
          have hp0 := (Finset.mem_filter.mp hx0).2
          have hmin := (hgeom γ1 γ2 hγ1_mem hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2).1
          have htr0 := (hx_facts x0 hx0Sk).2.2.2.1
          rw [(Prod.mk.inj hp0).1, (Prod.mk.inj hp0).2] at htr0
          have hCD_gt : ECDSAAdd.p < 2 ^ t * ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) := by
            dsimp only [c1Pred] at hnc1; rw [htr0, hF_eq] at hnc1; omega
          have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
          rw [runF_append] at hcop
          have hcF := forward_prefix_fiber_card F
            (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
            i (pref ++ γ1 ++ γ2)
            (fun x hx => by
              have hxSk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
              have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
              exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
            (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
          rw [hF_eq] at hcF
          have hq : ECDSAAdd.p / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) < 2 ^ t :=
            (Nat.div_lt_iff_lt_mul (Nat.mul_pos hpos.1 hpos.2)).mpr hCD_gt
          have hc1 : (F.card : ℝ) ≤ (2 : ℝ) ^ t := by
            have : F.card ≤ 2 ^ t := by omega
            exact_mod_cast this
          show (F.card : ℝ) ≤ (2 : ℝ) ^ t * (if min ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0)
          rw [if_pos hmin, mul_one]; exact hc1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
      rw [list_sum_mul_left] at h1; dsimp only [pairList] at h1; rw [list_sum_flatMap_real] at h1
      have hinner : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
          (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
            (fun p12 => if min ((runF (runF (2, 1) p12.1) p12.2).1 : ℝ) ((runF (runF (2, 1) p12.1) p12.2).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0)).sum ≤
          (29 / 37 * (2 : ℝ) ^ (2 * d)) * (2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) := fun γ1 hγ1 => by
        simp only [List.map_map, Function.comp_def]
        have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
        have hlen : γ1.length = k0 - 1 := (mem_pathsOf.mp hγ1).1
        have hmax := runF_max_le γ1 2 1
        rw [hlen, show max 2 1 = 2 by decide, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k0)] at hmax
        have hk2d : 2 ^ k0 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hkd
        have hC1 : ((runF (2, 1) γ1).1 : ℝ) ≤ (2 : ℝ) ^ d := by
          have : (runF (2, 1) γ1).1 ≤ 2 ^ d := (le_max_left _ _).trans (hmax.trans hk2d)
          exact_mod_cast this
        have hD1 : ((runF (2, 1) γ1).2 : ℝ) ≤ (2 : ℝ) ^ d := by
          have : (runF (2, 1) γ1).2 ≤ 2 ^ d := (le_max_right _ _).trans (hmax.trans hk2d)
          exact_mod_cast this
        have hc := cntMin_box ((2 : ℝ) ^ d) m (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 hpos1.1 hpos1.2 hC1 hD1
        unfold cntMin at hc
        simp only [Prod.mk.eta] at hc
        refine hc.trans_eq ?_
        have h2d : (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [h2d]; ring
      have h2 := list_sum_map_le _ _ _ hinner
      rw [list_sum_mul_left] at h2
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
  exact hsplit.trans (add_le_add hD1 hD2)


theorem sum_Icc2_split (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, f k = (if 2 ≤ K then f 2 else 0) + (if 3 ≤ K then f 3 else 0) + ∑ k ∈ Finset.Icc 4 K, f k := by
  by_cases h3 : 3 ≤ K
  · have hs : Finset.Icc 2 K = insert 2 (insert 3 (Finset.Icc 4 K)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp), if_pos (by omega), if_pos h3]; ring
  · by_cases h2 : 2 ≤ K
    · have hK : K = 2 := by omega
      subst hK; simp
    · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega), if_neg h2, if_neg h3]; simp

theorem sum_two_pow_Icc4_le (K : ℕ) : ∑ k ∈ Finset.Icc 4 K, (2 : ℝ) / (2 : ℝ) ^ k ≤ 1 / 4 := by
  by_cases hK : K < 4
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 4 ≤ K by omega)
    subst hn; clear hK
    have hrew : ∑ k ∈ Finset.Icc 4 (4 + n), (2 : ℝ) / (2 : ℝ) ^ k = (1 / 8 : ℝ) * ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j := by
      induction n with
      | zero => simp; norm_num
      | succ n ih =>
        rw [show 4 + (n + 1) = (4 + n) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
            Finset.sum_range_succ, mul_add, ← ih, pow_add, pow_add, one_div_pow]; ring
    rw [hrew]
    have hg := geom_sum_le_inv (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n + 1)
    linarith [show (1 / 8 : ℝ) * (1 / (1 - 1 / 2 : ℝ)) = 1 / 4 by norm_num]

theorem SA2_le : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    395936803 / 250000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF3 P_F3 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem SA3_le : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF3 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    86380423 / 125000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF3 P_F3 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem SB2_le (y x : ℝ) (hy0 : 0 ≤ y) (hyx : y ≤ x) (g : ℕ) :
    ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 =>
      (1 / 4 : ℝ) ^ g * (1 / ((runF (2, 1) γ1).1 : ℝ) ^ 2 + 1 / (2 * ((runF (2, 1) γ1).2 : ℝ) ^ 2) +
        y / (4 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) +
      (1 / ((runF (2, 1) γ1).2 : ℝ) ^ 2 + y / (2 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))))).sum ≤
    (1 / 4 : ℝ) ^ g * (1 / 8 + 5 / 9 + x / 12) + (10 / 9 + x / 6) := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ g := by positivity
  norm_num [List.map, List.foldl]
  have := mul_le_mul_of_nonneg_left (show y / 12 ≤ x / 12 by linarith) h4
  nlinarith

theorem SB3_le (y x : ℝ) (hy0 : 0 ≤ y) (hyx : y ≤ x) (g : ℕ) :
    ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 =>
      (1 / 4 : ℝ) ^ g * (1 / ((runF (2, 1) γ1).1 : ℝ) ^ 2 + 1 / (2 * ((runF (2, 1) γ1).2 : ℝ) ^ 2) +
        y / (4 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) +
      (1 / ((runF (2, 1) γ1).2 : ℝ) ^ 2 + y / (2 * ((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))))).sum ≤
    (1 / 4 : ℝ) ^ g * (1 / 16 + 6458 / 11025 + x * (11 / 210)) + (12916 / 11025 + x * (11 / 105)) := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  have h4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ g := by positivity
  norm_num [List.map, List.foldl]
  have := mul_le_mul_of_nonneg_left (show y * (11 / 210) ≤ x * (11 / 210) by linarith) h4
  nlinarith


theorem SC2_le : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => 2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)))).sum ≤ 2 / 3 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num

theorem SC3_le : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => 2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)))).sum ≤ 44 / 105 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num


theorem badDrop_k0_zero_bound_u (i d g : Nat) (hi1 : 1 ≤ i) (hd : d ≤ 255) (hg : g + 1 ≤ i) (hd1 : 1 ≤ d) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG 2 1 * phM muG (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * (2 : ℝ) ^ (2 * d) := by
  set S0 := BadDrop_k0 i d g 0
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (i - 1)
  have htr_fact : ∀ x ∈ S0, traceKinds (SkywalkNat.init x ECDSAAdd.p) i = .O1 :: f1 x ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
    intro x hx
    have hxD := (Finset.mem_filter.mp hx).1
    obtain ⟨_, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (Finset.mem_filter.mp hx).2.2.1 hxp
    have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 (i - 1)
    rw [show 1 + (i - 1) = i by omega, htr1] at h1
    exact ⟨by simpa only [List.replicate_zero, List.nil_append, List.cons_append] using h1, badDrop_alive i d hd hxD⟩
  have hgeom : ∀ (γ : List StepKind), γ.length = i - 1 → ∀ x0 ∈ S0, f1 x0 = γ →
      min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d := by
    intro γ _ x0 hx0 hfx0
    have hx0D := (Finset.mem_filter.mp hx0).1
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    have htf := htr_fact x0 hx0
    have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i = .O1 :: γ := by rw [htf.1, hfx0]
    have hval0 := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i p_pos p_odd
      (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt htf.2))
    rw [htr0] at hB0
    have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
      (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
    have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
    rw [hF_eq] at hdot0
    have hdotR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
      exact_mod_cast hdot0.le.trans p_lt_256.le
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx0D).2
    have h := min_le_of_dot (by exact_mod_cast hpos.1) (by exact_mod_cast hpos.2)
      (by exact_mod_cast htf.2) (by exact_mod_cast hval0.1) (by positivity) hsumR hdotR
    refine h.trans_eq ?_
    rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
    field_simp
  have hfib := card_le_list_sum_fiber S0 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
  have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
      ((S0.filter (fun x => f1 x = γ)).card : ℝ) ≤
        (2 : ℝ) ^ 256 * (if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0) +
        (if min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by
    intro γ hγ
    set F := S0.filter (fun x => f1 x = γ)
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0S0 := (Finset.mem_filter.mp hx0).1
      have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
      have hsE : eSuf g γ := by
        rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
      have hmin := hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0
      rw [if_pos hsE, if_pos hmin]
      have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
      have hcF := forward_prefix_fiber_card F
        (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
        i (.O1 :: γ)
        (fun x hx => by
          have hxS0 := (Finset.mem_filter.mp hx).1
          have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
        hpos.1 hpos.2 hcop
      have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
      rw [hF_eq] at hcF
      have hdiv : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) + 1 : Nat) : ℝ) ≤
          (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) + 1 := by
        have h1 : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) : Nat) : ℝ) ≤
            (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (2, 1) γ).1 * (runF (2, 1) γ).2))
        have h3 : (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) ≤
            (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
        push_cast; linarith
      have hfm : fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 =
          1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) := by unfold fMinInv; rw [if_pos hmin]
      rw [hfm]
      exact ((Nat.cast_le.mpr hcF).trans hdiv).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := fMinInv_nonneg ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2
      have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ 256 * (if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0) := by split_ifs <;> positivity
      have hnn2 : (0 : ℝ) ≤ (if min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by split_ifs <;> positivity
      linarith
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_add_real, list_sum_mul_left] at h1
  have hbox := sum_fMinInv_suffix_box ((2 : ℝ) ^ d) (i - 1) g (2 * d) 2 1 (by omega) (by norm_num) (by norm_num)
    (by have h21 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1; push_cast; linarith)
    (by push_cast; exact one_le_pow₀ (by norm_num))
    (by rw [← pow_mul, mul_comm d 2]; push_cast; have := pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * d); nlinarith)
  have ht1 : (2 : ℝ) ^ 256 * ((pathsOf allKinds (i - 1)).map (fun γ => if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0)).sum ≤
      (2 : ℝ) ^ 256 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG 2 1 * phM muG (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) := by
    refine (mul_le_mul_of_nonneg_left hbox (by positivity)).trans_eq ?_
    rw [sqrt_two_pow_eq d]; simp only [Nat.cast_ofNat, Nat.cast_one, one_div_pow]; ring
  have ht2 : ((pathsOf allKinds (i - 1)).map (fun γ => if min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0)).sum ≤
      (29 / 37 : ℝ) * (2 : ℝ) ^ (2 * d) := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd1
    have hc := cntMin_21 ((2 : ℝ) ^ d) h2le (i - 1)
    unfold cntMin at hc
    have h2d : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
    rw [h2d] at hc; exact hc
  exact h1.trans (add_le_add ht1 ht2)

theorem badDrop_k0_pos_bound_u (i d k0 g : Nat) (hk0 : 2 ≤ k0) (h2k : 2 * k0 + g ≤ i) (hd : d ≤ 255) (hkd : k0 ≤ d) :
    ((BadDrop_k0 i d g k0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (2 * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) *
        psiG 1 1 * phM muG (2 * (d + 1 - k0) + 1) (i - 2 * k0 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * ((2 : ℝ) ^ (2 * d) * (4 / (2 : ℝ) ^ k0)) := by
  set Sk := BadDrop_k0 i d g k0
  set m : Nat := i - 2 * k0
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  have hEO_props : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      γ1.length = k0 - 1 ∧ (runF (2, 1) γ1).1 = 2 ^ k0 ∧ (runF (2, 1) γ1).2 < 2 ^ k0 := by
    intro γ1 hγ1
    have hlen1 := (mem_pathsOf.mp hγ1).1; have hEO1 := (mem_pathsOf.mp hγ1).2
    have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
        (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil => simp [runF]
      | append_singleton l k ih =>
        obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
        have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
        rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
        simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
    have h := hind γ1 hEO1; rw [hlen1, Nat.sub_add_cancel (by omega)] at h; exact ⟨hlen1, h.1, h.2⟩
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m ∧
      ((SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
       (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v) * 2 ^ k0 < 2 * ECDSAAdd.p := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hxD := hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2.1 hxp
    obtain ⟨hEO, _, _, hnat_lt, _⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2.1 hxp
    have hu_i := badDrop_alive i d hd hxD
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_i : traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m
      rw [show 2 * k0 + m = i by omega, htr_2k] at h1; exact h1
    exact ⟨hx0, hxp, hu_i, htr_i, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩, mem_pathsOf_all (traceKinds_length _ _), hnat_lt⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2.1, rfl⟩⟩
  have hgeom : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1), ∀ γ2 ∈ pathsOf allKinds m,
      ∀ x0 ∈ Sk, g1 x0 = γ1 → g2 x0 = γ2 →
      min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 := by
    intro γ1 _ γ2 _ x0 hx0 _ hg2
    have hf0 := hx_facts x0 hx0
    have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
    have hval2 := SkywalkNat.iter_valid (2 * k0) (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hval_i := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB2 := runB_traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m hval2.1 hval2.2.1
      (fun j hj => by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (show j + 2 * k0 ≤ i by omega) (Nat.ne_of_gt hf0.2.2.1))
    rw [← Function.iterate_add_apply, show m + 2 * k0 = i by omega, show traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x0 ECDSAAdd.p)) m = γ2 from hg2] at hB2
    have hdot' := runF_runB_dot γ2 1 1 (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB2] at hdot'; simp only [one_mul] at hdot'
    have hdotR : ((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤
        2 * (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 := by
      have h1 : (((runF (1, 1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
          ((runF (1, 1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) * (2 : ℝ) ^ k0 ≤
          2 * (2 : ℝ) ^ 256 := by
        have hlt : ((runF (1, 1) γ2).1 * (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u +
            (runF (1, 1) γ2).2 * (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v) * 2 ^ k0 ≤ 2 * 2 ^ 256 := by
          rw [hdot']; have := p_lt_256; linarith [hf0.2.2.2.2.2.2]
        exact_mod_cast hlt
      exact (le_div_iff₀ (by positivity)).mpr h1
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).2
    have h := min_le_of_dot (by exact_mod_cast hpos'.1) (by exact_mod_cast hpos'.2)
      (by exact_mod_cast hf0.2.2.1) (by exact_mod_cast hval_i.1) (by positivity) hsumR hdotR
    refine h.trans_eq ?_
    rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
    field_simp
  have hfib := card_le_list_sum_fiber Sk pairList (fun x => (g1 x, g2 x)) hpair_mem
  have hper : ∀ p12 ∈ pairList,
      ((Sk.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
        ((2 : ℝ) ^ 256 * (2 / (2 : ℝ) ^ k0)) *
          ((1 / ((runF (2, 1) p12.1).2 : ℝ)) *
            (if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2 else 0)) +
        (if min ((runF (1, 1) p12.2).1 : ℝ) ((runF (1, 1) p12.2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 then (1 : ℝ) else 0) := by
    rintro ⟨γ1, γ2⟩ hp12
    set F := Sk.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
    obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
    obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
    have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
    have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
    obtain ⟨hγ1_len, hC1, hD1_lt⟩ := hEO_props γ1 hγ1_mem
    have hpos' := runF_pos γ2 (by omega : 0 < 1) (by omega : 0 < 1)
    have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0Sk := (Finset.mem_filter.mp hx0).1
      have hp0 := (Finset.mem_filter.mp hx0).2
      have hmin := hgeom γ1 hγ1_mem γ2 hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2
      have hsE : eSuf g γ2 := by
        rw [← (Prod.mk.inj hp0).2]
        exact eSuf_of_sufE x0 i g (2 * k0) (by omega) (Finset.mem_filter.mp hx0Sk).2.2.2
      rw [if_pos hsE, if_pos hmin]
      have hcF := forward_opt2_fiber_card F k0 m (by omega) γ1 γ2 hγ1_len (mem_pathsOf.mp hγ2_mem).1 hC1 hD1_lt
        (fun x hx => by
          have hxSk := (Finset.mem_filter.mp hx).1
          have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
          have hi_eq : 2 * k0 + m = i := by omega
          exact ⟨hf.1, hf.2.1, by rw [hi_eq, hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], by rw [hi_eq]; exact hf.2.2.1, hf.2.2.2.2.2.2⟩)
      have hdiv : (2 * (ECDSAAdd.p : ℝ)) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) + 1 ≤
          (2 * (2 : ℝ) ^ 256) / ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) + 1 := by
        have hpR : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ) * ((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ) := by
          have : (0 : ℝ) < ((runF (2, 1) γ1).2 : ℝ) := by exact_mod_cast hpos1.2
          have : (0 : ℝ) < ((runF (1, 1) γ2).1 : ℝ) := by exact_mod_cast hpos'.1
          have : (0 : ℝ) < ((runF (1, 1) γ2).2 : ℝ) := by exact_mod_cast hpos'.2
          positivity
        linarith [div_le_div_of_nonneg_right (show 2 * (ECDSAAdd.p : ℝ) ≤ 2 * (2 : ℝ) ^ 256 by linarith) hden_pos.le]
      have hXk : 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 = (2 : ℝ) ^ (d + 1 - k0) := by
        rw [pow_sub₀ _ (by norm_num) (by omega), pow_succ]; ring
      have hfm : fMinInv ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 =
          1 / (((runF (1, 1) γ2).1 : ℝ) * ((runF (1, 1) γ2).2 : ℝ)) := by
        unfold fMinInv; rw [← hXk, if_pos hmin]
      rw [hfm]
      exact (hcF.trans hdiv).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := fMinInv_nonneg ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) γ2).1 (runF (1, 1) γ2).2
      have hnn1 : (0 : ℝ) ≤ ((2 : ℝ) ^ 256 * (2 / (2 : ℝ) ^ k0)) * ((1 / ((runF (2, 1) γ1).2 : ℝ)) *
          (if eSuf g γ2 then fMinInv ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) γ2).1 (runF (1, 1) γ2).2 else 0)) := by split_ifs <;> positivity
      have hnn2 : (0 : ℝ) ≤ (if min ((runF (1, 1) γ2).1 : ℝ) ((runF (1, 1) γ2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 then (1 : ℝ) else 0) := by split_ifs <;> positivity
      linarith
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_add_real, list_sum_mul_left] at h1
  dsimp only [pairList] at h1; rw [list_sum_flatMap_real, list_sum_flatMap_real] at h1
  have hinner1 : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
        (fun p12 => (1 / ((runF (2, 1) p12.1).2 : ℝ)) *
          (if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2 else 0))).sum ≤
      (1 / ((runF (2, 1) γ1).2 : ℝ)) * (psiG 1 1 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g) := fun γ1 _ => by
    simp only [List.map_map, Function.comp_def]; rw [list_sum_mul_left]
    have hb := sum_fMinInv_suffix_box ((2 : ℝ) ^ (d + 1 - k0)) m g (2 * (d + 1 - k0) + 1) 1 1 (by omega) (by norm_num) (by norm_num)
      (by push_cast; exact one_le_pow₀ (by norm_num)) (by push_cast; exact one_le_pow₀ (by norm_num))
      (by rw [← pow_mul, mul_comm (d + 1 - k0) 2]; push_cast; rw [pow_succ]
          have := pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * (d + 1 - k0)); nlinarith)
    rw [sqrt_two_pow_eq (d + 1 - k0)] at hb
    exact mul_le_mul_of_nonneg_left (hb.trans_eq (by simp only [Nat.cast_one, one_div_pow]; ring)) (by positivity)
  have ht1_sub := list_sum_map_le _ _ _ hinner1
  have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (1 / ((runF (2, 1) γ1).2 : ℝ)) * (psiG 1 1 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g))).sum =
      (psiG 1 1 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => 1 / ((runF (2, 1) γ1).2 : ℝ))).sum := by
    rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
  rw [hpull, eo0_sum_eq (k0 - 1) (fun d0 => (1 : ℝ) / (d0 : ℝ))] at ht1_sub
  have ht1 : ((2 : ℝ) ^ 256 * (2 / (2 : ℝ) ^ k0)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
      (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map (fun p12 => (1 / ((runF (2, 1) p12.1).2 : ℝ)) *
        (if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ (d + 1 - k0)) (runF (1, 1) p12.2).1 (runF (1, 1) p12.2).2 else 0))).sum)).sum ≤
      (2 : ℝ) ^ 256 * (2 * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) *
        psiG 1 1 * phM muG (2 * (d + 1 - k0) + 1) (m - g) / (2 : ℝ) ^ g) := by
    refine (mul_le_mul_of_nonneg_left ht1_sub (by positivity)).trans_eq ?_
    simp only [H_odd]; ring
  have hX0 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 := by positivity
  have hinner2 : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
        (fun p12 => if min ((runF (1, 1) p12.2).1 : ℝ) ((runF (1, 1) p12.2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 then (1 : ℝ) else 0)).sum ≤
      58 / 37 * (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) ^ 2 := fun γ1 _ => by
    simp only [List.map_map, Function.comp_def]
    have hc := cntMin_11 (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) hX0 m
    unfold cntMin at hc; exact hc
  have ht2_sub := list_sum_map_le _ _ _ hinner2
  have hconst : ((pathsOf eo0Kinds (k0 - 1)).map (fun _ => 58 / 37 * (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) ^ 2)).sum =
      (2 : ℝ) ^ (k0 - 1) * (58 / 37 * (2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0) ^ 2) := by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul, pathsOf_length]
    have hl : eo0Kinds.length = 2 := rfl; rw [hl]; norm_cast
  rw [hconst] at ht2_sub
  have ht2 : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
      (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map (fun p12 =>
        if min ((runF (1, 1) p12.2).1 : ℝ) ((runF (1, 1) p12.2).2 : ℝ) ≤ 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ k0 then (1 : ℝ) else 0)).sum)).sum ≤
      (29 / 37 : ℝ) * ((2 : ℝ) ^ (2 * d) * (4 / (2 : ℝ) ^ k0)) := by
    refine ht2_sub.trans_eq ?_
    have h2k' : (2 : ℝ) ^ k0 = 2 * (2 : ℝ) ^ (k0 - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2d : (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [h2d, h2k']; field_simp; ring
  exact h1.trans (add_le_add ht1 ht2)

theorem badDrop_k0_opt1_bound_u (i d g k0 : Nat) (hk0 : 2 ≤ k0) (h2k : 2 * k0 + g ≤ i) (hd : d ≤ 255) (hkd : k0 ≤ d) :
    ((BadDrop_k0 i d g k0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum *
        phM muG (2 * d + 1 - k0) (i - 2 * k0 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * ((2 : ℝ) ^ (2 * d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
          2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)))).sum) := by
  set Sk := BadDrop_k0 i d g k0
  set m : Nat := i - 2 * k0
  let pref : List StepKind := List.replicate k0 .E ++ [.O1]
  let g1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) (k0 - 1)
  let g2 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)) m
  have hrunF_pref : runF (0, 1) pref = (2, 1) := by
    have hrep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
    rw [runF_append, hrep]; rfl
  have hx_facts : ∀ x ∈ Sk,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x ∧
      g1 x ∈ pathsOf eo0Kinds (k0 - 1) ∧
      g2 x ∈ pathsOf allKinds m := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hxD := hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x k0 hmem.2.1 hmem.2.2.1 hxp
    obtain ⟨hEO, _, _, _, _⟩ := forced_eo0_phase x k0 (by omega) hmem.2.1 hmem.2.2.1 hxp
    have hu_i := badDrop_alive i d hd hxD
    have htr_2k : traceKinds (SkywalkNat.init x ECDSAAdd.p) (2 * k0) = pref ++ g1 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) (k0 - 1)
      rw [show (k0 + 1) + (k0 - 1) = 2 * k0 by omega, htr1] at h1; exact h1
    have htr_i : traceKinds (SkywalkNat.init x ECDSAAdd.p) i = pref ++ g1 x ++ g2 x := by
      have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) (2 * k0) m
      rw [show 2 * k0 + m = i by omega, htr_2k] at h1; exact h1
    exact ⟨hx0, hxp, hu_i, htr_i, mem_pathsOf.mpr ⟨traceKinds_length _ _, hEO⟩, mem_pathsOf_all (traceKinds_length _ _)⟩
  let pairList : List (List StepKind × List StepKind) :=
    (pathsOf eo0Kinds (k0 - 1)).flatMap (fun γ1 => (pathsOf allKinds m).map (fun γ2 => (γ1, γ2)))
  have hpair_mem : ∀ x ∈ Sk, (g1 x, g2 x) ∈ pairList := fun x hx => by
    have hf := hx_facts x hx
    exact List.mem_flatMap.mpr ⟨g1 x, hf.2.2.2.2.1, List.mem_map.mpr ⟨g2 x, hf.2.2.2.2.2, rfl⟩⟩
  have hF_eq : ∀ γ1 γ2 : List StepKind, runF (0, 1) (pref ++ γ1 ++ γ2) = runF (runF (2, 1) γ1) γ2 := by
    intro γ1 γ2; rw [runF_append, runF_append, hrunF_pref]
  have hgeom : ∀ (γ1 γ2 : List StepKind), γ1 ∈ pathsOf eo0Kinds (k0 - 1) → γ2 ∈ pathsOf allKinds m →
      ∀ x0 ∈ Sk, g1 x0 = γ1 → g2 x0 = γ2 →
      min ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ d := by
    intro γ1 γ2 _ _ x0 hx0 hg1 hg2
    have hf := hx_facts x0 hx0
    have hx0D := (Finset.mem_filter.mp hx0).1
    have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
    have hpos := runF_pos γ2 hpos1.1 hpos1.2
    have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i = pref ++ γ1 ++ γ2 := by rw [hf.2.2.2.1, hg1, hg2]
    have hval0 := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i p_pos p_odd
      (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hf.2.2.1))
    rw [htr0] at hB0
    have hdot0 := runF_runB_dot (pref ++ γ1 ++ γ2) 0 1
      (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
    rw [hF_eq] at hdot0
    have hdotR : ((runF (runF (2, 1) γ1) γ2).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (runF (2, 1) γ1) γ2).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
      exact_mod_cast hdot0.le.trans p_lt_256.le
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx0D).2
    have h := min_le_of_dot (by exact_mod_cast hpos.1) (by exact_mod_cast hpos.2)
      (by exact_mod_cast hf.2.2.1) (by exact_mod_cast hval0.1) (by positivity) hsumR hdotR
    refine h.trans_eq ?_
    rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
    field_simp
  have hfib := card_le_list_sum_fiber Sk pairList (fun x => (g1 x, g2 x)) hpair_mem
  have hper : ∀ p12 ∈ pairList,
      ((Sk.filter (fun x => (g1 x, g2 x) = p12)).card : ℝ) ≤
        (2 : ℝ) ^ 256 *
          (if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ d) (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 else 0) +
        (if min ((runF (runF (2, 1) p12.1) p12.2).1 : ℝ) ((runF (runF (2, 1) p12.1) p12.2).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by
    rintro ⟨γ1, γ2⟩ hp12
    obtain ⟨γ1', hγ1', hγ2'⟩ := List.mem_flatMap.mp hp12
    obtain ⟨γ2'', hγ2'', heqp⟩ := List.mem_map.mp hγ2'
    have hγ1_mem : γ1 ∈ pathsOf eo0Kinds (k0 - 1) := (Prod.mk.inj heqp).1 ▸ hγ1'
    have hγ2_mem : γ2 ∈ pathsOf allKinds m := (Prod.mk.inj heqp).2 ▸ hγ2''
    set F := Sk.filter (fun x => (g1 x, g2 x) = (γ1, γ2))
    have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
    have hpos := runF_pos γ2 hpos1.1 hpos1.2
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0Sk := (Finset.mem_filter.mp hx0).1
      have hp0 := (Finset.mem_filter.mp hx0).2
      have hmin := hgeom γ1 γ2 hγ1_mem hγ2_mem x0 hx0Sk (Prod.mk.inj hp0).1 (Prod.mk.inj hp0).2
      have hsE : eSuf g γ2 := by
        rw [← (Prod.mk.inj hp0).2]
        exact eSuf_of_sufE x0 i g (2 * k0) (by omega) (Finset.mem_filter.mp hx0Sk).2.2.2
      rw [if_pos hsE, if_pos hmin]
      have hcop := (runF_coprime_even_odd (γ1 ++ γ2) (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
      rw [runF_append] at hcop
      have hcF := forward_prefix_fiber_card F
        (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp hx).1; ⟨hf.1, hf.2.1⟩)
        i (pref ++ γ1 ++ γ2)
        (fun x hx => by
          have hxSk := (Finset.mem_filter.mp hx).1
          have hp := (Finset.mem_filter.mp hx).2; have hf := hx_facts x hxSk
          exact ⟨by rw [hf.2.2.2.1, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2], hf.2.2.1⟩)
        (by rw [hF_eq]; exact hpos.1) (by rw [hF_eq]; exact hpos.2) (by rw [hF_eq]; exact hcop)
      rw [hF_eq] at hcF
      have hdiv : ((ECDSAAdd.p / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) + 1 : Nat) : ℝ) ≤
          (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) + 1 := by
        have h1 : ((ECDSAAdd.p / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2) : Nat) : ℝ) ≤
            (ECDSAAdd.p : ℝ) / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) := by
          simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2))
        have h3 : (ECDSAAdd.p : ℝ) / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤
            (2 : ℝ) ^ 256 / ((runF (runF (2, 1) γ1) γ2).1 * (runF (runF (2, 1) γ1) γ2).2 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
        push_cast; linarith
      have hfm : fMinInv ((2 : ℝ) ^ d) (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 =
          1 / (((runF (runF (2, 1) γ1) γ2).1 : ℝ) * ((runF (runF (2, 1) γ1) γ2).2 : ℝ)) := by unfold fMinInv; rw [if_pos hmin]
      rw [hfm]
      exact ((Nat.cast_le.mpr hcF).trans hdiv).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := fMinInv_nonneg ((2 : ℝ) ^ d) (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2
      have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ 256 * (if eSuf g γ2 then fMinInv ((2 : ℝ) ^ d) (runF (runF (2, 1) γ1) γ2).1 (runF (runF (2, 1) γ1) γ2).2 else 0) := by split_ifs <;> positivity
      have hnn2 : (0 : ℝ) ≤ (if min ((runF (runF (2, 1) γ1) γ2).1 : ℝ) ((runF (runF (2, 1) γ1) γ2).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by split_ifs <;> positivity
      linarith
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_add_real, list_sum_mul_left] at h1
  dsimp only [pairList] at h1; rw [list_sum_flatMap_real, list_sum_flatMap_real] at h1
  have hinner1 : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
        (fun p12 => if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ d) (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 else 0)).sum ≤
      psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g) := fun γ1 hγ1 => by
    simp only [List.map_map, Function.comp_def]
    have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
    have hlen : γ1.length = k0 - 1 := (mem_pathsOf.mp hγ1).1
    have hEO1 := (mem_pathsOf.mp hγ1).2
    have hC1_eq : (runF (2, 1) γ1).1 = 2 ^ k0 ∧ (runF (2, 1) γ1).2 < 2 ^ k0 := by
      have hind : ∀ (l : List StepKind), (∀ k ∈ l, k ∈ eo0Kinds) →
          (runF (2, 1) l).1 = 2 ^ (l.length + 1) ∧ (runF (2, 1) l).2 < 2 ^ (l.length + 1) := by
        intro l hl
        induction l using List.reverseRecOn with
        | nil => simp [runF]
        | append_singleton l k ih =>
          obtain ⟨hCl, hDl⟩ := ih (fun x hx => hl x (List.mem_append_left _ hx))
          have hk : k ∈ eo0Kinds := hl k (List.mem_append_right _ List.mem_cons_self)
          rw [runF_append, runF_cons, runF_nil, List.length_append, List.length_singleton]
          simp only [eo0Kinds, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl <;> (simp only [stepF]; rw [hCl, pow_succ']; constructor <;> omega)
      have h := hind γ1 hEO1; rw [hlen, Nat.sub_add_cancel (by omega)] at h; exact h
    have hC1 : ((runF (2, 1) γ1).1 : ℝ) ≤ (2 : ℝ) ^ d := by
      rw [hC1_eq.1]; exact_mod_cast Nat.pow_le_pow_right (by decide) hkd
    have hD1 : ((runF (2, 1) γ1).2 : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast hC1_eq.2.le.trans (Nat.pow_le_pow_right (by decide) hkd)
    have hCD : ((2 : ℝ) ^ d) ^ 2 < (2 : ℝ) ^ (2 * d + 1 - k0) * (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)) := by
      rw [hC1_eq.1]; push_cast
      have hDge1 : (1 : ℝ) ≤ ((runF (2, 1) γ1).2 : ℝ) := by exact_mod_cast hpos1.2
      have hpow : (2 : ℝ) ^ (2 * d + 1 - k0) * ((2 : ℝ) ^ k0 * 1) = 2 * ((2 : ℝ) ^ d) ^ 2 := by
        rw [mul_one, ← pow_add, ← pow_mul, mul_comm d 2, ← pow_succ']; congr 1; omega
      have hpos2d : (0 : ℝ) < ((2 : ℝ) ^ d) ^ 2 := by positivity
      have hmul : (2 : ℝ) ^ (2 * d + 1 - k0) * ((2 : ℝ) ^ k0 * 1) ≤ (2 : ℝ) ^ (2 * d + 1 - k0) * ((2 : ℝ) ^ k0 * ((runF (2, 1) γ1).2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDge1 (by positivity)) (by positivity)
      linarith
    have hb := sum_fMinInv_suffix_box ((2 : ℝ) ^ d) m g (2 * d + 1 - k0) (runF (2, 1) γ1).1 (runF (2, 1) γ1).2
      (by omega) hpos1.1 hpos1.2 hC1 hD1 hCD
    rw [sqrt_two_pow_eq d] at hb
    simpa only [Prod.mk.eta] using hb.trans_eq (by rw [one_div_pow]; ring)
  have ht1_sub := list_sum_map_le _ _ _ hinner1
  have hpull : ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g))).sum =
      (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
    rw [← list_sum_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; ring
  rw [hpull] at ht1_sub
  have ht1 : (2 : ℝ) ^ 256 * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 =>
      (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map (fun p12 =>
        if eSuf g p12.2 then fMinInv ((2 : ℝ) ^ d) (runF (runF (2, 1) p12.1) p12.2).1 (runF (runF (2, 1) p12.1) p12.2).2 else 0)).sum)).sum ≤
      (2 : ℝ) ^ 256 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) *
        ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum *
        phM muG (2 * d + 1 - k0) (m - g) / (2 : ℝ) ^ g) :=
    (mul_le_mul_of_nonneg_left ht1_sub (by positivity)).trans_eq (by ring)
  have hinner2 : ∀ γ1 ∈ pathsOf eo0Kinds (k0 - 1),
      (((pathsOf allKinds m).map (fun γ2 => (γ1, γ2))).map
        (fun p12 => if min ((runF (runF (2, 1) p12.1) p12.2).1 : ℝ) ((runF (runF (2, 1) p12.1) p12.2).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0)).sum ≤
      (29 / 37 * (2 : ℝ) ^ (2 * d)) * (2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ))) := fun γ1 hγ1 => by
    simp only [List.map_map, Function.comp_def]
    have hpos1 := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
    have hlen : γ1.length = k0 - 1 := (mem_pathsOf.mp hγ1).1
    have hmax := runF_max_le γ1 2 1
    rw [hlen, show max 2 1 = 2 by decide, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k0)] at hmax
    have hk2d : 2 ^ k0 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hkd
    have hC1 : ((runF (2, 1) γ1).1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (le_max_left _ _).trans (hmax.trans hk2d)
    have hD1 : ((runF (2, 1) γ1).2 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (le_max_right _ _).trans (hmax.trans hk2d)
    have hc := cntMin_box ((2 : ℝ) ^ d) m (runF (2, 1) γ1).1 (runF (2, 1) γ1).2 hpos1.1 hpos1.2 hC1 hD1
    unfold cntMin at hc; simp only [Prod.mk.eta] at hc
    refine hc.trans_eq ?_
    have h2d : (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [h2d]; ring
  have ht2_sub := list_sum_map_le _ _ _ hinner2
  rw [list_sum_mul_left] at ht2_sub
  exact h1.trans (add_le_add ht1 (ht2_sub.trans_eq (by ring)))

def d1Fac (u : Bool) (t : Nat) : ℝ := if u then 1 else 1 + 1 / (2 : ℝ) ^ t
def d2Fac (u : Bool) (i d t : Nat) : ℝ := if u then 1 else if i + d + t ≤ 255 then 0 else (2 : ℝ) ^ t

theorem d1Fac_nonneg (u : Bool) (t : Nat) : 0 ≤ d1Fac u t := by unfold d1Fac; split_ifs <;> positivity
theorem d2Fac_nonneg (u : Bool) (i d t : Nat) : 0 ≤ d2Fac u i d t := by unfold d2Fac; split_ifs <;> positivity

theorem badDrop_k0_two_bound (u : Bool) (i d t g : Nat) (h : 4 + g ≤ i) (hd : d ≤ 255) (hkd : 2 ≤ d) :
    ((BadDrop_k0 i d g 2).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * (238561091 / 1000000000 : ℝ) * phM muG (2 * d - 1) (i - 4 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (2 / 3 : ℝ)) := by
  have hb : ((BadDrop_k0 i d g 2).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) *
        ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum *
        phM muG (2 * d - 1) (i - 4 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) *
        ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => 2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)))).sum) := by
    cases u
    · have h0 := badDrop_k0_opt1_bound i d t g 2 le_rfl (by omega) hd hkd
      rw [show i - 2 * 2 - g = i - 4 - g by omega, show 2 * d + 1 - 2 = 2 * d - 1 by omega] at h0
      refine h0.trans_eq ?_; unfold d1Fac d2Fac; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
    · have h0 := badDrop_k0_opt1_bound_u i d g 2 le_rfl (by omega) hd hkd
      rw [show i - 2 * 2 - g = i - 4 - g by omega, show 2 * d + 1 - 2 = 2 * d - 1 by omega] at h0
      refine h0.trans_eq ?_; unfold d1Fac d2Fac; simp
  have hSA := SG2_le; have hSB := SC2_le
  refine hb.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hρ : 0 ≤ phM muG (2 * d - 1) (i - 4 - g) := phM_nonneg (by unfold muG; norm_num) _ _
    have hfac : 0 ≤ d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) := mul_nonneg (d1Fac_nonneg u t) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA hfac) hρ) (by positivity)
  · have h2f : 0 ≤ (29 / 37 : ℝ) * d2Fac u i d t := mul_nonneg (by norm_num) (d2Fac_nonneg u i d t)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSB (by positivity)) h2f

theorem badDrop_k0_three_bound (u : Bool) (i d t g : Nat) (h : 6 + g ≤ i) (hd : d ≤ 255) (hkd : 3 ≤ d) :
    ((BadDrop_k0 i d g 3).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * (87681901 / 1000000000 : ℝ) * phM muG (2 * d - 2) (i - 6 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (44 / 105 : ℝ)) := by
  have hb : ((BadDrop_k0 i d g 3).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) *
        ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => psiG (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum *
        phM muG (2 * d - 2) (i - 6 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) *
        ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => 2 / (((runF (2, 1) γ1).1 : ℝ) * ((runF (2, 1) γ1).2 : ℝ)))).sum) := by
    cases u
    · have h0 := badDrop_k0_opt1_bound i d t g 3 (by norm_num) (by omega) hd hkd
      rw [show i - 2 * 3 - g = i - 6 - g by omega, show 2 * d + 1 - 3 = 2 * d - 2 by omega] at h0
      refine h0.trans_eq ?_; unfold d1Fac d2Fac; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
    · have h0 := badDrop_k0_opt1_bound_u i d g 3 (by norm_num) (by omega) hd hkd
      rw [show i - 2 * 3 - g = i - 6 - g by omega, show 2 * d + 1 - 3 = 2 * d - 2 by omega] at h0
      refine h0.trans_eq ?_; unfold d1Fac d2Fac; simp
  have hSA := SG3_le; have hSB := SC3_le
  refine hb.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hρ : 0 ≤ phM muG (2 * d - 2) (i - 6 - g) := phM_nonneg (by unfold muG; norm_num) _ _
    have hfac : 0 ≤ d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) := mul_nonneg (d1Fac_nonneg u t) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSA hfac) hρ) (by positivity)
  · have h2f : 0 ≤ (29 / 37 : ℝ) * d2Fac u i d t := mul_nonneg (by norm_num) (d2Fac_nonneg u i d t)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSB (by positivity)) h2f

theorem badDrop_step_bound_w11 (u : Bool) (i d t g : Nat) (hi2 : 2 ≤ i) (hd : d ≤ 255) (hd1 : 1 ≤ d)
    (hg : 2 * min d (i / 2) + g ≤ i) (hg2 : g + 2 ≤ i) (pick : Nat → Bool) :
    ((BadDropE i d g).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG 2 1 * phM muG (2 * d) (i - 1 - g) / (2 : ℝ) ^ g +
      d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG 2 1 * phM muG (2 * d) (i - 2 - g) / (2 : ℝ) ^ g +
      (if 2 ≤ min d (i / 2) then d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * (238561091 / 1000000000 : ℝ) * phM muG (2 * d - 1) (i - 4 - g) / (2 : ℝ) ^ g else 0) +
      (if 3 ≤ min d (i / 2) then d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * (87681901 / 1000000000 : ℝ) * phM muG (2 * d - 2) (i - 6 - g) / (2 : ℝ) ^ g else 0) +
      (∑ k0 ∈ Finset.Icc 4 (min d (i / 2)),
        if pick k0 then
          (2 * d1Fac u t) * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * psiG 1 1 * phM muG (2 * (d + 1 - k0) + 1) (i - 2 * k0 - g) / (2 : ℝ) ^ g
        else 1 / (2 : ℝ) ^ k0) +
      (if d < i / 2 then 1 / (2 : ℝ) ^ (i - d) else 1 / (2 : ℝ) ^ (i / 2 + 1)) +
      (d2Fac u i d t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (7279 / 2590 : ℝ)))) := by
  set kmax := min d (i / 2)
  have hkmax_d : kmax ≤ d := min_le_left _ _
  set Ktail := if d < i / 2 then i - d else i / 2 + 1
  set Stail := (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ Ktail ∣ x)
  have hcov : BadDropE i d g ⊆ BadDrop_k0 i d g 0 ∪ BadDrop_k0 i d g 1 ∪
      (Finset.Icc 2 kmax).biUnion (fun k0 => BadDrop_k0 i d g k0) ∪ Stail := by
    intro x hxE
    have hx := (Finset.mem_filter.mp hxE).1
    have hsufx := (Finset.mem_filter.mp hxE).2
    have hmem := Finset.mem_filter.mp hx
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hmem.1
    by_cases ht : 2 ^ Ktail ∣ x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, ht⟩)
    · apply Finset.mem_union_left
      have hKpos : 1 ≤ Ktail := by dsimp [Ktail]; split_ifs <;> omega
      have hex : ∃ k, ¬ 2 ^ (k + 1) ∣ x := ⟨Ktail - 1, by rwa [Nat.sub_add_cancel hKpos]⟩
      let k0 := Nat.find hex
      have hk0_lt : k0 < Ktail := by
        have := Nat.find_min' hex (show ¬ 2 ^ ((Ktail - 1) + 1) ∣ x by rwa [Nat.sub_add_cancel hKpos]); omega
      have hdiv : 2 ^ k0 ∣ x := by
        cases hk : k0 with
        | zero => simp
        | succ j => have hnj := Nat.find_min hex (show j < k0 by omega); push_neg at hnj; exact hnj
      have hodd : (x / 2 ^ k0) % 2 = 1 := by
        have hndiv : ¬ 2 ^ (k0 + 1) ∣ x := Nat.find_spec hex
        by_contra he; apply hndiv; obtain ⟨q, hq⟩ := hdiv
        have hq_even : q % 2 = 0 := by
          have : x / 2 ^ k0 = q := by rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
          omega
        refine ⟨q / 2, ?_⟩; rw [hq, pow_succ, mul_assoc]; congr 1; omega
      have hmk : x ∈ BadDrop_k0 i d g k0 := Finset.mem_filter.mpr ⟨hx, hdiv, hodd, hsufx⟩
      by_cases h0 : k0 = 0
      · rw [h0] at hmk; exact Finset.mem_union_left _ (Finset.mem_union_left _ hmk)
      · by_cases h1 : k0 = 1
        · rw [h1] at hmk; exact Finset.mem_union_left _ (Finset.mem_union_right _ hmk)
        · have hk0_le : k0 ≤ kmax := by
            dsimp only [kmax]
            by_cases hdi : d < i / 2
            · have hk_lt_id : k0 < i - d := by dsimp [Ktail] at hk0_lt; rw [if_pos hdi] at hk0_lt; exact hk0_lt
              suffices hle_d : k0 ≤ d by omega
              by_contra hgt_d
              by_cases h2k : 2 * k0 ≤ i
              · have hmono := skywalkNat_iter_sum_le x (2 * k0) i h2k
                have hsum_le : 2 ^ (256 - d) ≤ (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).u +
                    (SkywalkNat.step^[2 * k0] (SkywalkNat.init x ECDSAAdd.p)).v := hmem.2.trans hmono
                have hnat_lt := (forced_eo0_phase x k0 (by omega) hdiv hodd hxp).2.2.2.1
                have h256 := p_lt_256
                have hpow : 2 ^ (256 - d) * 2 ^ k0 ≥ 2 * 2 ^ 256 := by
                  rw [← pow_add, show 256 - d + k0 = (256 - d + k0 - 1) + 1 by omega, pow_succ']
                  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
                have hmul := Nat.mul_le_mul_right (2 ^ k0) hsum_le; omega
              · set j := i - (k0 + 1)
                have hj : j ≤ k0 - 1 := by omega
                have hst := forced_eo0_step x k0 (by omega) hdiv hodd hxp j hj
                rw [← Function.iterate_add_apply, show j + (k0 + 1) = i by omega] at hst
                obtain ⟨_, hv_eq, _, _, hlin⟩ := hst
                set u_i := (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u
                set v_i := (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v
                have hv_bd : 2 ^ (d + 1) * v_i < ECDSAAdd.p := by
                  have hxv : 2 ^ k0 * (x / 2 ^ k0) = x := Nat.mul_div_cancel' hdiv
                  have hp1 : 2 ^ (d + 1) ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
                  have hm := Nat.mul_le_mul_right (x / 2 ^ k0) hp1
                  rw [hv_eq]; omega
                have hu_bd : 2 ^ (d + 1) * u_i < ECDSAAdd.p := by
                  have hp2 : 2 ^ (d + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                  have hm := Nat.mul_le_mul_right u_i hp2
                  have hDpos : 0 < (runF (2, 1) (traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) j)).2 :=
                    (runF_pos _ (by omega : 0 < 2) (by omega : 0 < 1)).2
                  have hv0pos : 0 < x / 2 ^ k0 := by
                    by_contra h0'; have hz : x / 2 ^ k0 = 0 := by omega
                    rw [hz] at hodd; simp at hodd
                  have hterm : 1 ≤ (runF (2, 1) (traceKinds (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)) j)).2 * (x / 2 ^ k0) :=
                    Nat.mul_pos hDpos hv0pos
                  omega
                have hsum_lt : 2 ^ d * (u_i + v_i) < ECDSAAdd.p := by
                  have h2 : 2 * (2 ^ d * (u_i + v_i)) = 2 ^ (d + 1) * u_i + 2 ^ (d + 1) * v_i := by rw [pow_succ']; ring
                  omega
                have h256 := p_lt_256
                have hpow : 2 ^ d * 2 ^ (256 - d) = 2 ^ 256 := by rw [← pow_add, show d + (256 - d) = 256 by omega]
                have hge := Nat.mul_le_mul_left (2 ^ d) hmem.2
                omega
            · dsimp [Ktail] at hk0_lt; rw [if_neg hdi] at hk0_lt; omega
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k0, Finset.mem_Icc.mpr ⟨by omega, hk0_le⟩, hmk⟩)
  have hcard_split : ((BadDropE i d g).card : ℝ) ≤
      ((BadDrop_k0 i d g 0).card : ℝ) + ((BadDrop_k0 i d g 1).card : ℝ) +
      (∑ k0 ∈ Finset.Icc 2 kmax, ((BadDrop_k0 i d g k0).card : ℝ)) + (Stail.card : ℝ) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (BadDrop_k0 i d g 0 ∪ BadDrop_k0 i d g 1) ((Finset.Icc 2 kmax).biUnion (fun k0 => BadDrop_k0 i d g k0))
    have h3 := Finset.card_union_le (BadDrop_k0 i d g 0) (BadDrop_k0 i d g 1)
    have h4 := Finset.card_biUnion_le (s := Finset.Icc 2 kmax) (t := fun k0 => BadDrop_k0 i d g k0)
    have hnat : (BadDropE i d g).card ≤ (BadDrop_k0 i d g 0).card + (BadDrop_k0 i d g 1).card +
        (∑ k0 ∈ Finset.Icc 2 kmax, (BadDrop_k0 i d g k0).card) + Stail.card := by omega
    exact_mod_cast hnat
  rw [sum_Icc2_split (fun k0 => ((BadDrop_k0 i d g k0).card : ℝ)) kmax] at hcard_split
  have h2f_nn : 0 ≤ d2Fac u i d t := d2Fac_nonneg u i d t
  have hk2 : (if 2 ≤ kmax then ((BadDrop_k0 i d g 2).card : ℝ) else 0) ≤
      (2 : ℝ) ^ 256 * (if 2 ≤ kmax then d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * (238561091 / 1000000000 : ℝ) * phM muG (2 * d - 1) (i - 4 - g) / (2 : ℝ) ^ g else 0) +
      (if 2 ≤ kmax then (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (2 / 3 : ℝ)) else 0) := by
    by_cases hk : 2 ≤ kmax
    · rw [if_pos hk, if_pos hk, if_pos hk]; exact badDrop_k0_two_bound u i d t g (by omega) hd (by omega)
    · rw [if_neg hk, if_neg hk, if_neg hk]; simp
  have hk3 : (if 3 ≤ kmax then ((BadDrop_k0 i d g 3).card : ℝ) else 0) ≤
      (2 : ℝ) ^ 256 * (if 3 ≤ kmax then d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * (87681901 / 1000000000 : ℝ) * phM muG (2 * d - 2) (i - 6 - g) / (2 : ℝ) ^ g else 0) +
      (if 3 ≤ kmax then (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (44 / 105 : ℝ)) else 0) := by
    by_cases hk : 3 ≤ kmax
    · rw [if_pos hk, if_pos hk, if_pos hk]; exact badDrop_k0_three_bound u i d t g (by omega) hd (by omega)
    · rw [if_neg hk, if_neg hk, if_neg hk]; simp
  have h0_gen : ∀ j, 1 ≤ j → g + 1 ≤ j → j ≤ i →
      ((BadDrop_k0 j d g 0).card : ℝ) ≤
        (2 : ℝ) ^ 256 * (d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG 2 1 * phM muG (2 * d) (j - 1 - g) / (2 : ℝ) ^ g) +
        (29 / 37 : ℝ) * d2Fac u i d t * (2 : ℝ) ^ (2 * d) := by
    intro j hj1 hjg hji
    cases u
    · have hb := badDrop_k0_zero_bound j d t g hj1 hd hjg hd1
      refine hb.trans (add_le_add ?_ ?_)
      · unfold d1Fac; simp
      · unfold d2Fac; simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · simp
        · positivity
        · omega
        · exact le_rfl
    · have hb := badDrop_k0_zero_bound_u j d g hj1 hd hjg hd1
      refine hb.trans_eq ?_; unfold d1Fac d2Fac; simp
  have h0 := h0_gen i (by omega) (by omega) le_rfl
  have h1 : ((BadDrop_k0 i d g 1).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (d1Fac u t * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG 2 1 * phM muG (2 * d) (i - 2 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * d2Fac u i d t * (2 : ℝ) ^ (2 * d) := by
    have hr : ((BadDrop_k0 i d g 1).card : ℝ) ≤ ((BadDrop_k0 (i - 1) d g 0).card : ℝ) := by exact_mod_cast badDrop_k0_one_reduce i d g (by omega) (by omega)
    have hb := h0_gen (i - 1) (by omega) (by omega) (by omega)
    rw [show i - 1 - 1 - g = i - 2 - g by omega] at hb
    exact hr.trans hb
  have hpos_k : ∀ k0 ∈ Finset.Icc 4 kmax,
      ((BadDrop_k0 i d g k0).card : ℝ) ≤
        (2 : ℝ) ^ 256 * (if pick k0 then
            (2 * d1Fac u t) * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * Real.sqrt 2 ^ (d + 1 - k0)) * psiG 1 1 * phM muG (2 * (d + 1 - k0) + 1) (i - 2 * k0 - g) / (2 : ℝ) ^ g
          else 1 / (2 : ℝ) ^ k0) +
        (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (4 / (2 : ℝ) ^ k0)) := by
    intro k0 hk0
    have h2le : 2 ≤ k0 := by have := (Finset.mem_Icc.mp hk0).1; omega
    have hle : k0 ≤ kmax := (Finset.mem_Icc.mp hk0).2
    cases hp : pick k0 with
    | true =>
      simp only [↓reduceIte]
      cases u
      · have hb := badDrop_k0_pos_bound i d k0 t g h2le (by omega) hd (by omega)
        refine hb.trans_eq ?_; unfold d1Fac d2Fac; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring
      · have hb := badDrop_k0_pos_bound_u i d k0 g h2le (by omega) hd (by omega)
        refine hb.trans_eq ?_; unfold d1Fac d2Fac; simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : BadDrop_k0 i d g k0 ⊆ (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k0 ∣ x) := fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2.1⟩
      have hc : ((BadDrop_k0 i d g k0).card : ℝ) ≤ (2 : ℝ) ^ 256 * (1 / (2 : ℝ) ^ k0) :=
        ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (tail_k0_ge k0)).trans_eq (by ring)
      have hnn : 0 ≤ (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (4 / (2 : ℝ) ^ k0)) := by positivity
      linarith
  have hsum_pos := Finset.sum_le_sum hpos_k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pos
  have hd2_pos_sum : (∑ k0 ∈ Finset.Icc 4 kmax, (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (4 / (2 : ℝ) ^ k0))) ≤
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (1 / 2 : ℝ)) := by
    have hfact : ∑ k0 ∈ Finset.Icc 4 kmax, (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (4 / (2 : ℝ) ^ k0)) =
        (29 / 37 * (2 * (d2Fac u i d t * (2 : ℝ) ^ (2 * d)))) * (∑ k0 ∈ Finset.Icc 4 kmax, 2 / (2 : ℝ) ^ k0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfact]
    have := mul_le_mul_of_nonneg_left (sum_two_pow_Icc4_le kmax) (show (0 : ℝ) ≤ 29 / 37 * (2 * (d2Fac u i d t * (2 : ℝ) ^ (2 * d))) by positivity)
    linarith
  have htail : (Stail.card : ℝ) ≤ (2 : ℝ) ^ 256 * (if d < i / 2 then 1 / (2 : ℝ) ^ (i - d) else 1 / (2 : ℝ) ^ (i / 2 + 1)) := by
    have ht := tail_k0_ge Ktail
    refine ht.trans_eq ?_; dsimp only [Ktail]; split_ifs <;> ring
  have hc2 : (if 2 ≤ kmax then (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (2 / 3 : ℝ)) else 0) ≤
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (2 / 3 : ℝ)) := by split_ifs <;> first | exact le_rfl | positivity
  have hc3 : (if 3 ≤ kmax then (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (44 / 105 : ℝ)) else 0) ≤
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (44 / 105 : ℝ)) := by split_ifs <;> first | exact le_rfl | positivity
  have hd2_comb : (29 / 37 : ℝ) * d2Fac u i d t * (2 : ℝ) ^ (2 * d) +
      (29 / 37 : ℝ) * d2Fac u i d t * (2 : ℝ) ^ (2 * d) +
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (2 / 3 : ℝ)) +
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (44 / 105 : ℝ)) +
      (29 / 37 : ℝ) * d2Fac u i d t * ((2 : ℝ) ^ (2 * d) * (1 / 2 : ℝ)) =
      (2 : ℝ) ^ 256 * (d2Fac u i d t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (7279 / 2590 : ℝ))) := by
    field_simp; ring
  linarith

/-! ### 9. Sound 32-bit `DyadicHi` evaluator & `decide +kernel` bounds for all 5 Wave 11 envelopes -/

structure DyadicHi where
  m : Nat
  e : Int
  deriving Repr, DecidableEq

def DyadicHi.toReal (x : DyadicHi) : ℝ := (x.m : ℝ) * (2 : ℝ) ^ x.e

def DyadicHi.zero : DyadicHi := ⟨0, 0⟩
def DyadicHi.one : DyadicHi := ⟨1, 0⟩

def bitLen (n : Nat) : Nat :=
  let (n, a) := if n ≥ 18446744073709551616 then (n / 18446744073709551616, 64) else (n, 0)
  let (n, b) := if n ≥ 4294967296 then (n / 4294967296, a + 32) else (n, a)
  let (n, c) := if n ≥ 65536 then (n / 65536, b + 16) else (n, b)
  let (n, d) := if n ≥ 256 then (n / 256, c + 8) else (n, c)
  let (n, e) := if n ≥ 16 then (n / 16, d + 4) else (n, d)
  let (n, f) := if n ≥ 4 then (n / 4, e + 2) else (n, e)
  let (n, g) := if n ≥ 2 then (n / 2, f + 1) else (n, f)
  if n > 0 then g + 1 else g

def DyadicHi.norm (m : Nat) (e : Int) : DyadicHi :=
  if m = 0 then ⟨0, 0⟩
  else if m < 4294967296 then ⟨m, e⟩
  else
    let s := bitLen m - 32
    let p := 2 ^ s
    ⟨(m + p - 1) / p, e + (s : Int)⟩


def DyadicHi.shift (x : DyadicHi) (k : Int) : DyadicHi :=
  if x.m = 0 then ⟨0, 0⟩ else ⟨x.m, x.e + k⟩

def DyadicHi.mul (x y : DyadicHi) : DyadicHi := DyadicHi.norm (x.m * y.m) (x.e + y.e)

def DyadicHi.add (x y : DyadicHi) : DyadicHi :=
  if x.m = 0 then y
  else if y.m = 0 then x
  else if x.e ≥ y.e then
    let d := (x.e - y.e).toNat
    if d > 40 ∧ y.m ≤ 1099511627776 then DyadicHi.norm (x.m + 1) x.e
    else DyadicHi.norm (x.m * 2 ^ d + y.m) y.e
  else
    let d := (y.e - x.e).toNat
    if d > 40 ∧ x.m ≤ 1099511627776 then DyadicHi.norm (y.m + 1) y.e
    else DyadicHi.norm (y.m * 2 ^ d + x.m) x.e

def DyadicHi.ofRat (num den : Nat) : DyadicHi :=
  if num = 0 ∨ den = 0 then ⟨0, 0⟩
  else
    let bn := bitLen num
    let bd := bitLen den
    let s := if 32 + bd > bn then 32 + bd - bn else 0
    let m := (num * 2 ^ s + den - 1) / den
    DyadicHi.norm m (-(s : Int))

def DyadicHi.powAux : Nat → DyadicHi → DyadicHi → Nat → DyadicHi
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, n =>
    if n = 0 then acc
    else
      let acc' := if n % 2 = 1 then acc.mul base else acc
      DyadicHi.powAux fuel acc' (base.mul base) (n / 2)

def DyadicHi.pow (x : DyadicHi) (n : Nat) : DyadicHi := DyadicHi.powAux 12 DyadicHi.one x n

def DyadicHi.leRat (x : DyadicHi) (num den : Nat) : Bool :=
  if x.e ≥ 0 then x.m * 2 ^ x.e.toNat * den ≤ num
  else x.m * den ≤ num * 2 ^ (-x.e).toNat


-- Soundness proofs for `DyadicHi` (each 3-8 lines!)
theorem DyadicHi.toReal_nonneg (x : DyadicHi) : 0 ≤ x.toReal := by
  unfold DyadicHi.toReal; positivity

theorem DyadicHi.toReal_zero : DyadicHi.zero.toReal = 0 := by simp [DyadicHi.zero, DyadicHi.toReal]
theorem DyadicHi.toReal_one : DyadicHi.one.toReal = 1 := by simp [DyadicHi.one, DyadicHi.toReal]

theorem DyadicHi.norm_sound (m : Nat) (e : Int) : (m : ℝ) * (2 : ℝ) ^ e ≤ (DyadicHi.norm m e).toReal := by
  unfold DyadicHi.norm DyadicHi.toReal
  by_cases h0 : m = 0
  · rw [if_pos h0]; subst h0; simp
  · rw [if_neg h0]
    by_cases hlt : m < 4294967296
    · rw [if_pos hlt]
    · rw [if_neg hlt]; dsimp only
      set s := bitLen m - 32
      have h1 : m ≤ ((m + 2 ^ s - 1) / 2 ^ s) * 2 ^ s := by
        have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
        have h := Nat.div_add_mod (m + 2 ^ s - 1) (2 ^ s)
        rw [Nat.mul_comm] at h
        have hmod := Nat.mod_lt (m + 2 ^ s - 1) hpos
        omega
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have h1R : (m : ℝ) ≤ (((m + 2 ^ s - 1) / 2 ^ s : Nat) : ℝ) * (2 : ℝ) ^ s := by exact_mod_cast h1
      have hmul := mul_le_mul_of_nonneg_right h1R (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
      linarith


theorem DyadicHi.shift_sound (x : DyadicHi) (k : Int) : x.toReal * (2 : ℝ) ^ k ≤ (x.shift k).toReal := by
  unfold DyadicHi.shift DyadicHi.toReal
  split_ifs with h0
  · rw [h0]; simp
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf; exact le_rfl

theorem DyadicHi.mul_sound (x y : DyadicHi) : x.toReal * y.toReal ≤ (x.mul y).toReal := by
  unfold DyadicHi.mul
  have h := DyadicHi.norm_sound (x.m * y.m) (x.e + y.e)
  refine le_trans ?_ h
  unfold DyadicHi.toReal
  rw [Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf; exact le_rfl

theorem dyadic_add_aux (x y : DyadicHi) (hge : x.e ≥ y.e) :
    x.toReal + y.toReal ≤
      (if (x.e - y.e).toNat > 40 ∧ y.m ≤ 1099511627776 then DyadicHi.norm (x.m + 1) x.e
       else DyadicHi.norm (x.m * 2 ^ (x.e - y.e).toNat + y.m) y.e).toReal := by
  set d := (x.e - y.e).toNat
  have hd_eq : x.e = y.e + (d : Int) := by dsimp [d]; omega
  split_ifs with hbig
  · refine le_trans ?_ (DyadicHi.norm_sound (x.m + 1) x.e)
    unfold DyadicHi.toReal; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 : (y.m : ℝ) ≤ (2 : ℝ) ^ d := by
      have : y.m ≤ 2 ^ d := hbig.2.trans ((by decide : 1099511627776 ≤ 2 ^ 40).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      exact_mod_cast this
    rw [hd_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ y.e)
    linarith
  · refine le_trans ?_ (DyadicHi.norm_sound (x.m * 2 ^ d + y.m) y.e)
    unfold DyadicHi.toReal
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hd_eq,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    ring_nf; exact le_rfl

theorem DyadicHi.add_sound (x y : DyadicHi) : x.toReal + y.toReal ≤ (x.add y).toReal := by
  unfold DyadicHi.add
  split_ifs with hx0 hy0 hge
  · simp [DyadicHi.toReal, hx0]
  · simp [DyadicHi.toReal, hy0]
  · exact dyadic_add_aux x y hge
  · rw [add_comm]; exact dyadic_add_aux y x (by omega)

theorem DyadicHi.ofRat_sound (num den : Nat) (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (DyadicHi.ofRat num den).toReal := by
  unfold DyadicHi.ofRat
  by_cases hn0 : num = 0
  · subst hn0; simp [DyadicHi.toReal]
  · have hcond : ¬ (num = 0 ∨ den = 0) := by omega
    rw [if_neg hcond]; dsimp only
    set s := if 32 + bitLen den > bitLen num then 32 + bitLen den - bitLen num else 0
    refine le_trans ?_ (DyadicHi.norm_sound ((num * 2 ^ s + den - 1) / den) (-(s : Int)))
    have h1 : num * 2 ^ s ≤ ((num * 2 ^ s + den - 1) / den) * den := by
      have h := Nat.div_add_mod (num * 2 ^ s + den - 1) den
      rw [Nat.mul_comm] at h
      have hmod := Nat.mod_lt (num * 2 ^ s + den - 1) hden
      omega
    have h1R : (num : ℝ) * (2 : ℝ) ^ s ≤ (((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * (den : ℝ) := by exact_mod_cast h1
    rw [zpow_neg, zpow_natCast]
    rw [div_le_iff₀ (by exact_mod_cast hden : (0 : ℝ) < den)]
    have h2 := mul_le_mul_of_nonneg_right h1R (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹)
    have h2ne : (2 : ℝ) ^ s ≠ 0 := by positivity
    calc (num : ℝ) = ((num : ℝ) * (2 : ℝ) ^ s) * ((2 : ℝ) ^ s)⁻¹ := by field_simp [h2ne]
      _ ≤ ((((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * (den : ℝ)) * ((2 : ℝ) ^ s)⁻¹ := h2
      _ = (((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * ((2 : ℝ) ^ s)⁻¹ * (den : ℝ) := by ring

theorem DyadicHi.powAux_sound : ∀ (fuel : Nat) (acc base : DyadicHi) (n : Nat),
    n < 2 ^ fuel → acc.toReal * base.toReal ^ n ≤ (DyadicHi.powAux fuel acc base n).toReal
  | 0, acc, base, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [DyadicHi.powAux]
  | fuel + 1, acc, base, n, hn => by
    dsimp only [DyadicHi.powAux]
    by_cases h0 : n = 0
    · rw [if_pos h0]; subst h0; simp
    · rw [if_neg h0]
      have hn2 : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      have hih := DyadicHi.powAux_sound fuel (if n % 2 = 1 then acc.mul base else acc) (base.mul base) (n / 2) hn2
      refine le_trans ?_ hih
      have hb2 : (base.toReal ^ 2) ^ (n / 2) ≤ (base.mul base).toReal ^ (n / 2) := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [sq] using DyadicHi.mul_sound base base
      split_ifs with hmod
      · have hne : n = 2 * (n / 2) + 1 := by omega
        have h1 : acc.toReal * base.toReal ^ n = (acc.toReal * base.toReal) * (base.toReal ^ 2) ^ (n / 2) := by
          conv_lhs => rw [hne]
          rw [pow_succ, pow_mul]; ring
        rw [h1]
        exact mul_le_mul (DyadicHi.mul_sound acc base) hb2 (by positivity) (DyadicHi.toReal_nonneg _)
      · have hne : n = 2 * (n / 2) := by omega
        have h1 : acc.toReal * base.toReal ^ n = acc.toReal * (base.toReal ^ 2) ^ (n / 2) := by
          conv_lhs => rw [hne]
          rw [pow_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_left hb2 (DyadicHi.toReal_nonneg _)

theorem DyadicHi.pow_sound (x : DyadicHi) (n : Nat) (hn : n < 4096) :
    x.toReal ^ n ≤ (x.pow n).toReal := by
  simpa only [DyadicHi.toReal_one, one_mul] using DyadicHi.powAux_sound 12 DyadicHi.one x n (by omega)

theorem DyadicHi.leRat_sound (x : DyadicHi) (num den : Nat) (hden : 0 < den)
    (h : x.leRat num den = true) : x.toReal ≤ (num : ℝ) / (den : ℝ) := by
  unfold DyadicHi.leRat at h
  unfold DyadicHi.toReal
  rw [le_div_iff₀ (by exact_mod_cast hden : (0 : ℝ) < den)]
  split_ifs at h with hge
  · have hnat : x.m * 2 ^ x.e.toNat * den ≤ num := by simpa only [decide_eq_true_eq] using h
    have hR : (x.m : ℝ) * (2 : ℝ) ^ x.e.toNat * (den : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnat
    have he : (x.e.toNat : Int) = x.e := Int.toNat_of_nonneg hge
    rwa [← zpow_natCast, he] at hR
  · have hnat : x.m * den ≤ num * 2 ^ (-x.e).toNat := by simpa only [decide_eq_true_eq] using h
    have hR : (x.m : ℝ) * (den : ℝ) ≤ (num : ℝ) * (2 : ℝ) ^ (-x.e).toNat := by exact_mod_cast hnat
    have he : ((-x.e).toNat : Int) = -x.e := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, he, zpow_neg] at hR
    have h2 : (2 : ℝ) ^ x.e ≠ 0 := by positivity
    have hm := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ x.e)
    calc (x.m : ℝ) * (2 : ℝ) ^ x.e * (den : ℝ) = ((x.m : ℝ) * (den : ℝ)) * (2 : ℝ) ^ x.e := by ring
      _ ≤ ((num : ℝ) * ((2 : ℝ) ^ x.e)⁻¹) * (2 : ℝ) ^ x.e := hm
      _ = (num : ℝ) := by field_simp [h2]

-- Wave 3 computable `DyadicHi` helpers & constants (unified `twoA`, half-powers, unsplit `BadDrop`)
def DyadicHi.le (x y : DyadicHi) : Bool :=
  if x.e ≥ y.e then x.m * 2 ^ (x.e - y.e).toNat ≤ y.m
  else x.m ≤ y.m * 2 ^ (y.e - x.e).toNat

def d_rhoF3 : DyadicHi := ⟨2713989835, -32⟩
def d_sqrt2Hi : DyadicHi := DyadicHi.ofRat 14143 10000
def d_invSqrt2 : DyadicHi := DyadicHi.ofRat 99 140

def d_powHalfHi (n : Nat) : DyadicHi :=
  if n % 2 = 0 then DyadicHi.one.shift ((n / 2 : Nat) : Int)
  else d_sqrt2Hi.shift ((n / 2 : Nat) : Int)

def d_powQuartHi (n : Nat) : DyadicHi :=
  if n % 2 = 0 then d_powHalfHi (n / 2)
  else if n = 3 then DyadicHi.ofRat 1682 1000
  else d_powHalfHi (n / 2 + 1)

def d_sqrtRat12 (num den : Nat) : DyadicHi :=
  let s1n := 25 * num + 36 * den
  let s1d := 60 * den
  let top := num * (s1d * s1d) + den * (s1n * s1n)
  let bot := 2 * den * s1d * s1n
  DyadicHi.ofRat top bot

def d_powHalfRat (num den twoA : Nat) : DyadicHi :=
  let r := (DyadicHi.ofRat num den).pow (twoA / 2)
  if twoA % 2 = 0 then r else r.mul (d_sqrtRat12 num den)

def mul_invPowHalf2 (x : DyadicHi) (k0 twoA : Nat) : DyadicHi :=
  let p := (twoA * k0) / 2
  if (twoA * k0) % 2 = 0 then x.shift (-(p : Int))
  else (x.mul d_invSqrt2).shift (-(p : Int))

def d_rhoF1 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 5101 10000
  else if twoA = 8 then DyadicHi.ofRat 4170 10000
  else if twoA = 10 then DyadicHi.ofRat 2836 10000
  else if twoA = 14 then DyadicHi.ofRat 1355 10000
  else DyadicHi.ofRat 6743 100000

def d_rhoEO1 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 4250 10000
  else if twoA = 8 then DyadicHi.ofRat 3570 10000
  else if twoA = 10 then DyadicHi.ofRat 2525 10000
  else if twoA = 14 then DyadicHi.ofRat 1295 10000
  else DyadicHi.ofRat 409 6250

def d_f11_1 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 2614044045 1000000000
  else if twoA = 8 then DyadicHi.ofRat 11673454733 1000000000
  else if twoA = 10 then DyadicHi.ofRat 9473049020 1000000000
  else if twoA = 14 then DyadicHi.ofRat 3210042015343 250000000000
  else DyadicHi.ofRat 4320337 640000

def d_f21_1 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 870685247 1000000000
  else if twoA = 8 then DyadicHi.ofRat 3402540763 1000000000
  else if twoA = 10 then DyadicHi.ofRat 2091256445 1000000000
  else if twoA = 14 then DyadicHi.ofRat 61563343739 40000000000
  else DyadicHi.ofRat 416512637 972000000

def d_rhoF2 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 5110 10000
  else if twoA = 8 then DyadicHi.ofRat 4170 10000
  else if twoA = 10 then DyadicHi.ofRat 2836 10000
  else DyadicHi.ofRat 1355 10000

def d_rhoEO2 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 4920 10000
  else if twoA = 8 then DyadicHi.ofRat 3570 10000
  else if twoA = 10 then DyadicHi.ofRat 2525 10000
  else DyadicHi.ofRat 1295 10000

def d_f11_2 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 12361319132 1000000000
  else if twoA = 8 then DyadicHi.ofRat 11673454733 1000000000
  else if twoA = 10 then DyadicHi.ofRat 9473049020 1000000000
  else DyadicHi.ofRat 3210042015343 250000000000

def d_f21_2 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 4121871353 1000000000
  else if twoA = 8 then DyadicHi.ofRat 3402540763 1000000000
  else if twoA = 10 then DyadicHi.ofRat 2091256445 1000000000
  else DyadicHi.ofRat 61563343739 40000000000

def d_SA (twoA k0 : Nat) : DyadicHi :=
  if twoA = 7 ∧ k0 = 2 then DyadicHi.ofRat 334761336 1000000000
  else if twoA = 7 ∧ k0 = 3 then DyadicHi.ofRat 123039805 1000000000
  else if twoA = 7 ∧ k0 = 4 then DyadicHi.ofRat 44237694 1000000000
  else if twoA = 8 ∧ k0 = 2 then DyadicHi.ofRat 1111040224 1000000000
  else if twoA = 8 ∧ k0 = 3 then DyadicHi.ofRat 349202565 1000000000
  else if twoA = 8 ∧ k0 = 4 then DyadicHi.ofRat 108079820 1000000000
  else if twoA = 10 ∧ k0 = 2 then DyadicHi.ofRat 494508818 1000000000
  else if twoA = 10 ∧ k0 = 3 then DyadicHi.ofRat 113528961 1000000000
  else if twoA = 10 ∧ k0 = 4 then DyadicHi.ofRat 25839130 1000000000
  else if twoA = 14 ∧ k0 = 2 then DyadicHi.ofRat 93760502611 500000000000
  else if twoA = 14 ∧ k0 = 3 then DyadicHi.ofRat 5558122447 250000000000
  else if twoA = 14 ∧ k0 = 4 then DyadicHi.ofRat 2610773913 1000000000000
  else if twoA = 18 ∧ k0 = 2 then DyadicHi.ofRat 5421183 200000000
  else if twoA = 18 ∧ k0 = 3 then DyadicHi.ofRat 334919 200000000
  else if twoA = 18 ∧ k0 = 4 then DyadicHi.ofRat 10259 100000000
  else (d_f21_1 twoA).mul ((d_rhoEO1 twoA).pow (k0 - 1))

def d_rhoB (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 2344 10000
  else if twoA = 8 then DyadicHi.ofRat 19500 100000
  else if twoA = 10 then DyadicHi.ofRat 1358 10000
  else DyadicHi.ofRat 666 10000

def d_S2fac (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 200000 2251217
  else if twoA = 8 then DyadicHi.ofRat 50000 1085777
  else if twoA = 10 then DyadicHi.ofRat 48 3325
  else DyadicHi.ofRat 76800 30471091

def d_S3o1 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 13871076891 2124800000
  else if twoA = 8 then DyadicHi.ofRat 12178346787 2720000000
  else if twoA = 10 then DyadicHi.ofRat 3845972877 1000000000
  else DyadicHi.ofRat 2618883923 1000000000

def d_S3o2 (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 4623692297 531200000
  else if twoA = 8 then DyadicHi.ofRat 4059448929 680000000
  else if twoA = 10 then DyadicHi.ofRat 5127963836 1000000000
  else DyadicHi.ofRat 3491845230 1000000000

def d_opt1C (twoA : Nat) : DyadicHi :=
  if twoA = 7 then DyadicHi.ofRat 247253 10000
  else if twoA = 8 then DyadicHi.ofRat 4209 128
  else if twoA = 10 then DyadicHi.ofRat 15119 256
  else DyadicHi.ofRat 819689 4096

def d_sumRange (f : Nat → DyadicHi) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 => (d_sumRange f n).add (f n)

theorem d_sumRange_sound (f : Nat → DyadicHi) (g : Nat → ℝ) (h : ∀ j, g j ≤ (f j).toReal) (N : Nat) :
    ∑ j ∈ Finset.range N, g j ≤ (d_sumRange f N).toReal := by
  induction N with
  | zero => simp [d_sumRange, DyadicHi.toReal_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, d_sumRange]
    exact (add_le_add ih (h n)).trans (DyadicHi.add_sound _ _)

def d_H_odd_small (k0 : Nat) : DyadicHi :=
  d_sumRange (fun j => DyadicHi.ofRat 1 (2 * j + 1)) (2 ^ (k0 - 1))

def d_H_odd_val : Nat → DyadicHi
  | 0 => ⟨2147483648, -31⟩
  | 1 => ⟨2147483648, -31⟩
  | 2 => ⟨2863311531, -31⟩
  | 3 => ⟨3599591640, -31⟩
  | 4 => ⟨2170891675, -30⟩
  | 5 => ⟨2542760983, -30⟩
  | 6 => ⟨2914826069, -30⟩
  | 7 => ⟨3286940265, -30⟩
  | _ => ⟨3659066761, -30⟩

theorem d_H_odd_val_eq (k0 : Nat) (hk : k0 ≤ 8) : d_H_odd_val k0 = d_H_odd_small k0 := by
  interval_cases k0 <;> decide +kernel

def d_H_odd (k0 : Nat) : DyadicHi :=
  if k0 ≤ 8 then d_H_odd_val k0
  else (d_H_odd_val 8).add (DyadicHi.ofRat (21661 * (k0 - 8)) 62500)

def d_opt1SumHalf (k0 twoA : Nat) : DyadicHi :=
  if k0 ≤ 8 then
    d_sumRange (fun j => d_powHalfRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0) twoA) (2 ^ (k0 - 1))
  else (d_opt1C twoA).shift (((k0 - 3 : Nat) : Int))

def d_opt2Sum2 (k0 a2 : Nat) : DyadicHi :=
  (DyadicHi.ofRat (2 ^ a2 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) * 2 - (2 ^ a2 - 2) * 2 ^ 30 * 62500)
    (2 ^ 30 * 62500 * 2)).shift (k0 : Int)

def d_opt2Sum2Odd (k0 twoA : Nat) : DyadicHi :=
  let An := 2 ^ (twoA / 2) * 14143
  let Ad := 10000
  let Hn := 3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30
  let Hd := 2 ^ 30 * 62500
  (DyadicHi.ofRat (An * (8 * Hn - 3 * Hd)) (8 * Ad * Hd)).shift (k0 : Int)

def d_opt2SumHalf (k0 twoA : Nat) : DyadicHi :=
  if k0 ≤ 8 then
    d_sumRange (fun j =>
      (DyadicHi.ofRat (2 ^ k0 + (2 * j + 1)) (2 * j + 1)).mul
        (d_powHalfRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0) twoA)) (2 ^ (k0 - 1))
  else if twoA % 2 = 0 then d_opt2Sum2 k0 (twoA / 2)
  else d_opt2Sum2Odd k0 twoA

theorem SAF4_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF4 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    1111040224 / 1000000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num
  have h0 := phiF4_le_of_sqrt (C := 4) (D := 1) (s := (20000000000 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := phiF4_le_of_sqrt (C := 4) (D := 3) (s := (34641016151 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_F4 Q_F at h0 h1
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero] at h0 h1
  norm_num at h0 h1; linarith

theorem SAF4_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF4 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    349202565 / 1000000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num
  have h0 := phiF4_le_of_sqrt (C := 8) (D := 1) (s := (28284271247 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := phiF4_le_of_sqrt (C := 8) (D := 5) (s := (63245553203 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := phiF4_le_of_sqrt (C := 8) (D := 3) (s := (48989794855 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := phiF4_le_of_sqrt (C := 8) (D := 7) (s := (74833147735 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_F4 Q_F at h0 h1 h2 h3
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3; linarith

theorem SAF4_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiF4 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    108079820 / 1000000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  norm_num
  have h0 := phiF4_le_of_sqrt (C := 16) (D := 1) (s := (40000000000 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := phiF4_le_of_sqrt (C := 16) (D := 9) (s := (120000000000 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := phiF4_le_of_sqrt (C := 16) (D := 5) (s := (89442719099 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := phiF4_le_of_sqrt (C := 16) (D := 13) (s := (144222051018 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := phiF4_le_of_sqrt (C := 16) (D := 3) (s := (69282032302 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := phiF4_le_of_sqrt (C := 16) (D := 11) (s := (132664991614 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := phiF4_le_of_sqrt (C := 16) (D := 7) (s := (105830052442 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := phiF4_le_of_sqrt (C := 16) (D := 15) (s := (154919333848 / 10000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold P_F4 Q_F at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7; linarith

theorem SAF5_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF5 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    494508818 / 1000000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF5 P_F5 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem SAF5_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF5 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    113528961 / 1000000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF5 P_F5 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem SAF5_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiF5 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    25839130 / 1000000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF5 P_F5 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num


theorem SAF7_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF7 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    93760502611 / 500000000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF7 P_F7 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem SAF7_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF7 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    5558122447 / 250000000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF7 P_F7 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem SAF7_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiF7 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    2610773913 / 1000000000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF7 P_F7 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem SAF9_2 : ((pathsOf eo0Kinds (2 - 1)).map (fun γ1 => phiF9 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    5421183 / 200000000 := by
  simp only [show 2 - 1 = 1 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF9 P_F9 Q_F; norm_num

theorem SAF9_3 : ((pathsOf eo0Kinds (3 - 1)).map (fun γ1 => phiF9 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    334919 / 200000000 := by
  simp only [show 3 - 1 = 2 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF9 P_F9 Q_F; norm_num

theorem SAF9_4 : ((pathsOf eo0Kinds (4 - 1)).map (fun γ1 => phiF9 (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
    10259 / 100000000 := by
  simp only [show 4 - 1 = 3 from rfl, pathsOf, eo0Kinds, List.flatMap, List.map, List.flatten, List.sum_cons,
    List.sum_nil, runF, List.foldl, stepF, List.cons_append, List.nil_append, List.append_nil]
  unfold phiF9 P_F9 Q_F; norm_num

def fwd1OfNat (twoA : Nat) : FwdSpec :=
  if twoA = 7 then fwdSpecG else if twoA = 8 then fwdSpec4 else if twoA = 10 then fwdSpec5 else if twoA = 14 then fwdSpec7 else fwdSpec9

def backOfNat (twoA : Nat) : BackSpec :=
  if twoA = 7 then backSpec35 else if twoA = 8 then backSpec4 else if twoA = 10 then backSpec5 else backSpec7

def isValidFwd (twoA : Nat) : Bool := twoA == 7 || twoA == 8 || twoA == 10 || twoA == 14 || twoA == 18
def isValidBack (twoA : Nat) : Bool := twoA == 7 || twoA == 8 || twoA == 10 || twoA == 14

theorem d_H_odd_small_sound (k0 : Nat) : H_odd k0 ≤ (d_H_odd_small k0).toReal := by
  unfold H_odd d_H_odd_small
  exact d_sumRange_sound _ _ (fun j => by
    simpa only [Nat.cast_one] using DyadicHi.ofRat_sound 1 (2 * j + 1) (by omega)) _

theorem DdH8_bound : DdH 8 + 1 / (6 * 4 ^ 8) ≤ (21661 : ℝ) / 62500 := by
  have h1 : DdH 8 ≤ (d_sumRange (fun j => DyadicHi.ofRat 1 (2 * (2 ^ (8 - 1) + j) + 1)) (2 ^ (8 - 1))).toReal := by
    unfold DdH
    exact d_sumRange_sound _ _ (fun j => by
      simpa only [Nat.cast_one] using DyadicHi.ofRat_sound 1 (2 * (2 ^ (8 - 1) + j) + 1) (by omega)) _
  have h2 := DyadicHi.leRat_sound (d_sumRange (fun j => DyadicHi.ofRat 1 (2 * (2 ^ (8 - 1) + j) + 1)) (2 ^ (8 - 1)))
    2129347319 6144000000 (by norm_num) (by decide +kernel)
  push_cast at h1 h2
  calc DdH 8 + 1 / (6 * 4 ^ 8) ≤ (2129347319 : ℝ) / 6144000000 + 1 / (6 * 4 ^ 8) := by linarith
    _ = (21661 : ℝ) / 62500 := by norm_num

theorem H_odd8_le : H_odd 8 ≤ (3659066761 : ℝ) / 2 ^ 30 := by
  have h := d_H_odd_small_sound 8
  rw [← d_H_odd_val_eq 8 (by decide)] at h
  refine h.trans (le_of_eq ?_)
  simp only [d_H_odd_val, DyadicHi.toReal]; norm_num

theorem H_odd_le_lin (k0 : Nat) (hk : 8 < k0) :
    H_odd k0 ≤ (3659066761 : ℝ) / 2 ^ 30 + ((k0 - 8 : Nat) : ℝ) * (21661 / 62500) :=
  (H_odd_ge8_c _ DdH8_bound k0 (by omega)).trans (by linarith [H_odd8_le])

theorem d_H_odd_sound (k0 : Nat) : H_odd k0 ≤ (d_H_odd k0).toReal := by
  unfold d_H_odd; split_ifs with h8
  · rw [d_H_odd_val_eq k0 h8]; exact d_H_odd_small_sound k0
  · rw [d_H_odd_val_eq 8 (by decide)]
    refine (H_odd_ge8_c _ DdH8_bound k0 (by omega)).trans ((add_le_add (d_H_odd_small_sound 8) ?_).trans (DyadicHi.add_sound _ _))
    have h := DyadicHi.ofRat_sound (21661 * (k0 - 8)) 62500 (by decide)
    push_cast at h; linarith

theorem d_invSqrt2_sound : 1 / Real.sqrt 2 ≤ d_invSqrt2.toReal := by
  have hsq : (1 / Real.sqrt 2) ^ 2 ≤ (99 / 140 : ℝ) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : 1 / Real.sqrt 2 ≤ (99 / 140 : ℝ) := le_of_sq_le_sq hsq (by norm_num)
  exact h1.trans (by simpa [d_invSqrt2] using DyadicHi.ofRat_sound 99 140 (by decide))

theorem d_powHalfHi_sound (n : Nat) : powHalfHi n ≤ (d_powHalfHi n).toReal := by
  unfold powHalfHi d_powHalfHi; split_ifs with h
  · simpa only [DyadicHi.toReal_one, one_mul, zpow_natCast] using DyadicHi.shift_sound DyadicHi.one ((n / 2 : Nat) : Int)
  · have h1 : (14143 / 10000 : ℝ) ≤ d_sqrt2Hi.toReal := by
      simpa only [Nat.cast_ofNat] using DyadicHi.ofRat_sound 14143 10000 (by decide)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n / 2))).trans
      (by simpa only [zpow_natCast] using DyadicHi.shift_sound d_sqrt2Hi ((n / 2 : Nat) : Int))

theorem d_powQuartHi_sound (n : Nat) : powQuartHi n ≤ (d_powQuartHi n).toReal := by
  unfold powQuartHi d_powQuartHi; split_ifs
  · exact d_powHalfHi_sound _
  · simpa only [Nat.cast_ofNat] using DyadicHi.ofRat_sound 1682 1000 (by decide)
  · exact d_powHalfHi_sound _

theorem d_sqrtRat12_sound (num den : Nat) (hnum : 0 < num) (hden : 0 < den) :
    Real.sqrt ((num : ℝ) / (den : ℝ)) ≤ (d_sqrtRat12 num den).toReal := by
  unfold d_sqrtRat12; dsimp only
  have hnumR : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  set s1n : ℝ := 25 * (num : ℝ) + 36 * (den : ℝ)
  set s1d : ℝ := 60 * (den : ℝ)
  have hs1n : 0 < s1n := by positivity
  have hs1d : 0 < s1d := by positivity
  have hbot_pos : 0 < 2 * den * (60 * den) * (25 * num + 36 * den) := by positivity
  have h1 : Real.sqrt ((num : ℝ) / (den : ℝ)) ≤
      ((num : ℝ) * (s1d * s1d) + (den : ℝ) * (s1n * s1n)) / (2 * (den : ℝ) * s1d * s1n) := by
    have hsq : Real.sqrt ((num : ℝ) / (den : ℝ)) ^ 2 ≤
        (((num : ℝ) * (s1d * s1d) + (den : ℝ) * (s1n * s1n)) / (2 * (den : ℝ) * s1d * s1n)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow]
      rw [div_le_div_iff₀ hdenR (by positivity)]
      have hdiff : ((num : ℝ) * (s1d * s1d) + (den : ℝ) * (s1n * s1n)) ^ 2 * (den : ℝ) -
          (num : ℝ) * (2 * (den : ℝ) * s1d * s1n) ^ 2 =
          (den : ℝ) * ((num : ℝ) * (s1d * s1d) - (den : ℝ) * (s1n * s1n)) ^ 2 := by ring
      have hnn : 0 ≤ (den : ℝ) * ((num : ℝ) * (s1d * s1d) - (den : ℝ) * (s1n * s1n)) ^ 2 := by positivity
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have h2 := DyadicHi.ofRat_sound
    (num * (60 * den * (60 * den)) + den * ((25 * num + 36 * den) * (25 * num + 36 * den)))
    (2 * den * (60 * den) * (25 * num + 36 * den)) hbot_pos
  push_cast at h2
  exact h1.trans h2

theorem d_powHalfRat_sound (num den twoA : Nat) (hnum : 0 < num) (hden : 0 < den) (hA : twoA < 4096) :
    powHalf ((num : ℝ) / (den : ℝ)) twoA ≤ (d_powHalfRat num den twoA).toReal := by
  unfold powHalf d_powHalfRat; dsimp only
  have hbase := DyadicHi.ofRat_sound num den hden
  have hpow := (pow_le_pow_left₀ (by positivity) hbase (twoA / 2)).trans (DyadicHi.pow_sound _ _ (by omega))
  split_ifs
  · exact hpow
  · exact (mul_le_mul hpow (d_sqrtRat12_sound num den hnum hden) (Real.sqrt_nonneg _) (DyadicHi.toReal_nonneg _)).trans
      (DyadicHi.mul_sound _ _)

theorem mul_invPowHalf2_sound (x : DyadicHi) (k0 twoA : Nat) :
    x.toReal / powHalf (2 : ℝ) (twoA * k0) ≤ (mul_invPowHalf2 x k0 twoA).toReal := by
  unfold mul_invPowHalf2 powHalf; dsimp only
  split_ifs with hev
  · have hrew : x.toReal / (2 : ℝ) ^ (twoA * k0 / 2) = x.toReal * (2 : ℝ) ^ (-((twoA * k0 / 2 : Nat) : Int)) := by
      rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [hrew]; exact DyadicHi.shift_sound x _
  · have hrew : x.toReal / ((2 : ℝ) ^ (twoA * k0 / 2) * Real.sqrt 2) =
        (x.toReal * (1 / Real.sqrt 2)) * (2 : ℝ) ^ (-((twoA * k0 / 2 : Nat) : Int)) := by
      rw [zpow_neg, zpow_natCast]; field_simp
    rw [hrew]
    have hm := (mul_le_mul_of_nonneg_left d_invSqrt2_sound (DyadicHi.toReal_nonneg x)).trans (DyadicHi.mul_sound x d_invSqrt2)
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (DyadicHi.shift_sound _ _)

theorem opt1C_7 : powHalf (2 : ℝ) 7 + powHalf (7 / 4 : ℝ) 7 + powHalf (3 / 2 : ℝ) 7 + powHalf (5 / 4 : ℝ) 7 ≤ 247253 / 10000 := by
  unfold powHalf; norm_num
  have h1 : Real.sqrt 2 ≤ 141422 / 100000 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  have h2 : Real.sqrt (7 / 4 : ℝ) ≤ 132288 / 100000 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  have h3 : Real.sqrt (3 / 2 : ℝ) ≤ 122475 / 100000 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  have h4 : Real.sqrt (5 / 4 : ℝ) ≤ 111804 / 100000 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  norm_num at h2 h3 h4
  linarith

theorem d_opt1SumHalf_sound (k0 twoA : Nat) (hk0 : 1 ≤ k0) (ha2 : isValidBack twoA = true) :
    opt1SumHalf k0 twoA ≤ (d_opt1SumHalf k0 twoA).toReal := by
  unfold d_opt1SumHalf; split_ifs with h8
  · unfold opt1SumHalf
    have ha2_lt : twoA < 4096 := by simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2; omega
    have hsum1 : ∑ j ∈ Finset.range (2 ^ (k0 - 1)), powHalf (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) twoA ≤
        ∑ j ∈ Finset.range (2 ^ (k0 - 1)), (d_powHalfRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0) twoA).toReal := by
      apply Finset.sum_le_sum; intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hpow : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk0]
      have hlt : 2 * j + 1 < 2 * 2 ^ k0 := by omega
      have hrat : 2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 =
          ((2 * 2 ^ k0 - (2 * j + 1) : Nat) : ℝ) / ((2 ^ k0 : Nat) : ℝ) := by
        rw [Nat.cast_sub hlt.le]; push_cast; field_simp
      rw [hrat]; exact d_powHalfRat_sound _ _ twoA (by omega) (Nat.two_pow_pos k0) ha2_lt
    exact hsum1.trans (d_sumRange_sound _ _ (fun _ => le_rfl) _)
  · refine (opt1SumHalf_ge3 k0 twoA (by omega)).trans ?_
    have hc : (powHalf (2 : ℝ) twoA + powHalf (7 / 4 : ℝ) twoA + powHalf (3 / 2 : ℝ) twoA + powHalf (5 / 4 : ℝ) twoA) ≤ (d_opt1C twoA).toReal := by
      simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2
      rcases ha2 with ((rfl | rfl) | rfl) | rfl
      · exact opt1C_7.trans (by simpa [d_opt1C] using DyadicHi.ofRat_sound 247253 10000 (by decide))
      · exact (by unfold powHalf; norm_num : _ ≤ (4209 : ℝ) / (128 : ℝ)).trans (by simpa [d_opt1C] using DyadicHi.ofRat_sound 4209 128 (by decide))
      · exact (by unfold powHalf; norm_num : _ ≤ (15119 : ℝ) / (256 : ℝ)).trans (by simpa [d_opt1C] using DyadicHi.ofRat_sound 15119 256 (by decide))
      · exact (by unfold powHalf; norm_num : _ ≤ (819689 : ℝ) / (4096 : ℝ)).trans (by simpa [d_opt1C] using DyadicHi.ofRat_sound 819689 4096 (by decide))
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k0 - 3))
    rw [mul_comm ((2 : ℝ) ^ (k0 - 3)) (d_opt1C twoA).toReal] at hmul
    exact hmul.trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound (d_opt1C twoA) ((k0 - 3 : Nat) : Int))

theorem d_opt2Sum2_sound (k0 a2 : Nat) (hk : 8 < k0) (ha : 4 ≤ a2) :
    opt2Sum k0 a2 ≤ (d_opt2Sum2 k0 a2).toReal := by
  refine (opt2Sum_chord k0 a2 (by omega) ha).trans ?_
  have hH := H_odd_le_lin k0 hk
  have h2a : 2 ≤ 2 ^ a2 := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsub : (2 ^ a2 - 2) * 2 ^ 30 * 62500 ≤ 2 ^ a2 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) * 2 := by
    have : (2 ^ a2 - 2) * 2 ^ 30 * 62500 ≤ 2 ^ a2 * (2 ^ 30 * 62500) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    refine this.trans ?_; rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    have : 2 ^ 30 * 62500 ≤ 3659066761 * 62500 := by norm_num
    omega
  have hval := DyadicHi.ofRat_sound (2 ^ a2 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) * 2 - (2 ^ a2 - 2) * 2 ^ 30 * 62500)
    (2 ^ 30 * 62500 * 2) (by norm_num)
  have hsh := DyadicHi.shift_sound (DyadicHi.ofRat (2 ^ a2 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) * 2 - (2 ^ a2 - 2) * 2 ^ 30 * 62500)
    (2 ^ 30 * 62500 * 2)) (k0 : Int)
  unfold d_opt2Sum2; refine le_trans ?_ hsh
  rw [Nat.cast_sub hsub] at hval
  simp only [Nat.cast_mul, Nat.cast_sub h2a, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hval
  rw [zpow_natCast]
  have hK : (0 : ℝ) < 2 ^ k0 := by positivity
  have hA : (0 : ℝ) < 2 ^ a2 := by positivity
  have hk1 : (2 : ℝ) ^ k0 = 2 * 2 ^ (k0 - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set H := H_odd k0; set A : ℝ := 2 ^ a2; set q : ℝ := ((k0 - 8 : Nat) : ℝ)
  have key : A * 2 ^ k0 * H + 2 ^ (k0 - 1) * (2 - A) ≤
      2 ^ k0 * ((A * (3659066761 * 62500 + 21661 * q * 2 ^ 30) * 2 - (A - 2) * 2 ^ 30 * 62500) / (2 ^ 30 * 62500 * 2)) := by
    rw [hk1]
    have hHq : H ≤ 3659066761 / 2 ^ 30 + q * (21661 / 62500) := hH
    have : A * H ≤ A * (3659066761 / 2 ^ 30 + q * (21661 / 62500)) := mul_le_mul_of_nonneg_left hHq hA.le
    have hk1p : (0 : ℝ) < 2 ^ (k0 - 1) := by positivity
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * 2 ^ (k0 - 1))
    field_simp; nlinarith [this]
  refine key.trans ?_; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hval hK.le

theorem d_opt2Sum2Odd7_sound (k0 : Nat) (hk : 8 < k0) :
    opt2SumHalf k0 7 ≤ (d_opt2Sum2Odd k0 7).toReal := by
  refine (opt2SumHalf_tangent_7 k0 (by omega)).trans ?_
  have hH := H_odd_le_lin k0 hk
  have hs : Real.sqrt 2 ≤ 14143 / 10000 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  have hsub : 3 * (2 ^ 30 * 62500) ≤ 8 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) := by
    have h1 : 3 * (2 ^ 30 * 62500) ≤ 8 * (3659066761 * 62500) := by norm_num
    have h2 : 8 * (3659066761 * 62500) ≤ 8 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) :=
      Nat.mul_le_mul_left 8 (Nat.le_add_right _ _)
    exact h1.trans h2
  have hval := DyadicHi.ofRat_sound
    (2 ^ (7 / 2) * 14143 * (8 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) - 3 * (2 ^ 30 * 62500)))
    (8 * 10000 * (2 ^ 30 * 62500)) (by norm_num)
  have hsh := DyadicHi.shift_sound
    (DyadicHi.ofRat (2 ^ (7 / 2) * 14143 * (8 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) - 3 * (2 ^ 30 * 62500)))
      (8 * 10000 * (2 ^ 30 * 62500))) (k0 : Int)
  unfold d_opt2Sum2Odd; dsimp only; refine le_trans ?_ hsh
  rw [zpow_natCast]
  have hle : 8 * Real.sqrt 2 * (2 : ℝ) ^ k0 * (H_odd k0 - 3 / 8) ≤
      (((2 ^ (7 / 2) * 14143 * (8 * (3659066761 * 62500 + 21661 * (k0 - 8) * 2 ^ 30) - 3 * (2 ^ 30 * 62500)) : Nat) : ℝ) /
        ((8 * 10000 * (2 ^ 30 * 62500) : Nat) : ℝ)) * (2 : ℝ) ^ k0 := by
    have h72 : (2 ^ (7 / 2) : Nat) = 8 := by norm_num
    rw [h72, Nat.cast_mul, Nat.cast_sub hsub]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : H_odd k0 - 3 / 8 ≤ (3659066761 / 2 ^ 30 + ((k0 - 8 : Nat) : ℝ) * (21661 / 62500)) - 3 / 8 := by linarith
    have h2 : 0 ≤ (3659066761 / 2 ^ 30 + ((k0 - 8 : Nat) : ℝ) * (21661 / 62500)) - 3 / 8 := by
      have hq : (0 : ℝ) ≤ ((k0 - 8 : Nat) : ℝ) := Nat.cast_nonneg _
      linarith
    have h3 : 8 * Real.sqrt 2 * (H_odd k0 - 3 / 8) ≤ 8 * (14143 / 10000) * ((3659066761 / 2 ^ 30 + ((k0 - 8 : Nat) : ℝ) * (21661 / 62500)) - 3 / 8) := by
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * Real.sqrt 2)
      have hm2 := mul_le_mul_of_nonneg_right (show 8 * Real.sqrt 2 ≤ 8 * (14143 / 10000) by linarith) h2
      linarith
    have h4 : 8 * (14143 / 10000 : ℝ) * ((3659066761 / 2 ^ 30 + ((k0 - 8 : Nat) : ℝ) * (21661 / 62500)) - 3 / 8) =
        8 * 14143 * (8 * (3659066761 * 62500 + 21661 * ((k0 - 8 : Nat) : ℝ) * 2 ^ 30) - 3 * (2 ^ 30 * 62500)) /
          (8 * 10000 * (2 ^ 30 * 62500)) := by
      field_simp
    rw [← h4]
    have h5 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k0)
    linarith
  exact hle.trans (mul_le_mul_of_nonneg_right hval (by positivity))

theorem d_opt2SumHalf_sound (k0 twoA : Nat) (hk0 : 2 ≤ k0) (ha2 : isValidBack twoA = true) :
    opt2SumHalf k0 twoA ≤ (d_opt2SumHalf k0 twoA).toReal := by
  unfold d_opt2SumHalf; split_ifs with h8 hev
  · unfold opt2SumHalf
    have ha2_lt : twoA < 4096 := by simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2; omega
    have hsum1 : ∑ j ∈ Finset.range (2 ^ (k0 - 1)),
          ((2 : ℝ) ^ k0 / ((2 * j + 1 : Nat) : ℝ) + 1) * powHalf (2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0) twoA ≤
        ∑ j ∈ Finset.range (2 ^ (k0 - 1)),
          ((DyadicHi.ofRat (2 ^ k0 + (2 * j + 1)) (2 * j + 1)).mul
            (d_powHalfRat (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0) twoA)).toReal := by
      apply Finset.sum_le_sum; intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hpow : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hlt : 2 * j + 1 < 2 * 2 ^ k0 := by omega
      have hrat1 : (2 : ℝ) ^ k0 / ((2 * j + 1 : Nat) : ℝ) + 1 =
          ((2 ^ k0 + (2 * j + 1) : Nat) : ℝ) / ((2 * j + 1 : Nat) : ℝ) := by push_cast; field_simp
      have hrat2 : 2 - ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 =
          ((2 * 2 ^ k0 - (2 * j + 1) : Nat) : ℝ) / ((2 ^ k0 : Nat) : ℝ) := by
        rw [Nat.cast_sub hlt.le]; push_cast; field_simp
      rw [hrat1, hrat2]
      have hf1 := DyadicHi.ofRat_sound (2 ^ k0 + (2 * j + 1)) (2 * j + 1) (by omega)
      have hf2 := d_powHalfRat_sound (2 * 2 ^ k0 - (2 * j + 1)) (2 ^ k0) twoA (by omega) (Nat.two_pow_pos k0) ha2_lt
      exact (mul_le_mul hf1 hf2 (powHalf_nonneg (by positivity) _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    exact hsum1.trans (d_sumRange_sound _ _ (fun _ => le_rfl) _)
  · have hEq : twoA = 2 * (twoA / 2) := by omega
    have ha4 : 4 ≤ twoA / 2 := by simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2; omega
    conv_lhs => rw [hEq, opt2SumHalf_even]
    exact d_opt2Sum2_sound k0 (twoA / 2) (by omega) ha4
  · have h7 : twoA = 7 := by simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2; omega
    subst h7; exact d_opt2Sum2Odd7_sound k0 (by omega)

theorem fwd1_consts_sound (twoA : Nat) (ha : isValidFwd twoA = true) :
    (fwd1OfNat twoA).twoA = twoA ∧
    (fwd1OfNat twoA).rho ≤ (d_rhoF1 twoA).toReal ∧
    (fwd1OfNat twoA).rhoEO ≤ (d_rhoEO1 twoA).toReal ∧
    (fwd1OfNat twoA).phi 1 1 ≤ (d_f11_1 twoA).toReal ∧
    (fwd1OfNat twoA).phi 2 1 ≤ (d_f21_1 twoA).toReal := by
  simp only [isValidFwd, Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with (((rfl | rfl) | rfl) | rfl) | rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwd1OfNat, fwdSpecG, muG, d_rhoF1] using DyadicHi.ofRat_sound 5101 10000 (by decide)
    · simpa [fwd1OfNat, fwdSpecG, rhoEOG, d_rhoEO1] using DyadicHi.ofRat_sound 4250 10000 (by decide)
    · exact phiG_11_le.trans (by simpa [fwd1OfNat, fwdSpecG, d_f11_1] using DyadicHi.ofRat_sound 2614044045 1000000000 (by decide))
    · exact phiG_21_le.trans (by simpa [fwd1OfNat, fwdSpecG, d_f21_1] using DyadicHi.ofRat_sound 870685247 1000000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwd1OfNat, fwdSpec4, rhoF4, d_rhoF1] using DyadicHi.ofRat_sound 4170 10000 (by decide)
    · simpa [fwd1OfNat, fwdSpec4, rhoEO4, d_rhoEO1] using DyadicHi.ofRat_sound 3570 10000 (by decide)
    · exact phiF4_11_le.trans (by simpa [fwd1OfNat, fwdSpec4, d_f11_1] using DyadicHi.ofRat_sound 11673454733 1000000000 (by decide))
    · exact phiF4_21_le.trans (by simpa [fwd1OfNat, fwdSpec4, d_f21_1] using DyadicHi.ofRat_sound 3402540763 1000000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwd1OfNat, fwdSpec5, rhoF5, d_rhoF1] using DyadicHi.ofRat_sound 2836 10000 (by decide)
    · simpa [fwd1OfNat, fwdSpec5, rhoEO5, d_rhoEO1] using DyadicHi.ofRat_sound 2525 10000 (by decide)
    · exact phiF5_11_le.trans (by simpa [fwd1OfNat, fwdSpec5, d_f11_1] using DyadicHi.ofRat_sound 9473049020 1000000000 (by decide))
    · exact phiF5_21_le.trans (by simpa [fwd1OfNat, fwdSpec5, d_f21_1] using DyadicHi.ofRat_sound 2091256445 1000000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwd1OfNat, fwdSpec7, rhoF7, d_rhoF1] using DyadicHi.ofRat_sound 1355 10000 (by decide)
    · simpa [fwd1OfNat, fwdSpec7, rhoEO7, d_rhoEO1] using DyadicHi.ofRat_sound 1295 10000 (by decide)
    · exact phiF7_11_le.trans (by simpa [fwd1OfNat, fwdSpec7, d_f11_1] using DyadicHi.ofRat_sound 3210042015343 250000000000 (by decide))
    · exact phiF7_21_le.trans (by simpa [fwd1OfNat, fwdSpec7, d_f21_1] using DyadicHi.ofRat_sound 61563343739 40000000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · simpa [fwd1OfNat, fwdSpec9, rhoF9, d_rhoF1] using DyadicHi.ofRat_sound 6743 100000 (by decide)
    · simpa [fwd1OfNat, fwdSpec9, rhoEO9, d_rhoEO1] using DyadicHi.ofRat_sound 409 6250 (by decide)
    · exact phiF9_11_le.trans (by simpa [fwd1OfNat, fwdSpec9, d_f11_1] using DyadicHi.ofRat_sound 4320337 640000 (by decide))
    · exact phiF9_21_le.trans (by simpa [fwd1OfNat, fwdSpec9, d_f21_1] using DyadicHi.ofRat_sound 416512637 972000000 (by decide))

theorem d_SA_sound (twoA k0 : Nat) (ha : isValidFwd twoA = true) (hk0 : k0 < 4096) :
    ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwd1OfNat twoA).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum ≤
      (d_SA twoA k0).toReal := by
  unfold d_SA
  by_cases c0 : twoA = 7 ∧ k0 = 2
  · rw [if_pos c0]; obtain ⟨rfl, rfl⟩ := c0
    have hfw : (fwd1OfNat 7).phi = phiG := by simp [fwd1OfNat, fwdSpecG]
    rw [hfw]; exact le_trans SAG_2 (by simpa using DyadicHi.ofRat_sound 334761336 1000000000 (by decide))
  rw [if_neg c0]
  by_cases c1 : twoA = 7 ∧ k0 = 3
  · rw [if_pos c1]; obtain ⟨rfl, rfl⟩ := c1
    have hfw : (fwd1OfNat 7).phi = phiG := by simp [fwd1OfNat, fwdSpecG]
    rw [hfw]; exact le_trans SAG_3 (by simpa using DyadicHi.ofRat_sound 123039805 1000000000 (by decide))
  rw [if_neg c1]
  by_cases c2 : twoA = 7 ∧ k0 = 4
  · rw [if_pos c2]; obtain ⟨rfl, rfl⟩ := c2
    have hfw : (fwd1OfNat 7).phi = phiG := by simp [fwd1OfNat, fwdSpecG]
    rw [hfw]; exact le_trans SAG_4 (by simpa using DyadicHi.ofRat_sound 44237694 1000000000 (by decide))
  rw [if_neg c2]
  by_cases c3 : twoA = 8 ∧ k0 = 2
  · rw [if_pos c3]; obtain ⟨rfl, rfl⟩ := c3
    have hfw : (fwd1OfNat 8).phi = phiF4 := by simp [fwd1OfNat, fwdSpec4]
    rw [hfw]; exact le_trans SAF4_2 (by simpa using DyadicHi.ofRat_sound 1111040224 1000000000 (by decide))
  rw [if_neg c3]
  by_cases c4 : twoA = 8 ∧ k0 = 3
  · rw [if_pos c4]; obtain ⟨rfl, rfl⟩ := c4
    have hfw : (fwd1OfNat 8).phi = phiF4 := by simp [fwd1OfNat, fwdSpec4]
    rw [hfw]; exact le_trans SAF4_3 (by simpa using DyadicHi.ofRat_sound 349202565 1000000000 (by decide))
  rw [if_neg c4]
  by_cases c5 : twoA = 8 ∧ k0 = 4
  · rw [if_pos c5]; obtain ⟨rfl, rfl⟩ := c5
    have hfw : (fwd1OfNat 8).phi = phiF4 := by simp [fwd1OfNat, fwdSpec4]
    rw [hfw]; exact le_trans SAF4_4 (by simpa using DyadicHi.ofRat_sound 108079820 1000000000 (by decide))
  rw [if_neg c5]
  by_cases c6 : twoA = 10 ∧ k0 = 2
  · rw [if_pos c6]; obtain ⟨rfl, rfl⟩ := c6
    have hfw : (fwd1OfNat 10).phi = phiF5 := by simp [fwd1OfNat, fwdSpec5]
    rw [hfw]; exact le_trans SAF5_2 (by simpa using DyadicHi.ofRat_sound 494508818 1000000000 (by decide))
  rw [if_neg c6]
  by_cases c7 : twoA = 10 ∧ k0 = 3
  · rw [if_pos c7]; obtain ⟨rfl, rfl⟩ := c7
    have hfw : (fwd1OfNat 10).phi = phiF5 := by simp [fwd1OfNat, fwdSpec5]
    rw [hfw]; exact le_trans SAF5_3 (by simpa using DyadicHi.ofRat_sound 113528961 1000000000 (by decide))
  rw [if_neg c7]
  by_cases c8 : twoA = 10 ∧ k0 = 4
  · rw [if_pos c8]; obtain ⟨rfl, rfl⟩ := c8
    have hfw : (fwd1OfNat 10).phi = phiF5 := by simp [fwd1OfNat, fwdSpec5]
    rw [hfw]; exact le_trans SAF5_4 (by simpa using DyadicHi.ofRat_sound 25839130 1000000000 (by decide))
  rw [if_neg c8]
  by_cases c9 : twoA = 14 ∧ k0 = 2
  · rw [if_pos c9]; obtain ⟨rfl, rfl⟩ := c9
    have hfw : (fwd1OfNat 14).phi = phiF7 := by simp [fwd1OfNat, fwdSpec7]
    rw [hfw]; exact le_trans SAF7_2 (by simpa using DyadicHi.ofRat_sound 93760502611 500000000000 (by decide))
  rw [if_neg c9]
  by_cases c10 : twoA = 14 ∧ k0 = 3
  · rw [if_pos c10]; obtain ⟨rfl, rfl⟩ := c10
    have hfw : (fwd1OfNat 14).phi = phiF7 := by simp [fwd1OfNat, fwdSpec7]
    rw [hfw]; exact le_trans SAF7_3 (by simpa using DyadicHi.ofRat_sound 5558122447 250000000000 (by decide))
  rw [if_neg c10]
  by_cases c11 : twoA = 14 ∧ k0 = 4
  · rw [if_pos c11]; obtain ⟨rfl, rfl⟩ := c11
    have hfw : (fwd1OfNat 14).phi = phiF7 := by simp [fwd1OfNat, fwdSpec7]
    rw [hfw]; exact le_trans SAF7_4 (by simpa using DyadicHi.ofRat_sound 2610773913 1000000000000 (by decide))
  rw [if_neg c11]
  by_cases c12 : twoA = 18 ∧ k0 = 2
  · rw [if_pos c12]; obtain ⟨rfl, rfl⟩ := c12
    have hfw : (fwd1OfNat 18).phi = phiF9 := by simp [fwd1OfNat, fwdSpec9]
    rw [hfw]; exact le_trans SAF9_2 (by simpa using DyadicHi.ofRat_sound 5421183 200000000 (by decide))
  rw [if_neg c12]
  by_cases c13 : twoA = 18 ∧ k0 = 3
  · rw [if_pos c13]; obtain ⟨rfl, rfl⟩ := c13
    have hfw : (fwd1OfNat 18).phi = phiF9 := by simp [fwd1OfNat, fwdSpec9]
    rw [hfw]; exact le_trans SAF9_3 (by simpa using DyadicHi.ofRat_sound 334919 200000000 (by decide))
  rw [if_neg c13]
  by_cases c14 : twoA = 18 ∧ k0 = 4
  · rw [if_pos c14]; obtain ⟨rfl, rfl⟩ := c14
    have hfw : (fwd1OfNat 18).phi = phiF9 := by simp [fwd1OfNat, fwdSpec9]
    rw [hfw]; exact le_trans SAF9_4 (by simpa using DyadicHi.ofRat_sound 10259 100000000 (by decide))
  rw [if_neg c14]
  obtain ⟨_, _, hrEO, _, hf21⟩ := fwd1_consts_sound twoA ha
  have hs := sum_pathsEO0_F (fwd1OfNat twoA).phi (fwd1OfNat twoA).rhoEO (fwd1OfNat twoA).hrhoEO_nn (fwd1OfNat twoA).heo0 (k0 - 1) 2 1
    (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one] at hs
  have hp := (pow_le_pow_left₀ (fwd1OfNat twoA).hrhoEO_nn hrEO (k0 - 1)).trans (DyadicHi.pow_sound _ _ (by omega))
  exact hs.trans ((mul_le_mul hf21 hp (pow_nonneg (fwd1OfNat twoA).hrhoEO_nn _) (DyadicHi.toReal_nonneg _)).trans
    (DyadicHi.mul_sound _ _))

theorem back_consts_sound (twoA : Nat) (ha2 : isValidBack twoA = true) :
    (backOfNat twoA).fwd.twoA = twoA ∧
    (backOfNat twoA).fwd.rho ≤ (d_rhoF2 twoA).toReal ∧
    (backOfNat twoA).fwd.rhoEO ≤ (d_rhoEO2 twoA).toReal ∧
    (backOfNat twoA).fwd.phi 1 1 ≤ (d_f11_2 twoA).toReal ∧
    (backOfNat twoA).fwd.phi 2 1 ≤ (d_f21_2 twoA).toReal ∧
    (backOfNat twoA).rhoB ≤ (d_rhoB twoA).toReal ∧
    (1 / (backOfNat twoA).K) / (1 - (backOfNat twoA).qL) ≤ (d_S2fac twoA).toReal ∧
    (3 / 4 : ℝ) * (backOfNat twoA).psiB 1 1 / (1 - (backOfNat twoA).rhoB / (backOfNat twoA).qL) ≤ (d_S3o1 twoA).toReal ∧
    (1 : ℝ) * (backOfNat twoA).psiB 1 1 / (1 - (backOfNat twoA).rhoB / (backOfNat twoA).qL) ≤ (d_S3o2 twoA).toReal := by
  simp only [isValidBack, Bool.or_eq_true, beq_iff_eq] at ha2
  rcases ha2 with ((rfl | rfl) | rfl) | rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [backOfNat, backSpec35, fwdSpec35, rhoF35, d_rhoF2] using DyadicHi.ofRat_sound 5110 10000 (by decide)
    · simpa [backOfNat, backSpec35, fwdSpec35, rhoEO35, d_rhoEO2] using DyadicHi.ofRat_sound 4920 10000 (by decide)
    · exact phiF35_11_le.trans (by simpa [backOfNat, backSpec35, fwdSpec35, d_f11_2] using DyadicHi.ofRat_sound 12361319132 1000000000 (by decide))
    · exact phiF35_21_le.trans (by simpa [backOfNat, backSpec35, fwdSpec35, d_f21_2] using DyadicHi.ofRat_sound 4121871353 1000000000 (by decide))
    · simpa [backOfNat, backSpec35, rhoB55, d_rhoB] using DyadicHi.ofRat_sound 2344 10000 (by decide)
    · exact (by unfold backOfNat backSpec35; norm_num : _ ≤ (200000 : ℝ) / (2251217 : ℝ)).trans (by simpa [d_S2fac] using DyadicHi.ofRat_sound 200000 2251217 (by decide))
    · have h1 : (3 / 4 : ℝ) * psiB55 1 1 / (1 - rhoB55 / (50 / 100)) ≤ (13871076891 : ℝ) / (2124800000 : ℝ) := by
        have hp := psiB55_11_le; unfold rhoB55; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o1] using DyadicHi.ofRat_sound 13871076891 2124800000 (by decide))
    · have h1 : (1 : ℝ) * psiB55 1 1 / (1 - rhoB55 / (50 / 100)) ≤ (4623692297 : ℝ) / (531200000 : ℝ) := by
        have hp := psiB55_11_le; unfold rhoB55; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o2] using DyadicHi.ofRat_sound 4623692297 531200000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [backOfNat, backSpec4, fwdSpec4, rhoF4, d_rhoF2] using DyadicHi.ofRat_sound 4170 10000 (by decide)
    · simpa [backOfNat, backSpec4, fwdSpec4, rhoEO4, d_rhoEO2] using DyadicHi.ofRat_sound 3570 10000 (by decide)
    · exact phiF4_11_le.trans (by simpa [backOfNat, backSpec4, fwdSpec4, d_f11_2] using DyadicHi.ofRat_sound 11673454733 1000000000 (by decide))
    · exact phiF4_21_le.trans (by simpa [backOfNat, backSpec4, fwdSpec4, d_f21_2] using DyadicHi.ofRat_sound 3402540763 1000000000 (by decide))
    · simpa [backOfNat, backSpec4, rhoB6, d_rhoB] using DyadicHi.ofRat_sound 19500 100000 (by decide)
    · exact (by unfold backOfNat backSpec4; norm_num : _ ≤ (50000 : ℝ) / (1085777 : ℝ)).trans (by simpa [d_S2fac] using DyadicHi.ofRat_sound 50000 1085777 (by decide))
    · have h1 : (3 / 4 : ℝ) * psiB6 1 1 / (1 - rhoB6 / (45 / 100)) ≤ (12178346787 : ℝ) / (2720000000 : ℝ) := by
        have hp := psiB6_11_le; unfold rhoB6; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o1] using DyadicHi.ofRat_sound 12178346787 2720000000 (by decide))
    · have h1 : (1 : ℝ) * psiB6 1 1 / (1 - rhoB6 / (45 / 100)) ≤ (4059448929 : ℝ) / (680000000 : ℝ) := by
        have hp := psiB6_11_le; unfold rhoB6; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o2] using DyadicHi.ofRat_sound 4059448929 680000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [backOfNat, backSpec5, fwdSpec5, rhoF5, d_rhoF2] using DyadicHi.ofRat_sound 2836 10000 (by decide)
    · simpa [backOfNat, backSpec5, fwdSpec5, rhoEO5, d_rhoEO2] using DyadicHi.ofRat_sound 2525 10000 (by decide)
    · exact phiF5_11_le.trans (by simpa [backOfNat, backSpec5, fwdSpec5, d_f11_2] using DyadicHi.ofRat_sound 9473049020 1000000000 (by decide))
    · exact phiF5_21_le.trans (by simpa [backOfNat, backSpec5, fwdSpec5, d_f21_2] using DyadicHi.ofRat_sound 2091256445 1000000000 (by decide))
    · simpa [backOfNat, backSpec5, rhoB7, d_rhoB] using DyadicHi.ofRat_sound 1358 10000 (by decide)
    · exact (by unfold backOfNat backSpec5; norm_num : _ ≤ (48 : ℝ) / (3325 : ℝ)).trans (by simpa [d_S2fac] using DyadicHi.ofRat_sound 48 3325 (by decide))
    · have h1 : (3 / 4 : ℝ) * psiB7 1 1 / (1 - rhoB7 / (37 / 100)) ≤ (3845972877 : ℝ) / (1000000000 : ℝ) := by
        have hp := psiB7_11_le; unfold rhoB7; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o1] using DyadicHi.ofRat_sound 3845972877 1000000000 (by decide))
    · have h1 : (1 : ℝ) * psiB7 1 1 / (1 - rhoB7 / (37 / 100)) ≤ (5127963836 : ℝ) / (1000000000 : ℝ) := by
        have hp := psiB7_11_le; unfold rhoB7; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o2] using DyadicHi.ofRat_sound 5127963836 1000000000 (by decide))
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [backOfNat, backSpec7, fwdSpec7, rhoF7, d_rhoF2] using DyadicHi.ofRat_sound 1355 10000 (by decide)
    · simpa [backOfNat, backSpec7, fwdSpec7, rhoEO7, d_rhoEO2] using DyadicHi.ofRat_sound 1295 10000 (by decide)
    · exact phiF7_11_le.trans (by simpa [backOfNat, backSpec7, fwdSpec7, d_f11_2] using DyadicHi.ofRat_sound 3210042015343 250000000000 (by decide))
    · exact phiF7_21_le.trans (by simpa [backOfNat, backSpec7, fwdSpec7, d_f21_2] using DyadicHi.ofRat_sound 61563343739 40000000000 (by decide))
    · simpa [backOfNat, backSpec7, rhoB9, d_rhoB] using DyadicHi.ofRat_sound 666 10000 (by decide)
    · exact (by unfold backOfNat backSpec7; norm_num : _ ≤ (76800 : ℝ) / (30471091 : ℝ)).trans (by simpa [d_S2fac] using DyadicHi.ofRat_sound 76800 30471091 (by decide))
    · have h1 : (3 / 4 : ℝ) * psiB9 1 1 / (1 - rhoB9 / (26 / 100)) ≤ (2618883923 : ℝ) / (1000000000 : ℝ) := by
        have hp := psiB9_11_le; unfold rhoB9; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o1] using DyadicHi.ofRat_sound 2618883923 1000000000 (by decide))
    · have h1 : (1 : ℝ) * psiB9 1 1 / (1 - rhoB9 / (26 / 100)) ≤ (3491845230 : ℝ) / (1000000000 : ℝ) := by
        have hp := psiB9_11_le; unfold rhoB9; norm_num at *; linarith
      exact h1.trans (by simpa [d_S3o2] using DyadicHi.ofRat_sound 3491845230 1000000000 (by decide))

/-! ### 10. Executable plan evaluator (`evalEnvTotal`) & master soundness theorem (`badStack_of_dyadic`) -/

inductive BadSEntry where
  | k0 (a1 a2 m e : Nat)
  | k1Red (a1 a2 m e : Nat)
  | opt1 (a1 a2 m e : Nat) (wb : Bool)
  | opt2 (a1 a2 m e : Nat)
  | triv
  deriving Repr, DecidableEq

def validEntry (S k0 : Nat) : BadSEntry → Bool
  | .k0 a1 a2 m _ => decide (k0 = 0 ∧ 1 + m ≤ S ∧ S ≤ 512) && isValidFwd a1 && isValidBack a2
  | .k1Red a1 a2 m _ => decide (k0 = 1 ∧ 1 ≤ S ∧ 1 + m ≤ S - 1 ∧ S ≤ 512) && isValidFwd a1 && isValidBack a2
  | .opt1 a1 a2 m _ _ => decide (1 ≤ k0 ∧ 2 * k0 + m ≤ S ∧ S ≤ 512) && isValidFwd a1 && isValidBack a2
  | .opt2 a1 a2 m _ => decide (2 ≤ k0 ∧ 2 * k0 + m ≤ S ∧ S ≤ 512) && isValidFwd a1 && isValidBack a2
  | .triv => true

def evalK0Zero (S a1 a2 m e : Nat) : DyadicHi :=
  let mb := S - (1 + m)
  let s1 := ((d_f21_1 a1).mul ((d_rhoF1 a1).pow m)).shift ((64 * (a1 - 4) : Nat) : Int)
  let s2 := ((d_S2fac a2).mul ((d_f21_2 a2).mul ((d_rhoF2 a2).pow m))).shift (((128 * (a2 - 2) : Nat) : Int) - (e : Int))
  let s3 := ((d_S3o1 a2).mul ((d_rhoB a2).pow mb)).shift (e : Int)
  (s1.add s2).add s3

def evalEntry (S k0 : Nat) : BadSEntry → DyadicHi
  | .k0 a1 a2 m e => evalK0Zero S a1 a2 m e
  | .k1Red a1 a2 m e => evalK0Zero (S - 1) a1 a2 m e
  | .opt1 a1 a2 m e wb =>
    let mb := S - (2 * k0 + m)
    let s1 := ((d_SA a1 k0).mul ((d_rhoF1 a1).pow m)).shift ((64 * (a1 - 4) : Nat) : Int)
    let s2p := if wb then mul_invPowHalf2 ((d_f11_2 a2).mul (d_opt1SumHalf k0 a2)) k0 a2
               else (d_f21_2 a2).mul ((d_rhoEO2 a2).pow (k0 - 1))
    let s2 := ((d_S2fac a2).mul (s2p.mul ((d_rhoF2 a2).pow m))).shift (((128 * (a2 - 2) : Nat) : Int) - (e : Int))
    let s3 := ((d_S3o1 a2).mul ((d_rhoB a2).pow mb)).shift (e : Int)
    (s1.add s2).add s3
  | .opt2 a1 a2 m e =>
    let mb := S - (2 * k0 + m)
    let hfac := (d_H_odd k0).add (DyadicHi.one.shift (-1))
    let pf := d_powQuartHi (a1 - 4)
    let s1 := (mul_invPowHalf2 (hfac.mul (pf.mul ((d_f11_1 a1).mul ((d_rhoF1 a1).pow m)))) k0 (a1 - 2)).shift ((64 * (a1 - 4) : Nat) : Int)
    let s2raw := (d_S2fac a2).mul ((d_opt2SumHalf k0 a2).mul ((d_f11_2 a2).mul ((d_rhoF2 a2).pow m)))
    let s2 := (mul_invPowHalf2 s2raw k0 a2).shift (((128 * (a2 - 2) : Nat) : Int) - (e : Int))
    let s3 := ((d_S3o2 a2).mul ((d_rhoB a2).pow mb)).shift (e : Int)
    (s1.add s2).add s3
  | .triv => DyadicHi.one.shift (-(k0 : Int))

def validPlanAux (S : Nat) : Nat → List BadSEntry → Bool
  | _, [] => true
  | k0, e :: es => validEntry S k0 e && validPlanAux S (k0 + 1) es

def evalPlanAux (S : Nat) : Nat → List BadSEntry → DyadicHi
  | k0, [] => DyadicHi.one.shift (-(k0 : Int))
  | k0, e :: es => (evalEntry S k0 e).add (evalPlanAux S (k0 + 1) es)

def d_dropBase : DyadicHi := ⟨1980492927, -26⟩
def d_dropBaseG : DyadicHi := ⟨553932850, -26⟩
def d_muG : DyadicHi := ⟨2190862818, -32⟩

def evalBadDropStepT1 (i d t g : Nat) : DyadicHi :=
  let c : DyadicHi := d_dropBaseG.mul ⟨2 ^ t + 1, -(t : Int)⟩
  let k := min (i - 2 - g) (2 * d + 1)
  let d1 := ((c.mul (d_powHalfHi d)).mul (d_muG.pow k)).shift ((d : Int) - (g : Int) - ((i - 2 - g - k : Nat) : Int))
  let d1_tail := DyadicHi.one.shift (-(if d < i / 2 then ((i - d : Nat) : Int) else ((i / 2 + 1 : Nat) : Int)))
  let d2 := if i + d + t ≤ 255 then DyadicHi.zero else
    (DyadicHi.ofRat 7279 2590).shift ((2 * d : Int) - 256 + (t : Int))
  (d1.add d1_tail).add d2

def evalBadDropStepU1 (i d g : Nat) : DyadicHi :=
  let k := min (i - 2 - g) (2 * d + 1)
  let d1 := ((d_dropBaseG.mul (d_powHalfHi d)).mul (d_muG.pow k)).shift ((d : Int) - (g : Int) - ((i - 2 - g - k : Nat) : Int))
  let d1_tail := DyadicHi.one.shift (-(if d < i / 2 then ((i - d : Nat) : Int) else ((i / 2 + 1 : Nat) : Int)))
  let d2 := (DyadicHi.ofRat 7279 2590).shift ((2 * d : Int) - 256)
  (d1.add d1_tail).add d2

/-- `j` is a drop index checked by `GoodStack`. -/
def dropChecked (S : Nat) (pw : Nat → Nat) (j : Nat) : Prop :=
  1 ≤ j ∧ j < S ∧ pw j < (if j = 0 then 258 else pw (j - 1)) ∧ pw j < S - j + 1

/-- The previous checked drop `i - g` has width `pw i + 1`, so a first violation at `i` forces `g` `E` steps. -/
def gapOK (S : Nat) (pw : Nat → Nat) (i d g : Nat) : Prop :=
  g + 2 ≤ i ∧ 1 ≤ d ∧ 2 * min d (i / 2) + g ≤ i ∧ pw (i - g) = pw i + 1 ∧ dropChecked S pw (i - g)

def gapOKb (S : Nat) (pw : Nat → Nat) (i d g : Nat) : Bool :=
  decide (g + 2 ≤ i ∧ 1 ≤ d ∧ 2 * min d (i / 2) + g ≤ i ∧ pw (i - g) = pw i + 1 ∧
    (1 ≤ i - g ∧ i - g < S ∧ pw (i - g) < (if i - g = 0 then 258 else pw (i - g - 1)) ∧ pw (i - g) < S - (i - g) + 1))

theorem gapOKb_spec {S : Nat} {pw : Nat → Nat} {i d g : Nat} (h : gapOKb S pw i d g = true) : gapOK S pw i d g := by
  unfold gapOKb at h; unfold gapOK dropChecked; simpa using h

def dropGap (S : Nat) (pw : Nat → Nat) (i d : Nat) : Nat :=
  if gapOKb S pw i d 1 then 1 else if gapOKb S pw i d 2 then 2 else if gapOKb S pw i d 3 then 3 else 0

theorem dropGap_spec (S : Nat) (pw : Nat → Nat) (i d : Nat) :
    dropGap S pw i d = 0 ∨ (1 ≤ dropGap S pw i d ∧ gapOK S pw i d (dropGap S pw i d)) := by
  unfold dropGap
  split_ifs with h1 h2 h3
  · exact Or.inr ⟨le_rfl, gapOKb_spec h1⟩
  · exact Or.inr ⟨by norm_num, gapOKb_spec h2⟩
  · exact Or.inr ⟨by norm_num, gapOKb_spec h3⟩
  · exact Or.inl rfl

def evalBadDropStep (S : Nat) (pw : Nat → Nat) (i d : Nat) : DyadicHi :=
  let g := dropGap S pw i d
  let dd := max d 1
  let u := evalBadDropStepU1 i dd g
  if i + dd ≤ 255 then
    let sp := evalBadDropStepT1 i dd (min 32 (255 - (i + dd))) g
    if DyadicHi.le u sp then u else sp
  else u

def evalBadDropRange (S : Nat) (pw : Nat → Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let acc := evalBadDropRange S pw n
    if 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 then
      acc.add (evalBadDropStep S pw n (257 - pw n))
    else acc

def evalEnvTotal (S : Nat) (pw : Nat → Nat) (plan : List BadSEntry) : DyadicHi :=
  (evalPlanAux S 0 plan).add (evalBadDropRange S pw S)

theorem evalK0Zero_sound (S a1 a2 m e : Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (ha1 : isValidFwd a1 = true) (ha2 : isValidBack a2 = true) :
    ((BadS_k0 S 0).card : ℝ) ≤ (evalK0Zero S a1 a2 m e).toReal * (2 : ℝ) ^ 256 := by
  have hb := badS_k0_zero_gen (fwd1OfNat a1) (backOfNat a2) S m e hS hm
  obtain ⟨ha1_eq, hrF1, _, _, hf21_1⟩ := fwd1_consts_sound a1 ha1
  obtain ⟨ha2_eq, hrF2, _, _, hf21_2, hrB, hS2f, hS3f, _⟩ := back_consts_sound a2 ha2
  rw [ha1_eq, ha2_eq] at hb
  have hm_lt : m < 4096 := by omega
  have hmb_lt : S - (1 + m) < 4096 := by omega
  have h1 : (2 : ℝ) ^ (64 * (a1 - 4)) * (fwd1OfNat a1).phi 2 1 * (fwd1OfNat a1).rho ^ m ≤
      (((d_f21_1 a1).mul ((d_rhoF1 a1).pow m)).shift ((64 * (a1 - 4) : Nat) : Int)).toReal := by
    have hp := (pow_le_pow_left₀ (fwd1OfNat a1).hrho_nn hrF1 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have hmul := (mul_le_mul hf21_1 hp (pow_nonneg (fwd1OfNat a1).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ (64 * (a1 - 4)))]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans
      (by simpa only [zpow_natCast] using DyadicHi.shift_sound _ ((64 * (a1 - 4) : Nat) : Int))
  have h2 : (1 / (backOfNat a2).K) * (2 : ℝ) ^ (128 * (a2 - 2)) * (backOfNat a2).fwd.phi 2 1 * (backOfNat a2).fwd.rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e ≤
      (((d_S2fac a2).mul ((d_f21_2 a2).mul ((d_rhoF2 a2).pow m))).shift (((128 * (a2 - 2) : Nat) : Int) - (e : Int))).toReal := by
    have hp := (pow_le_pow_left₀ (backOfNat a2).fwd.hrho_nn hrF2 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1' := (mul_le_mul hf21_2 hp (pow_nonneg (backOfNat a2).fwd.hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2' := (mul_le_mul hS2f h1' (mul_nonneg ((backOfNat a2).fwd.hpos 2 1 (by norm_num) (by norm_num)).le (pow_nonneg (backOfNat a2).fwd.hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (1 / (backOfNat a2).K) * (2 : ℝ) ^ (128 * (a2 - 2)) * (backOfNat a2).fwd.phi 2 1 * (backOfNat a2).fwd.rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e =
        ((1 / (backOfNat a2).K) / (1 - (backOfNat a2).qL) * ((backOfNat a2).fwd.phi 2 1 * (backOfNat a2).fwd.rho ^ m)) *
          (2 : ℝ) ^ (((128 * (a2 - 2) : Nat) : Int) - (e : Int)) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have h3 : (3 / 4 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (1 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e ≤
      (((d_S3o1 a2).mul ((d_rhoB a2).pow (S - (1 + m)))).shift (e : Int)).toReal := by
    have hp := (pow_le_pow_left₀ (backOfNat a2).hrhoB_nn hrB (S - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have h1' := (mul_le_mul hS3f hp (pow_nonneg (backOfNat a2).hrhoB_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (3 / 4 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (1 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e =
        (((3 / 4 : ℝ) * (backOfNat a2).psiB 1 1 / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL)) * (backOfNat a2).rhoB ^ (S - (1 + m))) * (2 : ℝ) ^ (e : Int) := by
      rw [zpow_natCast]; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hsum : _ ≤ (evalK0Zero S a1 a2 m e).toReal :=
    (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem evalEntry_sound (S k0 : Nat) (ent : BadSEntry) (hv : validEntry S k0 ent = true) :
    ((BadS_k0 S k0).card : ℝ) ≤ (evalEntry S k0 ent).toReal * (2 : ℝ) ^ 256 := by
  cases ent with
  | k0 a1 a2 m e =>
    simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨rfl, hm, hS⟩, ha1⟩, ha2⟩
    exact evalK0Zero_sound S a1 a2 m e hS hm ha1 ha2
  | k1Red a1 a2 m e =>
    simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨rfl, hS1, hm, hS⟩, ha1⟩, ha2⟩
    have hr : ((BadS_k0 S 1).card : ℝ) ≤ ((BadS_k0 (S - 1) 0).card : ℝ) := by exact_mod_cast badS_k0_one_reduce S hS1
    exact hr.trans (evalK0Zero_sound (S - 1) a1 a2 m e (by omega) hm ha1 ha2)
  | opt1 a1 a2 m e wb =>
    simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hk0, ht, hS⟩, ha1⟩, ha2⟩
    have hb := badS_k0_opt1_gen (fwd1OfNat a1) (backOfNat a2) S k0 m e wb hS hk0 ht
    obtain ⟨ha1_eq, hrF1, _, _, _⟩ := fwd1_consts_sound a1 ha1
    obtain ⟨ha2_eq, hrF2, hrEO2, hf11_2, hf21_2, hrB, hS2f, hS3f, _⟩ := back_consts_sound a2 ha2
    rw [ha1_eq, ha2_eq] at hb
    have h1 : (2 : ℝ) ^ (64 * (a1 - 4)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwd1OfNat a1).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * (fwd1OfNat a1).rho ^ m ≤
        (((d_SA a1 k0).mul ((d_rhoF1 a1).pow m)).shift ((64 * (a1 - 4) : Nat) : Int)).toReal := by
      have hSA := d_SA_sound a1 k0 ha1 (by omega)
      have hSAnn : (0 : ℝ) ≤ ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwd1OfNat a1).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum := by
        apply List.sum_nonneg; intro y hy
        obtain ⟨γ1, _, rfl⟩ := List.mem_map.mp hy
        have hp := runF_pos γ1 (by omega : 0 < 2) (by omega : 0 < 1)
        exact ((fwd1OfNat a1).hpos _ _ (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)).le
      have hp2 := (pow_le_pow_left₀ (fwd1OfNat a1).hrho_nn hrF1 m).trans (DyadicHi.pow_sound _ _ (by omega))
      have h12 := (mul_le_mul hSA hp2 (pow_nonneg (fwd1OfNat a1).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (2 : ℝ) ^ (64 * (a1 - 4)) * ((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwd1OfNat a1).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * (fwd1OfNat a1).rho ^ m =
          (((pathsOf eo0Kinds (k0 - 1)).map (fun γ1 => (fwd1OfNat a1).phi (runF (2, 1) γ1).1 (runF (2, 1) γ1).2)).sum * (fwd1OfNat a1).rho ^ m) * (2 : ℝ) ^ ((64 * (a1 - 4) : Nat) : Int) := by
        rw [zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right h12 (by positivity)).trans (DyadicHi.shift_sound _ _)
    set s2pD : DyadicHi := if wb then mul_invPowHalf2 ((d_f11_2 a2).mul (d_opt1SumHalf k0 a2)) k0 a2
                           else (d_f21_2 a2).mul ((d_rhoEO2 a2).pow (k0 - 1))
    have ho1_nn : 0 ≤ opt1SumHalf k0 a2 := Finset.sum_nonneg (fun j hj => by
      have hjlt := Finset.mem_range.mp hj
      have hlt : 2 * j + 1 ≤ 2 ^ k0 := by rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel hk0]]; omega
      have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
      exact powHalf_nonneg (by linarith) _)
    have hs2p : (if wb then (backOfNat a2).fwd.phi 1 1 * opt1SumHalf k0 a2 / powHalf (2 : ℝ) (a2 * k0)
                 else (backOfNat a2).fwd.phi 2 1 * (backOfNat a2).fwd.rhoEO ^ (k0 - 1)) ≤ s2pD.toReal := by
      dsimp only [s2pD]; cases wb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hp := (pow_le_pow_left₀ (backOfNat a2).fwd.hrhoEO_nn hrEO2 (k0 - 1)).trans (DyadicHi.pow_sound _ _ (by omega))
        exact (mul_le_mul hf21_2 hp (pow_nonneg (backOfNat a2).fwd.hrhoEO_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      · simp only [↓reduceIte]
        have ho1 := d_opt1SumHalf_sound k0 a2 hk0 ha2
        have hm := (mul_le_mul hf11_2 ho1 ho1_nn (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
        exact (div_le_div_of_nonneg_right hm (powHalf_nonneg (by norm_num) _)).trans (mul_invPowHalf2_sound _ k0 a2)
    have hs2p_nn : 0 ≤ (if wb then (backOfNat a2).fwd.phi 1 1 * opt1SumHalf k0 a2 / powHalf (2 : ℝ) (a2 * k0)
                        else (backOfNat a2).fwd.phi 2 1 * (backOfNat a2).fwd.rhoEO ^ (k0 - 1)) := by
      cases wb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_nonneg ((backOfNat a2).fwd.hpos 2 1 (by norm_num) (by norm_num)).le (pow_nonneg (backOfNat a2).fwd.hrhoEO_nn _)
      · simp only [↓reduceIte]
        have h11 := ((backOfNat a2).fwd.hpos 1 1 (by norm_num) (by norm_num)).le
        exact div_nonneg (mul_nonneg h11 ho1_nn) (powHalf_nonneg (by norm_num) _)
    have h2 : (1 / (backOfNat a2).K) * (2 : ℝ) ^ (128 * (a2 - 2)) *
        (if wb then (backOfNat a2).fwd.phi 1 1 * opt1SumHalf k0 a2 / powHalf (2 : ℝ) (a2 * k0)
         else (backOfNat a2).fwd.phi 2 1 * (backOfNat a2).fwd.rhoEO ^ (k0 - 1)) * (backOfNat a2).fwd.rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e ≤
        (((d_S2fac a2).mul (s2pD.mul ((d_rhoF2 a2).pow m))).shift (((128 * (a2 - 2) : Nat) : Int) - (e : Int))).toReal := by
      have hp := (pow_le_pow_left₀ (backOfNat a2).fwd.hrho_nn hrF2 m).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hs2p hp (pow_nonneg (backOfNat a2).fwd.hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm2 := (mul_le_mul hS2f hm1 (mul_nonneg hs2p_nn (pow_nonneg (backOfNat a2).fwd.hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (1 / (backOfNat a2).K) * (2 : ℝ) ^ (128 * (a2 - 2)) *
          (if wb then (backOfNat a2).fwd.phi 1 1 * opt1SumHalf k0 a2 / powHalf (2 : ℝ) (a2 * k0)
           else (backOfNat a2).fwd.phi 2 1 * (backOfNat a2).fwd.rhoEO ^ (k0 - 1)) * (backOfNat a2).fwd.rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e =
          (((1 / (backOfNat a2).K) / (1 - (backOfNat a2).qL)) *
            ((if wb then (backOfNat a2).fwd.phi 1 1 * opt1SumHalf k0 a2 / powHalf (2 : ℝ) (a2 * k0)
              else (backOfNat a2).fwd.phi 2 1 * (backOfNat a2).fwd.rhoEO ^ (k0 - 1)) * (backOfNat a2).fwd.rho ^ m)) *
            (2 : ℝ) ^ (((128 * (a2 - 2) : Nat) : Int) - (e : Int)) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hm2 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have h3 : (3 / 4 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (2 * k0 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e ≤
        (((d_S3o1 a2).mul ((d_rhoB a2).pow (S - (2 * k0 + m)))).shift (e : Int)).toReal := by
      have hp := (pow_le_pow_left₀ (backOfNat a2).hrhoB_nn hrB (S - (2 * k0 + m))).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hS3f hp (pow_nonneg (backOfNat a2).hrhoB_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (3 / 4 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (2 * k0 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e =
          (((3 / 4 : ℝ) * (backOfNat a2).psiB 1 1 / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL)) * (backOfNat a2).rhoB ^ (S - (2 * k0 + m))) * (2 : ℝ) ^ (e : Int) := by
        rw [zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hsum : _ ≤ (evalEntry S k0 (.opt1 a1 a2 m e wb)).toReal :=
      (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
    exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))
  | opt2 a1 a2 m e =>
    simp only [validEntry, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨hk0, ht, hS⟩, ha1⟩, ha2⟩
    have hb := badS_k0_opt2_gen (fwd1OfNat a1) (backOfNat a2) S k0 m e hS hk0 ht
    obtain ⟨ha1_eq, hrF1, _, hf11_1, _⟩ := fwd1_consts_sound a1 ha1
    obtain ⟨ha2_eq, hrF2, _, hf11_2, _, hrB, hS2f, _, hS3f⟩ := back_consts_sound a2 ha2
    rw [ha1_eq, ha2_eq] at hb
    have h1 : (H_odd k0 + 1 / 2) * powQuartHi (a1 - 4) * (2 : ℝ) ^ (64 * (a1 - 4)) / powHalf (2 : ℝ) ((a1 - 2) * k0) *
        (fwd1OfNat a1).phi 1 1 * (fwd1OfNat a1).rho ^ m ≤
        ((mul_invPowHalf2 (((d_H_odd k0).add (DyadicHi.one.shift (-1))).mul
          ((d_powQuartHi (a1 - 4)).mul ((d_f11_1 a1).mul ((d_rhoF1 a1).pow m)))) k0 (a1 - 2)).shift
          ((64 * (a1 - 4) : Nat) : Int)).toReal := by
      have hh : H_odd k0 + 1 / 2 ≤ ((d_H_odd k0).add (DyadicHi.one.shift (-1))).toReal := by
        have hhalf : (1 / 2 : ℝ) ≤ (DyadicHi.one.shift (-1)).toReal := by
          have := DyadicHi.shift_sound DyadicHi.one (-1); norm_num [DyadicHi.toReal_one] at this; exact this
        exact (add_le_add (d_H_odd_sound k0) hhalf).trans (DyadicHi.add_sound _ _)
      have hp1 := (pow_le_pow_left₀ (fwd1OfNat a1).hrho_nn hrF1 m).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hf11_1 hp1 (pow_nonneg (fwd1OfNat a1).hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm2 := (mul_le_mul (d_powQuartHi_sound (a1 - 4)) hm1 (mul_nonneg ((fwd1OfNat a1).hpos 1 1 (by norm_num) (by norm_num)).le (pow_nonneg (fwd1OfNat a1).hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm3 := (mul_le_mul hh hm2 (mul_nonneg (powQuartHi_pos _).le (mul_nonneg ((fwd1OfNat a1).hpos 1 1 (by norm_num) (by norm_num)).le (pow_nonneg (fwd1OfNat a1).hrho_nn m))) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hdiv := (div_le_div_of_nonneg_right hm3 (powHalf_nonneg (by norm_num) _)).trans (mul_invPowHalf2_sound _ k0 (a1 - 2))
      have hrew : (H_odd k0 + 1 / 2) * powQuartHi (a1 - 4) * (2 : ℝ) ^ (64 * (a1 - 4)) / powHalf (2 : ℝ) ((a1 - 2) * k0) *
          (fwd1OfNat a1).phi 1 1 * (fwd1OfNat a1).rho ^ m =
          (((H_odd k0 + 1 / 2) * (powQuartHi (a1 - 4) * ((fwd1OfNat a1).phi 1 1 * (fwd1OfNat a1).rho ^ m))) / powHalf (2 : ℝ) ((a1 - 2) * k0)) *
            (2 : ℝ) ^ ((64 * (a1 - 4) : Nat) : Int) := by
        rw [zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans (DyadicHi.shift_sound _ _)
    have h2 : (1 / (backOfNat a2).K) * opt2SumHalf k0 a2 * (2 : ℝ) ^ (128 * (a2 - 2)) / powHalf (2 : ℝ) (a2 * k0) *
        (backOfNat a2).fwd.phi 1 1 * (backOfNat a2).fwd.rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e ≤
        ((mul_invPowHalf2 ((d_S2fac a2).mul ((d_opt2SumHalf k0 a2).mul ((d_f11_2 a2).mul ((d_rhoF2 a2).pow m)))) k0 a2).shift
          (((128 * (a2 - 2) : Nat) : Int) - (e : Int))).toReal := by
      have ho2 := d_opt2SumHalf_sound k0 a2 hk0 ha2
      have ho2_nn : 0 ≤ opt2SumHalf k0 a2 := Finset.sum_nonneg (fun j hj => by
        have hjlt := Finset.mem_range.mp hj
        have hlt : 2 * j + 1 ≤ 2 ^ k0 := by rw [show 2 ^ k0 = 2 * 2 ^ (k0 - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]; omega
        have : ((2 * j + 1 : Nat) : ℝ) / (2 : ℝ) ^ k0 ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hlt)
        exact mul_nonneg (by positivity) (powHalf_nonneg (by linarith) _))
      have hp := (pow_le_pow_left₀ (backOfNat a2).fwd.hrho_nn hrF2 m).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hf11_2 hp (pow_nonneg (backOfNat a2).fwd.hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm2 := (mul_le_mul ho2 hm1 (mul_nonneg ((backOfNat a2).fwd.hpos 1 1 (by norm_num) (by norm_num)).le (pow_nonneg (backOfNat a2).fwd.hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hm3 := (mul_le_mul hS2f hm2 (mul_nonneg ho2_nn (mul_nonneg ((backOfNat a2).fwd.hpos 1 1 (by norm_num) (by norm_num)).le (pow_nonneg (backOfNat a2).fwd.hrho_nn m))) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hdiv := (div_le_div_of_nonneg_right hm3 (powHalf_nonneg (by norm_num) _)).trans (mul_invPowHalf2_sound _ k0 a2)
      have hrew : (1 / (backOfNat a2).K) * opt2SumHalf k0 a2 * (2 : ℝ) ^ (128 * (a2 - 2)) / powHalf (2 : ℝ) (a2 * k0) *
          (backOfNat a2).fwd.phi 1 1 * (backOfNat a2).fwd.rho ^ m / (1 - (backOfNat a2).qL) / (2 : ℝ) ^ e =
          ((((1 / (backOfNat a2).K) / (1 - (backOfNat a2).qL)) * (opt2SumHalf k0 a2 * ((backOfNat a2).fwd.phi 1 1 * (backOfNat a2).fwd.rho ^ m))) / powHalf (2 : ℝ) (a2 * k0)) *
            (2 : ℝ) ^ (((128 * (a2 - 2) : Nat) : Int) - (e : Int)) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans (DyadicHi.shift_sound _ _)
    have h3 : (1 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (2 * k0 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e ≤
        (((d_S3o2 a2).mul ((d_rhoB a2).pow (S - (2 * k0 + m)))).shift (e : Int)).toReal := by
      have hp := (pow_le_pow_left₀ (backOfNat a2).hrhoB_nn hrB (S - (2 * k0 + m))).trans (DyadicHi.pow_sound _ _ (by omega))
      have hm1 := (mul_le_mul hS3f hp (pow_nonneg (backOfNat a2).hrhoB_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
      have hrew : (1 : ℝ) * (backOfNat a2).psiB 1 1 * (backOfNat a2).rhoB ^ (S - (2 * k0 + m)) / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL) * (2 : ℝ) ^ e =
          (((1 : ℝ) * (backOfNat a2).psiB 1 1 / (1 - (backOfNat a2).rhoB / (backOfNat a2).qL)) * (backOfNat a2).rhoB ^ (S - (2 * k0 + m))) * (2 : ℝ) ^ (e : Int) := by
        rw [zpow_natCast]; ring
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hsum : _ ≤ (evalEntry S k0 (.opt2 a1 a2 m e)).toReal :=
      (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
    exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))
  | triv =>
    have hsub : BadS_k0 S k0 ⊆ (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k0 ∣ x) := fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2.1⟩
    have hc : ((BadS_k0 S k0).card : ℝ) ≤ (2 : ℝ) ^ 256 / (2 : ℝ) ^ k0 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (tail_k0_ge k0)
    have hsh : (1 / (2 : ℝ) ^ k0) ≤ (DyadicHi.one.shift (-(k0 : Int))).toReal := by
      have := DyadicHi.shift_sound DyadicHi.one (-(k0 : Int))
      simpa only [DyadicHi.toReal_one, one_mul, zpow_neg, zpow_natCast, one_div] using this
    exact hc.trans ((mul_le_mul_of_nonneg_right hsh (by positivity)).trans_eq' (by ring))

theorem sum_lin_geom_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : Nat) :
    ∑ j ∈ Finset.range N, (a + b * (j : ℝ)) * r ^ j ≤ a / (1 - r) + b * r / (1 - r) ^ 2 := by
  have h1r : 1 - r ≠ 0 := by linarith
  have htel : ∀ j : Nat, (a + b * (j : ℝ)) * r ^ j =
      ((a + b * (j : ℝ)) * r ^ j / (1 - r) + b * r ^ (j + 1) / (1 - r) ^ 2) -
      ((a + b * ((j + 1 : Nat) : ℝ)) * r ^ (j + 1) / (1 - r) + b * r ^ (j + 1 + 1) / (1 - r) ^ 2) := by
    intro j; push_cast; rw [pow_succ, pow_succ]; field_simp [h1r]; ring
  rw [Finset.sum_congr rfl (fun j _ => htel j)]
  rw [Finset.sum_range_sub' (fun j => (a + b * (j : ℝ)) * r ^ j / (1 - r) + b * r ^ (j + 1) / (1 - r) ^ 2) N]
  have h0 : (a + b * ((0 : Nat) : ℝ)) * r ^ 0 / (1 - r) + b * r ^ (0 + 1) / (1 - r) ^ 2 =
      a / (1 - r) + b * r / (1 - r) ^ 2 := by
    simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, zero_add, pow_one]
  rw [h0]
  have hnn : 0 ≤ (a + b * (N : ℝ)) * r ^ N / (1 - r) + b * r ^ (N + 1) / (1 - r) ^ 2 := by
    have : 0 < 1 - r := by linarith
    positivity
  linarith

theorem sum_Icc_split_first (f : ℕ → ℝ) (a K : ℕ) :
    ∑ k ∈ Finset.Icc a K, f k = (if a ≤ K then f a else 0) + ∑ k ∈ Finset.Icc (a + 1) K, f k := by
  split_ifs with h
  · rw [← Finset.sum_insert (by simp), show insert a (Finset.Icc (a + 1) K) = Finset.Icc a K by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
  · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]; simp

theorem H_odd_ge8b (k0 : Nat) (hk : 8 ≤ k0) :
    H_odd k0 ≤ H_odd 8 + (5 / 12 : ℝ) * ((k0 - 8 : Nat) : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := H_odd_step (k0 := 8 + j) (by omega)
    rw [show 8 + j - 8 = j by omega] at ih
    rw [show 8 + (j + 1) - 8 = j + 1 by omega, show 8 + (j + 1) = 8 + j + 1 by omega]
    push_cast; linarith

theorem sum_H_odd_tailG_le (r : ℝ) (hr0 : 0 ≤ r) (hrr : r ≤ 679383 / 1000000) (kmax : Nat) :
    ∑ k0 ∈ Finset.Icc 4 kmax, H_odd k0 * r ^ k0 ≤ 926141 / 500000 := by
  have hmono : ∑ k0 ∈ Finset.Icc 4 kmax, H_odd k0 * r ^ k0 ≤
      ∑ k0 ∈ Finset.Icc 4 kmax, H_odd k0 * (679383 / 1000000 : ℝ) ^ k0 :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrr k) (H_odd_nonneg k))
  refine hmono.trans ?_
  clear hmono hrr hr0 r
  set r : ℝ := 679383 / 1000000 with hrdef
  have hr0 : 0 ≤ r := by rw [hrdef]; norm_num
  have hr1 : r < 1 := by rw [hrdef]; norm_num
  have hnn : ∀ k, 0 ≤ H_odd k * r ^ k := fun k => mul_nonneg (H_odd_nonneg k) (pow_nonneg hr0 k)
  rw [sum_Icc_split_first _ 4, sum_Icc_split_first _ 5, sum_Icc_split_first _ 6, sum_Icc_split_first _ 7]
  have hif : ∀ (a : ℕ), (if a ≤ kmax then H_odd a * r ^ a else 0) ≤ H_odd a * r ^ a := fun a => by
    split_ifs
    · exact le_rfl
    · exact hnn a
  have hpad : ∑ k0 ∈ Finset.Icc (7 + 1) kmax, H_odd k0 * r ^ k0 ≤
      ∑ k0 ∈ Finset.Icc 8 (max kmax 8), H_odd k0 * r ^ k0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_max_left _ _))
    intro k _ _; exact hnn k
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (le_max_right kmax 8)
  rw [hn] at hpad
  have htail : ∑ k0 ∈ Finset.Icc 8 (8 + n), H_odd k0 * r ^ k0 ≤
      r ^ 8 * (H_odd 8 / (1 - r) + (5 / 12 : ℝ) * r / (1 - r) ^ 2) := by
    have hbij : ∑ k0 ∈ Finset.Icc 8 (8 + n), H_odd k0 * r ^ k0 =
        ∑ j ∈ Finset.range (n + 1), H_odd (8 + j) * r ^ (8 + j) := by
      refine Finset.sum_bij (fun k _ => k - 8) ?_ ?_ ?_ ?_
      · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_Icc] at ha hb; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨8 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk; rw [show 8 + (k - 8) = k by omega]
    rw [hbij]
    have hle : ∑ j ∈ Finset.range (n + 1), H_odd (8 + j) * r ^ (8 + j) ≤
        r ^ 8 * ∑ j ∈ Finset.range (n + 1), (H_odd 8 + (5 / 12 : ℝ) * (j : ℝ)) * r ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
      have hH := H_odd_ge8b (8 + j) (by omega); rw [show 8 + j - 8 = j by omega] at hH
      have hpow : r ^ (8 + j) = r ^ 8 * r ^ j := pow_add r 8 j
      rw [hpow, show r ^ 8 * ((H_odd 8 + (5 / 12 : ℝ) * (j : ℝ)) * r ^ j) =
          (H_odd 8 + (5 / 12 : ℝ) * (j : ℝ)) * (r ^ 8 * r ^ j) by ring]
      exact mul_le_mul_of_nonneg_right hH (mul_nonneg (pow_nonneg hr0 8) (pow_nonneg hr0 j))
    exact hle.trans (mul_le_mul_of_nonneg_left
      (sum_lin_geom_le (H_odd_nonneg 8) (by norm_num) hr0 hr1 (n + 1)) (pow_nonneg hr0 8))
  have h4 := hif 4; have h5 := hif 5; have h6 := hif 6; have h7 := hif 7
  have hH4 : H_odd 4 = 91072 / 45045 := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH5 : H_odd 5 = (10686452707072 / 4512611027925 : ℝ) := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH6 : H_odd 6 = (50147388794069321227488256 / 18472920064106597929865025 : ℝ) := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH7 : H_odd 7 = (13885373660242348542280932311444486544456371164196864 / 4535922585257272954960512637377797738634127951103625 : ℝ) := by unfold H_odd; norm_num [Finset.sum_range_succ]
  have hH8 : H_odd 8 = (221964270143789404894258539990999112921713853353624423017158743530886996544262882478271521119467812704370688 / 65134729714436885436168002936626505274493455112928327538888490982573786624726691153873697518277375333357875 : ℝ) := by unfold H_odd; norm_num [Finset.sum_range_succ]
  rw [hH8] at htail
  have hnum : (91072 / 45045 : ℝ) * r ^ 4 + (10686452707072 / 4512611027925 : ℝ) * r ^ 5 + (50147388794069321227488256 / 18472920064106597929865025 : ℝ) * r ^ 6 + (13885373660242348542280932311444486544456371164196864 / 4535922585257272954960512637377797738634127951103625 : ℝ) * r ^ 7 +
      r ^ 8 * (((221964270143789404894258539990999112921713853353624423017158743530886996544262882478271521119467812704370688 / 65134729714436885436168002936626505274493455112928327538888490982573786624726691153873697518277375333357875 : ℝ) : ℝ) / (1 - r) + (5 / 12 : ℝ) * r / (1 - r) ^ 2) ≤ 926141 / 500000 := by
    rw [hrdef]; norm_num
  have e4 : H_odd 4 * r ^ 4 = (91072 / 45045 : ℝ) * r ^ 4 := by rw [hH4]
  have e5 : H_odd 5 * r ^ 5 = (10686452707072 / 4512611027925 : ℝ) * r ^ 5 := by rw [hH5]
  have e6 : H_odd 6 * r ^ 6 = (50147388794069321227488256 / 18472920064106597929865025 : ℝ) * r ^ 6 := by rw [hH6]
  have e7 : H_odd 7 * r ^ 7 = (13885373660242348542280932311444486544456371164196864 / 4535922585257272954960512637377797738634127951103625 : ℝ) * r ^ 7 := by rw [hH7]
  have key := add_le_add h4 (add_le_add h5 (add_le_add h6 (add_le_add h7 (hpad.trans htail))))
  refine key.trans (le_trans (le_of_eq ?_) hnum)
  rw [e4, e5, e6, e7]; ring

theorem badDropE_mono {i d d' g : Nat} (h : d ≤ d') : BadDropE i d g ⊆ BadDropE i d' g := by
  intro x hx
  unfold BadDropE BadDrop at *
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨⟨hx.1.1, (Nat.pow_le_pow_right (by decide) (by omega)).trans hx.1.2⟩, hx.2⟩

theorem evalBadDropStepB1_sound (u : Bool) (i d t g : Nat) (hi2 : 2 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) (hd1 : 1 ≤ d)
    (hg : 2 * min d (i / 2) + g ≤ i) (hg2 : g + 2 ≤ i) :
    ((BadDropE i d g).card : ℝ) ≤ (if u then evalBadDropStepU1 i d g else evalBadDropStepT1 i d t g).toReal * (2 : ℝ) ^ 256 := by
  have hb := badDrop_step_bound_w11 u i d t g hi2 hd hd1 hg hg2 (fun _ => true)
  simp only [↓reduceIte] at hb
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hslo : (141421356 / 100000000 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (141421356 / 100000000 : ℝ) = Real.sqrt ((141421356 / 100000000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hshi : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [show (14143 / 10000 : ℝ) = Real.sqrt ((14143 / 10000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hmu0 : 0 < muG := by unfold muG; norm_num
  set fac : ℝ := d1Fac u t with hfac
  have hfac0 : 0 ≤ fac := d1Fac_nonneg u t
  set s : ℝ := Real.sqrt 2 with hsdef
  set XX : ℝ := (2 : ℝ) ^ d * s ^ d with hXX
  have hmu12 : (1 / 2 : ℝ) ≤ muG := by unfold muG; norm_num
  set P : ℝ := phM muG (2 * d + 1) (i - 2 - g) with hP
  have hP0 : 0 ≤ P := by rw [hP]; exact phM_nonneg hmu0.le _ _
  set A : ℝ := fac * XX * P / (2 : ℝ) ^ g with hA
  have hA0 : 0 ≤ A := by rw [hA, hXX]; positivity
  have hr1 : phM muG (2 * d) (i - 1 - g) ≤ muG * P := by
    rw [hP, show i - 1 - g = (i - 2 - g) + 1 by omega, ← phM_succ]
    exact phM_mono hmu12 (by omega) _
  have hr2 : phM muG (2 * d) (i - 2 - g) ≤ P := by rw [hP]; exact phM_mono hmu12 (by omega) _
  have hc0 : 0 ≤ fac * XX * psiG 2 1 / (2 : ℝ) ^ g := by
    have := psiG_nonneg (C := 2) (D := 1) (by norm_num) (by norm_num); rw [hXX]; positivity
  have e01 : fac * XX * psiG 2 1 * phM muG (2 * d) (i - 1 - g) / (2 : ℝ) ^ g + fac * XX * psiG 2 1 * phM muG (2 * d) (i - 2 - g) / (2 : ℝ) ^ g
      ≤ A * (psiG 2 1 * (1 + muG)) := by
    have key : A * (psiG 2 1 * (1 + muG)) = fac * XX * psiG 2 1 / (2 : ℝ) ^ g * (muG * P) + fac * XX * psiG 2 1 / (2 : ℝ) ^ g * P := by
      rw [hA]; ring
    rw [key]
    calc fac * XX * psiG 2 1 * phM muG (2 * d) (i - 1 - g) / (2 : ℝ) ^ g + fac * XX * psiG 2 1 * phM muG (2 * d) (i - 2 - g) / (2 : ℝ) ^ g
        = fac * XX * psiG 2 1 / (2 : ℝ) ^ g * phM muG (2 * d) (i - 1 - g) + fac * XX * psiG 2 1 / (2 : ℝ) ^ g * phM muG (2 * d) (i - 2 - g) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hr1 hc0) (mul_le_mul_of_nonneg_left hr2 hc0)
  have hopt2 : (if 2 ≤ min d (i / 2) then fac * XX * (238561091 / 1000000000 : ℝ) * phM muG (2 * d - 1) (i - 4 - g) / (2 : ℝ) ^ g else 0) ≤
      A * ((238561091 / 1000000000 : ℝ) / muG ^ 2) := by
    split_ifs with hk
    · have hp : P = muG ^ 2 * phM muG (2 * d - 1) (i - 4 - g) := by
        rw [hP, phM_shift muG _ _ 2 (by omega) (by omega),
          show 2 * d + 1 - 2 = 2 * d - 1 by omega, show i - 2 - g - 2 = i - 4 - g by omega]
      rw [hA, hp]; apply le_of_eq; field_simp; try ring
    · positivity
  have hopt3 : (if 3 ≤ min d (i / 2) then fac * XX * (87681901 / 1000000000 : ℝ) * phM muG (2 * d - 2) (i - 6 - g) / (2 : ℝ) ^ g else 0) ≤
      A * (2 * (87681901 / 1000000000 : ℝ) / muG ^ 3) := by
    split_ifs with hk
    · have hp : P = muG ^ 4 * phM muG (2 * d - 3) (i - 6 - g) := by
        rw [hP, phM_shift muG _ _ 4 (by omega) (by omega),
          show 2 * d + 1 - 4 = 2 * d - 3 by omega, show i - 2 - g - 4 = i - 6 - g by omega]
      have hle := phM_le_succ hmu12 (2 * d - 3) (i - 6 - g)
      rw [show 2 * d - 3 + 1 = 2 * d - 2 by omega] at hle
      have hc : 0 ≤ fac * XX * (87681901 / 1000000000 : ℝ) / (2 : ℝ) ^ g := by rw [hXX]; positivity
      calc fac * XX * (87681901 / 1000000000 : ℝ) * phM muG (2 * d - 2) (i - 6 - g) / (2 : ℝ) ^ g
          = fac * XX * (87681901 / 1000000000 : ℝ) / (2 : ℝ) ^ g * phM muG (2 * d - 2) (i - 6 - g) := by ring
        _ ≤ fac * XX * (87681901 / 1000000000 : ℝ) / (2 : ℝ) ^ g * (2 * muG * phM muG (2 * d - 3) (i - 6 - g)) :=
            mul_le_mul_of_nonneg_left hle hc
        _ = A * (2 * (87681901 / 1000000000 : ℝ) / muG ^ 3) := by rw [hA, hp]; field_simp; try ring
    · positivity
  set r : ℝ := 1 / (4 * s * muG ^ 2) with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrr : r ≤ 679383 / 1000000 := by
    rw [hr, div_le_iff₀ (by positivity)]; unfold muG; nlinarith [hslo]
  have hpos_le : (∑ k0 ∈ Finset.Icc 4 (min d (i / 2)),
      (2 * fac) * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * s ^ (d + 1 - k0)) * psiG 1 1 *
        phM muG (2 * (d + 1 - k0) + 1) (i - 2 * k0 - g) / (2 : ℝ) ^ g) ≤
      A * (4 * s * muG ^ 2 * psiG 1 1 * (926141 / 500000)) := by
    have hfactor : ∀ k0 ∈ Finset.Icc 4 (min d (i / 2)),
        (2 * fac) * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * s ^ (d + 1 - k0)) * psiG 1 1 *
          phM muG (2 * (d + 1 - k0) + 1) (i - 2 * k0 - g) / (2 : ℝ) ^ g =
        (A * (4 * s * muG ^ 2 * psiG 1 1)) * (H_odd k0 * r ^ k0) := by
      intro k0 hk0
      have hkd : k0 ≤ d := (Finset.mem_Icc.mp hk0).2.trans (min_le_left _ _)
      have hk4 : 4 ≤ k0 := (Finset.mem_Icc.mp hk0).1
      have h2k : 2 * k0 + g ≤ i := by have := (Finset.mem_Icc.mp hk0).2; omega
      have e2 : (2 : ℝ) ^ (d + 1 - k0) = (2 : ℝ) ^ d * 2 / (2 : ℝ) ^ k0 := by
        rw [pow_sub₀ _ (by norm_num) (by omega), pow_succ]; ring
      have es : s ^ (d + 1 - k0) = s ^ d * s / s ^ k0 := by
        rw [pow_sub₀ _ hs0.ne' (by omega), pow_succ]; ring
      have em : P = phM muG (2 * (d + 1 - k0) + 1) (i - 2 * k0 - g) * (muG ^ 2) ^ k0 / muG ^ 2 := by
        rw [hP, phM_shift muG _ _ (2 * k0 - 2) (by omega) (by omega),
          show 2 * d + 1 - (2 * k0 - 2) = 2 * (d + 1 - k0) + 1 by omega,
          show i - 2 - g - (2 * k0 - 2) = i - 2 * k0 - g by omega]
        have hpw : (muG ^ 2) ^ k0 = muG ^ (2 * k0 - 2) * muG ^ 2 := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [hpw]; field_simp; try ring
      have er : r ^ k0 = 1 / ((2 : ℝ) ^ k0 * (2 : ℝ) ^ k0 * s ^ k0 * (muG ^ 2) ^ k0) := by
        rw [hr, div_pow, one_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow, mul_pow]
      rw [e2, es, hA, hXX, em, er]; field_simp; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have hnn : 0 ≤ A * (4 * s * muG ^ 2 * psiG 1 1) := by
      have := psiG_nonneg (C := 1) (D := 1) (by norm_num) (by norm_num); positivity
    exact (mul_le_mul_of_nonneg_left (sum_H_odd_tailG_le r hr0 hrr _) hnn).trans_eq (by ring)
  have hbase : psiG 2 1 * (1 + muG) + (238561091 / 1000000000 : ℝ) / muG ^ 2 + 2 * (87681901 / 1000000000 : ℝ) / muG ^ 3 +
      4 * s * muG ^ 2 * psiG 1 1 * (926141 / 500000) ≤ d_dropBaseG.toReal := by
    have hf1 := psiG_11_le; have hf2 := psiG_21_le
    have hp11 := psiG_nonneg (C := 1) (D := 1) (by norm_num) (by norm_num)
    have h4 : 4 * s * muG ^ 2 * psiG 1 1 * (926141 / 500000) ≤ 4 * (14143 / 10000) * muG ^ 2 * (1862847147 / 1000000000 : ℝ) * (926141 / 500000) := by
      have : 0 ≤ muG ^ 2 := by positivity
      have h1 : s * psiG 1 1 ≤ (14143 / 10000) * (1862847147 / 1000000000 : ℝ) := mul_le_mul hshi hf1 hp11 (by norm_num)
      nlinarith
    unfold d_dropBaseG DyadicHi.toReal; unfold muG at h4 ⊢; norm_num at h4 hf2 ⊢; linarith
  have hsplitA : A * (psiG 2 1 * (1 + muG) + (238561091 / 1000000000 : ℝ) / muG ^ 2 + 2 * (87681901 / 1000000000 : ℝ) / muG ^ 3 +
      4 * s * muG ^ 2 * psiG 1 1 * (926141 / 500000)) =
      A * (psiG 2 1 * (1 + muG)) + A * ((238561091 / 1000000000 : ℝ) / muG ^ 2) + A * (2 * (87681901 / 1000000000 : ℝ) / muG ^ 3) +
      A * (4 * s * muG ^ 2 * psiG 1 1 * (926141 / 500000)) := by ring
  have hAb := mul_le_mul_of_nonneg_left hbase hA0
  have hph : s ^ d ≤ (d_powHalfHi d).toReal := (sqrt_two_pow_le_powHalfHi d).trans (d_powHalfHi_sound d)
  have hmuD : muG ≤ d_muG.toReal := by unfold muG d_muG DyadicHi.toReal; norm_num
  have hp : muG ^ (min (i - 2 - g) (2 * d + 1)) ≤ (d_muG.pow (min (i - 2 - g) (2 * d + 1))).toReal :=
    (pow_le_pow_left₀ hmu0.le hmuD _).trans (DyadicHi.pow_sound _ _ (by omega))
  have hrewA : A * d_dropBaseG.toReal = (d_dropBaseG.toReal * fac * s ^ d * muG ^ (min (i - 2 - g) (2 * d + 1))) *
      (2 : ℝ) ^ ((d : Int) - (g : Int) - ((i - 2 - g - min (i - 2 - g) (2 * d + 1) : Nat) : Int)) := by
    rw [hA, hXX, hP]; unfold phM
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
      zpow_natCast, one_div_pow]
    field_simp; try ring
  have htail : (if d < i / 2 then 1 / (2 : ℝ) ^ (i - d) else 1 / (2 : ℝ) ^ (i / 2 + 1)) ≤
      (DyadicHi.one.shift (-(if d < i / 2 then ((i - d : Nat) : Int) else ((i / 2 + 1 : Nat) : Int)))).toReal := by
    have := DyadicHi.shift_sound DyadicHi.one (-(if d < i / 2 then ((i - d : Nat) : Int) else ((i / 2 + 1 : Nat) : Int)))
    simp only [DyadicHi.toReal_one, one_mul, zpow_neg] at this
    split_ifs at this ⊢ <;> simpa only [zpow_natCast, one_div] using this
  have hd1_le :
      fac * XX * psiG 2 1 * phM muG (2 * d) (i - 1 - g) / (2 : ℝ) ^ g +
      fac * XX * psiG 2 1 * phM muG (2 * d) (i - 2 - g) / (2 : ℝ) ^ g +
      (if 2 ≤ min d (i / 2) then fac * XX * (238561091 / 1000000000 : ℝ) * phM muG (2 * d - 1) (i - 4 - g) / (2 : ℝ) ^ g else 0) +
      (if 3 ≤ min d (i / 2) then fac * XX * (87681901 / 1000000000 : ℝ) * phM muG (2 * d - 2) (i - 6 - g) / (2 : ℝ) ^ g else 0) +
      (∑ k0 ∈ Finset.Icc 4 (min d (i / 2)),
        (2 * fac) * H_odd k0 / (2 : ℝ) ^ k0 * ((2 : ℝ) ^ (d + 1 - k0) * s ^ (d + 1 - k0)) * psiG 1 1 *
          phM muG (2 * (d + 1 - k0) + 1) (i - 2 * k0 - g) / (2 : ℝ) ^ g) ≤ A * d_dropBaseG.toReal := by
    linarith
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hX : fac = (⟨2 ^ t + 1, -(t : Int)⟩ : DyadicHi).toReal := by
      rw [hfac]; unfold d1Fac DyadicHi.toReal; simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast; rw [zpow_neg, zpow_natCast]; field_simp
    have hc : d_dropBaseG.toReal * fac ≤ (d_dropBaseG.mul ⟨2 ^ t + 1, -(t : Int)⟩).toReal := by
      rw [hX]; exact DyadicHi.mul_sound _ _
    have h1 := (mul_le_mul hc hph (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hdy : A * d_dropBaseG.toReal ≤ ((((d_dropBaseG.mul ⟨2 ^ t + 1, -(t : Int)⟩).mul (d_powHalfHi d)).mul
        (d_muG.pow (min (i - 2 - g) (2 * d + 1)))).shift ((d : Int) - (g : Int) - ((i - 2 - g - min (i - 2 - g) (2 * d + 1) : Nat) : Int))).toReal := by
      rw [hrewA]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hd2 : d2Fac false i d t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (7279 / 2590 : ℝ)) ≤
        (if i + d + t ≤ 255 then DyadicHi.zero else (DyadicHi.ofRat 7279 2590).shift ((2 * d : Int) - 256 + (t : Int))).toReal := by
      unfold d2Fac; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp [DyadicHi.toReal_zero]
      · have hn := DyadicHi.ofRat_sound 7279 2590 (by norm_num)
        have hrew : (2 : ℝ) ^ t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (7279 / 2590 : ℝ)) =
            (((7279 : Nat) : ℝ) / ((2590 : Nat) : ℝ)) * (2 : ℝ) ^ ((2 * d : Int) - 256 + (t : Int)) := by
          have he : ((2 * d : Int) - 256 + (t : Int)) = ((2 * d + t : Nat) : Int) - ((256 : Nat) : Int) := by push_cast; omega
          rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; push_cast; field_simp; ring
        rw [hrew]; exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hsum : _ ≤ (evalBadDropStepT1 i d t g).toReal :=
      (add_le_add ((add_le_add (hd1_le.trans hdy) htail).trans (DyadicHi.add_sound _ _)) hd2).trans (DyadicHi.add_sound _ _)
    exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))
  · simp only [↓reduceIte]
    have hfac1 : fac = 1 := by rw [hfac]; unfold d1Fac; simp
    have h1 : d_dropBaseG.toReal * fac * s ^ d ≤ (d_dropBaseG.mul (d_powHalfHi d)).toReal := by
      rw [hfac1, mul_one]
      exact (mul_le_mul_of_nonneg_left hph (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hdy : A * d_dropBaseG.toReal ≤ (((d_dropBaseG.mul (d_powHalfHi d)).mul
        (d_muG.pow (min (i - 2 - g) (2 * d + 1)))).shift ((d : Int) - (g : Int) - ((i - 2 - g - min (i - 2 - g) (2 * d + 1) : Nat) : Int))).toReal := by
      rw [hrewA]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hd2 : d2Fac true i d t * ((2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (7279 / 2590 : ℝ)) ≤
        ((DyadicHi.ofRat 7279 2590).shift ((2 * d : Int) - 256)).toReal := by
      unfold d2Fac; simp only [↓reduceIte, one_mul]
      have hn := DyadicHi.ofRat_sound 7279 2590 (by norm_num)
      have hrew : (2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ 256 * (7279 / 2590 : ℝ) =
          (((7279 : Nat) : ℝ) / ((2590 : Nat) : ℝ)) * (2 : ℝ) ^ ((2 * d : Int) - 256) := by
        have he : ((2 * d : Int) - 256) = ((2 * d : Nat) : Int) - ((256 : Nat) : Int) := by push_cast; omega
        rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; push_cast; field_simp
      rw [hrew]; exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans (DyadicHi.shift_sound _ _)
    have hsum : _ ≤ (evalBadDropStepU1 i d g).toReal :=
      (add_le_add ((add_le_add (hd1_le.trans hdy) htail).trans (DyadicHi.add_sound _ _)) hd2).trans (DyadicHi.add_sound _ _)
    exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem evalBadDropStepT1_sound (i d t g : Nat) (hi2 : 2 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) (hd1 : 1 ≤ d)
    (hg : 2 * min d (i / 2) + g ≤ i) (hg2 : g + 2 ≤ i) :
    ((BadDropE i d g).card : ℝ) ≤ (evalBadDropStepT1 i d t g).toReal * (2 : ℝ) ^ 256 := by
  simpa using evalBadDropStepB1_sound false i d t g hi2 hi_lt hd hd1 hg hg2

theorem evalBadDropStepU1_sound (i d g : Nat) (hi2 : 2 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) (hd1 : 1 ≤ d)
    (hg : 2 * min d (i / 2) + g ≤ i) (hg2 : g + 2 ≤ i) :
    ((BadDropE i d g).card : ℝ) ≤ (evalBadDropStepU1 i d g).toReal * (2 : ℝ) ^ 256 := by
  simpa using evalBadDropStepB1_sound true i d 0 g hi2 hi_lt hd hd1 hg hg2

theorem evalBadDropStep_sound (S : Nat) (pw : Nat → Nat) (i d : Nat) (hi2 : 2 ≤ i) (hi_lt : i < 4096)
    (hd : d ≤ 255) :
    ((BadDropE i d (dropGap S pw i d)).card : ℝ) ≤ (evalBadDropStep S pw i d).toReal * (2 : ℝ) ^ 256 := by
  have hspec := dropGap_spec S pw i d
  have hg : 2 * min d (i / 2) + dropGap S pw i d ≤ i ∧ dropGap S pw i d + 2 ≤ i := by
    rcases hspec with h0 | h
    · rw [h0]; omega
    · exact ⟨h.2.2.2.1, h.2.1⟩
  have hsub := badDropE_mono (i := i) (g := dropGap S pw i d) (le_max_left d 1)
  have hc : ((BadDropE i d (dropGap S pw i d)).card : ℝ) ≤ ((BadDropE i (max d 1) (dropGap S pw i d)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  unfold evalBadDropStep; dsimp only
  split_ifs
  · exact hc.trans (evalBadDropStepU1_sound i (max d 1) _ hi2 hi_lt (by omega) (by omega) (by omega) hg.2)
  · exact hc.trans (evalBadDropStepT1_sound i (max d 1) _ _ hi2 hi_lt (by omega) (by omega) (by omega) hg.2)
  · exact hc.trans (evalBadDropStepU1_sound i (max d 1) _ hi2 hi_lt (by omega) (by omega) (by omega) hg.2)

end
end ShorECDLP.Entrant.SkywalkTail485
