import ShorECDLP.Submission.«2607_13816».Challenge.O3bParseval

/-!
# B1.10b, part 6, and B1.10c: O3b against A3's exact walk, split by the infinity flag

On each output `o` the O3b branch state and A3's are A3's kernel applied to the end states of two walks
(`o3bBranchState_kernel`, `a3BranchState_kernel`): B1's basis walk `o3bEnd` and A3's exact walk `a3End`.

- **The flag (B1.10c).** The first window writes the point at infinity exactly on the O rows (`O3bORow`), with the
  infinity bit on wire 838 (`pointWrite_838`). No B1 window changes wire 838 on a ready state (`b1_windowStep_838`,
  from `b1WindowState_frame`). So the O3b branch state splits into a part on the words outside the O rows and a part
  on the O rows, with disjoint supports (`o3bEnd_838`), and its mass is at least that of the first part.
- **Agreement.** Off the exceptional event (`O3bBad`), B1's walk is A3's exact walk (`o3bEnd_eq_a3End`, from
  `b1_window_assigned_clear` at every step).
- **The bound** (`o3bEntry_accepted_ge`). With R22's Young inequality and Parseval for A3's kernel
  (`a3KernelState_parseval`), O3b's accepted mass is at least
  `(1 − t)·Σ_o [accept o]·‖G_o‖² − (1/t − 1)·2·2^-480·#{non-O-row bad words}`, where `G_o` is A3's exact branch state
  restricted to the words outside the O rows.
- **A3's exact law, split** (`a3Exact_total`, `a3Exact_split`, `a3Exact_ORow_mass`, `a3Entry_accepted_kernel`): the
  restricted and the O-row parts of A3's exact state are orthogonal in sum, their total is 1, the O-row part has mass
  `2^-480·#{O-row words}`, and A3's accepted mass is `Σ_o [accept o]·‖E_o‖²`. B1.10e's punctured bound takes these as
  its hypotheses.

The end states use canonical window lists (`o3bLeftWins`, `o3bRightWins`): a walk reads only the windows of a path,
not its outputs (`o3bInputEndState_fst`, `a3InputEnd_fst`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local instance low] Classical.propDecidable

attribute [local irreducible] fourierOutcomes

/-! ## States with disjoint supports -/

theorem o3b_inner_eq_zero_of_disjoint (ψ φ : State) (h : ∀ s, ψ s ≠ 0 → φ s = 0) : Quantum.inner ψ φ = 0 := by
  unfold Quantum.inner
  simp only [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [h s (Finsupp.mem_support_iff.mp hs), mul_zero]

/-- Two states with disjoint supports: the squared norm of the sum is the sum of the squared norms. -/
theorem o3b_normSq_add_of_disjoint (ψ φ : State) (h : ∀ s, ψ s ≠ 0 → φ s = 0) :
    normSq (ψ + φ) = normSq ψ + normSq φ := by
  have h1 := o3b_inner_eq_zero_of_disjoint ψ φ h
  have h2 : Quantum.inner φ ψ = 0 := o3b_inner_eq_zero_of_disjoint φ ψ (fun s hs => by
    by_contra hne
    exact hs (h s hne))
  unfold normSq
  rw [inner_add_left, inner_add_right, inner_add_right, h1, h2]
  simp

theorem o3b_supported_smul (V : BasisState → Prop) (c : ℂ) (ψ : State) (h : SupportedOn V ψ) :
    SupportedOn V (c • ψ) := by
  intro s hs
  apply h s
  intro h0
  exact hs (by simp [h0])

theorem o3b_supported_sum {A : Type} (V : BasisState → Prop) (xs : List A) (f : A → State)
    (hf : ∀ x ∈ xs, SupportedOn V (f x)) : SupportedOn V (xs.map f).sum := by
  induction xs with
  | nil => exact supportedOn_zero V
  | cons x xs ih =>
    intro s hs
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply] at hs
    by_cases hx : f x s = 0
    · rw [hx, zero_add] at hs
      exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) s hs
    · exact hf x List.mem_cons_self s hx

/-! ## Linearity of the kernel state -/

theorem a3KernelState_add (bl br : List Bool) (lp : List (A3AddWindow × List Bool)) (rp : List (Fin 13 × List Bool))
    (v w : List Bool → List (List Bool) → List (List Bool) → State) :
    a3KernelState bl br lp rp (fun a b c => v a b c + w a b c) =
      a3KernelState bl br lp rp v + a3KernelState bl br lp rp w := by
  rw [a3KernelState_flat, a3KernelState_flat, a3KernelState_flat, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [smul_add]

theorem a3KernelState_sub (bl br : List Bool) (lp : List (A3AddWindow × List Bool)) (rp : List (Fin 13 × List Bool))
    (v w : List Bool → List (List Bool) → List (List Bool) → State) :
    a3KernelState bl br lp rp (fun a b c => v a b c - w a b c) =
      a3KernelState bl br lp rp v - a3KernelState bl br lp rp w := by
  rw [eq_sub_iff_add_eq, ← a3KernelState_add]
  simp only [sub_add_cancel]

theorem a3KernelState_supported (V : BasisState → Prop) (bl br : List Bool) (lp : List (A3AddWindow × List Bool))
    (rp : List (Fin 13 × List Bool)) (v : List Bool → List (List Bool) → List (List Bool) → State)
    (hv : ∀ a b c, SupportedOn V (v a b c)) : SupportedOn V (a3KernelState bl br lp rp v) := by
  rw [a3KernelState_flat]
  exact o3b_supported_sum V _ _ (fun x _ => o3b_supported_smul V _ _ (hv _ _ _))

/-! ## Walks read only the windows of a path -/

theorem o3bInputEndState_fst {ι : Type} (step : ι → List Bool → BasisState → BasisState) :
    ∀ (windows windows' : List (ι × List Bool)), windows.map Prod.fst = windows'.map Prod.fst →
      ∀ (inputs : List (List Bool)) (s : BasisState),
        o3bInputEndState step windows inputs s = o3bInputEndState step windows' inputs s
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (w, a) :: windows, (w', a') :: windows', h, inputs, s => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hw, h⟩ := h
    subst hw
    cases inputs with
    | nil => rfl
    | cons input inputs =>
      simp only [o3bInputEndState]
      exact o3bInputEndState_fst step windows windows' h inputs _

theorem a3InputEnd_fst {ι : Type} (digit : ι → Nat → Point) :
    ∀ (windows windows' : List (ι × List Bool)), windows.map Prod.fst = windows'.map Prod.fst →
      ∀ (inputs : List (List Bool)) (P : Point), a3InputEnd digit windows inputs P = a3InputEnd digit windows' inputs P
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (w, a) :: windows, (w', a') :: windows', h, inputs, P => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hw, h⟩ := h
    subst hw
    cases inputs with
    | nil => rfl
    | cons input inputs =>
      simp only [a3InputEnd]
      exact a3InputEnd_fst digit windows windows' h inputs _

/-- The canonical left windows (A3's order), with empty outputs. -/
def o3bLeftWins : List (A3AddWindow × List Bool) := a3LeftAdditionOrder.map (fun W => (W, []))

/-- The canonical right windows (`k = 0, …, 12`), with empty outputs. -/
def o3bRightWins : List (Fin 13 × List Bool) := (List.finRange 13).map (fun k => (k, []))

theorem o3b_map_fst_pairs {α β : Type} (l : List α) (b : β) : (l.map (fun a => (a, b))).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]

theorem o3bLeftWins_fst (lp : List (A3AddWindow × List Bool)) (h : lp ∈ outputPaths a3LeftAdditionOrder) :
    lp.map Prod.fst = o3bLeftWins.map Prod.fst := by
  rw [(outputPaths_fst _ lp h).1, o3bLeftWins, o3b_map_fst_pairs]

theorem o3bRightWins_fst (rp : List (Fin 13 × List Bool)) (h : rp ∈ outputPaths (List.finRange 13)) :
    rp.map Prod.fst = o3bRightWins.map Prod.fst := by
  rw [(outputPaths_fst _ rp h).1, o3bRightWins, o3b_map_fst_pairs]

/-! ## The two end states -/

/-- The end state of O3b's walk: A3's first load, then B1's 16 left and 13 right windows. -/
def o3bEnd (Q : Point) (input : List Bool) (iL iR : List (List Bool)) : BasisState :=
  o3bInputEndState (o3bRightStep Q) o3bRightWins iR
    (o3bInputEndState (o3bLeftStep Q) o3bLeftWins iL (pointWrite (a3FirstTable Q (boolWordToNat input)) a3BaseState))

/-- The end state of A3's exact walk. -/
def a3End (Q : Point) (input : List Bool) (iL iR : List (List Bool)) : BasisState :=
  pointWrite (a3InputEnd (a3RightDigit Q) o3bRightWins iR
    (a3InputEnd (a3LeftDigit Q) o3bLeftWins iL (a3FirstTable Q (boolWordToNat input)))) a3BaseState

/-- O3b's branch state is A3's kernel applied to the end states of B1's walk. -/
theorem o3bBranchState_kernel (Q : Point) (bl br : List Bool) (lp : List (A3AddWindow × List Bool))
    (rp : List (Fin 13 × List Bool)) (hlp : lp ∈ outputPaths a3LeftAdditionOrder)
    (hrp : rp ∈ outputPaths (List.finRange 13)) :
    o3bBranchState Q bl br lp rp = a3KernelState bl br lp rp (fun input iL iR => ket (o3bEnd Q input iL iR)) := by
  rw [o3bBranchState_sum]
  unfold a3KernelState o3bEnd
  simp only [o3bInputEndState_fst (o3bLeftStep Q) lp o3bLeftWins (o3bLeftWins_fst lp hlp),
    o3bInputEndState_fst (o3bRightStep Q) rp o3bRightWins (o3bRightWins_fst rp hrp)]

/-- A3's branch state is A3's kernel applied to the end states of the exact walk. -/
theorem a3BranchState_kernel (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (bl br : List Bool)
    (lp : List (A3AddWindow × List Bool)) (rp : List (Fin 13 × List Bool))
    (hlp : lp ∈ outputPaths a3LeftAdditionOrder) (hrp : rp ∈ outputPaths (List.finRange 13)) :
    a3BranchState Q bl br lp rp = a3KernelState bl br lp rp (fun input iL iR => ket (a3End Q input iL iR)) := by
  have hl : ∀ p ∈ lp, p.1 ∈ a3LeftAdditionOrder := by
    intro p hp
    rw [← (outputPaths_fst _ lp hlp).1]
    exact List.mem_map_of_mem hp
  have hr : ∀ p ∈ rp, p.1 ∈ List.finRange 13 := fun p _ => List.mem_finRange _
  rw [a3BranchState_sum Q hQ hn bl br lp rp hl hr]
  unfold a3KernelState a3End
  simp only [a3InputEnd_fst (a3LeftDigit Q) lp o3bLeftWins (o3bLeftWins_fst lp hlp),
    a3InputEnd_fst (a3RightDigit Q) rp o3bRightWins (o3bRightWins_fst rp hrp)]

/-! ## The infinity flag (B1.10c) -/

/-- The O rows of `Q`: the first digits whose load is the point at infinity. -/
def O3bORow (Q : Point) (input : List Bool) : Prop := a3FirstTable Q (boolWordToNat input) = 0

theorem pointStateCoordinates_fst (s : BasisState) : (pointStateCoordinates s).1 = s 838 := rfl

theorem pointWrite_838 (P : Point) (s : BasisState) : pointWrite P s 838 = (fig14PointEncoding P).1 :=
  (pointStateCoordinates_fst (pointWrite P s)).symm.trans (congrArg Prod.fst (pointWrite_coordinates P s))

theorem fig14PointEncoding_fst_iff (P : Point) : (fig14PointEncoding P).1 = true ↔ P = 0 := by
  cases P with
  | zero => simp [fig14PointEncoding]; rfl
  | some h => simp [fig14PointEncoding]

theorem o3b_838_not_x : (838 : Wire) ∉ List.range' 263 256 := by simp [List.mem_range'_1]
theorem o3b_838_not_y : (838 : Wire) ∉ List.range' 580 256 := by simp [List.mem_range'_1]
theorem o3b_838_not_bank : (838 : Wire) ∉ streamAddress := by decide +kernel

/-- A B1 window step leaves the infinity bit on wire 838 unchanged on a ready state. -/
theorem b1_windowStep_838 (Q' : Point) (w : OddWindow) (input : List Bool) (s : BasisState)
    (hs : BatchedPointReady s) : windowStep (b1WindowState Q') w input s 838 = s 838 := by
  unfold windowStep
  rw [fourierClear_frame _ _ 838 (by simpa only [List.mem_reverse] using o3b_838_not_bank),
    b1WindowState_frame Q' w _ (bankStable_phaseWord batchedPointReady_bankStable input s hs) 838
      o3b_838_not_x o3b_838_not_y,
    phaseWordState_frame _ _ _ 838 o3b_838_not_bank]

theorem o3bInputEndState_838 {ι : Type} (step : ι → List Bool → BasisState → BasisState)
    (ws : List ι) (hv : StepsValid step BatchedPointReady ws)
    (h838 : ∀ w ∈ ws, ∀ input s, BatchedPointReady s → step w input s 838 = s 838) :
    ∀ (windows : List (ι × List Bool)), (∀ p ∈ windows, p.1 ∈ ws) →
      ∀ (inputs : List (List Bool)) (s : BasisState), BatchedPointReady s →
        o3bInputEndState step windows inputs s 838 = s 838
  | [], _, inputs, s, _ => by cases inputs <;> rfl
  | (w, a) :: windows, hw, inputs, s, hs => by
    cases inputs with
    | nil => rfl
    | cons input inputs =>
      have hw0 : w ∈ ws := hw (w, a) List.mem_cons_self
      simp only [o3bInputEndState]
      rw [o3bInputEndState_838 step ws hv h838 windows (fun p hp => hw p (List.mem_cons_of_mem _ hp)) inputs _
        (hv w hw0 input s hs).1, h838 w hw0 input s hs]

/-- Wire 838 of O3b's end state is the first load's infinity bit: true exactly on the O rows. -/
theorem o3bEnd_838 (Q : Point) (input : List Bool) (iL iR : List (List Bool)) :
    o3bEnd Q input iL iR 838 = true ↔ O3bORow Q input := by
  have h0 := o3b_pointWrite_base (a3FirstTable Q (boolWordToNat input))
  have hL := o3bInputEndState_838 (o3bLeftStep Q) (o3bLeftWins.map Prod.fst) (o3bLeft_stepsValid Q _)
    (fun W _ input s hs => b1_windowStep_838 (W.key Q) W.template input s hs) o3bLeftWins
    (fun p hp => List.mem_map_of_mem hp) iL _ h0.1
  have hv := o3bInputEndState_valid (o3bLeftStep Q) BatchedPointReady (o3bLeftWins.map Prod.fst)
    (o3bLeft_stepsValid Q _) o3bLeftWins (fun p hp => List.mem_map_of_mem hp) iL _ h0.1 h0.2
  have hR := o3bInputEndState_838 (o3bRightStep Q) (o3bRightWins.map Prod.fst) (o3bRight_stepsValid Q _)
    (fun k _ input s hs => b1_windowStep_838 Q (a3RightTemplate k) input s hs) o3bRightWins
    (fun p hp => List.mem_map_of_mem hp) iR _ hv.1
  unfold o3bEnd
  rw [hR, hL, pointWrite_838, fig14PointEncoding_fst_iff]
  rfl

/-! ## Agreement off the exceptional event -/

/-- The exact walk along given bank inputs meets an exceptional point of its next addend. -/
def a3WalkBad {ι : Type} (digit : ι → Nat → Point) :
    List (ι × List Bool) → List (List Bool) → Point → Prop
  | (w, _) :: windows, input :: inputs, P =>
      P ∈ fig14ExceptionalPoints (digit w (boolWordToNat input)) ∨
        a3WalkBad digit windows inputs (P + digit w (boolWordToNat input))
  | _, _, _ => False

theorem o3bInputEndState_point {ι : Type} (step : ι → List Bool → BasisState → BasisState)
    (digit : ι → Nat → Point) (s : BasisState) (ws : List ι)
    (hstep : ∀ w ∈ ws, ∀ (input : List Bool) (P : Point), input.length = 16 →
      P ∉ fig14ExceptionalPoints (digit w (boolWordToNat input)) →
        step w input (pointWrite P s) = pointWrite (P + digit w (boolWordToNat input)) s) :
    ∀ (windows : List (ι × List Bool)), (∀ p ∈ windows, p.1 ∈ ws) →
      ∀ (inputs : List (List Bool)), (∀ x ∈ inputs, x.length = 16) → ∀ (P : Point),
        ¬ a3WalkBad digit windows inputs P →
          o3bInputEndState step windows inputs (pointWrite P s) = pointWrite (a3InputEnd digit windows inputs P) s
  | [], _, inputs, _, P, _ => by cases inputs <;> rfl
  | (w, a) :: windows, hw, inputs, hl, P, hgood => by
    cases inputs with
    | nil => rfl
    | cons input inputs =>
      simp only [a3WalkBad, not_or] at hgood
      have hw0 : w ∈ ws := hw (w, a) List.mem_cons_self
      simp only [o3bInputEndState, a3InputEnd]
      rw [hstep w hw0 input P (hl input List.mem_cons_self) hgood.1]
      exact o3bInputEndState_point step digit s ws hstep windows (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        inputs (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ hgood.2

theorem o3bLeftStep_point (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (W : A3AddWindow) (input : List Bool)
    (P : Point) (hi : input.length = 16) (hout : P ∉ fig14ExceptionalPoints (a3LeftDigit Q W (boolWordToNat input))) :
    o3bLeftStep Q W input (pointWrite P a3BaseState) =
      pointWrite (P + a3LeftDigit Q W (boolWordToNat input)) a3BaseState :=
  b1_window_assigned_clear (W.key Q) (W.key_order Q hQ) (W.key_ne_zero Q hn) W.template P a3BaseState
    a3BaseState_input a3BaseState_clean input hi hout

theorem o3bRightStep_point (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (k : Fin 13) (input : List Bool)
    (P : Point) (hi : input.length = 16) (hout : P ∉ fig14ExceptionalPoints (a3RightDigit Q k (boolWordToNat input))) :
    o3bRightStep Q k input (pointWrite P a3BaseState) =
      pointWrite (P + a3RightDigit Q k (boolWordToNat input)) a3BaseState :=
  b1_window_assigned_clear Q hQ hn (a3RightTemplate k) P a3BaseState a3BaseState_input a3BaseState_clean
    input hi hout

/-- A word is bad when A3's exact walk meets an exceptional point: on the left from the first load, or on the right
from the left end. -/
def O3bBad (Q : Point) (input : List Bool) (iL iR : List (List Bool)) : Prop :=
  a3WalkBad (a3LeftDigit Q) o3bLeftWins iL (a3FirstTable Q (boolWordToNat input)) ∨
    a3WalkBad (a3RightDigit Q) o3bRightWins iR (a3InputEnd (a3LeftDigit Q) o3bLeftWins iL (a3FirstTable Q (boolWordToNat input)))

/-- Off the exceptional event, B1's walk ends where A3's exact walk does. -/
theorem o3bEnd_eq_a3End (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0) (input : List Bool) (iL iR : List (List Bool))
    (hiL : ∀ x ∈ iL, x.length = 16) (hiR : ∀ x ∈ iR, x.length = 16) (hgood : ¬ O3bBad Q input iL iR) :
    o3bEnd Q input iL iR = a3End Q input iL iR := by
  simp only [O3bBad, not_or] at hgood
  unfold o3bEnd a3End
  rw [o3bInputEndState_point (o3bLeftStep Q) (a3LeftDigit Q) a3BaseState (o3bLeftWins.map Prod.fst)
      (fun W _ input P hi hout => o3bLeftStep_point Q hQ hn W input P hi hout) o3bLeftWins
      (fun p hp => List.mem_map_of_mem hp) iL hiL _ hgood.1,
    o3bInputEndState_point (o3bRightStep Q) (a3RightDigit Q) a3BaseState (o3bRightWins.map Prod.fst)
      (fun k _ input P hi hout => o3bRightStep_point Q hQ hn k input P hi hout) o3bRightWins
      (fun p hp => List.mem_map_of_mem hp) iR hiR _ hgood.2]

/-! ## The masks -/

/-- `v` on the words outside the O rows. -/
def o3bOff (Q : Point) (v : List Bool → List (List Bool) → List (List Bool) → State) :
    List Bool → List (List Bool) → List (List Bool) → State :=
  fun input iL iR => if O3bORow Q input then 0 else v input iL iR

/-- `v` on the O rows. -/
def o3bOn (Q : Point) (v : List Bool → List (List Bool) → List (List Bool) → State) :
    List Bool → List (List Bool) → List (List Bool) → State :=
  fun input iL iR => if O3bORow Q input then v input iL iR else 0

theorem o3bOff_add_on (Q : Point) (v : List Bool → List (List Bool) → List (List Bool) → State) :
    (fun input iL iR => o3bOff Q v input iL iR + o3bOn Q v input iL iR) = v := by
  funext input iL iR
  unfold o3bOff o3bOn
  split_ifs <;> simp

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
