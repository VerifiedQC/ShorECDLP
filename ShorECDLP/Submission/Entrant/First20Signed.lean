import ShorECDLP.Submission.Entrant.WideBank8

set_option Elab.async false

/-! ### Consolidated from `Readout3.lean` -/
section
/-! Three neighbouring right words from one 204-bit sample: the centre, `+1`, and `-1`.
Direct specialization of `NeighborReadout` (matching `Readout56` at 1 positive and 1 negative step).
Every gate is a record-controlled Clifford on wires 0 and 1 (`weight4 = 0`, `residue = 0`). -/


namespace ShorECDLP.Entrant.Readout3
open Quantum ShorECDLP.Challenge ShorECDLP.Entrant.RoundedReadout ShorECDLP.Entrant.NeighborReadout
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def suffix3 (n start width : Nat) (bits : Vector (Fin start) width) :
    Straight n start (start + 2 + 8 * width) :=
  let c := initialCursor bits
  let q := c.lift (1 * (2 * width))
  castFinish (by omega)
    ((constantStep n start).append
      ((positiveWords n 1 (start + 2) width c).append
        ((complementStep n q).append
          (negativeWords n 1 (start + 2 + 1 * (2 * width) + 2 * width) width q.next))))

def rightWords3 {start width : Nat} (bits : Vector (Fin start) width) : List (Vector Nat width) :=
  bits.map Fin.val ::
    List.ofFn (fun i : Fin 1 => sumPositions (start + 2 + i.val * (2 * width)) width) ++
    List.ofFn (fun i : Fin 1 => sumPositions
      (start + 2 + 1 * (2 * width) + 2 * width + i.val * (4 * width) + 2 * width) width)


attribute [local irreducible] positiveWords negativeWords incrementStep complementStep







/-- Every nonzero readout branch writes all 3 neighbouring 204-bit residues explicitly. -/
theorem suffix3_branch (n start : Nat) (bits : Vector (Fin start) 204)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (ψ : State) (hψ : SupportedOn CleanReadout ψ) (b : InstrumentBranch)
    (hb : b ∈ ((suffix3 n start 204 bits).instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) :
    b.kraus ψ = ψ ∧
      (∀ i : Fin 1, readWord (List.ofFn history ++ b.history)
        (sumPositions (start + 2 + i.val * 408) 204).toList =
        some ((i.val + 1 + inputValue bits history) % 2^204)) ∧
      (∀ i : Fin 1, readWord (List.ofFn history ++ b.history)
        (sumPositions (start + 2 + 408 + 408 + i.val * 816 + 408) 204).toList =
        some (2^204 - 1 - ((i.val + 1 + (2^204 - 1 - inputValue bits history)) % 2^204))) := by
  unfold suffix3 at hb
  rw [castFinish_instantiate] at hb
  obtain ⟨h₁, a, u, ha, hu, he₁, rfl⟩ := straight_append_branch _ _ read history b hb
  have han : a.kraus ψ ≠ 0 := by
    intro h; apply hn; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hc := constantStep_branch n start read history ψ hψ a ha han
  have hun : u.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hc.1] using hn
  have hcarr := initial_carry bits history h₁ (he₁.trans (by rw [hc.2]))
  have hval := initial_value bits history h₁ a.history he₁
  obtain ⟨h₂, p, v, hp, hv, he₂, rfl⟩ := straight_append_branch _ _ read h₁ u hu
  have hpn : p.kraus ψ ≠ 0 := by
    intro h; apply hun; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hpos := positiveWords_branch n 1 (start + 2) 204 (initialCursor bits)
    read h₁ hcarr ψ hψ p hp hpn
  have hvn : v.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hpos.1] using hun
  let q := (initialCursor bits).lift (1 * (2 * 204))
  have hqc : h₂ q.carry = true := (lift_carry (initialCursor bits) _ h₁ h₂ p.history he₂).trans hcarr
  have hqv : cursorValue q h₂ = inputValue bits history :=
    (lift_value (initialCursor bits) _ h₁ h₂ p.history he₂).trans hval
  obtain ⟨h₃, c, t, hc', ht, he₃, rfl⟩ := straight_append_branch _ _ read h₂ v hv
  have hcn : c.kraus ψ ≠ 0 := by
    intro h; apply hvn; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hcomp := complementStep_post n q read h₂ hqc ψ hψ c hc' hcn h₃ he₃
  have htn : t.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hcomp.1] using hvn
  have hneg := negativeWords_branch n 1 (start + 2 + 1 * (2 * 204) + 2 * 204) 204 q.next
    read h₃ hcomp.2.1 ψ hψ t ht htn
  have hfull₁ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₁ ++ (p.seq (c.seq t)).history := by
    rw [he₁]; simp only [InstrumentBranch.seq, List.append_assoc]
  have hfull₂ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₂ ++ (c.seq t).history := by
    rw [hfull₁, he₂]; simp only [InstrumentBranch.seq, List.append_assoc]
  have hfull₃ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₃ ++ t.history := by
    rw [hfull₂, he₃]; simp only [InstrumentBranch.seq, List.append_assoc]
  refine ⟨by simp only [InstrumentBranch.seq, LinearMap.comp_apply, hc.1, hpos.1, hcomp.1, hneg.1], ?_, ?_⟩
  · intro i
    rw [hfull₂, readWord_append_left (List.ofFn h₂) (c.seq t).history _ (by
      intro j hj
      have hj' := sumPositions_bound (start + 2 + i.val * 408) 204 j hj
      have hi := i.isLt
      simp only [List.length_ofFn]
      omega), he₂]
    simpa only [hval] using hpos.2 i
  · intro i
    rw [hfull₃]
    simpa only [hcomp.2.2, hqv] using hneg.2 i

theorem positive_word_mod204 (b i : Nat) :
    (i + b) % 2^204 = ((((b : Nat) : ℤ) + (i : ℤ)) % (2^204 : Nat)).toNat := by
  omega

theorem negative_word_mod204 (b i : Nat) (hb : b < 2^204) :
    2^204 - 1 - (i + (2^204 - 1 - b)) % 2^204 =
      ((((b : Nat) : ℤ) - (i : ℤ)) % (2^204 : Nat)).toNat := by
  omega

/-- The physical word list contains a correct explicit record for every offset `-1, 0, +1`. -/
theorem suffix3_reads (n start : Nat) (bits : Vector (Fin start) 204)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (ψ : State) (hψ : SupportedOn CleanReadout ψ) (b : InstrumentBranch)
    (hb : b ∈ ((suffix3 n start 204 bits).instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) (j : ℤ) (hj : -1 ≤ j ∧ j ≤ 1) :
    ∃ ps ∈ rightWords3 bits, readWord (List.ofFn history ++ b.history) ps.toList =
      some ((((inputValue bits history : Nat) : ℤ) + j) % (2^204 : Nat)).toNat := by
  have hs := suffix3_branch n start bits read history ψ hψ b hb hn
  by_cases hz : j = 0
  · subst j
    refine ⟨bits.map Fin.val, by simp [rightWords3], ?_⟩
    rw [readWord_append_left (List.ofFn history) b.history _ (by
      intro i hi
      simp only [Vector.toList_map, List.mem_map] at hi
      obtain ⟨k, _, rfl⟩ := hi
      simpa only [List.length_ofFn] using k.isLt), input_read]
    congr 1
    simpa only [Nat.zero_add, Int.natCast_zero, Nat.mod_eq_of_lt (input_lt bits history)] using
      (positive_word_mod204 (inputValue bits history) 0)
  · by_cases hp : 0 < j
    · let i : Fin 1 := ⟨0, by omega⟩
      have hi : (i.val + 1 : ℤ) = j := by dsimp [i]; omega
      refine ⟨sumPositions (start + 2 + i.val * 408) 204, ?_, ?_⟩
      · unfold rightWords3
        apply List.mem_cons_of_mem
        apply List.mem_append_left
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      · rw [hs.2.1 i, positive_word_mod204]
        congr 2
        exact congrArg (fun z : ℤ => (((inputValue bits history : Nat) : ℤ) + z) % (2^204 : Nat)) hi
    · let i : Fin 1 := ⟨0, by omega⟩
      have hi : -((i.val + 1 : Nat) : ℤ) = j := by dsimp [i]; omega
      refine ⟨sumPositions (start + 2 + 408 + 408 + i.val * 816 + 408) 204, ?_, ?_⟩
      · unfold rightWords3
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      · rw [hs.2.2 i, negative_word_mod204 _ _ (input_lt bits history)]
        congr 2
        rw [sub_eq_add_neg, hi]

#print axioms suffix3_reads

end
end ShorECDLP.Entrant.Readout3
end

/-! ### Consolidated from `ComplementLoss.lean` -/
section
namespace ShorECDLP.Entrant.ComplementLoss
open Quantum Challenge AndGadget ApproximatePhase34 WeightedPhase28
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem mass_upper (psi phi : State) (eps : ℝ) :
    eps*normSq (psi+phi) ≤ (eps+eps^2)*normSq psi + (1+eps)*normSq phi := by
  classical
  let S := psi.support ∪ phi.support
  have ha : (psi+phi).support ⊆ S := Finsupp.support_add
  rw [mass_on psi S Finset.subset_union_left,mass_on phi S Finset.subset_union_right,
    mass_on (psi+phi) S ha]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  simp only [Finsupp.add_apply,Complex.normSq_apply,Complex.add_re,Complex.add_im]
  nlinarith [sq_nonneg (eps*(psi s).re-(phi s).re),sq_nonneg (eps*(psi s).im-(phi s).im)]

theorem expectation_upper {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi phi : State)
    (accept : (Fin e → Bool) → Bool) (eps : ℝ) :
    eps*expectation read p history (psi+phi) accept ≤
    (eps+eps^2)*expectation read p history psi accept +
      (1+eps)*expectation read p history phi accept := by
  induction p generalizing psi phi with
  | done =>
    simp only [expectation]
    split_ifs
    · exact mass_upper psi phi eps
    · simp
  | gate g p ih =>
    simpa only [expectation,map_add] using ih history
      (Quantum.run (g.instantiate read) psi) (Quantum.run (g.instantiate read) phi) accept
  | recordGate i v g p ih =>
    simpa only [expectation,map_add] using ih history
      (Quantum.run (if history i=v then [g] else []) psi)
      (Quantum.run (if history i=v then [g] else []) phi) accept
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) (xResetKraus w false phi) accept
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) (xResetKraus w true phi) accept
    simp only [expectation,map_add]
    linarith

theorem expectation_neg {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) :
    expectation read p history (-psi) accept = expectation read p history psi accept := by
  induction p generalizing psi with
  | done => simp [expectation]
  | gate g p ih => simp only [expectation,map_neg,ih]
  | recordGate i v g p ih => simp only [expectation,map_neg,ih]
  | measure w p ih => simp only [expectation,map_neg,ih]

theorem expectation_compl {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed) :
    expectation read p history psi accept +
      expectation read p history psi (fun h => !accept h) = normSq psi := by
  induction p generalizing psi with
  | done => cases ha : accept history <;> simp [expectation,ha]
  | gate g p ih =>
    simp only [expectation]
    rw [ih _ _ accept hp.2]
    exact normSq_run _ (g.instantiate_wellFormed read hp.1) psi
  | recordGate i v g p ih =>
    simp only [expectation]
    rw [ih _ _ accept hp.2]
    apply normSq_run
    split_ifs
    · simpa [CircuitWellFormed] using hp.1
    · simp [CircuitWellFormed]
  | measure w p ih =>
    have h0 := ih (Fin.lastCases false history) (xResetKraus w false psi) accept hp
    have h1 := ih (Fin.lastCases true history) (xResetKraus w true psi) accept hp
    have hm := normSq_xResetKraus_false_add_true w psi
    simp only [expectation]
    linarith

theorem loss {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi phi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed)
    (delta : ℝ) (hd : 0 < delta) (hn : normSq phi = normSq psi)
    (he : normSq (phi-psi) ≤ delta^2*normSq psi) :
    expectation read p history phi accept ≤ expectation read p history psi accept + delta*normSq psi := by
  have hA := expectation_upper read p history psi (phi-psi) accept delta
  have hB := expectation_upper read p history phi (psi-phi) (fun h => !accept h) delta
  have hsumA : psi+(phi-psi)=phi := by abel
  have hsumB : phi+(psi-phi)=psi := by abel
  rw [hsumA] at hA
  rw [hsumB] at hB
  have hphi := expectation_compl read p history phi accept hp
  have hpsi := expectation_compl read p history psi accept hp
  rw [hn] at hphi
  have hdiff := expectation_compl read p history (phi-psi) accept hp
  have hneg : psi-phi = -(phi-psi) := by abel
  rw [hneg,expectation_neg] at hB
  have hscaled := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+delta by positivity)
  have hprod : (delta*(2+delta)) * (expectation read p history phi accept - expectation read p history psi accept) ≤
      (delta*(2+delta)) * (delta*normSq psi) := by nlinarith
  have hpos : 0 < delta*(2+delta) := by positivity
  have hle := (mul_le_mul_iff_right₀ hpos).mp hprod
  linarith
theorem phase_loss {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed)
    (dir : PhaseDir) (k : Nat) (t : Wire) (delta : ℝ) (hd : 0 < delta)
    (ha : (phaseAngle dir k/2)^2 ≤ delta^2) :
    expectation read p history (applyGate (.P dir k t) psi) accept ≤
      expectation read p history psi accept + delta*normSq psi := by
  have hw : Complex.normSq (Complex.exp (Complex.I * ((-(phaseAngle dir k/2) : ℝ) : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  let phi := Complex.exp (Complex.I * ((-(phaseAngle dir k/2) : ℝ) : ℂ)) • applyGate (.P dir k t) psi
  have hphi : expectation read p history phi accept =
      expectation read p history (applyGate (.P dir k t) psi) accept := by
    simp only [phi, AndGadget.expectation_smul, hw, one_mul]
  have hn : normSq phi = normSq psi := by
    simp only [phi, centered_smul_mass, hw, one_mul]
    exact applyGate_preservesNormSq _ (by trivial) psi
  rw [← hphi]
  have hdiff : normSq (phi-psi) ≤ delta^2 * normSq psi :=
    (phase_centered_mass dir k t psi).trans
      (mul_le_mul_of_nonneg_right ha (mass_nonneg psi))
  exact loss read p history psi phi accept hp delta hd hn hdiff

theorem dropped_loss {n s e} (read : ConstantBit n → Bool) (p : Straight n s e)
    (history : Fin s → Bool) (psi : State) (accept : (Fin e → Bool) → Bool)
    (hp : p.WellFormed) (g : Gate) (hg : largePhase 27 g = true) :
    expectation read p history (applyGate g psi) accept ≤
      expectation read p history psi accept + charge g*normSq psi := by
  cases g <;> simp only [largePhase, Bool.false_eq_true, decide_eq_true_eq] at hg
  case P dir k t =>
    have hd : 0 < (6283186/1000000:ℝ)/(2:ℝ)^(k+1) := by positivity
    have hangle : (phaseAngle dir k/2)^2 ≤ ((6283186/1000000:ℝ)/(2:ℝ)^(k+1))^2 := by
      have hpi := Real.pi_lt_d6
      have hb : 2*Real.pi/(2:ℝ)^k/2 ≤ (6283186/1000000:ℝ)/(2:ℝ)^(k+1) := by
        rw [pow_succ, div_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      have hz : 0 ≤ 2*Real.pi/(2:ℝ)^k/2 := by positivity
      cases dir <;> simp only [phaseAngle, neg_div, neg_sq] <;> nlinarith
    simpa only [charge, hg, if_true] using
      phase_loss read p history psi accept hp dir k t _ hd hangle

theorem dropped_loss27 {n s e} (read : ConstantBit n → Bool) (p : Straight n s e)
    (history : Fin s → Bool) (psi : State) (accept : (Fin e → Bool) → Bool)
    (hp : p.WellFormed) (g : ShorECDLP.Gate) (hg : largePhase 26 g = true)
    (hg27 : largePhase 27 g = false) :
    expectation read p history (applyGate g psi) accept ≤
      expectation read p history psi accept + unit*normSq psi := by
  cases g <;> simp only [largePhase, Bool.false_eq_true] at hg hg27
  case P dir k t =>
    have h1 : 26 < k := by simpa using hg
    have h2 : ¬ 27 < k := by simpa using hg27
    have hk : k = 27 := by omega
    subst hk
    have hd : 0 < (6283186/1000000:ℝ)/(2)^28 := by positivity
    have hangle : (phaseAngle dir (27:Nat)/2)^2 ≤ ((6283186/1000000:ℝ)/(2)^28)^2 := by
      have hpi := Real.pi_lt_d6
      have hb : 2*Real.pi/(2:ℝ)^27/2 ≤ (6283186/1000000:ℝ)/(2)^28 := by
        rw [pow_succ, div_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      have hz : 0 ≤ 2*Real.pi/(2:ℝ)^27/2 := by positivity
      cases dir <;> simp only [phaseAngle, neg_div, neg_sq] <;> nlinarith
    have hunit : (6283186/1000000:ℝ)/(2)^28 = unit := rfl
    simpa only [hunit] using
      phase_loss read p history psi accept hp dir (27:Nat) t _ hd hangle

theorem trimN_expectation {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (N : Nat) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) (hp : p.WellFormed) :
    expectation read p history psi accept ≤
      expectation read (trimN N p) history psi accept +
      (errorCost p + N*unit)*normSq psi := by
  induction p generalizing psi N with
  | done =>
    have hu : (0:ℝ) ≤ unit := by simp only [unit]; positivity
    have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    have hpsi : (0:ℝ) ≤ normSq psi := mass_nonneg psi
    have hprod : (0:ℝ) ≤ (↑N*unit)*normSq psi :=
      mul_nonneg (mul_nonneg hN hu) hpsi
    simp [trimN, errorCost, expectation]
    exact hprod
  | measure w p ih =>
    have h0 := ih N (Fin.lastCases false history) (xResetKraus w false psi) accept hp
    have h1 := ih N (Fin.lastCases true history) (xResetKraus w true psi) accept hp
    have hm := normSq_xResetKraus_false_add_true w psi
    have hme := congrArg (fun x : ℝ => (errorCost p + N*unit)*x) hm
    simp only [trimN, errorCost, expectation]
    nlinarith
  | recordGate i v g p ih =>
    by_cases h27 : largePhase 27 g = true
    · have hi := ih N history psi accept hp.2
      have hs := dropped_loss read p history psi accept hp.2 g h27
      simp only [trimN, h27, if_true, errorCost, expectation]
      by_cases hr : history i = v
      · simp only [hr, if_true, run_singleton]
        nlinarith
      · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
        have hsq : (0:ℝ) ≤ normSq psi := mass_nonneg psi
        have hu2 : (0:ℝ) ≤ unit := by simp only [unit]; positivity
        have hn := mul_nonneg (charge_nonneg g) (mass_nonneg psi)
        nlinarith
    · have h27f : largePhase 27 g = false := Bool.eq_false_iff.mpr h27
      by_cases hN : (decide (N > 0) && largePhase 26 g) = true
      · have hg26 : largePhase 26 g = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
          exact hN.2
        have hs := dropped_loss27 read p history psi accept hp.2 g hg26 h27f
        have hi := ih (N - 1) history psi accept hp.2
        have hc0 : charge g = 0 := charge_false g h27f
        have hNpos : 0 < N := by
          have h := hN
          simp at h
          exact h.1
        have hcast : ((N - 1 : Nat) : ℝ) = (N:ℝ) - 1 := Nat.cast_pred hNpos
        simp only [hcast] at hi
        simp only [trimN, h27f, Bool.false_eq_true, if_false, hN, if_true,
          errorCost, hc0, zero_add, expectation]
        by_cases hr : history i = v
        · simp only [hr, if_true, run_singleton]
          nlinarith
        · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
          have hsq : (0:ℝ) ≤ normSq psi := mass_nonneg psi
          have hu2 : (0:ℝ) ≤ unit := by simp only [unit]; positivity
          have hn := mul_nonneg (charge_nonneg g) (mass_nonneg psi)
          nlinarith
      · have hNf : (decide (N > 0) && largePhase 26 g) = false :=
          Bool.eq_false_iff.mpr hN
        have hi := ih N history (run (if history i=v then [g] else []) psi)
          accept hp.2
        have hc0 : charge g = 0 := charge_false g h27f
        have hn : normSq (run (if history i=v then [g] else []) psi) = normSq psi := by
          apply normSq_run
          split_ifs
          · simpa [ShorECDLP.CircuitWellFormed] using hp.1
          · simp [ShorECDLP.CircuitWellFormed]
        rw [hn] at hi
        simp only [trimN, h27f, if_false, hNf, if_false, errorCost, hc0,
          zero_add, expectation]
        exact hi
  | gate g p ih =>
    cases g with
    | literal g =>
      by_cases h27 : largePhase 27 g = true
      · have hs := dropped_loss read p history psi accept hp.2 g h27
        have hi := ih N history psi accept hp.2
        simp only [trimN, h27, if_true, errorCost, expectation,
          TemplateGate.instantiate, run_singleton]
        nlinarith
      · have h27f : largePhase 27 g = false := Bool.eq_false_iff.mpr h27
        by_cases hN : (decide (N > 0) && largePhase 26 g) = true
        · have hg26 : largePhase 26 g = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
            exact hN.2
          have hs := dropped_loss27 read p history psi accept hp.2 g hg26 h27f
          have hi := ih (N - 1) history psi accept hp.2
          have hc0 : charge g = 0 := charge_false g h27f
          have hNpos : 0 < N := by
            have h := hN
            simp at h
            exact h.1
          have hcast : ((N - 1 : Nat) : ℝ) = (N:ℝ) - 1 := Nat.cast_pred hNpos
          simp only [hcast] at hi
          simp only [trimN, h27f, Bool.false_eq_true, if_false, hN, if_true,
            errorCost, hc0, zero_add, expectation, TemplateGate.instantiate,
            run_singleton]
          nlinarith
        · have hNf : (decide (N > 0) && largePhase 26 g) = false :=
            Bool.eq_false_iff.mpr hN
          have hi := ih N history (applyGate g psi) accept hp.2
          rw [normSq_gate g hp.1 psi] at hi
          have hc0 : charge g = 0 := charge_false g h27f
          simp only [trimN, h27f, if_false, hNf, if_false, errorCost, hc0,
            zero_add, expectation, TemplateGate.instantiate, run_singleton]
          exact hi
    | whenBit r v g =>
      by_cases h27 : largePhase 27 g = true
      · have hi := ih N history psi accept hp.2
        have hs := dropped_loss read p history psi accept hp.2 g h27
        simp only [trimN, h27, if_true, errorCost, expectation, TemplateGate.instantiate]
        by_cases hr : read r = v
        · simp only [hr, if_true, run_singleton]
          nlinarith
        · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
          have hsq : (0:ℝ) ≤ normSq psi := mass_nonneg psi
          have hu2 : (0:ℝ) ≤ unit := by simp only [unit]; positivity
          have hn := mul_nonneg (charge_nonneg g) (mass_nonneg psi)
          nlinarith
      · have h27f : largePhase 27 g = false := Bool.eq_false_iff.mpr h27
        by_cases hN : (decide (N > 0) && largePhase 26 g) = true
        · have hg26 : largePhase 26 g = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
            exact hN.2
          have hs := dropped_loss27 read p history psi accept hp.2 g hg26 h27f
          have hi := ih (N - 1) history psi accept hp.2
          have hc0 : charge g = 0 := charge_false g h27f
          have hNpos : 0 < N := by
            have h := hN
            simp at h
            exact h.1
          have hcast : ((N - 1 : Nat) : ℝ) = (N:ℝ) - 1 := Nat.cast_pred hNpos
          simp only [hcast] at hi
          simp only [trimN, h27f, Bool.false_eq_true, if_false, hN, if_true,
            errorCost, hc0, zero_add, expectation, TemplateGate.instantiate]
          by_cases hr : read r = v
          · simp only [hr, if_true, run_singleton]
            nlinarith
          · simp only [hr, if_false, run_nil, LinearMap.id_coe, id_eq]
            have hsq : (0:ℝ) ≤ normSq psi := mass_nonneg psi
            have hu2 : (0:ℝ) ≤ unit := by simp only [unit]; positivity
            have hn := mul_nonneg (charge_nonneg g) (mass_nonneg psi)
            nlinarith
        · have hNf : (decide (N > 0) && largePhase 26 g) = false :=
            Bool.eq_false_iff.mpr hN
          have hi := ih N history (run ((TemplateGate.whenBit r v g).instantiate read) psi)
            accept hp.2
          rw [normSq_template read (.whenBit r v g) hp.1 psi] at hi
          have hc0 : charge g = 0 := charge_false g h27f
          simp only [trimN, h27f, if_false, hNf, if_false, errorCost, hc0,
            zero_add, expectation]
          exact hi




theorem expectation_nonneg {n s e} (read : ConstantBit n → Bool)
    (p : Straight n s e) (history : Fin s → Bool) (psi : State)
    (accept : (Fin e → Bool) → Bool) : 0 ≤ expectation read p history psi accept := by
  induction p generalizing psi with
  | done => simp only [expectation]; split_ifs; exact mass_nonneg psi; rfl
  | gate g p ih => exact ih history _ accept
  | recordGate i v g p ih => exact ih history _ accept
  | measure w p ih => exact add_nonneg (ih _ _ accept) (ih _ _ accept)


#print axioms trimN_expectation
end
end ShorECDLP.Entrant.ComplementLoss
end

/-! ### Consolidated from `SineCircuit.lean` -/
section
/-! Centered 10-bit sine window state preparation circuit (`sineFromPlus`) and exact
semiclassical QPE + character-expansion bridge (`windowedEventMass_distribution`).

Given `ws` (10 wires, LSB-first) already in `|+⟩^{⊗10}` via `prepareOuterBank`,
`sineFromPlus ws` transforms `|+⟩^{⊗10}` into:
  `2^{-5} ∑_{u < 1024} sineWeight 10 u |u⟩`
where `sineWeight h u = (√2)⁻¹ (e^{iπ u / 2^h} - e^{-iπ u / 2^h}) = i √2 sin(π u / 2^h)`.

Cost per axis: 52 gate slots, 0 CCXs (`added = 0`), 28 non-Clifford T-model phase gates
(`weight4 = 28`, with 2 catalyzed `k = 2` S-gates), all phase depths `k ≤ 11` (untouched by
phase trimming `cutoff ≥ 11`), zero extra qubits (`circuitWires ⊆ ws`). -/


namespace ShorECDLP.Entrant.SineCircuit
open Classical Quantum Secp256k1 Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open Quantum.PhaseEstimation Quantum.OrderFinding Single Single.Distribution
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-! ### Part 1: 2-mode `sineWeight` (`α = π / 32`) and `sineFromPlus` circuit -/

/-- Mixing angle `α = π / 32` for the 2-mode odd-sine QPE window. -/
def alpha2 : ℝ := Real.pi / 32

/-- Constant unit global phase carried by `sineFromPlus`. -/
def win2GPhase : ℂ := Complex.I * Complex.exp (Complex.I * (alpha2 : ℂ))

theorem win2GPhase_normSq : Complex.normSq win2GPhase = 1 := by
  unfold win2GPhase
  rw [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_eq_norm_sq,
    show Complex.I * (alpha2 : ℂ) = (alpha2 : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_pow]

theorem cos_alpha2_bounds :
    (995184 / 1000000 : ℝ) ≤ Real.cos alpha2 ∧ Real.cos alpha2 ≤ 995185 / 1000000 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc4_eq : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq2_lo : (141421356 / 100000000 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 ≤ 141421357 / 100000000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc4_lo : (70710678 / 100000000 : ℝ) ≤ Real.cos (Real.pi / 4) := by linarith
  have hc4_hi : Real.cos (Real.pi / 4) ≤ 70710679 / 100000000 := by linarith
  have hhalf : ∀ x : ℝ, 2 * Real.cos x ^ 2 = 1 + Real.cos (2 * x) := fun x => by
    have := Real.cos_two_mul x; linarith
  have hc8_nn : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc8_sq : 2 * Real.cos (Real.pi / 8) ^ 2 = 1 + Real.cos (Real.pi / 4) := by
    simpa [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] using hhalf (Real.pi / 8)
  have hc8_lo : (92387953 / 100000000 : ℝ) ≤ Real.cos (Real.pi / 8) := by nlinarith
  have hc8_hi : Real.cos (Real.pi / 8) ≤ 92387954 / 100000000 := by nlinarith
  have hc16_nn : 0 ≤ Real.cos (Real.pi / 16) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc16_sq : 2 * Real.cos (Real.pi / 16) ^ 2 = 1 + Real.cos (Real.pi / 8) := by
    simpa [show 2 * (Real.pi / 16) = Real.pi / 8 by ring] using hhalf (Real.pi / 16)
  have hc16_lo : (98078527 / 100000000 : ℝ) ≤ Real.cos (Real.pi / 16) := by nlinarith
  have hc16_hi : Real.cos (Real.pi / 16) ≤ 98078529 / 100000000 := by nlinarith
  have hc32_nn : 0 ≤ Real.cos alpha2 :=
    Real.cos_nonneg_of_mem_Icc ⟨by unfold alpha2; linarith, by unfold alpha2; linarith⟩
  have hc32_sq : 2 * Real.cos alpha2 ^ 2 = 1 + Real.cos (Real.pi / 16) := by
    unfold alpha2
    simpa [show 2 * (Real.pi / 32) = Real.pi / 16 by ring] using hhalf (Real.pi / 32)
  exact ⟨by nlinarith, by nlinarith⟩

theorem sin_alpha2_bounds :
    (98017 / 1000000 : ℝ) ≤ Real.sin alpha2 ∧ Real.sin alpha2 ≤ 98018 / 1000000 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc4_eq : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsq2_lo : (141421356 / 100000000 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 ≤ 141421357 / 100000000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc4_lo : (70710678 / 100000000 : ℝ) ≤ Real.cos (Real.pi / 4) := by linarith
  have hc4_hi : Real.cos (Real.pi / 4) ≤ 70710679 / 100000000 := by linarith
  have hhalf : ∀ x : ℝ, 2 * Real.cos x ^ 2 = 1 + Real.cos (2 * x) := fun x => by
    have := Real.cos_two_mul x; linarith
  have hc8_nn : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc8_sq : 2 * Real.cos (Real.pi / 8) ^ 2 = 1 + Real.cos (Real.pi / 4) := by
    simpa [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] using hhalf (Real.pi / 8)
  have hc8_lo : (92387953 / 100000000 : ℝ) ≤ Real.cos (Real.pi / 8) := by nlinarith
  have hc8_hi : Real.cos (Real.pi / 8) ≤ 92387954 / 100000000 := by nlinarith
  have hc16_nn : 0 ≤ Real.cos (Real.pi / 16) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc16_sq : 2 * Real.cos (Real.pi / 16) ^ 2 = 1 + Real.cos (Real.pi / 8) := by
    simpa [show 2 * (Real.pi / 16) = Real.pi / 8 by ring] using hhalf (Real.pi / 16)
  have hc16_lo : (98078527 / 100000000 : ℝ) ≤ Real.cos (Real.pi / 16) := by nlinarith
  have hc16_hi : Real.cos (Real.pi / 16) ≤ 98078529 / 100000000 := by nlinarith
  have hs32_nn : 0 ≤ Real.sin alpha2 :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by unfold alpha2; linarith) (by unfold alpha2; linarith)
  have hs32_sq : 2 * Real.sin alpha2 ^ 2 = 1 - Real.cos (Real.pi / 16) := by
    have h1 := Real.sin_sq_add_cos_sq alpha2
    have h2 : 2 * Real.cos alpha2 ^ 2 = 1 + Real.cos (Real.pi / 16) := by
      unfold alpha2
      simpa [show 2 * (Real.pi / 32) = Real.pi / 16 by ring] using hhalf (Real.pi / 32)
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Normalized 2-mode odd-sine window amplitude multiplier on top-`h` index `u`. -/
def sineWeight (h u : Nat) : ℂ :=
  win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (((Real.cos alpha2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((Real.pi * (u : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ)) -
         Complex.exp (-(Complex.I * ((Real.pi * (u : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ)))) -
     ((Real.sin alpha2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ)) -
         Complex.exp (-(Complex.I * ((3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h : ℝ) : ℂ)))))

theorem sineWeight_eq_sin (h u : Nat) :
    sineWeight h u = win2GPhase * ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I *
      ((Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) -
        Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℝ) : ℂ) := by
  unfold sineWeight
  have hexp : ∀ θ : ℝ,
      Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ))) =
        (2 : ℂ) * Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
    intro θ
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring_nf
    rw [Complex.I_sq]; ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hr : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      rw [inv_mul_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt (by norm_num)]
    have hC : ((((Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ)) = ((Real.sqrt 2 : ℝ) : ℂ) := congrArg Complex.ofReal hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hC
  rw [hexp (Real.pi * (u : ℝ) / (2 : ℝ) ^ h), hexp (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h),
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    win2GPhase * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        ((Real.cos alpha2 : ℂ) * (2 * Complex.I * (Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℂ)) -
         (Real.sin alpha2 : ℂ) * (2 * Complex.I * (Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℂ)))
      = win2GPhase * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2) * Complex.I *
          ((Real.cos alpha2 : ℂ) * (Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℂ) -
           (Real.sin alpha2 : ℂ) * (Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h) : ℂ)) := by ring
    _ = _ := by rw [hsq]

theorem sineWeight_normSq (h u : Nat) :
    Complex.normSq (sineWeight h u) =
      2 * (Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) -
           Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)) ^ 2 := by
  rw [sineWeight_eq_sin, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    win2GPhase_normSq, one_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one,
    Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num), sq]

theorem sineWeight_normSq_le (h u : Nat) :
    Complex.normSq (sineWeight h u) ≤ 2391 / 1000 := by
  rw [sineWeight_normSq]
  have hc := cos_alpha2_bounds
  have hs := sin_alpha2_bounds
  have h1 := Real.abs_sin_le_one (Real.pi * (u : ℝ) / (2 : ℝ) ^ h)
  have h3 := Real.abs_sin_le_one (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)
  have habs : |Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) -
      Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)| ≤
      (995185 / 1000000 : ℝ) + 98018 / 1000000 := by
    calc
      |Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) -
          Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)|
        ≤ |Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h)| +
          |Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)| := abs_sub _ _
      _ = |Real.cos alpha2| * |Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h)| +
          |Real.sin alpha2| * |Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)| := by
            rw [abs_mul, abs_mul]
      _ ≤ (995185 / 1000000 : ℝ) * 1 + (98018 / 1000000 : ℝ) * 1 := by
            rw [abs_of_nonneg (a := Real.cos alpha2) (by linarith [hc.1]),
              abs_of_nonneg (a := Real.sin alpha2) (by linarith [hs.1])]
            exact add_le_add (mul_le_mul hc.2 h1 (abs_nonneg _) (by norm_num))
              (mul_le_mul hs.2 h3 (abs_nonneg _) (by norm_num))
      _ = (995185 / 1000000 : ℝ) + 98018 / 1000000 := by ring
  have hsq : (Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ h) -
      Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ h)) ^ 2 ≤
      ((995185 / 1000000 : ℝ) + 98018 / 1000000) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  nlinarith

theorem sineWeight_zero (h : Nat) : sineWeight h 0 = 0 := by
  rw [sineWeight_eq_sin]; simp

/-- Controlled phase kickback block on `(c, t)` applying `± 2π / 2^k` when `c = true`. -/
def cPhaseBlock (c t : Wire) (k : Nat) : Circuit :=
  [.P .inverse k t, .CX c t, .P .forward k t, .CX c t]

def cPhaseLoop (c : Wire) : List Wire → Nat → Circuit
  | [], _ => []
  | t :: ts, k => cPhaseBlock c t k ++ cPhaseLoop c ts (k - 1)

def centerLoop : List Wire → Nat → Circuit
  | [], _ => []
  | t :: ts, k => .P .forward k t :: centerLoop ts (k - 1)

/-- 10-qubit circuit transforming `|+⟩^{⊗10}` (on LSB-first `ws`) into the 2-mode `α = π/32` odd-sine window state. -/
def sineFromPlus (ws : List Wire) : Circuit :=
  let lo8 := ws.take 8
  let w8 := ws.getD 8 0
  let w9 := ws.getD 9 0
  ([.P .forward 1 w8, .P .forward 5 w9, .H w9, .X w9, .P .forward 2 w9, .CX w8 w9,
    .P .inverse 2 w8, .P .forward 10 w8, .P .inverse 2 w9, .P .forward 11 w9] : Circuit) ++
  cPhaseLoop w9 lo8 11 ++ cPhaseLoop w8 lo8 10 ++
  [.H w8] ++ cPhaseBlock w9 w8 3 ++ [.H w9] ++
  centerLoop ws 11 ++ centerLoop ws 10

theorem cPhaseBlock_ket (c t : Wire) (hne : c ≠ t) (k : Nat) (s : BasisState) :
    Quantum.run (cPhaseBlock c t k) (ket s) =
      (if s c then (if s t then phaseCoeff .inverse k else phaseCoeff .forward k) else 1) • ket s := by
  have h1 : Quantum.run (cPhaseBlock c t k) (ket s) =
      applyGate (.CX c t) (applyGate (.P .forward k t) (applyGate (.CX c t) (applyGate (.P .inverse k t) (ket s)))) := by
    simp only [cPhaseBlock, Quantum.run_cons, Quantum.run_nil]
  rw [h1]
  have hupd_same_state (b : Bool) (hb : s t = b) : s[t ↦ b] = s := by
    funext w; by_cases hw : w = t <;> simp [upd, hw, hb]
  have hupd_twice (b1 b2 : Bool) (hb : s t = b2) : (s[t ↦ b1])[t ↦ b2] = s := by
    funext w; by_cases hw : w = t <;> simp [upd, hw, hb]
  cases hsc : s c <;> cases hst : s t
  · rw [applyGate_P_ket, hst]; simp only [Bool.false_eq_true, if_false, one_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_false, hupd_same_state false hst]
    rw [applyGate_P_ket, hst]; simp only [Bool.false_eq_true, if_false, one_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_false, hupd_same_state false hst]
  · rw [applyGate_P_ket, hst]; simp only [if_true, map_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_false, hupd_same_state true hst]
    rw [applyGate_P_ket, hst]; simp only [if_true, map_smul, smul_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_false, hupd_same_state true hst]
    have hmul : phaseCoeff .inverse k * phaseCoeff .forward k = 1 := by
      simpa [PhaseDir.adjoint] using phaseCoeff_adjoint_mul .forward k
    rw [hmul]; simp only [Bool.false_eq_true, if_false]
  · have hc1 : (s[t ↦ true]) c = true := by rw [upd_other s t true hne, hsc]
    rw [applyGate_P_ket, hst]; simp only [Bool.false_eq_true, if_false, one_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_true, Bool.not_false]
    rw [applyGate_P_ket, upd_same]; simp only [if_true, map_smul]
    rw [applyGate_CX_ket, upd_same, hc1]; simp only [Bool.xor_true, Bool.not_true, hupd_twice true false hst]
  · have hc1 : (s[t ↦ false]) c = true := by rw [upd_other s t false hne, hsc]
    rw [applyGate_P_ket, hst]; simp only [if_true, map_smul]
    rw [applyGate_CX_ket, hsc, hst]; simp only [Bool.xor_true, Bool.not_true]
    rw [applyGate_P_ket, upd_same]; simp only [Bool.false_eq_true, if_false, one_smul]
    rw [applyGate_CX_ket, upd_same, hc1]; simp only [Bool.xor_true, Bool.not_false, hupd_twice false true hst]

theorem cPhaseLoop_ket (c : Wire) : ∀ (ts : List Wire) (k : Nat),
    c ∉ ts → ts.length < k → ∀ s : BasisState,
    Quantum.run (cPhaseLoop c ts k) (ket s) =
      (if s c then
        Complex.exp (Complex.I *
          (((2 * Real.pi / (2 : ℝ) ^ k) *
            (((2 ^ ts.length - 1 : Nat) : ℝ) - 2 * (tableAddressValue ts s : ℝ)) : ℝ) : ℂ))
       else 1) • ket s
  | [], k, _, _, s => by
    simp [cPhaseLoop, Quantum.run, tableAddressValue]
  | t :: ts, k, hc, hk, s => by
    have hct : c ≠ t := fun h => hc (h ▸ List.mem_cons_self)
    have hcts : c ∉ ts := fun h => hc (List.mem_cons_of_mem _ h)
    have hk' : ts.length < k - 1 := by simp only [List.length_cons] at hk; omega
    have hk1 : 1 ≤ k := by simp only [List.length_cons] at hk; omega
    rw [cPhaseLoop, Quantum.run_append, cPhaseBlock_ket c t hct k s, map_smul,
      cPhaseLoop_ket c ts (k - 1) hcts hk' s, smul_smul]
    cases hsc : s c
    · simp
    · simp only [if_true]
      congr 1
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      have hsub1 : (1 : Nat) ≤ 2 ^ ts.length := Nat.one_le_pow _ _ (by decide)
      have hsub2 : (1 : Nat) ≤ 2 ^ (ts.length + 1) := Nat.one_le_pow _ _ (by decide)
      have hcast1 : ((2 ^ ts.length - 1 : Nat) : ℝ) = (2 : ℝ) ^ ts.length - 1 := by
        rw [Nat.cast_sub hsub1]; push_cast; rfl
      have hcast2 : ((2 ^ (t :: ts).length - 1 : Nat) : ℝ) = 2 * (2 : ℝ) ^ ts.length - 1 := by
        rw [List.length_cons, Nat.cast_sub hsub2, pow_succ]; push_cast; ring
      have haddr : (tableAddressValue (t :: ts) s : ℝ) =
          ((s t).toNat : ℝ) + 2 * (tableAddressValue ts s : ℝ) := by
        change (((s t).toNat + 2 * tableAddressValue ts s : Nat) : ℝ) = _
        push_cast; rfl
      cases hst : s t
      · simp only [Bool.false_eq_true, if_false, phaseCoeff, phaseAngle]
        rw [← Complex.exp_add]
        congr 1
        rw [hcast1, hcast2, haddr, hst]
        simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
        have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have hreal : 2 * Real.pi / (2 : ℝ) ^ k +
            2 * Real.pi / (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ ts.length - 1 - 2 * ↑(tableAddressValue ts s)) =
            2 * Real.pi / (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ ts.length - 1 - 2 * (2 * ↑(tableAddressValue ts s))) := by
          rw [hpow]; field_simp [h2ne]; ring
        have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
        simpa [Complex.ofReal_add, mul_add] using hC
      · simp only [if_true, phaseCoeff, phaseAngle]
        rw [← Complex.exp_add]
        congr 1
        rw [hcast1, hcast2, haddr, hst]
        simp only [Bool.toNat_true, Nat.cast_one]
        have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have hreal : -(2 * Real.pi / (2 : ℝ) ^ k) +
            2 * Real.pi / (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ ts.length - 1 - 2 * ↑(tableAddressValue ts s)) =
            2 * Real.pi / (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ ts.length - 1 - 2 * (1 + 2 * ↑(tableAddressValue ts s))) := by
          rw [hpow]; field_simp [h2ne]; ring
        have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
        simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using hC

theorem centerLoop_ket : ∀ (ts : List Wire) (k : Nat),
    ts.length ≤ k → ∀ s : BasisState,
    Quantum.run (centerLoop ts k) (ket s) =
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ k) * (tableAddressValue ts s : ℝ) : ℝ) : ℂ)) • ket s
  | [], k, _, s => by simp [centerLoop, Quantum.run, tableAddressValue]
  | t :: ts, k, hk, s => by
    have hk' : ts.length ≤ k - 1 := by simp only [List.length_cons] at hk; omega
    have hk1 : 1 ≤ k := by simp only [List.length_cons] at hk; omega
    rw [centerLoop, Quantum.run_cons, applyGate_P_ket, map_smul, centerLoop_ket ts (k - 1) hk' s, smul_smul]
    congr 1
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have haddr : (tableAddressValue (t :: ts) s : ℝ) =
        ((s t).toNat : ℝ) + 2 * (tableAddressValue ts s : ℝ) := by
      change (((s t).toNat + 2 * tableAddressValue ts s : Nat) : ℝ) = _
      push_cast; rfl
    cases hst : s t
    · simp only [Bool.false_eq_true, if_false, one_mul]
      congr 1
      rw [haddr, hst]
      simp only [Bool.toNat_false, Nat.cast_zero, zero_add]
      have hreal : 2 * Real.pi / (2 : ℝ) ^ (k - 1) * ↑(tableAddressValue ts s) =
          2 * Real.pi / (2 : ℝ) ^ k * (2 * ↑(tableAddressValue ts s)) := by
        rw [hpow]; field_simp [h2ne]
      exact congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
    · simp only [if_true, phaseCoeff, phaseAngle]
      rw [← Complex.exp_add]
      congr 1
      rw [haddr, hst]
      simp only [Bool.toNat_true, Nat.cast_one]
      have hreal : 2 * Real.pi / (2 : ℝ) ^ k + 2 * Real.pi / (2 : ℝ) ^ (k - 1) * ↑(tableAddressValue ts s) =
          2 * Real.pi / (2 : ℝ) ^ k * (1 + 2 * ↑(tableAddressValue ts s)) := by
        rw [hpow]; field_simp [h2ne]
      have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
      simpa [Complex.ofReal_add, mul_add] using hC

theorem tableAddressValue_phaseWordState (ws : List Wire) (hnd : ws.Nodup)
    (bs : List Bool) (hl : bs.length = ws.length) (s : BasisState) :
    tableAddressValue ws (phaseWordState ws bs s) = boolWordToNat bs := by
  have he : ∀ (vs : List Wire) (t : BasisState), tableAddressValue vs t = boolWordToNat (wireValues vs t) := by
    intro vs; induction vs with
    | nil => intro _; rfl
    | cons w vs ih =>
      intro t
      change (t w).toNat + 2 * tableAddressValue vs t = (t w).toNat + 2 * boolWordToNat (wireValues vs t)
      rw [ih]
  rw [he, phaseWordState_word ws hnd bs hl s]

theorem boolWordToNat_append (a b : List Bool) :
    boolWordToNat (a ++ b) = boolWordToNat a + 2 ^ a.length * boolWordToNat b := by
  induction a with
  | nil => simp [boolWordToNat]
  | cons x xs ih =>
    simp only [List.cons_append, boolWordToNat, ih, List.length_cons, pow_succ]
    ring

theorem boolWordToNat_lt (a : List Bool) : boolWordToNat a < 2 ^ a.length := by
  induction a with
  | nil => simp [boolWordToNat]
  | cons x xs ih =>
    simp only [boolWordToNat, List.length_cons, pow_succ]
    cases x <;> simp <;> omega

theorem fourierOutcomes_add (n m : Nat) :
    fourierOutcomes (n + m) = (fourierOutcomes n).flatMap (fun a => (fourierOutcomes m).map (fun b => a ++ b)) := by
  induction n with
  | zero => simp [fourierOutcomes]
  | succ n ih =>
    simp only [Nat.succ_add, fourierOutcomes, ih, List.flatMap_append, List.flatMap_map,
      List.map_flatMap, List.map_map, Function.comp_def, List.cons_append]

theorem fourierOutcomes_one : fourierOutcomes 1 = [[false], [true]] := rfl

theorem fourierOutcomes_two :
    fourierOutcomes 2 = [[false, false], [false, true], [true, false], [true, true]] := rfl

attribute [local irreducible] fourierOutcomes

theorem applyGate_H_twice (w : Wire) (s : BasisState) :
    applyGate (.H w) (applyGate (.H w) (ket s)) = ket s := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hC := congrArg Complex.ofReal hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hC
  have hs0 : (s[w ↦ false])[w ↦ false] = s[w ↦ false] := by
    funext v; by_cases hv : v = w <;> simp [upd, hv]
  have hs1 : (s[w ↦ false])[w ↦ true] = s[w ↦ true] := by
    funext v; by_cases hv : v = w <;> simp [upd, hv]
  have hs2 : (s[w ↦ true])[w ↦ false] = s[w ↦ false] := by
    funext v; by_cases hv : v = w <;> simp [upd, hv]
  have hs3 : (s[w ↦ true])[w ↦ true] = s[w ↦ true] := by
    funext v; by_cases hv : v = w <;> simp [upd, hv]
  have hsw : ∀ b, s w = b → s[w ↦ b] = s := by
    intro b hb; funext v; by_cases hv : v = w <;> simp [upd, hv, hb]
  cases h : s w
  · simp only [applyGate_H_ket, h, Bool.false_eq_true, if_false, mul_one, map_add, map_smul,
      upd_same, if_true, mul_neg, hs0, hs1, hs2, hs3, smul_add, smul_smul, h2]
    rw [hsw false h]
    module
  · simp only [applyGate_H_ket, h, if_true, mul_neg, mul_one, map_add, map_smul,
      upd_same, Bool.false_eq_true, if_false, hs0, hs1, hs2, hs3, smul_add, smul_smul,
      neg_mul, mul_neg, neg_neg, h2]
    rw [hsw true h]
    module

theorem applyGate_H_twice_state (w : Wire) (ψ : State) :
    applyGate (.H w) (applyGate (.H w) ψ) = ψ := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single s c =>
    have hs : Finsupp.single s c = c • ket s := by simp [ket, Finsupp.smul_single]
    rw [hs, map_smul, map_smul, applyGate_H_twice]

private theorem ws_split_8_2 (ws : List Wire) (hl : ws.length = 10) :
    ws = ws.take 8 ++ [ws.getD 8 0, ws.getD 9 0] := by
  have hdrop : ws.drop 8 = [ws.getD 8 0, ws.getD 9 0] := by
    cases h : ws.drop 8 with
    | nil => have := congrArg List.length h; simp [hl] at this
    | cons a rest =>
      cases h2 : rest with
      | nil => have := congrArg List.length h; simp [hl, h2] at this
      | cons b rest2 =>
        have hlen := congrArg List.length h
        simp [hl, h2] at hlen
        subst hlen
        have ha : ws.getD 8 0 = a := by
          have h1 : (ws.drop 8)[0]? = some a := by rw [h]; rfl
          rw [List.getElem?_drop, Nat.add_zero] at h1
          simp [List.getD_eq_getElem?_getD, h1]
        have hb : ws.getD 9 0 = b := by
          have h1 : (ws.drop 8)[1]? = some b := by rw [h, h2]; rfl
          rw [List.getElem?_drop] at h1
          simp [List.getD_eq_getElem?_getD, h1]
        rw [ha, hb]
  simpa [hdrop] using (List.take_append_drop 8 ws).symm

private theorem had_pair (r a b : ℂ) (x y : State) :
    a • (r • x + r • y) + b • (r • x + (-r) • y) = (r * (a + b)) • x + (r * (a - b)) • y := by
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
  congr 1 <;> congr 1 <;> ring

private theorem step_H_w8 (w8 w9 : Wire) (hw89 : w8 ≠ w9) (t : BasisState)
    (a00 a10 a01 a11 : ℂ) :
    let t00 := (t[w8 ↦ false])[w9 ↦ false]
    let t10 := (t[w8 ↦ true])[w9 ↦ false]
    let t01 := (t[w8 ↦ false])[w9 ↦ true]
    let t11 := (t[w8 ↦ true])[w9 ↦ true]
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    applyGate (.H w8) (a00 • ket t00 + a10 • ket t10 + a01 • ket t01 + a11 • ket t11) =
      (r * (a00 + a10)) • ket t00 + (r * (a00 - a10)) • ket t10 +
      (r * (a01 + a11)) • ket t01 + (r * (a01 - a11)) • ket t11 := by
  have hw98 : w9 ≠ w8 := hw89.symm
  dsimp only
  let t00 := (t[w8 ↦ false])[w9 ↦ false]
  let t10 := (t[w8 ↦ true])[w9 ↦ false]
  let t01 := (t[w8 ↦ false])[w9 ↦ true]
  let t11 := (t[w8 ↦ true])[w9 ↦ true]
  have hst_w8 : t00 w8 = false ∧ t10 w8 = true ∧ t01 w8 = false ∧ t11 w8 = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_other, upd_same, hw89, hw98]
  have hupd8 : ∀ b8 b9 b8', ((t[w8 ↦ b8])[w9 ↦ b9])[w8 ↦ b8'] = (t[w8 ↦ b8'])[w9 ↦ b9] := by
    intro b8 b9 b8'; funext w
    by_cases h9 : w = w9
    · subst h9; simp [upd, hw98]
    · by_cases h8 : w = w8 <;> simp [upd, h8, h9, hw89]
  change applyGate (.H w8) (a00 • ket t00 + a10 • ket t10 + a01 • ket t01 + a11 • ket t11) = _
  simp only [map_add, map_smul, applyGate_H_ket,
    hst_w8.1, hst_w8.2.1, hst_w8.2.2.1, hst_w8.2.2.2,
    Bool.false_eq_true, if_false, if_true, mul_one, mul_neg, hupd8, t00, t10, t01, t11]
  rw [add_assoc (a00 • _ + a10 • _), had_pair, had_pair, ← add_assoc]

private theorem step_H_w9 (w8 w9 : Wire) (t : BasisState)
    (a00 a10 a01 a11 : ℂ) :
    let t00 := (t[w8 ↦ false])[w9 ↦ false]
    let t10 := (t[w8 ↦ true])[w9 ↦ false]
    let t01 := (t[w8 ↦ false])[w9 ↦ true]
    let t11 := (t[w8 ↦ true])[w9 ↦ true]
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    applyGate (.H w9) (a00 • ket t00 + a10 • ket t10 + a01 • ket t01 + a11 • ket t11) =
      (r * (a00 + a01)) • ket t00 + (r * (a10 + a11)) • ket t10 +
      (r * (a00 - a01)) • ket t01 + (r * (a10 - a11)) • ket t11 := by
  dsimp only
  let t00 := (t[w8 ↦ false])[w9 ↦ false]
  let t10 := (t[w8 ↦ true])[w9 ↦ false]
  let t01 := (t[w8 ↦ false])[w9 ↦ true]
  let t11 := (t[w8 ↦ true])[w9 ↦ true]
  have hst_w9 : t00 w9 = false ∧ t10 w9 = false ∧ t01 w9 = true ∧ t11 w9 = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_same]
  have hupd9 : ∀ b8 b9 b9', ((t[w8 ↦ b8])[w9 ↦ b9])[w9 ↦ b9'] = (t[w8 ↦ b8])[w9 ↦ b9'] := by
    intro b8 b9 b9'; funext w
    by_cases h9 : w = w9 <;> simp [upd, h9]
  change applyGate (.H w9) (a00 • ket t00 + a10 • ket t10 + a01 • ket t01 + a11 • ket t11) = _
  simp only [map_add, map_smul, applyGate_H_ket,
    hst_w9.1, hst_w9.2.1, hst_w9.2.2.1, hst_w9.2.2.2,
    Bool.false_eq_true, if_false, if_true, mul_one, mul_neg, hupd9, t00, t10, t01, t11]
  rw [add_assoc (a00 • _ + a10 • _), add_add_add_comm, had_pair, had_pair, add_add_add_comm, ← add_assoc]

private theorem prep_tail_ket (w8 w9 : Wire) (hw89 : w8 ≠ w9) (t : BasisState) :
    let P : Circuit := [.X w9, .P .forward 2 w9, .CX w8 w9,
      .P .inverse 2 w8, .P .forward 10 w8, .P .inverse 2 w9, .P .forward 11 w9]
    let t00 := (t[w8 ↦ false])[w9 ↦ false]
    let t10 := (t[w8 ↦ true])[w9 ↦ false]
    let t01 := (t[w8 ↦ false])[w9 ↦ true]
    let t11 := (t[w8 ↦ true])[w9 ↦ true]
    Quantum.run P (ket t00) = (phaseCoeff .forward 2 * phaseCoeff .inverse 2 * phaseCoeff .forward 11) • ket t01 ∧
    Quantum.run P (ket t10) = (phaseCoeff .forward 2 * phaseCoeff .inverse 2 * phaseCoeff .forward 10) • ket t10 ∧
    Quantum.run P (ket t01) = ket t00 ∧
    Quantum.run P (ket t11) =
      (phaseCoeff .inverse 2 * phaseCoeff .forward 10 * phaseCoeff .inverse 2 * phaseCoeff .forward 11) • ket t11 := by
  have hw8 (b8 b9 : Bool) : ((t[w8 ↦ b8])[w9 ↦ b9]) w8 = b8 := by
    rw [upd_other _ w9 b9 hw89, upd_same]
  have hw9 (b8 b9 : Bool) : ((t[w8 ↦ b8])[w9 ↦ b9]) w9 = b9 := upd_same _ w9 b9
  have hupd9 (b8 b9 b9' : Bool) : ((t[w8 ↦ b8])[w9 ↦ b9])[w9 ↦ b9'] = (t[w8 ↦ b8])[w9 ↦ b9'] := by
    funext w; by_cases h : w = w9 <;> simp [upd, h]
  have hstep (b8 b9 : Bool) :
      Quantum.run [.X w9, .P .forward 2 w9, .CX w8 w9,
        .P .inverse 2 w8, .P .forward 10 w8, .P .inverse 2 w9, .P .forward 11 w9]
        (ket ((t[w8 ↦ b8])[w9 ↦ b9])) =
      ((if !b9 then phaseCoeff .forward 2 else 1) *
       (if b8 then phaseCoeff .inverse 2 else 1) *
       (if b8 then phaseCoeff .forward 10 else 1) *
       (if Bool.xor (!b9) b8 then phaseCoeff .inverse 2 else 1) *
       (if Bool.xor (!b9) b8 then phaseCoeff .forward 11 else 1)) •
        ket ((t[w8 ↦ b8])[w9 ↦ Bool.xor (!b9) b8]) := by
    rw [Quantum.run_cons, applyGate_X_ket, hw9, hupd9,
      Quantum.run_cons, applyGate_P_ket, hw9, map_smul,
      Quantum.run_cons, applyGate_CX_ket, hw8, hw9, hupd9,
      Quantum.run_cons, applyGate_P_ket, hw8, map_smul,
      Quantum.run_cons, applyGate_P_ket, hw8, map_smul,
      Quantum.run_cons, applyGate_P_ket, hw9, map_smul,
      Quantum.run_cons, applyGate_P_ket, hw9, Quantum.run_nil]
    simp only [smul_smul, ← mul_assoc]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, if_true, if_false, one_mul, mul_one, one_smul] using hstep false false
  · simpa only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, if_true, if_false, one_mul, mul_one, one_smul] using hstep true false
  · simpa only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, if_true, if_false, one_mul, mul_one, one_smul] using hstep false true
  · simpa only [Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true,
      Bool.false_eq_true, if_true, if_false, one_mul, mul_one, one_smul] using hstep true true

private theorem prep_coeffs :
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    r * (r * r - r * r * phaseCoeff .forward 5) =
      win2GPhase * r * (-((Real.sin alpha2 : ℝ) : ℂ)) ∧
    r * (r * r * phaseCoeff .forward 1 + r * r * phaseCoeff .forward 1 * phaseCoeff .forward 5) *
        (phaseCoeff .forward 2 * phaseCoeff .inverse 2 * phaseCoeff .forward 10) =
      win2GPhase * r * (-((Real.cos alpha2 : ℝ) : ℂ)) * phaseCoeff .inverse 2 * phaseCoeff .forward 10 ∧
    r * (r * r + r * r * phaseCoeff .forward 5) *
        (phaseCoeff .forward 2 * phaseCoeff .inverse 2 * phaseCoeff .forward 11) =
      win2GPhase * r * ((Real.cos alpha2 : ℝ) : ℂ) * phaseCoeff .inverse 2 * phaseCoeff .forward 11 ∧
    r * (r * r * phaseCoeff .forward 1 - r * r * phaseCoeff .forward 1 * phaseCoeff .forward 5) *
        (phaseCoeff .inverse 2 * phaseCoeff .forward 10 * phaseCoeff .inverse 2 * phaseCoeff .forward 11) =
      win2GPhase * r * ((Real.sin alpha2 : ℝ) : ℂ) * phaseCoeff .inverse 2 * phaseCoeff .forward 10 *
        phaseCoeff .inverse 2 * phaseCoeff .forward 11 := by
  dsimp only
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hinv2 : r * r = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hC := congrArg Complex.ofReal hr
    simpa only [r, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using hC
  have hp1 : phaseCoeff .forward 1 = -1 := by
    unfold phaseCoeff phaseAngle
    have : Complex.I * ((2 * Real.pi / (2 : ℝ) ^ 1 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hp2f : phaseCoeff .forward 2 = Complex.I := by
    unfold phaseCoeff phaseAngle
    have : Complex.I * ((2 * Real.pi / (2 : ℝ) ^ 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hp5_trig : (1 + phaseCoeff .forward 5) / 2 =
        Complex.exp (Complex.I * (alpha2 : ℂ)) * ((Real.cos alpha2 : ℝ) : ℂ) ∧
      (1 - phaseCoeff .forward 5) / 2 =
        Complex.exp (Complex.I * (alpha2 : ℂ)) * (-Complex.I * ((Real.sin alpha2 : ℝ) : ℂ)) := by
    have h5 : phaseCoeff .forward 5 =
        Complex.exp (Complex.I * (alpha2 : ℂ)) * Complex.exp (Complex.I * (alpha2 : ℂ)) := by
      unfold phaseCoeff phaseAngle alpha2
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_inv : Complex.exp (Complex.I * (alpha2 : ℂ)) * Complex.exp (-(Complex.I * (alpha2 : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hcos : ((Real.cos alpha2 : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (alpha2 : ℂ)) + Complex.exp (-(Complex.I * (alpha2 : ℂ)))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    have hsin : ((Real.sin alpha2 : ℝ) : ℂ) =
        (Complex.exp (Complex.I * (alpha2 : ℂ)) - Complex.exp (-(Complex.I * (alpha2 : ℂ)))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; ring_nf; simp [Complex.I_sq]
    constructor
    · rw [h5, hcos]
      calc (1 + Complex.exp (Complex.I * ↑alpha2) * Complex.exp (Complex.I * ↑alpha2)) / 2
          = (Complex.exp (Complex.I * ↑alpha2) * Complex.exp (-(Complex.I * ↑alpha2)) +
              Complex.exp (Complex.I * ↑alpha2) * Complex.exp (Complex.I * ↑alpha2)) / 2 := by rw [hexp_inv]
        _ = _ := by ring
    · rw [h5, hsin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      rw [sq]
      calc 1 - Complex.exp (Complex.I * ↑alpha2) * Complex.exp (Complex.I * ↑alpha2)
          = Complex.exp (Complex.I * ↑alpha2) * Complex.exp (-(Complex.I * ↑alpha2)) -
              Complex.exp (Complex.I * ↑alpha2) * Complex.exp (Complex.I * ↑alpha2) := by rw [hexp_inv]
        _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc r * (r * r - r * r * phaseCoeff .forward 5)
        = r * ((r * r) * (1 - phaseCoeff .forward 5)) := by ring
      _ = r * ((1 - phaseCoeff .forward 5) / 2) := by rw [hinv2]; ring
      _ = _ := by rw [hp5_trig.2, win2GPhase]; ring
  · calc _ = r * ((r * r) * (1 + phaseCoeff .forward 5)) * phaseCoeff .forward 1 * phaseCoeff .forward 2 *
            phaseCoeff .inverse 2 * phaseCoeff .forward 10 := by ring
      _ = r * ((1 + phaseCoeff .forward 5) / 2) * phaseCoeff .forward 1 * phaseCoeff .forward 2 *
            phaseCoeff .inverse 2 * phaseCoeff .forward 10 := by rw [hinv2]; ring
      _ = _ := by rw [hp5_trig.1, hp1, hp2f, win2GPhase]; ring
  · calc _ = r * ((r * r) * (1 + phaseCoeff .forward 5)) * phaseCoeff .forward 2 *
            phaseCoeff .inverse 2 * phaseCoeff .forward 11 := by ring
      _ = r * ((1 + phaseCoeff .forward 5) / 2) * phaseCoeff .forward 2 *
            phaseCoeff .inverse 2 * phaseCoeff .forward 11 := by rw [hinv2]; ring
      _ = _ := by rw [hp5_trig.1, hp2f, win2GPhase]; ring
  · calc _ = r * ((r * r) * (1 - phaseCoeff .forward 5)) * phaseCoeff .forward 1 *
            phaseCoeff .inverse 2 * phaseCoeff .forward 10 * phaseCoeff .inverse 2 * phaseCoeff .forward 11 := by ring
      _ = r * ((1 - phaseCoeff .forward 5) / 2) * phaseCoeff .forward 1 *
            phaseCoeff .inverse 2 * phaseCoeff .forward 10 * phaseCoeff .inverse 2 * phaseCoeff .forward 11 := by rw [hinv2]; ring
      _ = _ := by rw [hp5_trig.2, hp1, win2GPhase]; ring

private theorem sineFromPlus_prep (w8 w9 : Wire) (hw89 : w8 ≠ w9) (t : BasisState)
    (ht_w8 : t w8 = false) (ht_w9 : t w9 = false) :
    Quantum.run
      ([.P .forward 1 w8, .P .forward 5 w9, .H w9, .X w9, .P .forward 2 w9, .CX w8 w9,
        .P .inverse 2 w8, .P .forward 10 w8, .P .inverse 2 w9, .P .forward 11 w9] : Circuit)
      (Quantum.run [.H w8, .H w9] (ket t)) =
    (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.sin alpha2 : ℝ) : ℂ))) •
      ket ((t[w8 ↦ false])[w9 ↦ false]) +
    (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha2 : ℝ) : ℂ)) *
      phaseCoeff .inverse 2 * phaseCoeff .forward 10) •
      ket ((t[w8 ↦ true])[w9 ↦ false]) +
    (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha2 : ℝ) : ℂ) *
      phaseCoeff .inverse 2 * phaseCoeff .forward 11) •
      ket ((t[w8 ↦ false])[w9 ↦ true]) +
    (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha2 : ℝ) : ℂ) *
      phaseCoeff .inverse 2 * phaseCoeff .forward 10 *
      phaseCoeff .inverse 2 * phaseCoeff .forward 11) •
      ket ((t[w8 ↦ true])[w9 ↦ true]) := by
  have hw98 : w9 ≠ w8 := hw89.symm
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let t00 := (t[w8 ↦ false])[w9 ↦ false]
  let t10 := (t[w8 ↦ true])[w9 ↦ false]
  let t01 := (t[w8 ↦ false])[w9 ↦ true]
  let t11 := (t[w8 ↦ true])[w9 ↦ true]
  have hst_w8 : t00 w8 = false ∧ t10 w8 = true ∧ t01 w8 = false ∧ t11 w8 = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_other, upd_same, hw89, hw98]
  have hst_w9 : t00 w9 = false ∧ t10 w9 = false ∧ t01 w9 = true ∧ t11 w9 = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_same]
  have hH89 : Quantum.run [.H w8, .H w9] (ket t) =
      (r * r) • ket t00 + (r * r) • ket t10 + (r * r) • ket t01 + (r * r) • ket t11 := by
    simp only [Quantum.run_cons, Quantum.run_nil, LinearMap.id_apply]
    rw [applyGate_H_ket, ht_w8]; simp only [Bool.false_eq_true, if_false, mul_one, map_add, map_smul]
    rw [applyGate_H_ket, applyGate_H_ket, upd_other t w8 false hw98, upd_other t w8 true hw98, ht_w9]
    simp only [Bool.false_eq_true, if_false, mul_one, smul_add, smul_smul]
    change (r * r) • ket t00 + (r * r) • ket t01 + ((r * r) • ket t10 + (r * r) • ket t11) = _
    rw [add_add_add_comm, ← add_assoc]
  have hsplit : ([.P .forward 1 w8, .P .forward 5 w9, .H w9, .X w9, .P .forward 2 w9, .CX w8 w9,
      .P .inverse 2 w8, .P .forward 10 w8, .P .inverse 2 w9, .P .forward 11 w9] : Circuit) =
      [.P .forward 1 w8, .P .forward 5 w9] ++ ([.H w9] ++ [.X w9, .P .forward 2 w9, .CX w8 w9,
        .P .inverse 2 w8, .P .forward 10 w8, .P .inverse 2 w9, .P .forward 11 w9]) := rfl
  rw [hH89, hsplit, Quantum.run_append, Quantum.run_append]
  have hp15 : Quantum.run [.P .forward 1 w8, .P .forward 5 w9]
      ((r * r) • ket t00 + (r * r) • ket t10 + (r * r) • ket t01 + (r * r) • ket t11) =
      (r * r) • ket t00 + (r * r * phaseCoeff .forward 1) • ket t10 +
      (r * r * phaseCoeff .forward 5) • ket t01 +
      (r * r * phaseCoeff .forward 1 * phaseCoeff .forward 5) • ket t11 := by
    simp only [Quantum.run_cons, Quantum.run_nil, LinearMap.id_apply, map_add, map_smul,
      applyGate_P_ket, hst_w8.1, hst_w8.2.1, hst_w8.2.2.1, hst_w8.2.2.2,
      hst_w9.1, hst_w9.2.1, hst_w9.2.2.1, hst_w9.2.2.2,
      Bool.false_eq_true, if_false, if_true, one_smul, smul_smul, ← mul_assoc]
  rw [hp15]
  have hH9_run : Quantum.run [.H w9]
      ((r * r) • ket t00 + (r * r * phaseCoeff .forward 1) • ket t10 +
        (r * r * phaseCoeff .forward 5) • ket t01 +
        (r * r * phaseCoeff .forward 1 * phaseCoeff .forward 5) • ket t11) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r * r + r * r * phaseCoeff .forward 5)) • ket (t[w8 ↦ false][w9 ↦ false]) +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r * r * phaseCoeff .forward 1 + r * r * phaseCoeff .forward 1 * phaseCoeff .forward 5)) • ket (t[w8 ↦ true][w9 ↦ false]) +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r * r - r * r * phaseCoeff .forward 5)) • ket (t[w8 ↦ false][w9 ↦ true]) +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (r * r * phaseCoeff .forward 1 - r * r * phaseCoeff .forward 1 * phaseCoeff .forward 5)) • ket (t[w8 ↦ true][w9 ↦ true]) := by
    rw [Quantum.run_cons, Quantum.run_nil]
    exact step_H_w9 w8 w9 t (r * r) (r * r * phaseCoeff .forward 1)
      (r * r * phaseCoeff .forward 5) (r * r * phaseCoeff .forward 1 * phaseCoeff .forward 5)
  rw [hH9_run]
  have htail := prep_tail_ket w8 w9 hw89 t
  dsimp only at htail
  simp only [map_add, map_smul, htail.1, htail.2.1, htail.2.2.1, htail.2.2.2, smul_smul]
  have hreord (x0 x1 x2 x3 : State) : x2 + x1 + x0 + x3 = x0 + x1 + x2 + x3 :=
    congrArg (· + x3) (by rw [add_right_comm x2 x1 x0, add_comm x2 x0, add_right_comm x0 x2 x1])
  rw [hreord]
  have hc := prep_coeffs
  dsimp only at hc
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]

private theorem sineFromPlus_post (w8 w9 : Wire) (hw89 : w8 ≠ w9) (t : BasisState)
    (a00 a10 a01 a11 : ℂ) :
    let t00 := (t[w8 ↦ false])[w9 ↦ false]
    let t10 := (t[w8 ↦ true])[w9 ↦ false]
    let t01 := (t[w8 ↦ false])[w9 ↦ true]
    let t11 := (t[w8 ↦ true])[w9 ↦ true]
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    Quantum.run [.H w9] (Quantum.run (cPhaseBlock w9 w8 3) (Quantum.run [.H w8]
      (a00 • ket t00 + a10 • ket t10 + a01 • ket t01 + a11 • ket t11))) =
    (r ^ 2 * (a00 + a10 + (a01 + a11) * phaseCoeff .forward 3)) • ket t00 +
    (r ^ 2 * (a00 - a10 + (a01 - a11) * phaseCoeff .inverse 3)) • ket t10 +
    (r ^ 2 * (a00 + a10 - (a01 + a11) * phaseCoeff .forward 3)) • ket t01 +
    (r ^ 2 * (a00 - a10 - (a01 - a11) * phaseCoeff .inverse 3)) • ket t11 := by
  have hw98 : w9 ≠ w8 := hw89.symm
  dsimp only
  let t00 := (t[w8 ↦ false])[w9 ↦ false]
  let t10 := (t[w8 ↦ true])[w9 ↦ false]
  let t01 := (t[w8 ↦ false])[w9 ↦ true]
  let t11 := (t[w8 ↦ true])[w9 ↦ true]
  have hst_w8 : t00 w8 = false ∧ t10 w8 = true ∧ t01 w8 = false ∧ t11 w8 = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_other, upd_same, hw89, hw98]
  have hst_w9 : t00 w9 = false ∧ t10 w9 = false ∧ t01 w9 = true ∧ t11 w9 = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [t00, t10, t01, t11, upd_same]
  simp only [Quantum.run_cons, Quantum.run_nil, LinearMap.id_apply]
  have h8 := step_H_w8 w8 w9 hw89 t a00 a10 a01 a11
  dsimp only at h8
  rw [h8]
  have hcp : Quantum.run (cPhaseBlock w9 w8 3)
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 + a10)) • ket t00 +
       ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 - a10)) • ket t10 +
       ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 + a11)) • ket t01 +
       ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 - a11)) • ket t11) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 + a10)) • ket t00 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 - a10)) • ket t10 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 + a11) * phaseCoeff .forward 3) • ket t01 +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 - a11) * phaseCoeff .inverse 3) • ket t11 := by
    simp only [map_add, map_smul, cPhaseBlock_ket w9 w8 hw98 3,
      hst_w8.1, hst_w8.2.1, hst_w8.2.2.1, hst_w8.2.2.2,
      hst_w9.1, hst_w9.2.1, hst_w9.2.2.1, hst_w9.2.2.2,
      Bool.false_eq_true, if_false, if_true, one_smul, smul_smul]
  change Quantum.applyGate (.H w9) (Quantum.run (cPhaseBlock w9 w8 3)
      (_ • ket t00 + _ • ket t10 + _ • ket t01 + _ • ket t11)) = _
  rw [hcp]
  have h9 := step_H_w9 w8 w9 t
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 + a10))
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a00 - a10))
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 + a11) * phaseCoeff .forward 3)
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a01 - a11) * phaseCoeff .inverse 3)
  dsimp only at h9
  change Quantum.applyGate (.H w9) (_ • ket (t[w8 ↦ false][w9 ↦ false]) +
    _ • ket (t[w8 ↦ true][w9 ↦ false]) + _ • ket (t[w8 ↦ false][w9 ↦ true]) +
    _ • ket (t[w8 ↦ true][w9 ↦ true])) = _
  rw [h9]
  congr 1; congr 1; congr 1
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring

private theorem sineFromPlus_amps (v : Nat) :
    let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let c : ℂ := ((Real.cos alpha2 : ℝ) : ℂ)
    let s : ℂ := ((Real.sin alpha2 : ℝ) : ℂ)
    let e1 : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
    let e2 : ℂ := Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
    let e3 : ℂ := Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
    let qm : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
    let a00 : ℂ := win2GPhase * r * (-s)
    let a10 : ℂ := win2GPhase * r * (-c) * e2
    let a01 : ℂ := win2GPhase * r * c * qm * e1
    let a11 : ℂ := win2GPhase * r * s * qm * e3
    let ce := fun u : Nat =>
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 10) * (u : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (u : ℝ) : ℝ) : ℂ))
    ce v * (r ^ 2 * (a00 + a10 + (a01 + a11) * phaseCoeff .forward 3)) = r ^ 2 * sineWeight 10 v ∧
    ce (v + 256) * (r ^ 2 * (a00 - a10 + (a01 - a11) * phaseCoeff .inverse 3)) = r ^ 2 * sineWeight 10 (v + 256) ∧
    ce (v + 512) * (r ^ 2 * (a00 + a10 - (a01 + a11) * phaseCoeff .forward 3)) = r ^ 2 * sineWeight 10 (v + 512) ∧
    ce (v + 768) * (r ^ 2 * (a00 - a10 - (a01 - a11) * phaseCoeff .inverse 3)) = r ^ 2 * sineWeight 10 (v + 768) := by
  dsimp only
  set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set c : ℂ := ((Real.cos alpha2 : ℝ) : ℂ)
  set s : ℂ := ((Real.sin alpha2 : ℝ) : ℂ)
  set e1 : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
  set e2 : ℂ := Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
  set e3 : ℂ := Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
  set qm : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
  have hq_fwd : qm * phaseCoeff .forward 3 = 1 := by
    dsimp only [qm]; unfold phaseCoeff phaseAngle
    rw [← Complex.exp_add]
    have : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) + Complex.I * ((2 * Real.pi / (2 : ℝ) ^ 3 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero]
  have hq_inv : qm * phaseCoeff .inverse 3 = -Complex.I := by
    dsimp only [qm]; unfold phaseCoeff phaseAngle
    rw [← Complex.exp_add]
    have : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) + Complex.I * ((-(2 * Real.pi / (2 : ℝ) ^ 3) : ℝ) : ℂ) =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, neg_mul, Complex.exp_neg, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hcent (u : Nat) :
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 10) * (u : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (u : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    have hreal : 2 * Real.pi / (2 : ℝ) ^ 10 * (u : ℝ) + 2 * Real.pi / (2 : ℝ) ^ 11 * (u : ℝ) =
        3 * Real.pi * (u : ℝ) / 1024 := by norm_num; ring
    have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
    simpa [Complex.ofReal_add, mul_add] using hC
  have hI_exp : Complex.I = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hmI_exp : -Complex.I = Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) := by
    rw [show Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hm1_exp : (-1 : ℂ) = Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) := by
    rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
  have hI_mul (z : ℂ) : Complex.I * z = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * z :=
    congrArg (· * z) hI_exp
  have hmI_mul (z : ℂ) : (-Complex.I) * z = Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) * z :=
    congrArg (· * z) hmI_exp
  have hm1_mul (z : ℂ) : (-1 : ℂ) * z = Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) * z :=
    congrArg (· * z) hm1_exp
  have h2pi_exp (x : ℝ) (k : ℤ) :
      Complex.exp (Complex.I * (((x + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((x : ℝ) : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hmatch (u : Nat) (s0 s1 s2 s3 : ℂ)
      (hs0 : s0 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 : ℝ) : ℂ)))
      (hs1 : s1 * e1 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 : ℝ) : ℂ)))
      (hs2 : s2 * e2 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 : ℝ) : ℂ))))
      (hs3 : s3 * e3 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 : ℝ) : ℂ)))) :
      (Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 10) * (u : ℝ) : ℝ) : ℂ)) *
       Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (u : ℝ) : ℝ) : ℂ))) *
      (r ^ 2 * (win2GPhase * r * (c * (s1 * e1 - s2 * e2) - s * (s0 - s3 * e3)))) =
      r ^ 2 * sineWeight 10 u := by
    rw [hcent u]
    unfold sineWeight
    calc Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ)) *
          (r ^ 2 * (win2GPhase * r * (c * (s1 * e1 - s2 * e2) - s * (s0 - s3 * e3))))
        = r ^ 2 * (win2GPhase * r *
            (c * (s1 * e1 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ)) -
                  s2 * e2 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ))) -
             s * (s0 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ)) -
                  s3 * e3 * Complex.exp (Complex.I * ((3 * Real.pi * (u : ℝ) / 1024 : ℝ) : ℂ))))) := by ring
      _ = _ := by rw [hs0, hs1, hs2, hs3]
  have hfactor00 :
      win2GPhase * r * (-s) + win2GPhase * r * (-c) * e2 +
        (win2GPhase * r * c * qm * e1 + win2GPhase * r * s * qm * e3) * phaseCoeff .forward 3 =
      win2GPhase * r * (c * (1 * e1 - 1 * e2) - s * (1 - 1 * e3)) := by
    calc _ = win2GPhase * r * (c * ((qm * phaseCoeff .forward 3) * e1 - e2) -
          s * (1 - (qm * phaseCoeff .forward 3) * e3)) := by ring
      _ = _ := by rw [hq_fwd]; ring
  have hfactor10 :
      win2GPhase * r * (-s) - win2GPhase * r * (-c) * e2 +
        (win2GPhase * r * c * qm * e1 - win2GPhase * r * s * qm * e3) * phaseCoeff .inverse 3 =
      win2GPhase * r * (c * ((-Complex.I) * e1 - (-1) * e2) - s * (1 - Complex.I * e3)) := by
    calc _ = win2GPhase * r * (c * ((qm * phaseCoeff .inverse 3) * e1 + e2) -
          s * (1 + (qm * phaseCoeff .inverse 3) * e3)) := by ring
      _ = _ := by rw [hq_inv]; ring
  have hfactor01 :
      win2GPhase * r * (-s) + win2GPhase * r * (-c) * e2 -
        (win2GPhase * r * c * qm * e1 + win2GPhase * r * s * qm * e3) * phaseCoeff .forward 3 =
      win2GPhase * r * (c * ((-1) * e1 - 1 * e2) - s * (1 - (-1) * e3)) := by
    calc _ = win2GPhase * r * (c * (-(qm * phaseCoeff .forward 3) * e1 - e2) -
          s * (1 + (qm * phaseCoeff .forward 3) * e3)) := by ring
      _ = _ := by rw [hq_fwd]; ring
  have hfactor11 :
      win2GPhase * r * (-s) - win2GPhase * r * (-c) * e2 -
        (win2GPhase * r * c * qm * e1 - win2GPhase * r * s * qm * e3) * phaseCoeff .inverse 3 =
      win2GPhase * r * (c * (Complex.I * e1 - (-1) * e2) - s * (1 - (-Complex.I) * e3)) := by
    calc _ = win2GPhase * r * (c * (-(qm * phaseCoeff .inverse 3) * e1 + e2) -
          s * (1 - (qm * phaseCoeff .inverse 3) * e3)) := by ring
      _ = _ := by rw [hq_inv]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfactor00]
    exact hmatch v 1 1 1 1
      (by simp only [one_mul]; rw [show (2 : ℝ) ^ 10 = 1024 by norm_num])
      (by dsimp only [e1]; rw [one_mul, ← Complex.exp_add]; congr 1
          have : -(2 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * (v : ℝ) / 1024 =
              Real.pi * (v : ℝ) / (2 : ℝ) ^ 10 := by norm_num; ring
          simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this)
      (by dsimp only [e2]; rw [one_mul, ← Complex.exp_add]; congr 1
          have : -(4 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * (v : ℝ) / 1024 =
              -(Real.pi * (v : ℝ) / (2 : ℝ) ^ 10) := by norm_num; ring
          simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this)
      (by dsimp only [e3]; rw [one_mul, ← Complex.exp_add]; congr 1
          have : -(6 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * (v : ℝ) / 1024 =
              -(3 * Real.pi * (v : ℝ) / (2 : ℝ) ^ 10) := by norm_num; ring
          simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this)
  · rw [hfactor10]
    exact hmatch (v + 256) 1 (-Complex.I) (-1) Complex.I
      (by simp only [one_mul]; rw [show (2 : ℝ) ^ 10 = 1024 by norm_num])
      (by dsimp only [e1]; rw [hmI_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1
          have : -(Real.pi / 2) + -(2 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 256 : Nat) : ℝ) / 1024 =
              Real.pi * ((v + 256 : Nat) : ℝ) / (2 : ℝ) ^ 10 := by push_cast; norm_num; ring
          simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this)
      (by dsimp only [e2]; rw [hm1_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * (Real.pi : ℂ) + -(Complex.I * ((4 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 256 : Nat) : ℝ) / 1024 : ℝ) : ℂ) =
              Complex.I * (((-(Real.pi * ((v + 256 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi + -(4 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 256 : Nat) : ℝ) / 1024 =
                -(Real.pi * ((v + 256 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; norm_num; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
      (by dsimp only [e3]; rw [hI_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + -(Complex.I * ((6 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 256 : Nat) : ℝ) / 1024 : ℝ) : ℂ) =
              Complex.I * (((-(3 * Real.pi * ((v + 256 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi / 2 + -(6 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 256 : Nat) : ℝ) / 1024 =
                -(3 * Real.pi * ((v + 256 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; norm_num; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
  · rw [hfactor01]
    exact hmatch (v + 512) 1 (-1) 1 (-1)
      (by simp only [one_mul]; rw [show (2 : ℝ) ^ 10 = 1024 by norm_num])
      (by dsimp only [e1]; rw [hm1_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * (Real.pi : ℂ) + -(Complex.I * ((2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 512 : Nat) : ℝ) / 1024 : ℝ) : ℂ) =
              Complex.I * (((Real.pi * ((v + 512 : Nat) : ℝ) / (2 : ℝ) ^ 10 + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi + -(2 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 512 : Nat) : ℝ) / 1024 =
                Real.pi * ((v + 512 : Nat) : ℝ) / (2 : ℝ) ^ 10 + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; norm_num; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp])
      (by dsimp only [e2]; rw [one_mul, ← Complex.exp_add]
          have h1 : -(Complex.I * ((4 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 512 : Nat) : ℝ) / 1024 : ℝ) : ℂ) =
              Complex.I * (((-(Real.pi * ((v + 512 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : -(4 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 512 : Nat) : ℝ) / 1024 =
                -(Real.pi * ((v + 512 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; norm_num; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
      (by dsimp only [e3]; rw [hm1_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * (Real.pi : ℂ) + -(Complex.I * ((6 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 512 : Nat) : ℝ) / 1024 : ℝ) : ℂ) =
              Complex.I * (((-(3 * Real.pi * ((v + 512 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((2 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi + -(6 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 512 : Nat) : ℝ) / 1024 =
                -(3 * Real.pi * ((v + 512 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; norm_num; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
  · rw [hfactor11]
    exact hmatch (v + 768) 1 Complex.I (-1) (-Complex.I)
      (by simp only [one_mul]; rw [show (2 : ℝ) ^ 10 = 1024 by norm_num])
      (by dsimp only [e1]; rw [hI_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + -(Complex.I * ((2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 768 : Nat) : ℝ) / 1024 : ℝ) : ℂ) =
              Complex.I * (((Real.pi * ((v + 768 : Nat) : ℝ) / (2 : ℝ) ^ 10 + ((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi / 2 + -(2 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 768 : Nat) : ℝ) / 1024 =
                Real.pi * ((v + 768 : Nat) : ℝ) / (2 : ℝ) ^ 10 + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; norm_num; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp])
      (by dsimp only [e2]; rw [hm1_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * (Real.pi : ℂ) + -(Complex.I * ((4 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 768 : Nat) : ℝ) / 1024 : ℝ) : ℂ) =
              Complex.I * (((-(Real.pi * ((v + 768 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((2 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : Real.pi + -(4 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 768 : Nat) : ℝ) / 1024 =
                -(Real.pi * ((v + 768 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; norm_num; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])
      (by dsimp only [e3]; rw [hmI_mul, ← Complex.exp_add, ← Complex.exp_add]
          have h1 : Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) + -(Complex.I * ((6 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) +
              Complex.I * ((3 * Real.pi * ((v + 768 : Nat) : ℝ) / 1024 : ℝ) : ℂ) =
              Complex.I * (((-(3 * Real.pi * ((v + 768 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((2 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
            have : -(Real.pi / 2) + -(6 * Real.pi * (v : ℝ) / 1024) + 3 * Real.pi * ((v + 768 : Nat) : ℝ) / 1024 =
                -(3 * Real.pi * ((v + 768 : Nat) : ℝ) / (2 : ℝ) ^ 10) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
              push_cast; norm_num; ring
            simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using congrArg (fun x : ℝ => Complex.I * (x : ℂ)) this
          rw [h1, h2pi_exp]; congr 1; simp [Complex.ofReal_neg])

private theorem sineFromPlus_run (ws : List Wire) (ψ : State) :
    Quantum.run (sineFromPlus ws) ψ =
    Quantum.run (centerLoop ws 10) (Quantum.run (centerLoop ws 11)
      (Quantum.run [.H (ws.getD 9 0)] (Quantum.run (cPhaseBlock (ws.getD 9 0) (ws.getD 8 0) 3)
        (Quantum.run [.H (ws.getD 8 0)] (Quantum.run (cPhaseLoop (ws.getD 8 0) (ws.take 8) 10)
          (Quantum.run (cPhaseLoop (ws.getD 9 0) (ws.take 8) 11)
            (Quantum.run
              ([.P .forward 1 (ws.getD 8 0), .P .forward 5 (ws.getD 9 0), .H (ws.getD 9 0),
                .X (ws.getD 9 0), .P .forward 2 (ws.getD 9 0), .CX (ws.getD 8 0) (ws.getD 9 0),
                .P .inverse 2 (ws.getD 8 0), .P .forward 10 (ws.getD 8 0),
                .P .inverse 2 (ws.getD 9 0), .P .forward 11 (ws.getD 9 0)] : Circuit) ψ))))))) := by
  unfold sineFromPlus
  simp only [Quantum.run_append]

private theorem sineFromPlus_cphase (lo8 : List Wire) (w8 w9 : Wire) (hw89 : w8 ≠ w9)
    (hlo_len : lo8.length = 8) (hw8_not_lo : w8 ∉ lo8) (hw9_not_lo : w9 ∉ lo8)
    (t : BasisState) (v : Nat) (ht_lo : tableAddressValue lo8 t = v) :
    let e1 : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
    let e2 : ℂ := Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
    let e3 : ℂ := Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
    let qm : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
    Quantum.run (cPhaseLoop w8 lo8 10) (Quantum.run (cPhaseLoop w9 lo8 11)
      ((win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.sin alpha2 : ℝ) : ℂ))) •
          ket ((t[w8 ↦ false])[w9 ↦ false]) +
       (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha2 : ℝ) : ℂ)) *
         phaseCoeff .inverse 2 * phaseCoeff .forward 10) •
          ket ((t[w8 ↦ true])[w9 ↦ false]) +
       (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha2 : ℝ) : ℂ) *
         phaseCoeff .inverse 2 * phaseCoeff .forward 11) •
          ket ((t[w8 ↦ false])[w9 ↦ true]) +
       (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha2 : ℝ) : ℂ) *
         phaseCoeff .inverse 2 * phaseCoeff .forward 10 *
         phaseCoeff .inverse 2 * phaseCoeff .forward 11) •
          ket ((t[w8 ↦ true])[w9 ↦ true]))) =
    (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.sin alpha2 : ℝ) : ℂ))) •
        ket ((t[w8 ↦ false])[w9 ↦ false]) +
    (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha2 : ℝ) : ℂ)) * e2) •
        ket ((t[w8 ↦ true])[w9 ↦ false]) +
    (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha2 : ℝ) : ℂ) * qm * e1) •
        ket ((t[w8 ↦ false])[w9 ↦ true]) +
    (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha2 : ℝ) : ℂ) * qm * e3) •
        ket ((t[w8 ↦ true])[w9 ↦ true]) := by
  dsimp only
  have hw98 : w9 ≠ w8 := hw89.symm
  have hst_w8 : ((t[w8 ↦ false])[w9 ↦ false]) w8 = false ∧ ((t[w8 ↦ true])[w9 ↦ false]) w8 = true ∧
      ((t[w8 ↦ false])[w9 ↦ true]) w8 = false ∧ ((t[w8 ↦ true])[w9 ↦ true]) w8 = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [upd_other, upd_same, hw89, hw98]
  have hst_w9 : ((t[w8 ↦ false])[w9 ↦ false]) w9 = false ∧ ((t[w8 ↦ true])[w9 ↦ false]) w9 = false ∧
      ((t[w8 ↦ false])[w9 ↦ true]) w9 = true ∧ ((t[w8 ↦ true])[w9 ↦ true]) w9 = true := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [upd_same]
  have hlo_eq : ∀ b8 b9, tableAddressValue lo8 ((t[w8 ↦ b8])[w9 ↦ b9]) = v := by
    intro b8 b9
    refine (tableAddressValue_congr lo8 _ t (fun w hw => ?_)).trans ht_lo
    rw [upd_other _ w9 b9 (fun h => hw9_not_lo (h ▸ hw)),
        upd_other _ w8 b8 (fun h => hw8_not_lo (h ▸ hw))]
  have hlo10 : tableAddressValue lo8 ((t[w8 ↦ true])[w9 ↦ false]) = v := hlo_eq true false
  have hlo01 : tableAddressValue lo8 ((t[w8 ↦ false])[w9 ↦ true]) = v := hlo_eq false true
  have hlo11 : tableAddressValue lo8 ((t[w8 ↦ true])[w9 ↦ true]) = v := hlo_eq true true
  simp only [map_add, map_smul,
    cPhaseLoop_ket w9 lo8 11 hw9_not_lo (by rw [hlo_len]; decide),
    cPhaseLoop_ket w8 lo8 10 hw8_not_lo (by rw [hlo_len]; decide),
    hst_w9.1, hst_w9.2.1, hst_w9.2.2.1, hst_w9.2.2.2,
    hst_w8.1, hst_w8.2.1, hst_w8.2.2.1, hst_w8.2.2.2,
    Bool.false_eq_true, if_false, if_true, one_smul, smul_smul, hlo_len, hlo10, hlo01, hlo11]
  set e1 : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
  set e2 : ℂ := Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
  set e3 : ℂ := Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)))
  set qm : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))
  have hph8 : phaseCoeff .inverse 2 * phaseCoeff .forward 10 *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 10) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      e2 := by
    dsimp only [e2]; simp only [phaseCoeff, phaseAngle, ← Complex.exp_add]
    congr 1
    have hreal : -(2 * Real.pi / (2 : ℝ) ^ 2) + 2 * Real.pi / (2 : ℝ) ^ 10 +
        2 * Real.pi / (2 : ℝ) ^ 10 * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) =
        -(4 * Real.pi * (v : ℝ) / 1024) := by norm_num; ring
    have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
    simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using hC
  have hph9 : phaseCoeff .inverse 2 * phaseCoeff .forward 11 *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-(Real.pi / 4) - 2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) := by
    simp only [phaseCoeff, phaseAngle, ← Complex.exp_add]
    congr 1
    have hreal : -(2 * Real.pi / (2 : ℝ) ^ 2) + 2 * Real.pi / (2 : ℝ) ^ 11 +
        2 * Real.pi / (2 : ℝ) ^ 11 * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) =
        -(Real.pi / 4) - 2 * Real.pi * (v : ℝ) / 1024 := by norm_num; ring
    have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
    simpa [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sub, mul_add, mul_sub] using hC
  have hph9' : Complex.exp (Complex.I * ((-(Real.pi / 4) - 2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ)) = qm * e1 := by
    dsimp only [qm, e1]; rw [← Complex.exp_add]; congr 1
    simp [Complex.ofReal_sub, Complex.ofReal_neg, mul_sub]; ring
  have he12 : e1 * e2 = e3 := by
    dsimp only [e1, e2, e3]; rw [← Complex.exp_add]; congr 1
    have hreal : -(2 * Real.pi * (v : ℝ) / 1024) + -(4 * Real.pi * (v : ℝ) / 1024) =
        -(6 * Real.pi * (v : ℝ) / 1024) := by ring
    have hC := congrArg (fun x : ℝ => Complex.I * (x : ℂ)) hreal
    simpa [Complex.ofReal_add, Complex.ofReal_neg, mul_add] using hC
  have hc10 :
      win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha2 : ℝ) : ℂ)) *
        phaseCoeff .inverse 2 * phaseCoeff .forward 10 *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 10) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha2 : ℝ) : ℂ)) * e2 := by
    rw [← hph8]; ring
  have hc01 :
      win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha2 : ℝ) : ℂ) *
        phaseCoeff .inverse 2 * phaseCoeff .forward 11 *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha2 : ℝ) : ℂ) * qm * e1 := by
    rw [mul_assoc _ qm e1, ← hph9', ← hph9]; ring
  have hc11 :
      win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha2 : ℝ) : ℂ) *
        phaseCoeff .inverse 2 * phaseCoeff .forward 10 *
        phaseCoeff .inverse 2 * phaseCoeff .forward 11 *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 10) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) =
      win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha2 : ℝ) : ℂ) * qm * e3 := by
    rw [← he12, ← hph8]
    have : qm * e1 = phaseCoeff .inverse 2 * phaseCoeff .forward 11 *
        Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ)) :=
      hph9'.symm.trans hph9.symm
    calc _ = win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha2 : ℝ) : ℂ) *
          (phaseCoeff .inverse 2 * phaseCoeff .forward 11 *
            Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ))) *
          (phaseCoeff .inverse 2 * phaseCoeff .forward 10 *
            Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 10) * (((2 ^ 8 - 1 : Nat) : ℝ) - 2 * (v : ℝ)) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [← this]; ring
  rw [hc10, hc01, hc11]

/-- Exact action of 2-mode `sineFromPlus ws` after `ws.map Gate.H` on any clean 10-wire bank `ws`. -/
theorem sineFromPlus_ket (ws : List Wire) (hl : ws.length = 10) (hnd : ws.Nodup)
    (s : BasisState) (hclean : Clean ws s) :
    Quantum.run (sineFromPlus ws) (Quantum.run (ws.map Gate.H) (ket s)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 10) •
        ((fourierOutcomes 10).map (fun bs =>
          sineWeight 10 (boolWordToNat bs) • ket (phaseWordState ws bs s))).sum := by
  let lo8 := ws.take 8
  let w8 := ws.getD 8 0
  let w9 := ws.getD 9 0
  have hws : ws = lo8 ++ [w8, w9] := ws_split_8_2 ws hl
  have hlo_len : lo8.length = 8 := by simp [lo8, hl]
  have hnd' : (lo8 ++ [w8, w9]).Nodup := by rwa [← hws]
  have hlo_nd : lo8.Nodup := (List.nodup_append.mp hnd').1
  have h89_nd : [w8, w9].Nodup := (List.nodup_append.mp hnd').2.1
  have hw89 : w8 ≠ w9 := by simp at h89_nd; exact h89_nd
  have hw8_not_lo : w8 ∉ lo8 := fun hm => (List.nodup_append.mp hnd').2.2 w8 hm w8 (by simp) rfl
  have hw9_not_lo : w9 ∉ lo8 := fun hm => (List.nodup_append.mp hnd').2.2 w9 hm w9 (by simp) rfl
  have hclean_lo : Clean lo8 s := fun w hw => hclean w (by rw [hws]; exact List.mem_append_left _ hw)
  have hclean_w8 : s w8 = false := hclean w8 (by rw [hws]; simp)
  have hclean_w9 : s w9 = false := hclean w9 (by rw [hws]; simp)
  have hH_split : Quantum.run (ws.map Gate.H) (ket s) =
      Quantum.run [.H w8, .H w9] (Quantum.run (lo8.map Gate.H) (ket s)) := by
    rw [hws, List.map_append, Quantum.run_append]; rfl
  rw [hH_split, phaseHadamards_uniform lo8 hlo_nd s hclean_lo, hlo_len]
  simp only [phaseUniformSum, hlo_len, map_smul, stateLinear_list_sum, List.map_map, Function.comp_def]
  have hcenter (u : Nat) (x : ℂ) (st : BasisState) (hu : tableAddressValue ws st = u) :
      Quantum.run (centerLoop ws 10) (Quantum.run (centerLoop ws 11) (x • ket st)) =
      (Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 10) * (u : ℝ) : ℝ) : ℂ)) *
       Complex.exp (Complex.I * (((2 * Real.pi / (2 : ℝ) ^ 11) * (u : ℝ) : ℝ) : ℂ)) * x) • ket st := by
    simp only [map_smul, centerLoop_ket ws 11 (by omega), centerLoop_ket ws 10 (by omega), hu, smul_smul]
    congr 1; ring
  have hswap4 (x0 x1 x2 x3 : State) : x0 + x1 + x2 + x3 = x0 + x2 + x1 + x3 :=
    congrArg (· + x3) (add_right_comm x0 x1 x2)
  have hterm (bs : List Bool) (hbs : bs ∈ fourierOutcomes 8) :
      Quantum.run (sineFromPlus ws) (Quantum.run [.H w8, .H w9] (ket (phaseWordState lo8 bs s))) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) •
        (sineWeight 10 (boolWordToNat (bs ++ [false, false])) • ket (phaseWordState ws (bs ++ [false, false]) s) +
         sineWeight 10 (boolWordToNat (bs ++ [false, true])) • ket (phaseWordState ws (bs ++ [false, true]) s) +
         sineWeight 10 (boolWordToNat (bs ++ [true, false])) • ket (phaseWordState ws (bs ++ [true, false]) s) +
         sineWeight 10 (boolWordToNat (bs ++ [true, true])) • ket (phaseWordState ws (bs ++ [true, true]) s)) := by
    have hbl : bs.length = 8 := (fourierOutcomes_mem 8 bs).mp hbs
    let t := phaseWordState lo8 bs s
    have ht_w8 : t w8 = false := (phaseWordState_frame lo8 bs s w8 hw8_not_lo).trans hclean_w8
    have ht_w9 : t w9 = false := (phaseWordState_frame lo8 bs s w9 hw9_not_lo).trans hclean_w9
    set v : Nat := boolWordToNat bs
    have ht_lo : tableAddressValue lo8 t = v :=
      tableAddressValue_phaseWordState lo8 hlo_nd bs (hbl.trans hlo_len.symm) s
    rw [sineFromPlus_run ws, sineFromPlus_prep w8 w9 hw89 t ht_w8 ht_w9]
    have hcp := sineFromPlus_cphase lo8 w8 w9 hw89 hlo_len hw8_not_lo hw9_not_lo t v ht_lo
    dsimp only at hcp
    rw [hcp]
    have hpost := sineFromPlus_post w8 w9 hw89 t
      (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.sin alpha2 : ℝ) : ℂ)))
      (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-((Real.cos alpha2 : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((4 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ))))
      (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.cos alpha2 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((2 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ))))
      (win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sin alpha2 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * ((6 * Real.pi * (v : ℝ) / 1024 : ℝ) : ℂ))))
    dsimp only at hpost
    rw [hpost]
    have ht00' : (t[w8 ↦ false])[w9 ↦ false] = phaseWordState ws (bs ++ [false, false]) s := by
      rw [hws, phaseWordState_append lo8 ([w8, w9]) bs ([false, false]) (hbl.trans hlo_len.symm) s]; rfl
    have ht10' : (t[w8 ↦ true])[w9 ↦ false] = phaseWordState ws (bs ++ [true, false]) s := by
      rw [hws, phaseWordState_append lo8 ([w8, w9]) bs ([true, false]) (hbl.trans hlo_len.symm) s]; rfl
    have ht01' : (t[w8 ↦ false])[w9 ↦ true] = phaseWordState ws (bs ++ [false, true]) s := by
      rw [hws, phaseWordState_append lo8 ([w8, w9]) bs ([false, true]) (hbl.trans hlo_len.symm) s]; rfl
    have ht11' : (t[w8 ↦ true])[w9 ↦ true] = phaseWordState ws (bs ++ [true, true]) s := by
      rw [hws, phaseWordState_append lo8 ([w8, w9]) bs ([true, true]) (hbl.trans hlo_len.symm) s]; rfl
    have haddr00 : tableAddressValue ws (phaseWordState ws (bs ++ [false, false]) s) = v := by
      rw [tableAddressValue_phaseWordState ws hnd _ (by simp [hbl, hl]) s, boolWordToNat_append, hbl]
      simp [boolWordToNat, v]
    have haddr10 : tableAddressValue ws (phaseWordState ws (bs ++ [true, false]) s) = v + 256 := by
      rw [tableAddressValue_phaseWordState ws hnd _ (by simp [hbl, hl]) s, boolWordToNat_append, hbl]
      simp [boolWordToNat, v]
    have haddr01 : tableAddressValue ws (phaseWordState ws (bs ++ [false, true]) s) = v + 512 := by
      rw [tableAddressValue_phaseWordState ws hnd _ (by simp [hbl, hl]) s, boolWordToNat_append, hbl]
      simp [boolWordToNat, v]
    have haddr11 : tableAddressValue ws (phaseWordState ws (bs ++ [true, true]) s) = v + 768 := by
      rw [tableAddressValue_phaseWordState ws hnd _ (by simp [hbl, hl]) s, boolWordToNat_append, hbl]
      simp [boolWordToNat, v]
    have hv00 : boolWordToNat (bs ++ [false, false]) = v := by
      rw [boolWordToNat_append, hbl]; simp [boolWordToNat, v]
    have hv10 : boolWordToNat (bs ++ [true, false]) = v + 256 := by
      rw [boolWordToNat_append, hbl]; simp [boolWordToNat, v]
    have hv01 : boolWordToNat (bs ++ [false, true]) = v + 512 := by
      rw [boolWordToNat_append, hbl]; simp [boolWordToNat, v]
    have hv11 : boolWordToNat (bs ++ [true, true]) = v + 768 := by
      rw [boolWordToNat_append, hbl]; simp [boolWordToNat, v]
    rw [ht00', ht10', ht01', ht11', hv00, hv10, hv01, hv11]
    simp only [map_add]
    rw [hcenter v _ _ haddr00, hcenter (v + 256) _ _ haddr10,
      hcenter (v + 512) _ _ haddr01, hcenter (v + 768) _ _ haddr11]
    have hamps := sineFromPlus_amps v
    dsimp only at hamps
    rw [hamps.1, hamps.2.1, hamps.2.2.1, hamps.2.2.2]
    simp only [smul_add, smul_smul]
    exact hswap4 _ _ _ _
  have hmap : ((fourierOutcomes 8).map (fun bs =>
      Quantum.run (sineFromPlus ws) (Quantum.run [.H w8, .H w9] (ket (phaseWordState lo8 bs s))))).sum =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) •
        ((fourierOutcomes 10).map (fun bs =>
          sineWeight 10 (boolWordToNat bs) • ket (phaseWordState ws bs s))).sum := by
    rw [List.map_congr_left hterm]
    rw [show (10 : Nat) = 8 + 2 from rfl, fourierOutcomes_add 8 2, fourierOutcomes_two]
    simp only [List.map_cons, List.map_nil, List.map_flatMap, List.flatMap_map]
    have hflat : ∀ (xs : List (List Bool)) (f : List Bool → State),
        (xs.flatMap (fun a =>
          [f (a ++ [false, false]), f (a ++ [false, true]), f (a ++ [true, false]), f (a ++ [true, true])])).sum =
        (xs.map (fun a =>
          f (a ++ [false, false]) + f (a ++ [false, true]) + f (a ++ [true, false]) + f (a ++ [true, true]))).sum := by
      intro xs f; induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, add_assoc]
    rw [hflat (fourierOutcomes 8) (fun bs =>
      sineWeight (8 + 2) (boolWordToNat bs) • ket (phaseWordState ws bs s))]
    have hsmul : ∀ (xs : List (List Bool)) (c : ℂ) (f : List Bool → State),
        (xs.map (fun a => c • f a)).sum = c • (xs.map f).sum := by
      intro xs c f; induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, smul_add]
    exact hsmul _ _ _
  rw [hmap, smul_smul, ← pow_add]

/-! ### Static properties of `sineFromPlus` -/

theorem cPhaseLoop_wf (c : Wire) : ∀ (ts : List Wire) (k : Nat),
    c ∉ ts → CircuitWellFormed (cPhaseLoop c ts k)
  | [], _, _ => by simp [cPhaseLoop, CircuitWellFormed]
  | t :: ts, k, hc => by
    rw [cPhaseLoop, circuitWellFormed_append]
    have hne : c ≠ t := fun h => hc (h ▸ List.mem_cons_self)
    exact ⟨by simp [cPhaseBlock, CircuitWellFormed, Gate.WellFormed, hne],
      cPhaseLoop_wf c ts (k - 1) (fun h => hc (List.mem_cons_of_mem _ h))⟩

theorem centerLoop_wf : ∀ (ts : List Wire) (k : Nat), CircuitWellFormed (centerLoop ts k)
  | [], _ => by simp [centerLoop, CircuitWellFormed]
  | t :: ts, k => by
    rw [centerLoop, CircuitWellFormed, List.forall_mem_cons]
    exact ⟨trivial, centerLoop_wf ts (k - 1)⟩

theorem sineFromPlus_wellFormed (ws : List Wire) (hl : ws.length = 10) (hnd : ws.Nodup) :
    CircuitWellFormed (sineFromPlus ws) := by
  let lo8 := ws.take 8
  let w8 := ws.getD 8 0
  let w9 := ws.getD 9 0
  have hws : ws = lo8 ++ [w8, w9] := ws_split_8_2 ws hl
  have hnd' : (lo8 ++ [w8, w9]).Nodup := by rwa [← hws]
  have h89_nd : [w8, w9].Nodup := (List.nodup_append.mp hnd').2.1
  have hw89 : w8 ≠ w9 := by simp at h89_nd; exact h89_nd
  have hw98 : w9 ≠ w8 := hw89.symm
  have hw8_not_lo : w8 ∉ lo8 := fun hm => (List.nodup_append.mp hnd').2.2 w8 hm w8 (by simp) rfl
  have hw9_not_lo : w9 ∉ lo8 := fun hm => (List.nodup_append.mp hnd').2.2 w9 hm w9 (by simp) rfl
  have hw89' : ws[8]?.getD 0 ≠ ws[9]?.getD 0 := by simpa [w8, w9] using hw89
  have hw98' : ws[9]?.getD 0 ≠ ws[8]?.getD 0 := hw89'.symm
  unfold sineFromPlus
  simp only [circuitWellFormed_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, cPhaseLoop_wf w9 lo8 11 hw9_not_lo⟩, cPhaseLoop_wf w8 lo8 10 hw8_not_lo⟩,
    by simp [CircuitWellFormed, Gate.WellFormed]⟩,
    by simp [cPhaseBlock, CircuitWellFormed, Gate.WellFormed, hw89', hw98']⟩,
    by simp [CircuitWellFormed, Gate.WellFormed]⟩,
    centerLoop_wf ws 11⟩, centerLoop_wf ws 10⟩
  simp [CircuitWellFormed, Gate.WellFormed, hw89']

theorem cPhaseLoop_wires (c : Wire) : ∀ (ts : List Wire) (k : Nat),
    circuitWires (cPhaseLoop c ts k) ⊆ c :: ts
  | [], _, _, h => by simp [cPhaseLoop, circuitWires] at h
  | t :: ts, k, w, h => by
    rw [cPhaseLoop, MeasuredClear.circuitWires_append] at h
    rcases List.mem_append.mp h with h | h
    · simp only [cPhaseBlock, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | (rfl | rfl) | rfl | (rfl | rfl) <;> simp
    · have hw := cPhaseLoop_wires c ts (k - 1) h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)

theorem centerLoop_wires : ∀ (ts : List Wire) (k : Nat), circuitWires (centerLoop ts k) ⊆ ts
  | [], _, _, h => by simp [centerLoop, circuitWires] at h
  | t :: ts, k, w, h => by
    simp only [centerLoop, circuitWires, List.flatMap_cons, gateWires, List.mem_append,
      List.mem_singleton] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (centerLoop_wires ts (k - 1) h)

theorem sineFromPlus_wires (ws : List Wire) (hl : ws.length = 10) :
    circuitWires (sineFromPlus ws) ⊆ ws := by
  have hw8_mem : ws.getD 8 0 ∈ ws := by
    rw [List.getD_eq_getElem _ _ (by omega : 8 < ws.length)]
    exact List.getElem_mem (by omega)
  have hw9_mem : ws.getD 9 0 ∈ ws := by
    rw [List.getD_eq_getElem _ _ (by omega : 9 < ws.length)]
    exact List.getElem_mem (by omega)
  unfold sineFromPlus
  intro w hw
  simp only [MeasuredClear.circuitWires_append, List.mem_append] at hw
  rcases hw with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · simp only [circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil, List.mem_append,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | (rfl | rfl) | rfl | rfl | rfl | rfl <;>
      first | exact hw8_mem | exact hw9_mem
  · have h := cPhaseLoop_wires _ _ 11 h2
    rcases List.mem_cons.mp h with rfl | h
    · exact hw9_mem
    · exact List.mem_of_mem_take h
  · have h := cPhaseLoop_wires _ _ 10 h3
    rcases List.mem_cons.mp h with rfl | h
    · exact hw8_mem
    · exact List.mem_of_mem_take h
  · simp only [circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false] at h4
    subst h4; exact hw8_mem
  · simp only [cPhaseBlock, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h5
    rcases h5 with rfl | (rfl | rfl) | rfl | (rfl | rfl) <;>
      first | exact hw8_mem | exact hw9_mem
  · simp only [circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false] at h6
    subst h6; exact hw9_mem
  · exact centerLoop_wires ws 11 h7
  · exact centerLoop_wires ws 10 h8

theorem cPhaseLoop_length (c : Wire) : ∀ (ts : List Wire) (k : Nat),
    (cPhaseLoop c ts k).length = 4 * ts.length
  | [], _ => rfl
  | t :: ts, k => by
    rw [cPhaseLoop, List.length_append, cPhaseLoop_length c ts (k - 1)]
    simp [cPhaseBlock]; omega

theorem centerLoop_length : ∀ (ts : List Wire) (k : Nat), (centerLoop ts k).length = ts.length
  | [], _ => rfl
  | _ :: ts, k => by simp [centerLoop, centerLoop_length ts (k - 1)]

theorem sineFromPlus_length (ws : List Wire) (hl : ws.length = 10) :
    (sineFromPlus ws).length = 100 := by
  unfold sineFromPlus
  simp only [List.length_append, List.length_cons, List.length_nil, cPhaseLoop_length,
    centerLoop_length, cPhaseBlock, List.length_take, hl]
  decide

theorem literalProgram_weight4_eq {n s : Nat} (c : Circuit) :
    ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) c) =
      (c.map ConditionalCatalyst.weightedLiteral).sum := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change ConditionalCatalyst.weight4 (.gate (.literal g) (literalProgram gs)) = _
    simp [ConditionalCatalyst.weight4, ih]

theorem literalProgram_added_eq {n s : Nat} (c : Circuit) :
    AndGadget.added (literalProgram (n := n) (s := s) c) =
      (c.map (fun g => match g with | .CCX _ _ _ => 1 | _ => 0)).sum := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change AndGadget.added (.gate (.literal g) (literalProgram gs)) = _
    cases g <;> simp [AndGadget.added, ih]

theorem cPhaseLoop_weight4 (c : Wire) : ∀ (ts : List Wire) (k : Nat),
    ts.length + 2 ≤ k →
    ((cPhaseLoop c ts k).map ConditionalCatalyst.weightedLiteral).sum = 2 * ts.length
  | [], _, _ => rfl
  | t :: ts, k, hk => by
    have hk2 : k ≠ 2 := by simp at hk; omega
    have hk' : ts.length + 2 ≤ k - 1 := by simp at hk; omega
    rw [cPhaseLoop, List.map_append, List.sum_append, cPhaseLoop_weight4 c ts (k - 1) hk']
    simp [cPhaseBlock, ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost, hk2]
    omega

theorem centerLoop_weight4 : ∀ (ts : List Wire) (k : Nat),
    k = ts.length + 1 → 1 ≤ ts.length →
    ((centerLoop ts k).map ConditionalCatalyst.weightedLiteral).sum = ts.length - 1
  | [], _, _, h1 => by simp at h1
  | [t], k, hk, _ => by
    have hk2 : k = 2 := by simp at hk; omega
    subst hk2
    simp [centerLoop, ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost]
  | t :: t2 :: ts, k, hk, _ => by
    have hk2 : k ≠ 2 := by simp at hk; omega
    have hk' : k - 1 = (t2 :: ts).length + 1 := by simp at hk ⊢; omega
    rw [centerLoop, List.map_cons, List.sum_cons, centerLoop_weight4 (t2 :: ts) (k - 1) hk' (by simp)]
    simp [ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost, hk2]
    omega

theorem centerLoop_weight4_eq : ∀ (ts : List Wire) (k : Nat),
    k = ts.length → 2 ≤ ts.length →
    ((centerLoop ts k).map ConditionalCatalyst.weightedLiteral).sum = ts.length - 1
  | [], _, _, h2 => by simp at h2
  | [_], _, _, h2 => by simp at h2
  | [t1, t2], k, hk, _ => by
    have hk2 : k = 2 := by simp at hk; omega
    subst hk2
    simp [centerLoop, ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost]
  | t :: t1 :: t2 :: ts, k, hk, _ => by
    have hk2 : k ≠ 2 := by simp at hk; omega
    have hk' : k - 1 = (t1 :: t2 :: ts).length := by simp at hk ⊢; omega
    rw [centerLoop, List.map_cons, List.sum_cons, centerLoop_weight4_eq (t1 :: t2 :: ts) (k - 1) hk' (by simp)]
    simp [ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
      ConditionalCatalyst.phaseTwoGate, tCost, hk2]
    omega

theorem sineFromPlus_weight4 {n s : Nat} (ws : List Wire) (hl : ws.length = 10) :
    ConditionalCatalyst.weight4 (literalProgram (n := n) (s := s) (sineFromPlus ws)) = 56 := by
  rw [literalProgram_weight4_eq]
  unfold sineFromPlus
  simp only [List.map_append, List.sum_append]
  rw [cPhaseLoop_weight4 _ _ 11 (by simp [hl]), cPhaseLoop_weight4 _ _ 10 (by simp [hl]),
    centerLoop_weight4 ws 11 (by omega) (by omega), centerLoop_weight4_eq ws 10 (by omega) (by omega)]
  simp [cPhaseBlock, ConditionalCatalyst.weightedLiteral, ConditionalCatalyst.weightedGate,
    ConditionalCatalyst.phaseTwoGate, tCost, hl]

theorem sineFromPlus_largePhase_false (ws : List Wire) (cutoff : Nat) (hc : 11 ≤ cutoff) :
    ∀ g ∈ sineFromPlus ws, ApproximatePhase34.largePhase cutoff g = false := by
  have h1 : ∀ (c : Wire) (ts : List Wire) (k : Nat), k ≤ cutoff →
      ∀ g ∈ cPhaseLoop c ts k, ApproximatePhase34.largePhase cutoff g = false := by
    intro c ts; induction ts with
    | nil => intro _ _ _ hg; simp [cPhaseLoop] at hg
    | cons t ts ih =>
      intro k hk g hg
      rw [cPhaseLoop, List.mem_append] at hg
      rcases hg with hg | hg
      · simp only [cPhaseBlock, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;>
          simp [ApproximatePhase34.largePhase, show ¬ cutoff < k by omega]
      · exact ih (k - 1) (by omega) g hg
  have h2 : ∀ (ts : List Wire) (k : Nat), k ≤ cutoff →
      ∀ g ∈ centerLoop ts k, ApproximatePhase34.largePhase cutoff g = false := by
    intro ts; induction ts with
    | nil => intro _ _ _ hg; simp [centerLoop] at hg
    | cons t ts ih =>
      intro k hk g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [ApproximatePhase34.largePhase, show ¬ cutoff < k by omega]
      · exact ih (k - 1) (by omega) g hg
  unfold sineFromPlus
  intro g hg
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((((((hpref | hg) | hg) | rfl) | hcb) | rfl) | hg) | hg
  · rcases hpref with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ApproximatePhase34.largePhase, show ¬ cutoff < 1 by omega, show ¬ cutoff < 2 by omega,
        show ¬ cutoff < 5 by omega, show ¬ cutoff < 10 by omega, show ¬ cutoff < 11 by omega]
  · exact h1 _ _ 11 hc g hg
  · exact h1 _ _ 10 (by omega) g hg
  · rfl
  · simp only [cPhaseBlock, List.mem_cons, List.not_mem_nil, or_false] at hcb
    rcases hcb with rfl | rfl | rfl | rfl <;>
      simp [ApproximatePhase34.largePhase, show ¬ cutoff < 3 by omega]
  · rfl
  · exact h2 ws 11 hc g hg
  · exact h2 ws 10 (by omega) g hg



/-! ### Extending `sineFromPlus` to a full window bank `bank = pref ++ top10` -/

theorem sineFromPlus_bank (bank : List Wire) (hw : 10 ≤ bank.length) (hnd : bank.Nodup)
    (s : BasisState) (hclean : Clean bank s) :
    Quantum.run (sineFromPlus (bank.drop (bank.length - 10))) (Quantum.run (bank.map Gate.H) (ket s)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ bank.length) •
        ((fourierOutcomes bank.length).map (fun bs =>
          sineWeight 10 (boolWordToNat bs / 2 ^ (bank.length - 10)) • ket (phaseWordState bank bs s))).sum := by
  let d := bank.length - 10
  let pref := bank.take d
  let top := bank.drop d
  have hbank : bank = pref ++ top := (List.take_append_drop d bank).symm
  have hpref_len : pref.length = d := by simp [pref, d]
  have htop_len : top.length = 10 := by simp [top, d]; omega
  have hnd' : (pref ++ top).Nodup := by rwa [← hbank]
  obtain ⟨hpref_nd, htop_nd, hdisj⟩ := List.nodup_append.mp hnd'
  have hclean_pref : Clean pref s := fun w hm => hclean w (by rw [hbank]; exact List.mem_append_left _ hm)
  have hclean_top : Clean top s := fun w hm => hclean w (by rw [hbank]; exact List.mem_append_right _ hm)
  have hH_split : Quantum.run (bank.map Gate.H) (ket s) =
      Quantum.run (top.map Gate.H) (Quantum.run (pref.map Gate.H) (ket s)) := by
    rw [hbank, List.map_append, Quantum.run_append]
  rw [hH_split, phaseHadamards_uniform pref hpref_nd s hclean_pref, hpref_len]
  simp only [phaseUniformSum, hpref_len, map_smul, stateLinear_list_sum, List.map_map, Function.comp_def]
  have hper (a : List Bool) (ha : a ∈ fourierOutcomes d) :
      Quantum.run (sineFromPlus top) (Quantum.run (top.map Gate.H) (ket (phaseWordState pref a s))) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 10) •
        ((fourierOutcomes 10).map (fun b =>
          sineWeight 10 (boolWordToNat (a ++ b) / 2 ^ d) • ket (phaseWordState bank (a ++ b) s))).sum := by
    have hal : a.length = d := (fourierOutcomes_mem d a).mp ha
    have hct : Clean top (phaseWordState pref a s) := fun w hm => by
      rw [phaseWordState_frame pref a s w (fun hp => hdisj w hp w hm rfl)]
      exact hclean_top w hm
    rw [sineFromPlus_ket top htop_len htop_nd (phaseWordState pref a s) hct]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have hdiv : boolWordToNat (a ++ b) / 2 ^ d = boolWordToNat b := by
      rw [boolWordToNat_append, hal, Nat.add_mul_div_left _ _ (pow_pos (by decide) d),
        Nat.div_eq_of_lt (by simpa [hal] using boolWordToNat_lt a), Nat.zero_add]
    have hst : phaseWordState top b (phaseWordState pref a s) = phaseWordState bank (a ++ b) s := by
      rw [hbank, phaseWordState_append pref top a b (hal.trans hpref_len.symm) s]
    rw [hdiv, hst]
  rw [List.map_congr_left hper]
  have hsmul : ∀ (xs : List (List Bool)) (c : ℂ) (f : List Bool → State),
      (xs.map (fun a => c • f a)).sum = c • (xs.map f).sum := by
    intro xs c f; induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, smul_add]
  have hflat_sum : ∀ (xs : List (List Bool)) (f : List Bool → List State),
      (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
    intro xs f; induction xs with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [hsmul, smul_smul, ← pow_add]
  have hlen : d + 10 = bank.length := by omega
  rw [← hlen, fourierOutcomes_add d 10, List.map_flatMap]
  congr 1
  rw [hflat_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp [List.map_map, Function.comp_def, Nat.add_sub_cancel]

/-! ### Part 2: `sinePhaseAmplitude`, `windowedPointState`, and character expansion -/

/-- Exact 1D phase-estimation amplitude for the 10-bit centered sine window. -/
def sinePhaseAmplitude (precision : Nat) (phase : ℝ) (value : Nat) : ℂ :=
  ((2 ^ precision : Nat) : ℂ)⁻¹ *
    ∑ x ∈ Finset.range (2 ^ precision),
      sineWeight 10 (x / 2 ^ (precision - 10)) * eigenvalue (phase - (value : ℝ) / (2 ^ precision : Nat)) ^ x

theorem sinePhaseAmplitude_mod (precision r x value : Nat) (hr : 0 < r) :
    sinePhaseAmplitude precision ((x : ℝ) / r) value =
      sinePhaseAmplitude precision (((x % r : Nat) : ℝ) / r) value := by
  unfold sinePhaseAmplitude
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hdiv : (x : ℝ) / r - (value : ℝ) / (2 ^ precision : Nat) =
      (((x % r : Nat) : ℝ) / r - (value : ℝ) / (2 ^ precision : Nat)) + ((x / r : Nat) : ℝ) := by
    have h := Nat.mod_add_div x r
    have hR : (x : ℝ) = ((x % r : Nat) : ℝ) + r * ((x / r : Nat) : ℝ) := by exact_mod_cast h.symm
    rw [hR]; field_simp [hr0]; ring
  rw [hdiv]
  have he : ∀ (θ : ℝ) (m : Nat), eigenvalue (θ + (m : ℝ)) = eigenvalue θ := by
    intro θ m
    rw [eigenvalue_add]
    have hm : eigenvalue (m : ℝ) = 1 := by
      unfold eigenvalue
      have : Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    rw [hm, mul_one]
  rw [he]

/-- Exact 2D character-mixture output probability for the 10-bit sine-windowed Shor circuit. -/
def sinePairMass (r n m d : Nat) (out : Fin (2 ^ n) × Fin (2 ^ m)) : ℝ :=
  (r : ℝ)⁻¹ * ∑ k : Fin r,
    Complex.normSq (sinePhaseAmplitude n ((k.val : ℝ) / r) out.1.val) *
    Complex.normSq (sinePhaseAmplitude m (((d * k.val % r : Nat) : ℝ) / r) out.2.val)

/-- Coherent Fourier sum for two sine-windowed axes, before measuring the point register. -/
def windowedPointState (Q : Point) (root : BasisState) (n m : Nat) (x y : List Bool) : State :=
  let c : ℂ := ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (n + m)
  c • ((fourierOutcomes n).map (fun a =>
    ((fourierOutcomes m).map (fun b =>
      (c * (sineWeight 10 (boolWordToNat a / 2 ^ (n - 10)) *
            dyadicFourierKernel .inverse n (boolWordToNat a) (fourierWordLSB x)) *
           (sineWeight 10 (boolWordToNat b / 2 ^ (m - 10)) *
            dyadicFourierKernel .inverse m (boolWordToNat b) (fourierWordLSB y))) •
      ket (pointWrite (boolWordToNat a • G + boolWordToNat b • Q) root))).sum)).sum

def windowedEventMass (Q : Point) (root : BasisState) (n m : Nat)
    (accept : Nat → Nat → Bool) : ℝ :=
  ((fourierOutcomes n).map (fun x => ((fourierOutcomes m).map (fun y =>
    if accept (fourierWordLSB x) (fourierWordLSB y) then
      normSq (windowedPointState Q root n m x y) else 0)).sum)).sum

private theorem outcome_words_perm_local (n : Nat) :
    ((fourierOutcomes n).map boolWordToNat).Perm (List.range (2 ^ n)) := by
  have hbw : ∀ bs : List Bool, boolWordToNat bs = fourierWordLSB bs := by
    intro bs; induction bs with
    | nil => rfl
    | cons x xs ih => simp [boolWordToNat, fourierWordLSB, ih]
  have hn : ((fourierOutcomes n).map boolWordToNat).Nodup :=
    (fourierOutcomes_nodup n).map_on (by
      intro a ha b hb hv
      rw [hbw a, hbw b] at hv
      exact fourierWordLSB_injective a b
        (((fourierOutcomes_mem _ _).mp ha).trans ((fourierOutcomes_mem _ _).mp hb).symm) hv)
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro k
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨bs, hbs, rfl⟩
    rw [hbw bs]
    simpa only [(fourierOutcomes_mem _ _).mp hbs] using fourierWordLSB_lt bs
  · intro hk
    obtain ⟨bs, hlen, hv⟩ := fourierWordLSB_surjective n k hk
    exact ⟨bs, (fourierOutcomes_mem _ _).mpr hlen, (hbw bs).trans hv⟩

private theorem sum_map_range_local (n : Nat) (f : Nat → ℂ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem norm_sq_half (n : Nat) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) = ((2 ^ n : Nat) : ℂ)⁻¹ := by
  have hh : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2) = (2 : ℂ)⁻¹ := by
    have h : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
    rw [← Complex.ofReal_pow, h, Complex.ofReal_inv]
    norm_num
  rw [← pow_two, ← pow_mul, Nat.mul_comm n 2, pow_mul, hh, inv_pow]
  norm_cast

private theorem kernel_mul_eigenvalue (phase : ℝ) (n v : Nat) (out : List Bool) (hlen : out.length = n) :
    dyadicFourierKernel .inverse n v (fourierWordLSB out) * eigenvalue (phase * v) =
      eigenvalue (phase - (fourierWordLSB out : ℝ) / (2 ^ n : Nat)) ^ v := by
  rw [dyadicFourierKernel, eigenvalue_pow_eq_eigenvalue_mul]
  unfold phaseCoeff phaseAngle eigenvalue
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sineWord_weighted_sum (phase : ℝ) (n : Nat) (out : List Bool) (hlen : out.length = n) :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
      ((fourierOutcomes n).map (fun bs =>
        (sineWeight 10 (boolWordToNat bs / 2 ^ (n - 10)) *
          dyadicFourierKernel .inverse n (boolWordToNat bs) (fourierWordLSB out)) *
          eigenvalue (phase * boolWordToNat bs))).sum =
      sinePhaseAmplitude n phase (fourierWordLSB out) := by
  rw [norm_sq_half]
  have hperm := ((outcome_words_perm_local n).map (fun v =>
    sineWeight 10 (v / 2 ^ (n - 10)) *
      (dyadicFourierKernel .inverse n v (fourierWordLSB out) * eigenvalue (phase * v)))).sum_eq
  simp only [List.map_map, Function.comp_def, sum_map_range_local] at hperm
  have hre : ((fourierOutcomes n).map (fun bs =>
      (sineWeight 10 (boolWordToNat bs / 2 ^ (n - 10)) *
        dyadicFourierKernel .inverse n (boolWordToNat bs) (fourierWordLSB out)) *
        eigenvalue (phase * boolWordToNat bs))).sum =
      ∑ x ∈ Finset.range (2 ^ n),
        sineWeight 10 (x / 2 ^ (n - 10)) *
          eigenvalue (phase - (fourierWordLSB out : ℝ) / (2 ^ n : Nat)) ^ x := by
    calc
      _ = ((fourierOutcomes n).map (fun bs =>
            sineWeight 10 (boolWordToNat bs / 2 ^ (n - 10)) *
              (dyadicFourierKernel .inverse n (boolWordToNat bs) (fourierWordLSB out) *
                eigenvalue (phase * boolWordToNat bs)))).sum := by
        congr 1; apply List.map_congr_left; intro bs _; ring
      _ = ∑ x ∈ Finset.range (2 ^ n),
            sineWeight 10 (x / 2 ^ (n - 10)) *
              (dyadicFourierKernel .inverse n x (fourierWordLSB out) * eigenvalue (phase * x)) := hperm
      _ = _ := by
        apply Finset.sum_congr rfl; intro x _
        rw [kernel_mul_eigenvalue phase n x out hlen]
  rw [hre]; rfl

theorem windowedPointState_mass (Q : Point) (d : Nat) (hd : Q = d • G)
    (root : BasisState) (n m : Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = m)
    (out : Fin (2 ^ n) × Fin (2 ^ m))
    (hox : fourierWordLSB x = out.1.val) (hoy : fourierWordLSB y = out.2.val) :
    normSq (windowedPointState Q root n m x y) = sinePairMass order n m d out := by
  unfold windowedPointState
  rw [pointDoubleSum_normalize _ _ _ _ _ G Q d hd root, pow_add]
  have hw := weighted_point_character_sum order_prime G generator_order root
    ((fourierOutcomes n).map boolWordToNat) ((fourierOutcomes m).map boolWordToNat)
    (fun a => sineWeight 10 (a / 2 ^ (n - 10)) * dyadicFourierKernel .inverse n a (fourierWordLSB x))
    (fun b => sineWeight 10 (b / 2 ^ (m - 10)) * dyadicFourierKernel .inverse m b (fourierWordLSB y)) d
  simp only [List.map_map, Function.comp_def] at hw
  rw [hw, smul_comm, Finset.smul_sum]
  have hterm (k : Fin order) :
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m)) •
      ((((fourierOutcomes n).map (fun a =>
          sineWeight 10 (boolWordToNat a / 2 ^ (n - 10)) *
            dyadicFourierKernel .inverse n (boolWordToNat a) (fourierWordLSB x) *
            eigenvalue ((k.val : ℝ) / (order : ℝ) * boolWordToNat a))).sum *
        ((fourierOutcomes m).map (fun b =>
          sineWeight 10 (boolWordToNat b / 2 ^ (m - 10)) *
            dyadicFourierKernel .inverse m (boolWordToNat b) (fourierWordLSB y) *
            eigenvalue (((k.val * d : Nat) : ℝ) / (order : ℝ) * boolWordToNat b))).sum) •
        pointCyclicState G root k) =
      (sinePhaseAmplitude n ((k.val : ℝ) / (order : ℝ)) out.1.val *
       sinePhaseAmplitude m (((d * k.val % order : Nat) : ℝ) / (order : ℝ)) out.2.val) •
        pointCyclicState G root k := by
    rw [smul_smul]
    congr 1
    have ha := sineWord_weighted_sum ((k.val : ℝ) / (order : ℝ)) n x hx
    have hb := sineWord_weighted_sum (((k.val * d : Nat) : ℝ) / (order : ℝ)) m y hy
    rw [hox] at ha; rw [hoy] at hb
    have hbm : sinePhaseAmplitude m (((k.val * d : Nat) : ℝ) / (order : ℝ)) out.2.val =
        sinePhaseAmplitude m (((d * k.val % order : Nat) : ℝ) / (order : ℝ)) out.2.val := by
      rw [Nat.mul_comm k.val d]
      exact sinePhaseAmplitude_mod m order (d * k.val) out.2.val order_prime.pos
    rw [hox, hoy, ← ha, ← hbm, ← hb]
    ring
  simp_rw [hterm]
  rw [Finset.smul_sum]
  simp only [smul_smul, pointCyclicState]
  rw [cyclicState_mass order_prime _ (pointCyclicBasis_orthonormal G root generator_order)]
  have hn : Complex.normSq ((((Real.sqrt order)⁻¹ : ℝ) : ℂ)) = 1 / (order : ℝ) := by
    simp [Complex.normSq_ofReal]
  simp_rw [Complex.normSq_mul, hn]
  rw [← Finset.mul_sum]
  simp [sinePairMass, one_div]

private theorem outcome_sum_local (n : Nat) (f : List Bool → ℝ) :
    ((fourierOutcomes n).map f).sum = ∑ v : Fin (2 ^ n), f (paperOutcomeBits n v) := by
  rw [← List.sum_toFinset _ (fourierOutcomes_nodup n)]
  symm
  apply Finset.sum_bij (fun v _ => paperOutcomeBits n v)
  · intro v _
    exact List.mem_toFinset.mpr ((fourierOutcomes_mem n _).mpr (paperOutcomeBits_length n v))
  · intro u _ v _ huv
    apply Fin.ext
    rw [← paperOutcomeBits_word n u, ← paperOutcomeBits_word n v, huv]
  · intro bs hbs
    have hlen : bs.length = n := (fourierOutcomes_mem n bs).mp (List.mem_toFinset.mp hbs)
    refine ⟨⟨fourierWordLSB bs, by simpa only [hlen] using fourierWordLSB_lt bs⟩, Finset.mem_univ _, ?_⟩
    exact fourierWordLSB_injective _ _ ((paperOutcomeBits_length n _).trans hlen.symm)
      (paperOutcomeBits_word n _)
  · intro _ _; rfl

theorem windowedEventMass_distribution (Q : Point) (d : Nat) (hd : Q = d • G)
    (root : BasisState) (n m : Nat) (accept : Nat → Nat → Bool) :
    windowedEventMass Q root n m accept =
      ∑ a : Fin (2 ^ n), ∑ b : Fin (2 ^ m),
        if accept a.val b.val then sinePairMass order n m d (a, b) else 0 := by
  unfold windowedEventMass
  rw [outcome_sum_local n]
  apply Finset.sum_congr rfl
  intro a _
  rw [outcome_sum_local m]
  apply Finset.sum_congr rfl
  intro b _
  simp only [paperOutcomeBits_word]
  split_ifs
  · exact windowedPointState_mass Q d hd root n m _ _ (paperOutcomeBits_length n a)
      (paperOutcomeBits_length m b) (a, b) (paperOutcomeBits_word n a) (paperOutcomeBits_word m b)
  · rfl

/-! ### Part 3: Windowed semiclassical QPE bridge (`selectedTwoAxes` → `windowedEventMass`) -/

section WindowedBridge
variable [b : Single.WindowBody] [ledger : Single.ProducerResources b]

def WindowedFirstRule {n : Nat} {read : ConstantBit n → Bool}
    (root : BasisState) (ψ : State) (w : WindowModel read) : Prop :=
  10 ≤ w.physical.wires.length ∧
  ∀ prior bits, w.step prior bits ψ =
    (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ w.physical.wires.length) •
      ((fourierOutcomes w.physical.wires.length).map (fun input =>
        (sineWeight 10 (boolWordToNat input / 2 ^ (w.physical.wires.length - 10)) *
          fourierBitAmplitude .inverse input.reverse prior bits) •
          ket (pointWrite (w.point (boolWordToNat input)) root))).sum

def WindowedPointRule {n : Nat} {read : ConstantBit n → Bool}
    (root : BasisState) (w : WindowModel read) : Prop :=
  10 ≤ w.physical.wires.length ∧
  ∀ prior bits P, w.step prior bits (ket (pointWrite P root)) =
    (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ w.physical.wires.length) •
      ((fourierOutcomes w.physical.wires.length).map (fun input =>
        (sineWeight 10 (boolWordToNat input / 2 ^ (w.physical.wires.length - 10)) *
          fourierBitAmplitude .inverse input.reverse prior bits) •
          ket (pointWrite (P + w.point (boolWordToNat input)) root))).sum

theorem scalarWord_head_div (input : List Bool) (inputs : List (List Bool)) (h10 : 10 ≤ input.length) :
    boolWordToNat (scalarWord (input :: inputs)) / 2 ^ ((input.length + inputs.flatten.length) - 10) =
      boolWordToNat input / 2 ^ (input.length - 10) := by
  have hlt : boolWordToNat (scalarWord inputs) < 2 ^ inputs.flatten.length := by
    have hlen : (scalarWord inputs).length = inputs.flatten.length := by
      simp [scalarWord, List.length_flatten, List.map_map, Function.comp_def, List.length_reverse]
    simpa [hlen] using boolWordToNat_lt (scalarWord inputs)
  have hpow : 2 ^ ((input.length + inputs.flatten.length) - 10) =
      2 ^ inputs.flatten.length * 2 ^ (input.length - 10) := by
    rw [← pow_add]; congr 1; omega
  rw [scalarWord_cons, hpow, ← Nat.div_div_eq_div_mul,
    Nat.mul_comm (boolWordToNat input), Nat.mul_add_div (pow_pos (by decide) _),
    Nat.div_eq_of_lt hlt, Nat.add_zero]

private theorem windowed_axis_expand {n : Nat} {read : ConstantBit n → Bool}
    (root : BasisState) (f : WindowModel read) (fBits : List Bool) (rest : List (WindowModel read × List Bool))
    (hrest : ∀ w ∈ rest, PointRule root w.1) (A : Point)
    (hstep : f.step List.nil fBits (ket (pointWrite A root)) =
      (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ f.physical.wires.length) •
        ((fourierOutcomes f.physical.wires.length).map (fun input =>
          (sineWeight 10 (boolWordToNat input / 2 ^ (f.physical.wires.length - 10)) *
            fourierBitAmplitude .inverse input.reverse List.nil fBits) •
            ket (pointWrite (A + f.point (boolWordToNat input)) root))).sum) :
    let path := logicalPath modelDigit ((f, fBits) :: rest)
    modelBranch ((f, fBits) :: rest) List.nil (ket (pointWrite A root)) =
      ((inputWords (pathWidths path)).map (fun inputs =>
        (sineWeight 10 (boolWordToNat (inputs.headD []) / 2 ^ (f.physical.wires.length - 10)) *
          inputWeight path List.nil inputs) •
          ket (pointWrite (pathEnd path inputs A) root))).sum := by
  dsimp only
  simp only [modelBranch, LinearMap.comp_apply, hstep, map_smul, stateLinear_list_sum,
    List.map_map, Function.comp_def]
  simp_rw [modelBranch_point modelDigit root rest (fun w hw prior P => hrest w hw prior w.2 P),
    pointKernel_inputs]
  simp only [logicalPath, pathWidths, List.map_cons, modelDigit, inputWords, List.map_flatMap,
    List.map_map, Function.comp_def, flat_sum, List.smul_sum, smul_smul, inputWeight, pathEnd]
  congr 1
  apply List.map_congr_left
  intro input _
  apply congrArg List.sum
  apply List.map_congr_left
  intro inputs _
  congr 1; simp only [List.headD_cons]; ring

theorem windowed_two_modelBranches {n : Nat} {read : ConstantBit n → Bool}
    (Q : Point) (root : BasisState) (ψ : State)
    (fL : WindowModel read) (restL : List (WindowModel read))
    (fR : WindowModel read) (restR : List (WindowModel read))
    (hfL : WindowedFirstRule root ψ fL)
    (hfR : WindowedPointRule root fR)
    (hrest : ∀ w ∈ restL ++ restR, PointRule root w)
    (hwL : ModelWeights G (fL :: restL)) (hwR : ModelWeights Q (fR :: restR))
    (hbias : ((fL :: restL).map WindowModel.bias).sum + ((fR :: restR).map WindowModel.bias).sum = 0)
    (lbp : List (WindowModel read × List Bool)) (hlbp : lbp ∈ outputPaths (fL :: restL))
    (rbp : List (WindowModel read × List Bool)) (hrbp : rbp ∈ outputPaths (fR :: restR)) :
    modelBranch rbp List.nil (modelBranch lbp List.nil ψ) =
      windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR))
        (lbp.map Prod.snd).flatten (rbp.map Prod.snd).flatten := by
  obtain ⟨bL, hbL, hmL⟩ := List.mem_flatMap.mp hlbp
  obtain ⟨ltail, hltail, rfl⟩ := List.mem_map.mp hmL
  obtain ⟨bR, hbR, hmR⟩ := List.mem_flatMap.mp hrbp
  obtain ⟨rtail, hrtail, rfl⟩ := List.mem_map.mp hmR
  have hruleL : ∀ w ∈ ltail, PointRule root w.1 := fun w hw => by
    apply hrest w.1 (List.mem_append_left _ _)
    rw [← outputPath_models restL ltail hltail]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  have hruleR : ∀ w ∈ rtail, PointRule root w.1 := fun w hw => by
    apply hrest w.1 (List.mem_append_right _ _)
    rw [← outputPath_models restR rtail hrtail]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
  let pathL := logicalPath modelDigit ((fL, bL) :: ltail)
  let pathR := logicalPath modelDigit ((fR, bR) :: rtail)
  have hL_exp : modelBranch ((fL, bL) :: ltail) List.nil ψ =
      ((inputWords (pathWidths pathL)).map (fun inputsL =>
        (sineWeight 10 (boolWordToNat (inputsL.headD []) / 2 ^ (fL.physical.wires.length - 10)) *
          inputWeight pathL List.nil inputsL) •
          ket (pointWrite (pathEnd pathL inputsL 0) root))).sum := by
    simp only [modelBranch, LinearMap.comp_apply, hfL.2, map_smul, stateLinear_list_sum,
      List.map_map, Function.comp_def]
    simp_rw [modelBranch_point modelDigit root ltail (fun w hw prior P => hruleL w hw prior w.2 P),
      pointKernel_inputs]
    simp only [pathL, logicalPath, pathWidths, List.map_cons, modelDigit, inputWords, List.map_flatMap,
      List.map_map, Function.comp_def, flat_sum, List.smul_sum, smul_smul, inputWeight, pathEnd, zero_add]
    congr 1
    apply List.map_congr_left; intro input _
    apply congrArg List.sum; apply List.map_congr_left; intro inputs _
    congr 1; simp only [List.headD_cons]; ring
  rw [hL_exp, stateLinear_list_sum, List.map_map]
  have hR_exp (A : Point) : modelBranch ((fR, bR) :: rtail) List.nil (ket (pointWrite A root)) =
      ((inputWords (pathWidths pathR)).map (fun inputsR =>
        (sineWeight 10 (boolWordToNat (inputsR.headD []) / 2 ^ (fR.physical.wires.length - 10)) *
          inputWeight pathR List.nil inputsR) •
          ket (pointWrite (pathEnd pathR inputsR A) root))).sum :=
    windowed_axis_expand root fR bR rtail hruleR A (hfR.2 List.nil bR A)
  simp only [Function.comp_def, map_smul, hR_exp, List.smul_sum, List.map_map, smul_smul]
  have hlenL := outputPath_lengths (fL :: restL) ((fL, bL) :: ltail) hlbp
  have hlenR := outputPath_lengths (fR :: restR) ((fR, bR) :: rtail) hrbp
  have hdescL := outputPath_weights G (fL :: restL) hwL ((fL, bL) :: ltail) hlbp
  have hdescR := outputPath_weights Q (fR :: restR) hwR ((fR, bR) :: rtail) hrbp
  have hbias_zero : (0 : Point) = biasSum DigitWindow.bias pathL + biasSum DigitWindow.bias pathR := by
    have h1 := outputPath_bias (fL :: restL) ((fL, bL) :: ltail) hlbp
    have h2 := outputPath_bias (fR :: restR) ((fR, bR) :: rtail) hrbp
    dsimp only [pathL, pathR]
    rw [h1, h2]
    exact hbias.symm
  have hwl : (pathWidths pathL).sum = precision (fL :: restL) := by
    rw [outputPath_widths (fL :: restL) _ hlbp]; rfl
  have hwr : (pathWidths pathR).sum = precision (fR :: restR) := by
    rw [outputPath_widths (fR :: restR) _ hrbp]; rfl
  let nL := (pathWidths pathL).sum
  let nR := (pathWidths pathR).sum
  let c : ℂ := ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (nL + nR)
  let F (a b : List Bool) : State :=
    (c * (c * (sineWeight 10 (boolWordToNat a / 2 ^ (nL - 10)) *
              dyadicFourierKernel .inverse nL (boolWordToNat a) (fourierWordLSB (pathL.map Prod.snd).flatten)) *
             (sineWeight 10 (boolWordToNat b / 2 ^ (nR - 10)) *
              dyadicFourierKernel .inverse nR (boolWordToNat b) (fourierWordLSB (pathR.map Prod.snd).flatten)))) •
      ket (pointWrite (boolWordToNat a • G + boolWordToNat b • Q) root)
  have hhead_divL : ∀ inputsL ∈ inputWords (pathWidths pathL),
      boolWordToNat (inputsL.headD []) / 2 ^ (fL.physical.wires.length - 10) =
        boolWordToNat (scalarWord inputsL) / 2 ^ (nL - 10) := by
    intro inputsL hinL
    have hm := (inputWords_mem _ _).mp hinL
    cases inputsL with
    | nil => simp [pathL, logicalPath, pathWidths] at hm
    | cons x xs =>
      simp only [pathL, logicalPath, pathWidths, modelDigit, List.map_cons, List.cons.injEq] at hm
      have hxs : xs.flatten.length = (pathWidths (logicalPath modelDigit ltail)).sum := by
        rw [List.length_flatten, hm.2]; rfl
      have hnL : nL = x.length + xs.flatten.length := by
        dsimp only [nL, pathL, logicalPath, pathWidths, modelDigit]
        simp only [List.map_cons, List.sum_cons, ← hm.1]
        rw [hxs]; rfl
      rw [hnL, ← hm.1, List.headD_cons]
      exact (scalarWord_head_div x xs (by rw [hm.1]; exact hfL.1)).symm
  have hhead_divR : ∀ inputsR ∈ inputWords (pathWidths pathR),
      boolWordToNat (inputsR.headD []) / 2 ^ (fR.physical.wires.length - 10) =
        boolWordToNat (scalarWord inputsR) / 2 ^ (nR - 10) := by
    intro inputsR hinR
    have hm := (inputWords_mem _ _).mp hinR
    cases inputsR with
    | nil => simp [pathR, logicalPath, pathWidths] at hm
    | cons x xs =>
      simp only [pathR, logicalPath, pathWidths, modelDigit, List.map_cons, List.cons.injEq] at hm
      have hxs : xs.flatten.length = (pathWidths (logicalPath modelDigit rtail)).sum := by
        rw [List.length_flatten, hm.2]; rfl
      have hnR : nR = x.length + xs.flatten.length := by
        dsimp only [nR, pathR, logicalPath, pathWidths, modelDigit]
        simp only [List.map_cons, List.sum_cons, ← hm.1]
        rw [hxs]; rfl
      rw [hnR, ← hm.1, List.headD_cons]
      exact (scalarWord_head_div x xs (by rw [hm.1]; exact hfR.1)).symm
  have hmatch : ((inputWords (pathWidths pathL)).map (fun inputsL =>
        ((inputWords (pathWidths pathR)).map (fun inputsR =>
          ((sineWeight 10 (boolWordToNat (inputsL.headD []) / 2 ^ (fL.physical.wires.length - 10)) *
              inputWeight pathL List.nil inputsL) *
           (sineWeight 10 (boolWordToNat (inputsR.headD []) / 2 ^ (fR.physical.wires.length - 10)) *
              inputWeight pathR List.nil inputsR)) •
            ket (pointWrite (pathEnd pathR inputsR (pathEnd pathL inputsL 0)) root))).sum)).sum =
      ((inputWords (pathWidths pathL)).map (fun inputsL =>
        ((inputWords (pathWidths pathR)).map (fun inputsR =>
          F (scalarWord inputsL) (scalarWord inputsR))).sum)).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro inputsL hinL
    apply congrArg List.sum; apply List.map_congr_left; intro inputsR hinR
    have hrec := two_axes_reconstruct Q DigitWindow.bias DigitWindow.bias pathL pathR hdescL hdescR
      0 hbias_zero inputsL inputsR ((inputWords_mem _ _).mp hinL) ((inputWords_mem _ _).mp hinR)
    rw [hrec, hhead_divL inputsL hinL, hhead_divR inputsR hinR,
      inputWeight_kernel pathL inputsL hlenL ((inputWords_mem _ _).mp hinL),
      inputWeight_kernel pathR inputsR hlenR ((inputWords_mem _ _).mp hinR)]
    unfold F c
    congr 1
    change _ = (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ (nL + nR)) * _
    rw [show 2 * (pathWidths pathL).sum = nL + nL by dsimp [nL]; omega,
      show 2 * (pathWidths pathR).sum = nR + nR by dsimp [nR]; omega]
    simp only [pow_add]
    ring
  rw [hmatch]
  have hinner (a : List Bool) :
      ((inputWords (pathWidths pathR)).map (fun inputs => F a (scalarWord inputs))).sum =
        ((fourierOutcomes nR).map (F a)).sum :=
    scalarWords_sum _ (F a)
  simp_rw [hinner]
  rw [scalarWords_sum (pathWidths pathL) (fun a => ((fourierOutcomes nR).map (F a)).sum)]
  have hsl : (pathL.map Prod.snd).flatten = (((fL, bL) :: ltail).map Prod.snd).flatten := by
    simp [pathL, logicalPath, List.map_map, Function.comp_def]
  have hsr : (pathR.map Prod.snd).flatten = (((fR, bR) :: rtail).map Prod.snd).flatten := by
    simp [pathR, logicalPath, List.map_map, Function.comp_def]
  unfold windowedPointState
  simp only [List.smul_sum, List.map_map, Function.comp_def, smul_smul]
  rw [← hwl, ← hwr, ← hsl, ← hsr]

theorem windowed_idealTwoAxes_event_mass {n : Nat} {read : ConstantBit n → Bool}
    (Q : Point) (root : BasisState) (ψ : State)
    (fL : WindowModel read) (restL : List (WindowModel read))
    (fR : WindowModel read) (restR : List (WindowModel read))
    (hfL : WindowedFirstRule root ψ fL)
    (hfR : WindowedPointRule root fR)
    (hrest : ∀ w ∈ restL ++ restR, PointRule root w)
    (hwL : ModelWeights G (fL :: restL)) (hwR : ModelWeights Q (fR :: restR))
    (hbias : ((fL :: restL).map WindowModel.bias).sum + ((fR :: restR).map WindowModel.bias).sum = 0)
    (J : Instrument) (hJ : ∀ φ, J.bornMass φ = normSq φ) (accept : Nat → Nat → Bool) :
    (idealTwoAxes (fL :: restL) (fR :: restR) (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then J else List.nil)).bornMass ψ =
      windowedEventMass Q root (precision (fL :: restL)) (precision (fR :: restR)) accept := by
  unfold idealTwoAxes
  rw [idealAxis_paths_mass]
  have h1 : ((outputPaths (fL :: restL)).map (fun lbp =>
      (idealAxis (fR :: restR) List.nil (fun rhs =>
        if accept (fourierWordLSB ((lbp.map Prod.snd).flatten.reverse ++ List.nil).reverse)
            (fourierWordLSB rhs.reverse) then J else List.nil)).bornMass (modelBranch lbp List.nil ψ))).sum =
      ((outputPaths (fL :: restL)).map (fun lbp =>
        ((outputPaths (fR :: restR)).map (fun rbp =>
          if accept (fourierWordLSB (lbp.map Prod.snd).flatten) (fourierWordLSB (rbp.map Prod.snd).flatten) then
            normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR))
              (lbp.map Prod.snd).flatten (rbp.map Prod.snd).flatten) else 0)).sum)).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro lbp hlbp
    rw [idealAxis_paths_mass]
    apply congrArg List.sum; apply List.map_congr_left; intro rbp hrbp
    rw [windowed_two_modelBranches Q root ψ fL restL fR restR hfL hfR hrest hwL hwR hbias lbp hlbp rbp hrbp]
    simp only [List.append_nil, List.reverse_reverse]
    split_ifs
    · exact hJ _
    · simp [Instrument.bornMass]
  rw [h1]
  have hsum_out : ∀ (ws : List (WindowModel read)) (g : List Bool → ℝ),
      ((outputPaths ws).map (fun p => g (p.map Prod.snd).flatten)).sum =
        ((fourierOutcomes (precision ws)).map g).sum := by
    intro ws g
    rw [outputPaths_zip, List.map_map]
    have hflat := inputWords_flatten (ws.map (fun x => x.physical.wires.length))
    change _ = ((fourierOutcomes (ws.map (fun x => x.physical.wires.length)).sum).map g).sum
    rw [← hflat, List.map_map]
    apply congrArg List.sum; apply List.map_congr_left; intro ins hins
    have hl : ins.length = ws.length := by
      have := (inputWords_mem _ _).mp hins
      simpa using congrArg List.length this
    simp only [Function.comp_def]
    rw [List.map_snd_zip (by omega : ins.length ≤ ws.length)]
  have hinner (x : List Bool) :
      ((outputPaths (fR :: restR)).map (fun rbp =>
        if accept (fourierWordLSB x) (fourierWordLSB (rbp.map Prod.snd).flatten) then
          normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR))
            x (rbp.map Prod.snd).flatten) else 0)).sum =
      ((fourierOutcomes (precision (fR :: restR))).map (fun y =>
        if accept (fourierWordLSB x) (fourierWordLSB y) then
          normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)).sum :=
    hsum_out (fR :: restR) (fun y =>
      if accept (fourierWordLSB x) (fourierWordLSB y) then
        normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)
  simp_rw [hinner]
  exact hsum_out (fL :: restL) (fun x =>
    ((fourierOutcomes (precision (fR :: restR))).map (fun y =>
      if accept (fourierWordLSB x) (fourierWordLSB y) then
        normSq (windowedPointState Q root (precision (fL :: restL)) (precision (fR :: restR)) x y) else 0)).sum)

theorem windowed_physicalTwoAxes_event_mass {n : Nat} {read : ConstantBit n → Bool}
    (Q : Point) (root : BasisState) (ψ : State)
    (fL : WindowModel read) (restL : List (WindowModel read))
    (fR : WindowModel read) (restR : List (WindowModel read))
    (hfL : WindowedFirstRule root ψ fL)
    (hfR : WindowedPointRule root fR)
    (hrest : ∀ w ∈ restL ++ restR, PointRule root w)
    (hwL : ModelWeights G (fL :: restL)) (hwR : ModelWeights Q (fR :: restR))
    (hbias : ((fL :: restL).map WindowModel.bias).sum + ((fR :: restR).map WindowModel.bias).sum = 0)
    (hready : Ready ((fL :: restL) ++ (fR :: restR)) ψ)
    (start : Nat) (history : Fin start → Bool)
    (J : Instrument) (hJ : ∀ φ, J.bornMass φ = normSq φ) (accept : Nat → Nat → Bool) :
    (selectedTwoAxes (fL :: restL) (fR :: restR) start history (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then J else List.nil)).bornMass ψ =
      windowedEventMass Q root (precision (fL :: restL)) (precision (fR :: restR)) accept := by
  rw [selectedTwoAxes_mass (fL :: restL) (fR :: restR) start history _ ψ hready]
  exact windowed_idealTwoAxes_event_mass Q root ψ fL restL fR restR hfL hfR hrest hwL hwR hbias J hJ accept

end WindowedBridge

#print axioms sineFromPlus_ket
#print axioms sineFromPlus_weight4
#print axioms windowedEventMass_distribution
#print axioms windowed_physicalTwoAxes_event_mass

end
end ShorECDLP.Entrant.SineCircuit
end

/-! ### Consolidated from `SineBounds.lean` -/
section
/-! Analytical success probability lower bound (`≥ 9911 / 10000`) for the 10-bit centered sine
window at precisions `(L, R) = (258, 204)` with `K = 3` neighbouring right shifts `{-1, 0, +1}`.

Structure:
1. Discrete Parseval (`dft_parseval`) → exact unit mass `sinePhaseAmplitude_parseval`.
2. Factorization `sinePhaseAmplitude M β a = N⁻¹ * W(ω^B) * G(B, ω)` →
   - Far tail (`512 < phiR ∧ 512 < phiL`): `≤ 12 / 1000000` via 1024-point Parseval on first differences.
   - Closed form & small/medium pointwise bounds on `3/2 ≤ φ ≤ 512`:
     `small (≤ 17): ≤ (50761/1000000) * cos²(πNβ) / (φ² - 1/4)²`
     `medium (16..512): ≤ (31/100) * cos²(πNβ) / (φ - 1/2)⁴`, summing over both sides to `≤ (68/1000000) * cos²(πNβ)`.
3. Elementary box bounds in `|σ| ∈ [0, 1/2]` using rational `smallSumQ` and `cos x ≤ min(1 - x²/2 + x⁴/24, π/2 - x)`:
   - Left axis (`258` bits, `4 * order < 2^258`): `miss_L ≤ (586/100000) * cos²(πNβ) + 12/1000000`.
   - Right axis (`204` bits, `3` shifts `-1, 0, +1`): `miss_R ≤ 136/100000 + (900/100000) * cos²(πNβ) + 12/1000000`.
4. Exact character average `∑_{k : Fin r} cos²(π M k / r) = r / 2` for `r` prime, `r ∤ M` →
   `sine_pair_success` (`≥ 9911 / 10000`) and `decoder_budget258`. -/


namespace ShorECDLP.Entrant.SineBounds
open Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open ShorECDLP.Entrant.SineCircuit ShorECDLP.Entrant.WindowMassSharpProof
open ShorECDLP.Entrant.NeighborReadout ShorECDLP.Entrant.SinAverage ShorECDLP.Entrant.SinAverage261
open ShorECDLP.Paper2607_13816 ShorECDLP.Quantum.OrderFinding ShorECDLP.Quantum.PhaseEstimation
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 300
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-! ### Part 1: Elementary trig & DFT Parseval -/

theorem eigenvalue_normSq (θ : ℝ) : Complex.normSq (eigenvalue θ) = 1 := by
  unfold eigenvalue
  rw [Complex.normSq_eq_norm_sq, show Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ) =
    ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem eigenvalue_int (m : ℤ) : eigenvalue (m : ℝ) = 1 := by
  unfold eigenvalue
  rw [show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

theorem eigenvalue_add_int (θ : ℝ) (m : ℤ) : eigenvalue (θ + m) = eigenvalue θ := by
  rw [eigenvalue_add, eigenvalue_int, mul_one]

theorem eigenvalue_sub_int (θ : ℝ) (m : ℤ) : eigenvalue (θ - m) = eigenvalue θ := by
  simpa [sub_eq_add_neg] using eigenvalue_add_int θ (-m)

theorem normSq_eigenvalue_sub_one (θ : ℝ) :
    Complex.normSq (eigenvalue θ - 1) = 4 * Real.sin (Real.pi * θ) ^ 2 := by
  unfold eigenvalue
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num,
    show 2 * Real.pi * θ / 2 = Real.pi * θ by ring, mul_pow, sq_abs]
  norm_num

theorem normSq_eigenvalue_add_one (θ : ℝ) :
    Complex.normSq (eigenvalue θ + 1) = 4 * Real.cos (Real.pi * θ) ^ 2 := by
  have h1 : eigenvalue θ + 1 = -(eigenvalue (θ - 1/2) - 1) := by
    have hhalf : eigenvalue (-(1/2 : ℝ)) = -1 := by
      unfold eigenvalue
      have : Complex.I * ((2 * Real.pi * (-(1/2 : ℝ)) : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have hsub : eigenvalue (θ - 1/2) = -eigenvalue θ := by
      rw [sub_eq_add_neg, eigenvalue_add, hhalf]; ring
    rw [hsub]; ring
  rw [h1, Complex.normSq_neg, normSq_eigenvalue_sub_one]
  have hs : Real.sin (Real.pi * (θ - 1/2)) = -Real.cos (Real.pi * θ) := by
    rw [show Real.pi * (θ - 1/2) = Real.pi * θ - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
  rw [hs, neg_sq]

theorem sin_jordan (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have hx0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
  have hx : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have h := Real.mul_le_sin hx0 hx
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have he : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [hpi.ne']
  linarith



/-- General discrete Parseval identity on `Finset.range N`. -/
theorem dft_parseval (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    ∑ a ∈ range N, Complex.normSq (∑ x ∈ range N, f x * eigenvalue (-((a * x : ℕ) : ℝ) / N)) =
      (N : ℝ) * ∑ x ∈ range N, Complex.normSq (f x) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have horth (x y : ℕ) (hx : x < N) (hy : y < N) :
      (∑ a ∈ range N, eigenvalue (-((a * x : ℕ) : ℝ) / N) *
        starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N))) = if x = y then (N : ℂ) else 0 := by
    have hterm (a : ℕ) :
        eigenvalue (-((a * x : ℕ) : ℝ) / N) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N)) =
        eigenvalue (((y : ℝ) - (x : ℝ)) / N) ^ a := by
      unfold eigenvalue
      rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
    simp_rw [hterm]
    by_cases hxy : x = y
    · subst hxy
      simp [eigenvalue]
    · rw [if_neg hxy]
      set ω : ℂ := eigenvalue (((y : ℝ) - (x : ℝ)) / N)
      have hne : ω ≠ 1 := by
        intro h1
        unfold ω eigenvalue at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hratio : ((((y : ℝ) - (x : ℝ)) / N : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ h2pi
          calc
            ((((y : ℝ) - (x : ℝ)) / N : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
              = Complex.I * ((2 * Real.pi * (((y : ℝ) - (x : ℝ)) / N) : ℝ) : ℂ) := by push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        have hR : ((y : ℝ) - (x : ℝ)) / N = k := by exact_mod_cast hratio
        have hmul : (y : ℝ) - (x : ℝ) = (k : ℝ) * (N : ℝ) := (div_eq_iff hNR.ne').mp hR
        have hZ : (y : ℤ) - (x : ℤ) = k * (N : ℤ) := by exact_mod_cast hmul
        have hlt1 : -(N : ℤ) < (y : ℤ) - (x : ℤ) := by omega
        have hlt2 : (y : ℤ) - (x : ℤ) < (N : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        subst hk0
        omega
      rw [geom_sum_eq hne]
      have hpow : ω ^ N = 1 := by
        unfold ω
        rw [eigenvalue_pow_eq_eigenvalue_mul]
        have harg : (N : ℝ) * (((y : ℝ) - (x : ℝ)) / N) = ((y : ℤ) - (x : ℤ) : ℤ) := by
          push_cast; field_simp [hNR.ne']
        rw [harg, eigenvalue_int]
      rw [hpow, sub_self, zero_div]
  have hC : (∑ a ∈ range N, ((∑ x ∈ range N, f x * eigenvalue (-((a * x : ℕ) : ℝ) / N)) *
      starRingEnd ℂ (∑ y ∈ range N, f y * eigenvalue (-((a * y : ℕ) : ℝ) / N)))) =
      (N : ℂ) * ∑ x ∈ range N, f x * starRingEnd ℂ (f x) := by
    simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (x : ℕ) (hx : x ∈ range N) :
        (∑ a ∈ range N, ∑ y ∈ range N,
          f x * eigenvalue (-((a * x : ℕ) : ℝ) / N) *
            (starRingEnd ℂ (f y) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N)))) =
        (N : ℂ) * (f x * starRingEnd ℂ (f x)) := by
      rw [Finset.sum_comm]
      have hy (y : ℕ) (hy : y ∈ range N) :
          (∑ a ∈ range N,
            f x * eigenvalue (-((a * x : ℕ) : ℝ) / N) *
              (starRingEnd ℂ (f y) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N)))) =
          if x = y then (N : ℂ) * (f x * starRingEnd ℂ (f x)) else 0 := by
        have hrw : ∀ a ∈ range N,
            f x * eigenvalue (-((a * x : ℕ) : ℝ) / N) *
              (starRingEnd ℂ (f y) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N))) =
            (f x * starRingEnd ℂ (f y)) *
              (eigenvalue (-((a * x : ℕ) : ℝ) / N) * starRingEnd ℂ (eigenvalue (-((a * y : ℕ) : ℝ) / N))) := by
          intro a _; ring
        rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, horth x y (mem_range.mp hx) (mem_range.mp hy)]
        split_ifs with hxy
        · subst hxy; ring
        · ring
      rw [Finset.sum_congr rfl hy]
      simp [mem_range.mp hx]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hre := congrArg Complex.re hC
  have hns : ∀ z : ℂ, (z * starRingEnd ℂ z).re = Complex.normSq z := fun z => by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, Complex.re_sum] at hre
  simpa only [hns] using hre

/-- Exact sum of `cos (2π M k / r)` is `0` when `0 < r` and `¬ r ∣ M`. -/
theorem sum_cos_eq_zero (r M : ℕ) (hr : 0 < r) (hndvd : ¬ r ∣ M) :
    ∑ k ∈ range r, Real.cos (2 * Real.pi * M * (k : ℝ) / r) = 0 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set ω : ℂ := eigenvalue ((M : ℝ) / r)
  have hterm (k : ℕ) : Real.cos (2 * Real.pi * M * (k : ℝ) / r) = (ω ^ k).re := by
    rw [eigenvalue_pow_eq_eigenvalue_mul]
    unfold eigenvalue
    rw [show Complex.I * ((2 * Real.pi * ((k : ℝ) * ((M : ℝ) / r)) : ℝ) : ℂ) =
      ((2 * Real.pi * M * (k : ℝ) / r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hsum : ∑ k ∈ range r, Real.cos (2 * Real.pi * M * (k : ℝ) / r) = (∑ k ∈ range r, ω ^ k).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun k _ => hterm k)
  rw [hsum]
  have hne : ω ≠ 1 := by
    intro h1
    unfold ω eigenvalue at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hratio : (((M : ℝ) / r : ℝ) : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ h2pi
      calc
        (((M : ℝ) / r : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
          = Complex.I * ((2 * Real.pi * ((M : ℝ) / r) : ℝ) : ℂ) := by push_cast; ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have hR : (M : ℝ) / r = n := by exact_mod_cast hratio
    have hmul : (M : ℝ) = (n : ℝ) * (r : ℝ) := (div_eq_iff hrR.ne').mp hR
    have hZ : (M : ℤ) = n * (r : ℤ) := by exact_mod_cast hmul
    have hn0 : 0 ≤ n := by nlinarith
    lift n to ℕ using hn0
    have hN : M = r * n := by rw [mul_comm] at hZ; exact_mod_cast hZ
    exact hndvd ⟨n, hN⟩
  have hpow : ω ^ r = 1 := by
    unfold ω
    rw [eigenvalue_pow_eq_eigenvalue_mul]
    have harg : (r : ℝ) * ((M : ℝ) / r) = ((M : ℤ) : ℝ) := by push_cast; field_simp [hrR.ne']
    rw [harg, eigenvalue_int]
  rw [geom_sum_eq hne, hpow, sub_self, zero_div, Complex.zero_re]


theorem cos_sq_mod (r m t : ℕ) (hr : 0 < r) :
    Real.cos (Real.pi * m * ((t % r : ℕ) : ℝ) / r) ^ 2 = Real.cos (Real.pi * m * t / r) ^ 2 := by
  have hrR : (r : ℝ) ≠ 0 := by positivity
  have ht : (t : ℝ) = ((t % r : ℕ) : ℝ) + r * ((t / r : ℕ) : ℝ) := by
    have := Nat.mod_add_div t r
    exact_mod_cast this.symm
  have he : Real.pi * m * ((t % r : ℕ) : ℝ) / r =
      Real.pi * m * t / r - ((m * (t / r) : ℕ) : ℝ) * Real.pi := by
    rw [ht]; push_cast; field_simp; ring
  rw [he, Real.cos_sub_nat_mul_pi, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-! ### Part 2: Factorization, Parseval, and Far Tail (`≤ 12 / 1000000`) -/

def sineW (z : ℂ) : ℂ := ∑ u ∈ range 1024, sineWeight 10 u * z ^ u

def geomB (B : ℕ) (ω : ℂ) : ℂ := ∑ j ∈ range B, ω ^ j

theorem range_mul_sum {A : Type*} [AddCommMonoid A] (P Q : ℕ) (f : ℕ → A) :
    ∑ x ∈ range (P * Q), f x = ∑ u ∈ range P, ∑ j ∈ range Q, f (u * Q + j) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem sinePhaseAmplitude_factor (M : ℕ) (hM : 10 ≤ M) (β : ℝ) (a : ℕ) :
    let B : ℕ := 2 ^ (M - 10)
    let ω := eigenvalue (β - (a : ℝ) / (2 ^ M : ℕ))
    sinePhaseAmplitude M β a = ((2 ^ M : ℕ) : ℂ)⁻¹ * sineW (ω ^ B) * geomB B ω := by
  dsimp only
  set B : ℕ := 2 ^ (M - 10)
  set ω := eigenvalue (β - (a : ℝ) / (2 ^ M : ℕ))
  have hBpos : 0 < B := pow_pos (by decide) _
  have hN : 2 ^ M = 1024 * B := by
    have : 2 ^ M = 2 ^ 10 * 2 ^ (M - 10) := by rw [← pow_add, Nat.add_sub_cancel' hM]
    simpa [B] using this
  unfold sinePhaseAmplitude sineW geomB
  rw [mul_assoc, Finset.sum_mul_sum]
  congr 1
  change ∑ x ∈ range (2 ^ M), sineWeight 10 (x / B) * ω ^ x = _
  rw [hN, range_mul_sum 1024 B]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro j hj
  have hjlt : j < B := mem_range.mp hj
  have hdiv : (u * B + j) / B = u := by
    rw [Nat.mul_comm u B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hjlt, Nat.add_zero]
  rw [hdiv, pow_add, Nat.mul_comm u B, pow_mul, mul_assoc]

theorem sineWeight_sum_normSq :
    ∑ u ∈ range 1024, Complex.normSq (sineWeight 10 u) = 1024 := by
  have he : ∀ u ∈ range 1024,
      Complex.normSq (sineWeight 10 u) =
        1 - (Real.cos alpha2 ^ 2 + 2 * Real.cos alpha2 * Real.sin alpha2) *
              Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ)) +
            (2 * Real.cos alpha2 * Real.sin alpha2) *
              Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ)) -
            Real.sin alpha2 ^ 2 *
              Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ)) := by
    intro u _
    rw [sineWeight_normSq]
    set x : ℝ := Real.pi * (u : ℝ) / (2 : ℝ) ^ 10
    have hx3 : 3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 = 3 * x := by dsimp [x]; ring
    rw [hx3]
    have hs1 : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
      rw [Real.sin_sq_eq_half_sub]; ring
    have hs3 : 2 * Real.sin (3 * x) ^ 2 = 1 - Real.cos (6 * x) := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (3 * x) = 6 * x by ring]; ring
    have hprod : 2 * Real.sin x * Real.sin (3 * x) = Real.cos (2 * x) - Real.cos (4 * x) := by
      have hsub := Real.cos_sub (3 * x) x
      have hadd := Real.cos_add (3 * x) x
      rw [show 3 * x - x = 2 * x by ring] at hsub
      rw [show 3 * x + x = 4 * x by ring] at hadd
      linarith
    have ha1 : 2 * x = 2 * Real.pi * ((1 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ) := by
      dsimp [x]; push_cast; norm_num; ring
    have ha2 : 4 * x = 2 * Real.pi * ((2 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ) := by
      dsimp [x]; norm_num; ring
    have ha3 : 6 * x = 2 * Real.pi * ((3 : ℕ) : ℝ) * (u : ℝ) / (1024 : ℕ) := by
      dsimp [x]; norm_num; ring
    have hpyth := Real.sin_sq_add_cos_sq alpha2
    rw [← ha1, ← ha2, ← ha3]
    calc 2 * (Real.cos alpha2 * Real.sin x - Real.sin alpha2 * Real.sin (3 * x)) ^ 2
        = Real.cos alpha2 ^ 2 * (2 * Real.sin x ^ 2) -
            2 * Real.cos alpha2 * Real.sin alpha2 * (2 * Real.sin x * Real.sin (3 * x)) +
            Real.sin alpha2 ^ 2 * (2 * Real.sin (3 * x) ^ 2) := by ring
      _ = Real.cos alpha2 ^ 2 * (1 - Real.cos (2 * x)) -
            2 * Real.cos alpha2 * Real.sin alpha2 * (Real.cos (2 * x) - Real.cos (4 * x)) +
            Real.sin alpha2 ^ 2 * (1 - Real.cos (6 * x)) := by rw [hs1, hs3, hprod]
      _ = (Real.sin alpha2 ^ 2 + Real.cos alpha2 ^ 2) -
            (Real.cos alpha2 ^ 2 + 2 * Real.cos alpha2 * Real.sin alpha2) * Real.cos (2 * x) +
            (2 * Real.cos alpha2 * Real.sin alpha2) * Real.cos (4 * x) -
            Real.sin alpha2 ^ 2 * Real.cos (6 * x) := by ring
      _ = _ := by rw [hpyth]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_cos_eq_zero 1024 1 (by decide) (by decide),
    sum_cos_eq_zero 1024 2 (by decide) (by decide),
    sum_cos_eq_zero 1024 3 (by decide) (by decide)]
  simp

theorem sinePhaseAmplitude_parseval (M : ℕ) (hM : 10 ≤ M) (β : ℝ) :
    ∑ a ∈ range (2 ^ M), Complex.normSq (sinePhaseAmplitude M β a) = 1 := by
  set N := 2 ^ M
  set B := 2 ^ (M - 10)
  have hNpos : 0 < N := pow_pos (by decide) M
  have hBpos : 0 < B := pow_pos (by decide) _
  have hNB : N = 1024 * B := by
    have : 2 ^ M = 2 ^ 10 * 2 ^ (M - 10) := by rw [← pow_add, Nat.add_sub_cancel' hM]
    simpa [N, B] using this
  let f : ℕ → ℂ := fun x => sineWeight 10 (x / B) * eigenvalue (β * x)
  have hamp (a : ℕ) :
      Complex.normSq (sinePhaseAmplitude M β a) =
        ((N : ℝ) ^ 2)⁻¹ * Complex.normSq (∑ x ∈ range N, f x * eigenvalue (-((a * x : ℕ) : ℝ) / N)) := by
    unfold sinePhaseAmplitude
    rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast, ← sq]
    congr 2
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [f]
    rw [mul_assoc, ← eigenvalue_add, eigenvalue_pow_eq_eigenvalue_mul]
    congr 2; dsimp only [N]; push_cast; ring
  simp_rw [hamp]
  rw [← Finset.mul_sum, dft_parseval N hNpos f]
  have hf_norm (x : ℕ) : Complex.normSq (f x) = Complex.normSq (sineWeight 10 (x / B)) := by
    dsimp only [f]
    rw [Complex.normSq_mul, eigenvalue_normSq, mul_one]
  simp_rw [hf_norm]
  have hsum : ∑ x ∈ range N, Complex.normSq (sineWeight 10 (x / B)) = (N : ℝ) := by
    rw [hNB, range_mul_sum 1024 B]
    have hinner (u : ℕ) (_ : u ∈ range 1024) :
        ∑ j ∈ range B, Complex.normSq (sineWeight 10 ((u * B + j) / B)) =
          (B : ℝ) * Complex.normSq (sineWeight 10 u) := by
      have hcongr : ∀ j ∈ range B,
          Complex.normSq (sineWeight 10 ((u * B + j) / B)) = Complex.normSq (sineWeight 10 u) := by
        intro j hj
        rw [Nat.mul_comm u B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (mem_range.mp hj), Nat.add_zero]
      rw [Finset.sum_congr rfl hcongr]
      simp
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sineWeight_sum_normSq]
    push_cast; ring
  rw [hsum]
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  field_simp [hNR]

theorem one_sub_mul_sineW (z : ℂ) :
    (1 - z) * sineW z =
      (-sineWeight 10 1023 * z ^ 1024) +
      ∑ u ∈ range 1023, (sineWeight 10 (u + 1) - sineWeight 10 u) * z ^ (u + 1) := by
  unfold sineW
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hsplit : ∑ u ∈ range 1024, sineWeight 10 u * z ^ u =
      sineWeight 10 0 * z ^ 0 + ∑ u ∈ range 1023, sineWeight 10 (u + 1) * z ^ (u + 1) :=
    (Finset.sum_range_succ' (fun u => sineWeight 10 u * z ^ u) 1023).trans (add_comm _ _)
  have hsplit2 : ∑ u ∈ range 1024, z * (sineWeight 10 u * z ^ u) =
      (∑ u ∈ range 1023, sineWeight 10 u * z ^ (u + 1)) + sineWeight 10 1023 * z ^ 1024 := by
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl; intro u _; rw [pow_succ]; ring
    · rw [show (1024 : ℕ) = 1023 + 1 from rfl, pow_succ]; ring
  have hw0 : sineWeight 10 0 = 0 := sineWeight_zero 10
  rw [hsplit, hsplit2, hw0, zero_mul, zero_add]
  have hsub : (∑ u ∈ range 1023, sineWeight 10 (u + 1) * z ^ (u + 1)) -
      (∑ u ∈ range 1023, sineWeight 10 u * z ^ (u + 1)) =
      ∑ u ∈ range 1023, (sineWeight 10 (u + 1) - sineWeight 10 u) * z ^ (u + 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _; ring
  rw [← hsub]; ring

theorem sineW_diff_parseval (M : ℕ) (hM : 10 ≤ M) (β : ℝ) :
    let B : ℕ := 2 ^ (M - 10)
    ∑ r ∈ range 1024, Complex.normSq ((eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024) - 1) *
      sineW (eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024))) ≤ 2 * (129 / 100 : ℝ) ^ 2 * Real.pi ^ 2 := by
  dsimp only
  set B : ℕ := 2 ^ (M - 10)
  let d : ℕ → ℂ := fun u =>
    if u = 0 then -sineWeight 10 1023 * eigenvalue ((1024 * B : ℕ) * β)
    else sineWeight 10 u - sineWeight 10 (u - 1)
  let g : ℕ → ℂ := fun u => d u * eigenvalue ((B : ℝ) * β * u)
  have hmatch (r : ℕ) :
      Complex.normSq ((eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024) - 1) *
        sineW (eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024))) =
      Complex.normSq (∑ u ∈ range 1024, g u * eigenvalue (-((r * u : ℕ) : ℝ) / 1024)) := by
    set z := eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024)
    have hneg : (z - 1) * sineW z = -((1 - z) * sineW z) := by ring
    rw [hneg, Complex.normSq_neg, one_sub_mul_sineW]
    congr 1
    have hz1024 : z ^ 1024 = eigenvalue ((1024 * B : ℕ) * β) := by
      unfold z
      rw [eigenvalue_pow_eq_eigenvalue_mul]
      have harg : ((1024 : ℕ) : ℝ) * ((B : ℝ) * β - (r : ℝ) / 1024) = ((1024 * B : ℕ) : ℝ) * β - (r : ℤ) := by
        push_cast; ring
      rw [harg, eigenvalue_sub_int]
    have hzu (u : ℕ) : g u * eigenvalue (-((r * u : ℕ) : ℝ) / 1024) = d u * z ^ u := by
      dsimp only [g, z]
      rw [mul_assoc, ← eigenvalue_add, eigenvalue_pow_eq_eigenvalue_mul]
      congr 2; push_cast; ring
    simp_rw [hzu]
    rw [Finset.sum_range_succ' _ 1023]
    simp only [d, ↓reduceIte, pow_zero, mul_one, hz1024, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    ring
  simp_rw [hmatch]
  have hdft := dft_parseval 1024 (by decide) g
  simp only [Nat.cast_ofNat] at hdft
  rw [hdft]
  have hca := cos_alpha2_bounds
  have hsa := sin_alpha2_bounds
  have hg (u : ℕ) (_ : u ∈ range 1024) : Complex.normSq (g u) ≤ 2 * ((129 / 100 : ℝ) * (Real.pi / 1024)) ^ 2 := by
    dsimp only [g]
    rw [Complex.normSq_mul, eigenvalue_normSq, mul_one]
    have hpi1024 : 0 < Real.pi / 1024 := div_pos Real.pi_pos (by norm_num)
    by_cases hu : u = 0
    · simp only [d, hu, ↓reduceIte, Complex.normSq_mul, Complex.normSq_neg, eigenvalue_normSq,
        mul_one, sineWeight_normSq]
      have hsin1 : Real.sin (Real.pi * (1023 : ℝ) / (2 : ℝ) ^ 10) = Real.sin (Real.pi / 1024) := by
        rw [show Real.pi * (1023 : ℝ) / (2 : ℝ) ^ 10 = Real.pi - Real.pi / 1024 by norm_num; ring,
          Real.sin_pi_sub]
      have hsin3 : Real.sin (3 * Real.pi * (1023 : ℝ) / (2 : ℝ) ^ 10) = Real.sin (3 * Real.pi / 1024) := by
        rw [show 3 * Real.pi * (1023 : ℝ) / (2 : ℝ) ^ 10 = (Real.pi - 3 * Real.pi / 1024) + (1 : ℤ) * (2 * Real.pi) by
            push_cast; norm_num; ring,
          Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
      rw [Nat.cast_ofNat, hsin1, hsin3]
      have hle1 : |Real.sin (Real.pi / 1024)| ≤ Real.pi / 1024 := by
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpi1024.le (by linarith [Real.pi_pos]))]
        exact Real.sin_le hpi1024.le
      have hle3 : |Real.sin (3 * Real.pi / 1024)| ≤ 3 * (Real.pi / 1024) := by
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))]
        exact (Real.sin_le (by linarith)).trans (by linarith)
      have habs : |Real.cos alpha2 * Real.sin (Real.pi / 1024) -
          Real.sin alpha2 * Real.sin (3 * Real.pi / 1024)| ≤ (129 / 100 : ℝ) * (Real.pi / 1024) := by
        calc _ ≤ |Real.cos alpha2 * Real.sin (Real.pi / 1024)| +
              |Real.sin alpha2 * Real.sin (3 * Real.pi / 1024)| := abs_sub _ _
          _ = Real.cos alpha2 * |Real.sin (Real.pi / 1024)| +
              Real.sin alpha2 * |Real.sin (3 * Real.pi / 1024)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (a := Real.cos alpha2) (by linarith [hca.1]),
                  abs_of_nonneg (a := Real.sin alpha2) (by linarith [hsa.1])]
          _ ≤ Real.cos alpha2 * (Real.pi / 1024) + Real.sin alpha2 * (3 * (Real.pi / 1024)) :=
                add_le_add (mul_le_mul_of_nonneg_left hle1 (by linarith [hca.1]))
                  (mul_le_mul_of_nonneg_left hle3 (by linarith [hsa.1]))
          _ ≤ (129 / 100 : ℝ) * (Real.pi / 1024) := by nlinarith [hca.2, hsa.2]
      have hsq : (Real.cos alpha2 * Real.sin (Real.pi / 1024) -
          Real.sin alpha2 * Real.sin (3 * Real.pi / 1024)) ^ 2 ≤ ((129 / 100 : ℝ) * (Real.pi / 1024)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    · simp only [d, hu, ↓reduceIte]
      rw [sineWeight_eq_sin, sineWeight_eq_sin, ← mul_sub, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_mul, win2GPhase_normSq, one_mul, Complex.normSq_ofReal, Complex.normSq_I,
        mul_one, Real.mul_self_sqrt (by norm_num), ← Complex.ofReal_sub, Complex.normSq_ofReal, ← sq]
      have h1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr hu
      have hdiff1 : Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 - Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10 =
          Real.pi / 1024 := by
        rw [Nat.cast_sub h1]; push_cast; norm_num; ring
      have hdiff3 : 3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 - 3 * Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10 =
          3 * (Real.pi / 1024) := by
        rw [Nat.cast_sub h1]; push_cast; norm_num; ring
      have hlip1 := Real.abs_sin_sub_sin_le (Real.pi * (u : ℝ) / (2 : ℝ) ^ 10)
        (Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10)
      rw [hdiff1, abs_of_pos hpi1024] at hlip1
      have hlip3 := Real.abs_sin_sub_sin_le (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10)
        (3 * Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10)
      rw [hdiff3, abs_of_pos (by linarith : (0 : ℝ) < 3 * (Real.pi / 1024))] at hlip3
      have hre : (Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
            Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10)) -
          (Real.cos alpha2 * Real.sin (Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10) -
            Real.sin alpha2 * Real.sin (3 * Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10)) =
          Real.cos alpha2 * (Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
              Real.sin (Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10)) -
          Real.sin alpha2 * (Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
              Real.sin (3 * Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10)) := by ring
      have habs : |(Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
            Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10)) -
          (Real.cos alpha2 * Real.sin (Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10) -
            Real.sin alpha2 * Real.sin (3 * Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10))| ≤
          (129 / 100 : ℝ) * (Real.pi / 1024) := by
        rw [hre]
        calc _ ≤ |Real.cos alpha2 * (Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
                Real.sin (Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10))| +
              |Real.sin alpha2 * (Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
                Real.sin (3 * Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10))| := abs_sub _ _
          _ = Real.cos alpha2 * |Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
                Real.sin (Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10)| +
              Real.sin alpha2 * |Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
                Real.sin (3 * Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (a := Real.cos alpha2) (by linarith [hca.1]),
                  abs_of_nonneg (a := Real.sin alpha2) (by linarith [hsa.1])]
          _ ≤ Real.cos alpha2 * (Real.pi / 1024) + Real.sin alpha2 * (3 * (Real.pi / 1024)) :=
                add_le_add (mul_le_mul_of_nonneg_left hlip1 (by linarith [hca.1]))
                  (mul_le_mul_of_nonneg_left hlip3 (by linarith [hsa.1]))
          _ ≤ (129 / 100 : ℝ) * (Real.pi / 1024) := by nlinarith [hca.2, hsa.2]
      have hsq : ((Real.cos alpha2 * Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ 10) -
            Real.sin alpha2 * Real.sin (3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10)) -
          (Real.cos alpha2 * Real.sin (Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10) -
            Real.sin alpha2 * Real.sin (3 * Real.pi * ((u - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10))) ^ 2 ≤
          ((129 / 100 : ℝ) * (Real.pi / 1024)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
  have hsum := Finset.sum_le_sum hg
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hcalc : (1024 : ℝ) * ((1024 : ℝ) * (2 * ((129 / 100 : ℝ) * (Real.pi / 1024)) ^ 2)) =
      2 * (129 / 100 : ℝ) ^ 2 * Real.pi ^ 2 := by ring
  nlinarith

theorem sum_inv_sq_half_ge (S : Finset ℕ) (φ : ℕ → ℝ)
    (hφ : ∀ q ∈ S, (1 / 2 : ℝ) ≤ φ q)
    (hsep : ∀ q1 ∈ S, ∀ q2 ∈ S, |φ q1 - φ q2| < 1 → q1 = q2) :
    ∑ q ∈ S, 1 / (φ q) ^ 2 ≤ 5 := by
  let S0 := S.filter (fun q => φ q < 3 / 2)
  let S1 := S.filter (fun q => 3 / 2 ≤ φ q)
  have hS1 : S.filter (fun q => ¬ φ q < 3 / 2) = S1 := by
    ext q; simp [S1, not_lt]
  have hpart : ∑ q ∈ S, 1 / (φ q) ^ 2 = (∑ q ∈ S0, 1 / (φ q) ^ 2) + ∑ q ∈ S1, 1 / (φ q) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun q => φ q < 3 / 2), hS1]
  have h0 : ∑ q ∈ S0, 1 / (φ q) ^ 2 ≤ 4 := by
    by_cases he : S0 = ∅
    · simp [he]
    · obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hsub : S0 ⊆ {q0} := by
        intro q hq
        rw [Finset.mem_singleton]
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_filter.mp hq0
        have hp1 := hφ q h1.1
        have hp2 := hφ q0 h2.1
        exact hsep q h1.1 q0 h2.1 (abs_lt.mpr ⟨by linarith [h1.2, h2.2], by linarith [h1.2, h2.2]⟩)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => 1 / (φ q) ^ 2) hsub (fun _ _ _ => by positivity)
      rw [Finset.sum_singleton] at hle
      have hp0 := hφ q0 (Finset.mem_filter.mp hq0).1
      have h4 : 1 / (φ q0) ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  have h1 : ∑ q ∈ S1, 1 / (φ q) ^ 2 ≤ 1 := by
    have hi := sum_inv_sq_le_first S1 φ (3 / 2) (by norm_num)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q1 hq1 q2 hq2 => hsep q1 (Finset.mem_filter.mp hq1).1 q2 (Finset.mem_filter.mp hq2).1)
    unfold tailBound at hi
    linarith
  linarith

theorem phiR_add_phiL (N : ℕ) (c : ℝ) (a : ℕ) (hne : (a : ℝ) ≠ c) :
    phiR N c a + phiL N c a = N := by
  unfold phiR phiL
  by_cases h : c ≤ (a : ℝ)
  · have hlt : ¬ (a : ℝ) ≤ c := fun h2 => hne (le_antisymm h2 h)
    rw [if_pos h, if_neg hlt]; ring
  · have hle : (a : ℝ) ≤ c := le_of_not_ge h
    rw [if_neg h, if_pos hle]; ring

theorem abs_sin_phiR_half (N : ℕ) (hN : 0 < N) (β : ℝ) (a : ℕ)
    (hd : 0 < phiR N ((N : ℝ) * β) a) (hle : phiR N ((N : ℝ) * β) a ≤ (N : ℝ) / 2) :
    |Real.sin (Real.pi * (β - (a : ℝ) / N))| = Real.sin (Real.pi * (phiR N ((N : ℝ) * β) a / N)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 ≤ Real.sin (Real.pi * (phiR N ((N : ℝ) * β) a / N)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : phiR N ((N : ℝ) * β) a / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by linarith)
    nlinarith [Real.pi_pos]
  by_cases hca : (N : ℝ) * β ≤ a
  · have he : Real.pi * (β - (a : ℝ) / N) = -(Real.pi * (phiR N ((N : ℝ) * β) a / N)) := by
      simp only [phiR, if_pos hca]; field_simp [hNR.ne']; ring
    rw [he, Real.sin_neg, abs_neg, abs_of_nonneg hpos]
  · have he : Real.pi * (β - (a : ℝ) / N) = Real.pi - Real.pi * (phiR N ((N : ℝ) * β) a / N) := by
      simp only [phiR, if_neg hca]; field_simp [hNR.ne']; ring
    rw [he, Real.sin_pi_sub, abs_of_nonneg hpos]

theorem abs_sin_phiL_half (N : ℕ) (hN : 0 < N) (β : ℝ) (a : ℕ)
    (hd : 0 < phiL N ((N : ℝ) * β) a) (hle : phiL N ((N : ℝ) * β) a ≤ (N : ℝ) / 2) :
    |Real.sin (Real.pi * (β - (a : ℝ) / N))| = Real.sin (Real.pi * (phiL N ((N : ℝ) * β) a / N)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 ≤ Real.sin (Real.pi * (phiL N ((N : ℝ) * β) a / N)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : phiL N ((N : ℝ) * β) a / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by linarith)
    nlinarith [Real.pi_pos]
  by_cases hca : (a : ℝ) ≤ (N : ℝ) * β
  · have he : Real.pi * (β - (a : ℝ) / N) = Real.pi * (phiL N ((N : ℝ) * β) a / N) := by
      simp only [phiL, if_pos hca]; field_simp [hNR.ne']
    rw [he, abs_of_nonneg hpos]
  · have he : Real.pi * (β - (a : ℝ) / N) = Real.pi * (phiL N ((N : ℝ) * β) a / N) - Real.pi := by
      simp only [phiL, if_neg hca]; field_simp [hNR.ne']; ring
    rw [he, Real.sin_sub_pi, abs_neg, abs_of_nonneg hpos]

theorem phiR_sep_1024 (N : ℕ) (B : ℕ) (hN : N = 1024 * B) (c : ℝ) (r : ℕ)
    (q1 q2 : ℕ) (hq1 : q1 < B) (hq2 : q2 < B)
    (h : |phiR N c (1024 * q1 + r) / 1024 - phiR N c (1024 * q2 + r) / 1024| < 1) :
    q1 = q2 := by
  have h1024 : |phiR N c (1024 * q1 + r) - phiR N c (1024 * q2 + r)| < 1024 := by
    have := mul_lt_mul_of_pos_right h (by norm_num : (0 : ℝ) < 1024)
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1024), ← abs_mul] at this
    simpa [sub_mul, div_mul_cancel₀] using this
  unfold phiR at h1024
  split_ifs at h1024 <;>
    (have hNR : (N : ℝ) = 1024 * (B : ℝ) := by exact_mod_cast hN
     have hZ : |(q1 : ℤ) - (q2 : ℤ)| < 1 ∨ |(q1 : ℤ) - (q2 : ℤ) + (B : ℤ)| < 1 ∨
         |(q1 : ℤ) - (q2 : ℤ) - (B : ℤ)| < 1 := by
       try rw [hNR] at h1024
       first
       | left; have : |(q1 : ℝ) - (q2 : ℝ)| < 1 := by rw [abs_lt] at h1024 ⊢; constructor <;> push_cast at h1024 <;> linarith
         exact_mod_cast this
       | right; left; have : |(q1 : ℝ) - (q2 : ℝ) + (B : ℝ)| < 1 := by rw [abs_lt] at h1024 ⊢; constructor <;> push_cast at h1024 <;> linarith
         exact_mod_cast this
       | right; right; have : |(q1 : ℝ) - (q2 : ℝ) - (B : ℝ)| < 1 := by rw [abs_lt] at h1024 ⊢; constructor <;> push_cast at h1024 <;> linarith
         exact_mod_cast this
     rcases hZ with hZ | hZ | hZ <;> rw [abs_lt] at hZ <;> omega)

theorem phiL_sep_1024 (N : ℕ) (B : ℕ) (hN : N = 1024 * B) (c : ℝ) (r : ℕ)
    (q1 q2 : ℕ) (hq1 : q1 < B) (hq2 : q2 < B)
    (h : |phiL N c (1024 * q1 + r) / 1024 - phiL N c (1024 * q2 + r) / 1024| < 1) :
    q1 = q2 := by
  have h1024 : |phiL N c (1024 * q1 + r) - phiL N c (1024 * q2 + r)| < 1024 := by
    have := mul_lt_mul_of_pos_right h (by norm_num : (0 : ℝ) < 1024)
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1024), ← abs_mul] at this
    simpa [sub_mul, div_mul_cancel₀] using this
  unfold phiL at h1024
  split_ifs at h1024 <;>
    (have hNR : (N : ℝ) = 1024 * (B : ℝ) := by exact_mod_cast hN
     have hZ : |(q1 : ℤ) - (q2 : ℤ)| < 1 ∨ |(q1 : ℤ) - (q2 : ℤ) + (B : ℤ)| < 1 ∨
         |(q1 : ℤ) - (q2 : ℤ) - (B : ℤ)| < 1 := by
       try rw [hNR] at h1024
       first
       | left; have : |(q1 : ℝ) - (q2 : ℝ)| < 1 := by rw [abs_lt] at h1024 ⊢; constructor <;> push_cast at h1024 <;> linarith
         exact_mod_cast this
       | right; left; have : |(q1 : ℝ) - (q2 : ℝ) + (B : ℝ)| < 1 := by rw [abs_lt] at h1024 ⊢; constructor <;> push_cast at h1024 <;> linarith
         exact_mod_cast this
       | right; right; have : |(q1 : ℝ) - (q2 : ℝ) - (B : ℝ)| < 1 := by rw [abs_lt] at h1024 ⊢; constructor <;> push_cast at h1024 <;> linarith
         exact_mod_cast this
     rcases hZ with hZ | hZ | hZ <;> rw [abs_lt] at hZ <;> omega)

/-- `1 / sin² y ≤ 1 / y² + 1` in squared form, for `0 ≤ y ≤ 17/10`. -/
theorem sin_sq_inv_bound (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 17 / 10) :
    y ^ 2 ≤ Real.sin y ^ 2 * (1 + y ^ 2) := by
  have hc := sin_ge_cubic y hy0
  have hy3 : y ^ 2 ≤ 3 := by nlinarith
  have hp : 0 ≤ y - y ^ 3 / 6 := by nlinarith [mul_le_mul_of_nonneg_left hy3 hy0]
  have hsq : (y - y ^ 3 / 6) ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hp hc 2
  have hpoly : y ^ 2 ≤ (y - y ^ 3 / 6) ^ 2 * (1 + y ^ 2) := by
    have hs0 : 0 ≤ y ^ 2 := sq_nonneg y
    have hs1 : y ^ 2 ≤ 3 := by nlinarith
    have hq : 0 ≤ 2 / 3 - 11 / 36 * y ^ 2 + y ^ 4 / 36 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show (0 : ℝ) ≤ 8 - y ^ 2 by linarith)]
    have : 0 ≤ y ^ 2 * (y ^ 2 * (2 / 3 - 11 / 36 * y ^ 2 + y ^ 4 / 36)) :=
      mul_nonneg hs0 (mul_nonneg hs0 hq)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ 1 + y ^ 2 by positivity)]

theorem tailBound_anti {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) : tailBound x ≤ tailBound a := by
  unfold tailBound
  have h1 : 1 / x ^ 2 ≤ 1 / a ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hax 2)
  have h2 : 1 / (x + 1 / 2) ≤ 1 / (a + 1 / 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem tailBound_pair6 (m n : ℝ) (hm : 1 / 2 < m) (hn : 1 / 2 < n) (hmn : 2 ≤ m + n) :
    tailBound m + tailBound n ≤ 6 := by
  have key : ∀ a b : ℝ, 1 / 2 < a → 1 / 2 < b → 2 ≤ a + b → a ≤ b →
      tailBound a + tailBound b ≤ 6 := by
    intro a b ha hb hab hle
    have hb1 : 1 ≤ b := by linarith
    by_cases h1 : a ≤ 13 / 25
    · have := tailBound_anti (by norm_num : (0:ℝ) < 1 / 2) ha.le
      have := tailBound_anti (by norm_num : (0:ℝ) < 37 / 25) (show (37 / 25 : ℝ) ≤ b by linarith)
      unfold tailBound at *; norm_num at *; linarith
    by_cases h2 : a ≤ 3 / 5
    · have := tailBound_anti (by norm_num : (0:ℝ) < 13 / 25) (by linarith : (13 / 25 : ℝ) ≤ a)
      have := tailBound_anti (by norm_num : (0:ℝ) < 7 / 5) (show (7 / 5 : ℝ) ≤ b by linarith)
      unfold tailBound at *; norm_num at *; linarith
    · have := tailBound_anti (by norm_num : (0:ℝ) < 3 / 5) (by linarith : (3 / 5 : ℝ) ≤ a)
      have := tailBound_anti (by norm_num : (0:ℝ) < 1) hb1
      unfold tailBound at *; norm_num at *; linarith
  rcases le_total m n with h | h
  · exact key m n hm hn hmn h
  · have := key n m hn hm (by linarith) h; linarith

/-- Joint bound for two separated families whose pairwise sums are integers. -/
theorem sum_inv_sq_pair6 (S T : Finset ℕ) (φ ψ : ℕ → ℝ)
    (hφ : ∀ q ∈ S, (1 / 2 : ℝ) < φ q) (hψ : ∀ q ∈ T, (1 / 2 : ℝ) < ψ q)
    (hsepS : ∀ q1 ∈ S, ∀ q2 ∈ S, |φ q1 - φ q2| < 1 → q1 = q2)
    (hsepT : ∀ q1 ∈ T, ∀ q2 ∈ T, |ψ q1 - ψ q2| < 1 → q1 = q2)
    (hint : ∀ q1 ∈ S, ∀ q2 ∈ T, ∃ z : ℤ, φ q1 + ψ q2 = z) :
    (∑ q ∈ S, 1 / (φ q) ^ 2) + ∑ q ∈ T, 1 / (ψ q) ^ 2 ≤ 6 := by
  have h5S := sum_inv_sq_half_ge S φ (fun q hq => (hφ q hq).le) hsepS
  have h5T := sum_inv_sq_half_ge T ψ (fun q hq => (hψ q hq).le) hsepT
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [hS, Finset.sum_empty]; linarith
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp only [hT, Finset.sum_empty]; linarith
  obtain ⟨q0, hq0, hmin0⟩ := S.exists_min_image φ hS
  obtain ⟨q1, hq1, hmin1⟩ := T.exists_min_image ψ hT
  have hA := sum_inv_sq_le_first S φ (φ q0) (hφ q0 hq0) hmin0 hsepS
  have hB := sum_inv_sq_le_first T ψ (ψ q1) (hψ q1 hq1) hmin1 hsepT
  obtain ⟨z, hz⟩ := hint q0 hq0 q1 hq1
  have h1 : (1 : ℝ) < z := by rw [← hz]; linarith [hφ q0 hq0, hψ q1 hq1]
  have h2 : (2 : ℝ) ≤ z := by
    have : (1 : ℤ) < z := by exact_mod_cast h1
    have : (2 : ℤ) ≤ z := by omega
    exact_mod_cast this
  have := tailBound_pair6 (φ q0) (ψ q1) (hφ q0 hq0) (hψ q1 hq1) (by rw [hz]; exact h2)
  linarith

/-- Sharper far-tail bound (`≤ 49 / 10^7`, `M ≥ 20`) for the 2-mode window using
`1/sin² y ≤ 1/y² + 1` and the joint right/left separated-sum bound `sum_inv_sq_pair6`. -/
theorem sinePhaseAmplitude_far_tail29 (M : ℕ) (hM : 20 ≤ M) (β : ℝ) :
    (∑ a ∈ range (2 ^ M),
      if 512 < phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∧ 512 < phiL (2 ^ M) ((2 ^ M : ℕ) * β) a
      then Complex.normSq (sinePhaseAmplitude M β a) else 0) ≤ 49 / 10000000 := by
  set N := 2 ^ M
  set B := 2 ^ (M - 10)
  have hM10 : 10 ≤ M := by omega
  have hNpos : 0 < N := pow_pos (by decide) M
  have hBpos : 0 < B := pow_pos (by decide) _
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hNB : N = 1024 * B := by
    have : 2 ^ M = 2 ^ 10 * 2 ^ (M - 10) := by rw [← pow_add, Nat.add_sub_cancel' hM10]
    simpa [N, B] using this
  have hNBR : (N : ℝ) = 1024 * (B : ℝ) := by exact_mod_cast hNB
  have hreidx :
      (∑ a ∈ range N,
        if 512 < phiR N ((N : ℝ) * β) a ∧ 512 < phiL N ((N : ℝ) * β) a
        then Complex.normSq (sinePhaseAmplitude M β a) else 0) =
      ∑ r ∈ range 1024, ∑ q ∈ range B,
        if 512 < phiR N ((N : ℝ) * β) (q * 1024 + r) ∧ 512 < phiL N ((N : ℝ) * β) (q * 1024 + r)
        then Complex.normSq (sinePhaseAmplitude M β (q * 1024 + r)) else 0 := by
    rw [Finset.sum_comm, hNB, Nat.mul_comm 1024 B, range_mul_sum B 1024]
  rw [hreidx]
  have hper_r (r : ℕ) (hr : r ∈ range 1024) :
      (∑ q ∈ range B,
        if 512 < phiR N ((N : ℝ) * β) (q * 1024 + r) ∧ 512 < phiL N ((N : ℝ) * β) (q * 1024 + r)
        then Complex.normSq (sinePhaseAmplitude M β (q * 1024 + r)) else 0) ≤
      (6 / (4 * Real.pi ^ 2 * 1024 ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) *
        Complex.normSq ((eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024) - 1) *
          sineW (eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024))) := by
    set zr := eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024)
    set num := Complex.normSq ((zr - 1) * sineW zr)
    have hnum0 : 0 ≤ num := Complex.normSq_nonneg _
    let Rq := (range B).filter (fun q =>
      512 < phiR N ((N : ℝ) * β) (q * 1024 + r) ∧ phiR N ((N : ℝ) * β) (q * 1024 + r) ≤ (N : ℝ) / 2)
    let Lq := (range B).filter (fun q =>
      512 < phiL N ((N : ℝ) * β) (q * 1024 + r) ∧ phiL N ((N : ℝ) * β) (q * 1024 + r) ≤ (N : ℝ) / 2)
    have hpt (q : ℕ) (hq : q ∈ range B) (hfar : 512 < phiR N ((N : ℝ) * β) (q * 1024 + r) ∧
        512 < phiL N ((N : ℝ) * β) (q * 1024 + r)) :
        Complex.normSq (sinePhaseAmplitude M β (q * 1024 + r)) ≤
          num / (4 * Real.pi ^ 2 * 1024 ^ 2) *
            ((if 512 < phiR N ((N : ℝ) * β) (q * 1024 + r) ∧
                 phiR N ((N : ℝ) * β) (q * 1024 + r) ≤ (N : ℝ) / 2
              then 1 / (phiR N ((N : ℝ) * β) (q * 1024 + r) / 1024) ^ 2 else 0) +
             (if 512 < phiL N ((N : ℝ) * β) (q * 1024 + r) ∧
                 phiL N ((N : ℝ) * β) (q * 1024 + r) ≤ (N : ℝ) / 2
              then 1 / (phiL N ((N : ℝ) * β) (q * 1024 + r) / 1024) ^ 2 else 0)) +
          num / (4 * (N : ℝ) ^ 2) := by
      set a := q * 1024 + r
      set ω := eigenvalue (β - (a : ℝ) / N)
      have hωB : ω ^ B = zr := by
        unfold ω zr
        rw [eigenvalue_pow_eq_eigenvalue_mul]
        have harg : (B : ℝ) * (β - (a : ℝ) / N) = ((B : ℝ) * β - (r : ℝ) / 1024) - (q : ℤ) := by
          dsimp only [a]; rw [hNBR]; push_cast; field_simp [hBR.ne']; ring
        rw [harg, eigenvalue_sub_int]
      have hne_c : (a : ℝ) ≠ (N : ℝ) * β := by
        intro heq
        have h0 : phiR N ((N : ℝ) * β) a = 0 := by simp [phiR, heq]
        linarith [hfar.1]
      have hsum_phi := phiR_add_phiL N ((N : ℝ) * β) a hne_c
      have hbd (d : ℝ) (hd : 512 < d) (hd2 : d ≤ (N : ℝ) / 2)
          (habs : |Real.sin (Real.pi * (β - (a : ℝ) / N))| = Real.sin (Real.pi * (d / N))) :
          Complex.normSq (sinePhaseAmplitude M β a) ≤
            num / (4 * Real.pi ^ 2 * 1024 ^ 2) * (1 / (d / 1024) ^ 2) + num / (4 * (N : ℝ) ^ 2) := by
        have hsin_ge : 2 * (d / N) ≤ Real.sin (Real.pi * (d / N)) :=
          sin_jordan (d / N) (by positivity) ((div_le_iff₀ hNR).mpr (by linarith))
        have hsin_pos : 0 < |Real.sin (Real.pi * (β - (a : ℝ) / N))| := by
          rw [habs]; linarith [show (0 : ℝ) < 2 * (d / N) by positivity]
        have hω1 : ω ≠ 1 := by
          intro h1
          have h0 := normSq_eigenvalue_sub_one (β - (a : ℝ) / N)
          change Complex.normSq (ω - 1) = _ at h0
          rw [h1, sub_self, Complex.normSq_zero] at h0
          have hsp : 0 < 4 * Real.sin (Real.pi * (β - (a : ℝ) / N)) ^ 2 := by
            have := sq_pos_of_pos hsin_pos; rw [sq_abs] at this; linarith
          linarith
        have hfac := sinePhaseAmplitude_factor M hM10 β a
        change sinePhaseAmplitude M β a = ((N : ℂ)⁻¹) * sineW (ω ^ B) * geomB B ω at hfac
        rw [hfac, hωB, geomB, geom_sum_eq hω1, hωB]
        have heq : (N : ℂ)⁻¹ * sineW zr * ((zr - 1) / (ω - 1)) =
            (N : ℂ)⁻¹ * ((zr - 1) * sineW zr) / (ω - 1) := by ring
        rw [heq, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast,
          normSq_eigenvalue_sub_one]
        rw [show Real.sin (Real.pi * (β - (a : ℝ) / N)) ^ 2 = Real.sin (Real.pi * (d / N)) ^ 2 by
          rw [← sq_abs, habs]]
        have hy0 : 0 < Real.pi * (d / N) := by positivity
        have hdN : d / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by linarith)
        have hdN0 : 0 ≤ d / N := by positivity
        have hy1 : Real.pi * (d / N) ≤ 17 / 10 := by
          have := Real.pi_lt_d2; nlinarith
        have hsy := sin_sq_inv_bound (Real.pi * (d / N)) hy0.le hy1
        have hsinpos : 0 < Real.sin (Real.pi * (d / N)) := by
          rw [habs] at hsin_pos; exact hsin_pos
        have key : 1 / Real.sin (Real.pi * (d / N)) ^ 2 ≤ 1 / (Real.pi * (d / N)) ^ 2 + 1 := by
          rw [div_add_one (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hd0 : d ≠ 0 := by linarith
        calc ((N : ℝ) * N)⁻¹ * num / (4 * Real.sin (Real.pi * (d / N)) ^ 2)
            = ((N : ℝ) * N)⁻¹ * num / 4 * (1 / Real.sin (Real.pi * (d / N)) ^ 2) := by
              field_simp
          _ ≤ ((N : ℝ) * N)⁻¹ * num / 4 * (1 / (Real.pi * (d / N)) ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left key (by positivity)
          _ = _ := by field_simp
      by_cases hR : phiR N ((N : ℝ) * β) a ≤ (N : ℝ) / 2
      · have h1 := hbd _ hfar.1 hR (abs_sin_phiR_half N hNpos β a (by linarith [hfar.1]) hR)
        rw [if_pos ⟨hfar.1, hR⟩]
        have h2 : 0 ≤ (if 512 < phiL N ((N : ℝ) * β) a ∧ phiL N ((N : ℝ) * β) a ≤ (N : ℝ) / 2
            then 1 / (phiL N ((N : ℝ) * β) a / 1024) ^ 2 else 0) := by split_ifs <;> positivity
        have hmul : 0 ≤ num / (4 * Real.pi ^ 2 * 1024 ^ 2) := by positivity
        nlinarith [mul_nonneg hmul h2]
      · have hL : phiL N ((N : ℝ) * β) a ≤ (N : ℝ) / 2 := by linarith
        have h1 := hbd _ hfar.2 hL (abs_sin_phiL_half N hNpos β a (by linarith [hfar.2]) hL)
        rw [if_neg (fun h => hR h.2), if_pos ⟨hfar.2, hL⟩]
        have hmul : 0 ≤ num / (4 * Real.pi ^ 2 * 1024 ^ 2) := by positivity
        nlinarith
    have hsum1 :
        (∑ q ∈ range B,
          if 512 < phiR N ((N : ℝ) * β) (q * 1024 + r) ∧ 512 < phiL N ((N : ℝ) * β) (q * 1024 + r)
          then Complex.normSq (sinePhaseAmplitude M β (q * 1024 + r)) else 0) ≤
        num / (4 * Real.pi ^ 2 * 1024 ^ 2) *
          ((∑ q ∈ Rq, 1 / (phiR N ((N : ℝ) * β) (q * 1024 + r) / 1024) ^ 2) +
           (∑ q ∈ Lq, 1 / (phiL N ((N : ℝ) * β) (q * 1024 + r) / 1024) ^ 2)) +
        (B : ℝ) * (num / (4 * (N : ℝ) ^ 2)) := by
      have hRq : ∑ q ∈ Rq, 1 / (phiR N ((N : ℝ) * β) (q * 1024 + r) / 1024) ^ 2 =
          ∑ q ∈ range B, (if 512 < phiR N ((N : ℝ) * β) (q * 1024 + r) ∧
                phiR N ((N : ℝ) * β) (q * 1024 + r) ≤ (N : ℝ) / 2
             then 1 / (phiR N ((N : ℝ) * β) (q * 1024 + r) / 1024) ^ 2 else 0) := by
        rw [Finset.sum_filter]
      have hLq : ∑ q ∈ Lq, 1 / (phiL N ((N : ℝ) * β) (q * 1024 + r) / 1024) ^ 2 =
          ∑ q ∈ range B, (if 512 < phiL N ((N : ℝ) * β) (q * 1024 + r) ∧
                phiL N ((N : ℝ) * β) (q * 1024 + r) ≤ (N : ℝ) / 2
             then 1 / (phiL N ((N : ℝ) * β) (q * 1024 + r) / 1024) ^ 2 else 0) := by
        rw [Finset.sum_filter]
      have hBc : (B : ℝ) * (num / (4 * (N : ℝ) ^ 2)) = ∑ q ∈ range B, num / (4 * (N : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hRq, hLq, ← Finset.sum_add_distrib, Finset.mul_sum, hBc, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q hq
      by_cases hfar : 512 < phiR N ((N : ℝ) * β) (q * 1024 + r) ∧
          512 < phiL N ((N : ℝ) * β) (q * 1024 + r)
      · rw [if_pos hfar]
        exact hpt q hq hfar
      · rw [if_neg hfar]
        apply add_nonneg _ (by positivity)
        apply mul_nonneg (by positivity)
        apply add_nonneg <;> (split_ifs <;> positivity)
    have hsepR : ∀ q1 ∈ Rq, ∀ q2 ∈ Rq, |phiR N ((N : ℝ) * β) (q1 * 1024 + r) / 1024 - phiR N ((N : ℝ) * β) (q2 * 1024 + r) / 1024| < 1 → q1 = q2 := by
      intro q1 hq1 q2 hq2 hlt
      rw [Nat.mul_comm q1 1024, Nat.mul_comm q2 1024] at hlt
      exact phiR_sep_1024 N B hNB ((N : ℝ) * β) r q1 q2
        (mem_range.mp (Finset.mem_filter.mp hq1).1) (mem_range.mp (Finset.mem_filter.mp hq2).1) hlt
    have hsepL : ∀ q1 ∈ Lq, ∀ q2 ∈ Lq, |phiL N ((N : ℝ) * β) (q1 * 1024 + r) / 1024 - phiL N ((N : ℝ) * β) (q2 * 1024 + r) / 1024| < 1 → q1 = q2 := by
      intro q1 hq1 q2 hq2 hlt
      rw [Nat.mul_comm q1 1024, Nat.mul_comm q2 1024] at hlt
      exact phiL_sep_1024 N B hNB ((N : ℝ) * β) r q1 q2
        (mem_range.mp (Finset.mem_filter.mp hq1).1) (mem_range.mp (Finset.mem_filter.mp hq2).1) hlt
    have hint : ∀ q1 ∈ Rq, ∀ q2 ∈ Lq, ∃ z : ℤ,
        phiR N ((N : ℝ) * β) (q1 * 1024 + r) / 1024 + phiL N ((N : ℝ) * β) (q2 * 1024 + r) / 1024 = z := by
      intro q1 _ q2 _
      unfold phiR phiL
      rw [hNBR]
      split_ifs
      all_goals first
        | (refine ⟨(q1 : ℤ) - q2, ?_⟩; push_cast; ring_nf; done)
        | (refine ⟨(q1 : ℤ) - q2 + B, ?_⟩; push_cast; ring_nf; done)
        | (refine ⟨(q1 : ℤ) - q2 + 2 * B, ?_⟩; push_cast; ring)
    have hRL := sum_inv_sq_pair6 Rq Lq (fun q => phiR N ((N : ℝ) * β) (q * 1024 + r) / 1024)
      (fun q => phiL N ((N : ℝ) * β) (q * 1024 + r) / 1024)
      (fun q hq => by have := (Finset.mem_filter.mp hq).2.1; show (1 / 2 : ℝ) < _; linarith)
      (fun q hq => by have := (Finset.mem_filter.mp hq).2.1; show (1 / 2 : ℝ) < _; linarith)
      hsepR hsepL hint
    calc
      _ ≤ num / (4 * Real.pi ^ 2 * 1024 ^ 2) * 6 + (B : ℝ) * (num / (4 * (N : ℝ) ^ 2)) := by
          linarith [mul_le_mul_of_nonneg_left hRL (show 0 ≤ num / (4 * Real.pi ^ 2 * 1024 ^ 2) by positivity)]
      _ = (6 / (4 * Real.pi ^ 2 * 1024 ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) * num := by ring
  calc
    _ ≤ ∑ r ∈ range 1024, (6 / (4 * Real.pi ^ 2 * 1024 ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) *
          Complex.normSq ((eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024) - 1) *
            sineW (eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024))) := Finset.sum_le_sum hper_r
    _ = (6 / (4 * Real.pi ^ 2 * 1024 ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) * ∑ r ∈ range 1024,
          Complex.normSq ((eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024) - 1) *
            sineW (eigenvalue ((B : ℝ) * β - (r : ℝ) / 1024))) := by rw [← Finset.mul_sum]
    _ ≤ (6 / (4 * Real.pi ^ 2 * 1024 ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) * (2 * (129 / 100 : ℝ) ^ 2 * Real.pi ^ 2) :=
          mul_le_mul_of_nonneg_left (sineW_diff_parseval M hM10 β) (by positivity)
    _ ≤ 49 / 10000000 := by
          have hpi : Real.pi < 3141593 / 1000000 := by
            have := Real.pi_lt_d6; norm_num at this ⊢; linarith
          have hpi0 : 0 < Real.pi := Real.pi_pos
          have hN20 : (2 : ℝ) ^ 20 ≤ (N : ℝ) := by
            have : 2 ^ 20 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
            exact_mod_cast this
          have hB' : (B : ℝ) = (N : ℝ) / 1024 := by rw [hNBR]; ring
          have hexp : (6 / (4 * Real.pi ^ 2 * 1024 ^ 2) + (B : ℝ) / (4 * (N : ℝ) ^ 2)) * (2 * (129 / 100 : ℝ) ^ 2 * Real.pi ^ 2) =
              (129 / 100 : ℝ) ^ 2 * (3 / 1048576 + Real.pi ^ 2 / (2048 * (N : ℝ))) := by
            rw [hB']; field_simp; ring
          rw [hexp]
          have hsmall : Real.pi ^ 2 / (2048 * (N : ℝ)) ≤ 1 / 100000000 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          norm_num at hsmall ⊢; linarith

/-! ### Part 3: 2-mode closed form & pointwise bounds -/

private theorem eigenvalue_sub_one_eq (a : ℝ) :
    eigenvalue a - 1 = eigenvalue (a / 2) * ((2 : ℂ) * Complex.I * ((Real.sin (Real.pi * a) : ℝ) : ℂ)) := by
  have hsin : ((Real.sin (Real.pi * a) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * ((Real.pi * a : ℝ) : ℂ)) -
       Complex.exp (-(Complex.I * ((Real.pi * a : ℝ) : ℂ)))) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring_nf; simp [Complex.I_sq]
  rw [hsin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hden : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) hI
  rw [mul_div_cancel₀ _ hden]
  unfold eigenvalue
  rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : Complex.I * ((2 * Real.pi * (a / 2) : ℝ) : ℂ) + Complex.I * ((Real.pi * a : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) := by push_cast; ring
  have h2 : Complex.I * ((2 * Real.pi * (a / 2) : ℝ) : ℂ) + -(Complex.I * ((Real.pi * a : ℝ) : ℂ)) = 0 := by
    push_cast; ring
  rw [h1, h2, Complex.exp_zero]

private theorem eigenvalue_odd_half_pow (m : ℕ) (hodd : m % 2 = 1) :
    eigenvalue ((m : ℝ) / 2048) ^ 1024 = -1 ∧ eigenvalue (-((m : ℝ) / 2048)) ^ 1024 = -1 := by
  obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
  have hm : (m : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
  have hp : eigenvalue ((m : ℝ) / 2048) ^ 1024 = -1 := by
    rw [eigenvalue_pow_eq_eigenvalue_mul]
    unfold eigenvalue
    have harg : Complex.I * ((2 * Real.pi * (((1024 : ℕ) : ℝ) * ((m : ℝ) / 2048)) : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I + (q : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hm]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hn : eigenvalue (-((m : ℝ) / 2048)) ^ 1024 = -1 := by
    rw [eigenvalue_pow_eq_eigenvalue_mul]
    unfold eigenvalue
    have harg : Complex.I * ((2 * Real.pi * (((1024 : ℕ) : ℝ) * (-((m : ℝ) / 2048))) : ℝ) : ℂ) =
        -((Real.pi : ℂ) * Complex.I + (q : ℂ) * (2 * Real.pi * Complex.I)) := by
      rw [hm]; push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    norm_num
  exact ⟨hp, hn⟩

private theorem geom_odd_pair (z : ℂ) (θ : ℝ) (hz : z = eigenvalue θ) (m : ℕ) (hodd : m % 2 = 1)
    (hp : Real.sin (Real.pi * (θ + (m : ℝ) / 2048)) ≠ 0)
    (hm : Real.sin (Real.pi * (θ - (m : ℝ) / 2048)) ≠ 0) :
    (∑ u ∈ range 1024, (eigenvalue ((m : ℝ) / 2048) * z) ^ u) -
    (∑ u ∈ range 1024, (eigenvalue (-((m : ℝ) / 2048)) * z) ^ u) =
      (z ^ 1024 + 1) * (-Complex.I / 2) *
        ((Real.sin (Real.pi * (m : ℝ) / 1024) /
          (Real.sin (Real.pi * (θ + (m : ℝ) / 2048)) *
           Real.sin (Real.pi * (θ - (m : ℝ) / 2048))) : ℝ) : ℂ) := by
  set ζ : ℂ := eigenvalue ((m : ℝ) / 2048)
  set ζm : ℂ := eigenvalue (-((m : ℝ) / 2048))
  have hζp : ζ * z = eigenvalue (θ + (m : ℝ) / 2048) := by
    rw [hz, ← eigenvalue_add]; congr 1; ring
  have hζm : ζm * z = eigenvalue (θ - (m : ℝ) / 2048) := by
    rw [hz, ← eigenvalue_add]; congr 1; ring
  have hp_ne : ζ * z ≠ 1 := by
    intro h1
    have h0 := normSq_eigenvalue_sub_one (θ + (m : ℝ) / 2048)
    rw [← hζp, h1, sub_self, Complex.normSq_zero] at h0
    have : 0 < 4 * Real.sin (Real.pi * (θ + (m : ℝ) / 2048)) ^ 2 := by
      have := sq_pos_of_ne_zero hp; linarith
    linarith
  have hm_ne : ζm * z ≠ 1 := by
    intro h1
    have h0 := normSq_eigenvalue_sub_one (θ - (m : ℝ) / 2048)
    rw [← hζm, h1, sub_self, Complex.normSq_zero] at h0
    have : 0 < 4 * Real.sin (Real.pi * (θ - (m : ℝ) / 2048)) ^ 2 := by
      have := sq_pos_of_ne_zero hm; linarith
    linarith
  obtain ⟨hζ1024, hζm1024⟩ := eigenvalue_odd_half_pow m hodd
  rw [geom_sum_eq hp_ne, geom_sum_eq hm_ne, mul_pow, mul_pow, hζ1024, hζm1024]
  have hcomb : ((-1) * z ^ 1024 - 1) / (ζ * z - 1) - ((-1) * z ^ 1024 - 1) / (ζm * z - 1) =
      (z ^ 1024 + 1) * (((ζ - ζm) * z) / ((ζ * z - 1) * (ζm * z - 1))) := by
    have h1 : ζ * z - 1 ≠ 0 := sub_ne_zero.mpr hp_ne
    have h2 : ζm * z - 1 ≠ 0 := sub_ne_zero.mpr hm_ne
    rw [div_sub_div _ _ h1 h2]; ring
  rw [hcomb, mul_assoc]
  congr 1
  have hnum : ζ - ζm = (2 : ℂ) * Complex.I * ((Real.sin (Real.pi * (m : ℝ) / 1024) : ℝ) : ℂ) := by
    have hsin : ((Real.sin (Real.pi * (m : ℝ) / 1024) : ℝ) : ℂ) =
        (Complex.exp (Complex.I * ((Real.pi * (m : ℝ) / 1024 : ℝ) : ℂ)) -
         Complex.exp (-(Complex.I * ((Real.pi * (m : ℝ) / 1024 : ℝ) : ℂ)))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; ring_nf; simp [Complex.I_sq]
    rw [hsin, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
    unfold ζ ζm eigenvalue
    congr 1 <;> congr 1
    · push_cast; ring
    · push_cast; ring
  have hden : (ζ * z - 1) * (ζm * z - 1) =
      (-4 : ℂ) * z * (((Real.sin (Real.pi * (θ + (m : ℝ) / 2048)) *
        Real.sin (Real.pi * (θ - (m : ℝ) / 2048)) : ℝ) : ℂ)) := by
    rw [hζp, hζm, eigenvalue_sub_one_eq, eigenvalue_sub_one_eq]
    have hmid : eigenvalue ((θ + (m : ℝ) / 2048) / 2) * eigenvalue ((θ - (m : ℝ) / 2048) / 2) = z := by
      rw [← eigenvalue_add, hz]; congr 1; ring
    rw [Complex.ofReal_mul]
    calc eigenvalue ((θ + (m : ℝ) / 2048) / 2) * (2 * Complex.I * ((Real.sin (Real.pi * (θ + (m : ℝ) / 2048)) : ℝ) : ℂ)) *
          (eigenvalue ((θ - (m : ℝ) / 2048) / 2) * (2 * Complex.I * ((Real.sin (Real.pi * (θ - (m : ℝ) / 2048)) : ℝ) : ℂ)))
        = (eigenvalue ((θ + (m : ℝ) / 2048) / 2) * eigenvalue ((θ - (m : ℝ) / 2048) / 2)) * (4 * Complex.I ^ 2) *
            (((Real.sin (Real.pi * (θ + (m : ℝ) / 2048)) : ℝ) : ℂ) * ((Real.sin (Real.pi * (θ - (m : ℝ) / 2048)) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hmid, Complex.I_sq]; ring
  have hz_ne : z ≠ 0 := by rw [hz]; unfold eigenvalue; exact Complex.exp_ne_zero _
  have hprod_ne : (((Real.sin (Real.pi * (θ + (m : ℝ) / 2048)) *
      Real.sin (Real.pi * (θ - (m : ℝ) / 2048)) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero hp hm
  rw [hnum, hden, Complex.ofReal_div]
  field_simp [hz_ne, hprod_ne]
  ring

private theorem sineW_decomp (z : ℂ) :
    sineW z = win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (((Real.cos alpha2 : ℝ) : ℂ) *
          ((∑ u ∈ range 1024, (eigenvalue (1 / 2048) * z) ^ u) -
           (∑ u ∈ range 1024, (eigenvalue (-(1 / 2048)) * z) ^ u)) -
       ((Real.sin alpha2 : ℝ) : ℂ) *
          ((∑ u ∈ range 1024, (eigenvalue (3 / 2048) * z) ^ u) -
           (∑ u ∈ range 1024, (eigenvalue (-(3 / 2048)) * z) ^ u))) := by
  unfold sineW
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  unfold sineWeight
  simp only [mul_pow, eigenvalue_pow_eq_eigenvalue_mul]
  unfold eigenvalue
  have h1p : Complex.I * ((2 * Real.pi * ((u : ℝ) * (1 / 2048)) : ℝ) : ℂ) =
      Complex.I * ((Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 : ℝ) : ℂ) := by push_cast; norm_num; ring
  have h1m : Complex.I * ((2 * Real.pi * ((u : ℝ) * (-(1 / 2048))) : ℝ) : ℂ) =
      -(Complex.I * ((Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 : ℝ) : ℂ)) := by push_cast; norm_num; ring
  have h3p : Complex.I * ((2 * Real.pi * ((u : ℝ) * (3 / 2048)) : ℝ) : ℂ) =
      Complex.I * ((3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 : ℝ) : ℂ) := by push_cast; norm_num; ring
  have h3m : Complex.I * ((2 * Real.pi * ((u : ℝ) * (-(3 / 2048))) : ℝ) : ℂ) =
      -(Complex.I * ((3 * Real.pi * (u : ℝ) / (2 : ℝ) ^ 10 : ℝ) : ℂ)) := by push_cast; norm_num; ring
  rw [h1p, h1m, h3p, h3m]; ring

theorem sineW_closed_form (z : ℂ) (θ : ℝ) (hz : z = eigenvalue θ)
    (hp1 : Real.sin (Real.pi * (θ + 1 / 2048)) ≠ 0)
    (hm1 : Real.sin (Real.pi * (θ - 1 / 2048)) ≠ 0)
    (hp3 : Real.sin (Real.pi * (θ + 3 / 2048)) ≠ 0)
    (hm3 : Real.sin (Real.pi * (θ - 3 / 2048)) ≠ 0) :
    Complex.normSq (sineW z) =
      (1 / 2 : ℝ) * Real.cos (Real.pi * (1024 * θ)) ^ 2 *
        (Real.cos alpha2 * Real.sin (Real.pi / 1024) /
          (Real.sin (Real.pi * (θ + 1 / 2048)) * Real.sin (Real.pi * (θ - 1 / 2048))) -
         Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) /
          (Real.sin (Real.pi * (θ + 3 / 2048)) * Real.sin (Real.pi * (θ - 3 / 2048)))) ^ 2 := by
  have hg1 := geom_odd_pair z θ hz 1 (by decide)
    (by simpa using hp1) (by simpa using hm1)
  have hg3 := geom_odd_pair z θ hz 3 (by decide)
    (by simpa using hp3) (by simpa using hm3)
  simp only [Nat.cast_one, Nat.cast_ofNat, mul_one, show Real.pi * (3 : ℝ) / 1024 = 3 * Real.pi / 1024 by ring] at hg1 hg3
  rw [sineW_decomp, hg1, hg3]
  have hfact :
      win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (((Real.cos alpha2 : ℝ) : ℂ) *
            ((z ^ 1024 + 1) * (-Complex.I / 2) *
              ((Real.sin (Real.pi / 1024) /
                (Real.sin (Real.pi * (θ + 1 / 2048)) * Real.sin (Real.pi * (θ - 1 / 2048))) : ℝ) : ℂ)) -
         ((Real.sin alpha2 : ℝ) : ℂ) *
            ((z ^ 1024 + 1) * (-Complex.I / 2) *
              ((Real.sin (3 * Real.pi / 1024) /
                (Real.sin (Real.pi * (θ + 3 / 2048)) * Real.sin (Real.pi * (θ - 3 / 2048))) : ℝ) : ℂ))) =
      win2GPhase * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (z ^ 1024 + 1) * (-Complex.I / 2) *
        (((Real.cos alpha2 * Real.sin (Real.pi / 1024) /
            (Real.sin (Real.pi * (θ + 1 / 2048)) * Real.sin (Real.pi * (θ - 1 / 2048))) -
          Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) /
            (Real.sin (Real.pi * (θ + 3 / 2048)) * Real.sin (Real.pi * (θ - 3 / 2048))) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hfact, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    win2GPhase_normSq, one_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, ← sq, ← sq,
    inv_pow, Real.sq_sqrt (by norm_num), Complex.normSq_div, Complex.normSq_neg, Complex.normSq_I,
    Complex.normSq_ofNat]
  have hz1024 : z ^ 1024 = eigenvalue (1024 * θ) := by
    rw [hz, eigenvalue_pow_eq_eigenvalue_mul]; push_cast; rfl
  rw [hz1024, normSq_eigenvalue_add_one]
  ring

private theorem sineW_at_3half (θ : ℝ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (q : ℤ)
    (hθ : θ = sgn * (3 / 2048 : ℝ) + (q : ℝ)) :
    Complex.normSq (sineW (eigenvalue θ)) = (1 / 2 : ℝ) * Real.sin alpha2 ^ 2 * 1024 ^ 2 := by
  set z : ℂ := eigenvalue θ
  have hz_eq : z = eigenvalue (sgn * (3 / 2048 : ℝ)) := by
    dsimp [z]; rw [hθ, eigenvalue_add_int]
  have hz1024 : z ^ 1024 = -1 := by
    rw [hz_eq, eigenvalue_pow_eq_eigenvalue_mul]
    rcases hsgn with rfl | rfl
    · have := (eigenvalue_odd_half_pow 3 (by decide)).1
      rw [eigenvalue_pow_eq_eigenvalue_mul] at this
      simpa using this
    · have := (eigenvalue_odd_half_pow 3 (by decide)).2
      rw [eigenvalue_pow_eq_eigenvalue_mul] at this
      simpa [neg_div] using this
  have hzero_sum : ∀ m : ℕ, m % 2 = 1 → ∀ s : ℝ, s = 1 ∨ s = -1 →
      eigenvalue (s * ((m : ℝ) / 2048)) * z ≠ 1 →
      ∑ u ∈ range 1024, (eigenvalue (s * ((m : ℝ) / 2048)) * z) ^ u = 0 := by
    intro m hodd s hs hne
    rw [geom_sum_eq hne, mul_pow, hz1024]
    have hm1024 : eigenvalue (s * ((m : ℝ) / 2048)) ^ 1024 = -1 := by
      rcases hs with rfl | rfl
      · simpa using (eigenvalue_odd_half_pow m hodd).1
      · simpa using (eigenvalue_odd_half_pow m hodd).2
    rw [hm1024]; norm_num
  have hne_of_sin : ∀ a : ℝ, Real.sin (Real.pi * a) ≠ 0 → eigenvalue a ≠ 1 := by
    intro a hsin h1
    have h0 := normSq_eigenvalue_sub_one a
    rw [h1, sub_self, Complex.normSq_zero] at h0
    have := sq_pos_of_ne_zero hsin; linarith
  have hs1p : eigenvalue (1 / 2048) * z ≠ 1 := by
    rw [hz_eq, ← eigenvalue_add]
    apply hne_of_sin
    rcases hsgn with rfl | rfl
    · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    · rw [show Real.pi * (1 / 2048 + -1 * (3 / 2048)) = -(Real.pi * (2 / 2048)) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hs1m : eigenvalue (-(1 / 2048)) * z ≠ 1 := by
    rw [hz_eq, ← eigenvalue_add]
    apply hne_of_sin
    rcases hsgn with rfl | rfl
    · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    · rw [show Real.pi * (-(1 / 2048) + -1 * (3 / 2048)) = -(Real.pi * (4 / 2048)) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hsum1p : ∑ u ∈ range 1024, (eigenvalue (1 / 2048) * z) ^ u = 0 := by
    simpa using hzero_sum 1 (by decide) 1 (Or.inl rfl) (by simpa using hs1p)
  have hsum1m : ∑ u ∈ range 1024, (eigenvalue (-(1 / 2048)) * z) ^ u = 0 := by
    simpa using hzero_sum 1 (by decide) (-1) (Or.inr rfl) (by simpa using hs1m)
  rw [sineW_decomp, hsum1p, hsum1m, sub_self, mul_zero, zero_sub]
  rcases hsgn with rfl | rfl
  · have h3m : eigenvalue (-(3 / 2048)) * z = 1 := by
      rw [hz_eq, ← eigenvalue_add, show -(3 / 2048 : ℝ) + 1 * (3 / 2048) = 0 by ring]
      simpa using eigenvalue_int 0
    have h3p_ne : eigenvalue (3 / 2048) * z ≠ 1 := by
      rw [hz_eq, ← eigenvalue_add]
      exact hne_of_sin _ (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hsum3p : ∑ u ∈ range 1024, (eigenvalue (3 / 2048) * z) ^ u = 0 := by
      simpa using hzero_sum 3 (by decide) 1 (Or.inl rfl) (by simpa using h3p_ne)
    rw [hsum3p, h3m]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub,
      mul_neg, neg_neg, Complex.normSq_mul, win2GPhase_normSq, one_mul, Complex.normSq_ofReal,
      Complex.normSq_natCast, ← sq, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num; ring
  · have h3p : eigenvalue (3 / 2048) * z = 1 := by
      rw [hz_eq, ← eigenvalue_add, show (3 / 2048 : ℝ) + -1 * (3 / 2048) = 0 by ring]
      simpa using eigenvalue_int 0
    have h3m_ne : eigenvalue (-(3 / 2048)) * z ≠ 1 := by
      rw [hz_eq, ← eigenvalue_add]
      apply hne_of_sin
      rw [show Real.pi * (-(3 / 2048) + -1 * (3 / 2048)) = -(Real.pi * (6 / 2048)) by ring, Real.sin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
    have hsum3m : ∑ u ∈ range 1024, (eigenvalue (-(3 / 2048)) * z) ^ u = 0 := by
      simpa using hzero_sum 3 (by decide) (-1) (Or.inr rfl) (by simpa using h3m_ne)
    rw [h3p, hsum3m]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_zero,
      Complex.normSq_mul, Complex.normSq_neg, win2GPhase_normSq, one_mul, Complex.normSq_ofReal,
      Complex.normSq_natCast, ← sq, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num; ring

/-- Exact 2-mode closed form of `Complex.normSq (sinePhaseAmplitude M β a)` for `3/2 < φ ≤ 512`. -/
theorem sinePhaseAmplitude_closed_form (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (φ : ℝ)
    (hlo : 3 / 2 < φ) (hhi : φ ≤ 512)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    let N := (2 ^ M : ℕ)
    Complex.normSq (sinePhaseAmplitude M β a) =
      Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
      (Real.cos alpha2 * Real.sin (Real.pi / 1024) /
        (Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024)) -
       Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) /
        (Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024))) ^ 2 := by
  dsimp only
  set N := (2 ^ M : ℕ)
  set B := 2 ^ (M - 10)
  have hM10 : 10 ≤ M := by omega
  have hNpos : 0 < N := pow_pos (by decide) M
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hNB : N = 1024 * B := by
    have : 2 ^ M = 2 ^ 10 * 2 ^ (M - 10) := by rw [← pow_add, Nat.add_sub_cancel' hM10]
    simpa [N, B] using this
  have hNBR : (N : ℝ) = 1024 * (B : ℝ) := by exact_mod_cast hNB
  have hNbig : (1024 : ℝ) ≤ N := by
    have : 1024 ≤ N := by rw [hNB]; exact Nat.le_mul_of_pos_right 1024 (pow_pos (by decide) _)
    exact_mod_cast this
  set θ := (B : ℝ) * (β - (a : ℝ) / N)
  set ω := eigenvalue (β - (a : ℝ) / N)
  have hωB : ω ^ B = eigenvalue θ := by
    unfold ω θ; rw [eigenvalue_pow_eq_eigenvalue_mul]
  have hrel : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ k : ℤ,
      (N : ℝ) * β - (a : ℝ) = sgn * φ + (k : ℝ) * (N : ℝ) := by
    rcases hφ with rfl | rfl
    · unfold phiR; split_ifs
      · exact ⟨-1, Or.inr rfl, 0, by ring⟩
      · exact ⟨-1, Or.inr rfl, 1, by ring⟩
    · unfold phiL; split_ifs
      · exact ⟨1, Or.inl rfl, 0, by ring⟩
      · exact ⟨1, Or.inl rfl, -1, by ring⟩
  obtain ⟨sgn, hsgn, k, hrel⟩ := hrel
  have hθ : θ = (sgn * φ) / 1024 + (k * B : ℤ) := by
    unfold θ
    have h1 : (N : ℝ) * (β - (a : ℝ) / N) = (N : ℝ) * β - (a : ℝ) := by field_simp [hNR.ne']
    have h2 : (1024 : ℝ) * ((B : ℝ) * (β - (a : ℝ) / N)) = sgn * φ + (k : ℝ) * (1024 * (B : ℝ)) := by
      rw [← mul_assoc, ← hNBR, h1, hrel, hNBR]
    push_cast; linarith
  have hneg1_sq : ∀ m : ℤ, ((-1 : ℝ) ^ m) ^ 2 = 1 := fun m => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have hsin_sq_shift : ∀ (u : ℝ) (m : ℤ), Real.sin (u + (m : ℝ) * Real.pi) ^ 2 = Real.sin u ^ 2 := fun u m => by
    rw [Real.sin_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
  have hcos_sq_shift : ∀ (u : ℝ) (m : ℤ), Real.cos (u + (m : ℝ) * Real.pi) ^ 2 = Real.cos u ^ 2 := fun u m => by
    rw [Real.cos_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
  have hsin_prod_shift : ∀ (u v : ℝ) (m : ℤ),
      Real.sin (u + (m : ℝ) * Real.pi) * Real.sin (v + (m : ℝ) * Real.pi) = Real.sin u * Real.sin v := fun u v m => by
    rw [Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi]
    have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← sq, hneg1_sq]
    calc (-1 : ℝ) ^ m * Real.sin u * ((-1 : ℝ) ^ m * Real.sin v) =
          Real.sin u * Real.sin v * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) := by ring
      _ = _ := by rw [hsq, mul_one]
  have hsinN : Real.sin (Real.pi * (β - (a : ℝ) / N)) ^ 2 = Real.sin (Real.pi * φ / N) ^ 2 := by
    have harg : Real.pi * (β - (a : ℝ) / N) = sgn * (Real.pi * φ / N) + (k : ℝ) * Real.pi := by
      have h1 : (N : ℝ) * (β - (a : ℝ) / N) = sgn * φ + (k : ℝ) * (N : ℝ) := by
        rw [← hrel]; field_simp [hNR.ne']
      have h2 : β - (a : ℝ) / N = sgn * φ / N + (k : ℝ) := by
        field_simp [hNR.ne'] at h1 ⊢; linarith
      rw [h2]; ring
    rw [harg, hsin_sq_shift]
    rcases hsgn with rfl | rfl <;> simp
  have hsinθ : Real.sin (Real.pi * θ) ^ 2 = Real.sin (Real.pi * φ / 1024) ^ 2 := by
    rw [hθ, show Real.pi * (sgn * φ / 1024 + ((k * B : ℤ) : ℝ)) =
      sgn * (Real.pi * φ / 1024) + ((k * B : ℤ) : ℝ) * Real.pi by ring, hsin_sq_shift]
    rcases hsgn with rfl | rfl <;> simp
  have hcos1024 : Real.cos (Real.pi * (1024 * θ)) ^ 2 = Real.cos (Real.pi * (N : ℝ) * β) ^ 2 := by
    have harg : Real.pi * (1024 * θ) = Real.pi * (N : ℝ) * β + (((-(a : ℤ) : ℤ) : ℝ)) * Real.pi := by
      unfold θ
      have : (1024 : ℝ) * ((B : ℝ) * (β - (a : ℝ) / N)) = (N : ℝ) * β - (a : ℝ) := by
        rw [← mul_assoc, ← hNBR]; field_simp [hNR.ne']
      rw [this, Int.cast_neg, Int.cast_natCast]; ring
    rw [harg, hcos_sq_shift]
  have hsinPM : ∀ d : ℝ,
      Real.sin (Real.pi * (θ + d / 1024)) * Real.sin (Real.pi * (θ - d / 1024)) =
      Real.sin (Real.pi * (φ + d) / 1024) * Real.sin (Real.pi * (φ - d) / 1024) := by
    intro d
    rw [hθ,
      show Real.pi * (sgn * φ / 1024 + ((k * B : ℤ) : ℝ) + d / 1024) =
        Real.pi * (sgn * φ + d) / 1024 + ((k * B : ℤ) : ℝ) * Real.pi by ring,
      show Real.pi * (sgn * φ / 1024 + ((k * B : ℤ) : ℝ) - d / 1024) =
        Real.pi * (sgn * φ - d) / 1024 + ((k * B : ℤ) : ℝ) * Real.pi by ring,
      hsin_prod_shift]
    rcases hsgn with rfl | rfl
    · simp
    · rw [show Real.pi * (-1 * φ + d) / 1024 = -(Real.pi * (φ - d) / 1024) by ring,
        show Real.pi * (-1 * φ - d) / 1024 = -(Real.pi * (φ + d) / 1024) by ring,
        Real.sin_neg, Real.sin_neg]; ring
  have hsinPM1 :
      Real.sin (Real.pi * (θ + 1 / 2048)) * Real.sin (Real.pi * (θ - 1 / 2048)) =
      Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) := by
    have h := hsinPM (1 / 2)
    rw [show (1 / 2 : ℝ) / 1024 = 1 / 2048 by norm_num] at h; exact h
  have hsinPM3 :
      Real.sin (Real.pi * (θ + 3 / 2048)) * Real.sin (Real.pi * (θ - 3 / 2048)) =
      Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by
    have h := hsinPM (3 / 2)
    rw [show (3 / 2 : ℝ) / 1024 = 3 / 2048 by norm_num] at h; exact h
  have hpos_p1 : 0 < Real.sin (Real.pi * (φ + 1 / 2) / 1024) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hpos_m1 : 0 < Real.sin (Real.pi * (φ - 1 / 2) / 1024) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hpos_p3 : 0 < Real.sin (Real.pi * (φ + 3 / 2) / 1024) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hpos_m3 : 0 < Real.sin (Real.pi * (φ - 3 / 2) / 1024) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hpos_N : 0 < Real.sin (Real.pi * φ / N) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
      have h1 : φ / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by linarith)
      have h2 : Real.pi * φ / N = Real.pi * (φ / N) := by ring
      nlinarith [Real.pi_pos])
  have hpm1_ne : Real.sin (Real.pi * (θ + 1 / 2048)) ≠ 0 ∧ Real.sin (Real.pi * (θ - 1 / 2048)) ≠ 0 := by
    have hprod_ne : Real.sin (Real.pi * (θ + 1 / 2048)) * Real.sin (Real.pi * (θ - 1 / 2048)) ≠ 0 := by
      rw [hsinPM1]; exact (mul_pos hpos_p1 hpos_m1).ne'
    exact ⟨left_ne_zero_of_mul hprod_ne, right_ne_zero_of_mul hprod_ne⟩
  have hpm3_ne : Real.sin (Real.pi * (θ + 3 / 2048)) ≠ 0 ∧ Real.sin (Real.pi * (θ - 3 / 2048)) ≠ 0 := by
    have hprod_ne : Real.sin (Real.pi * (θ + 3 / 2048)) * Real.sin (Real.pi * (θ - 3 / 2048)) ≠ 0 := by
      rw [hsinPM3]; exact (mul_pos hpos_p3 hpos_m3).ne'
    exact ⟨left_ne_zero_of_mul hprod_ne, right_ne_zero_of_mul hprod_ne⟩
  have hω_ne : ω ≠ 1 := by
    intro h1
    have h0 := normSq_eigenvalue_sub_one (β - (a : ℝ) / N)
    change Complex.normSq (ω - 1) = _ at h0
    rw [h1, sub_self, Complex.normSq_zero, hsinN] at h0
    have : 0 < 4 * Real.sin (Real.pi * φ / N) ^ 2 := by positivity
    linarith
  have hfac := sinePhaseAmplitude_factor M hM10 β a
  change sinePhaseAmplitude M β a = ((N : ℂ)⁻¹) * sineW (ω ^ B) * geomB B ω at hfac
  rw [hfac, hωB, geomB, geom_sum_eq hω_ne, hωB]
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast,
    Complex.normSq_div, normSq_eigenvalue_sub_one, normSq_eigenvalue_sub_one,
    sineW_closed_form (eigenvalue θ) θ rfl hpm1_ne.1 hpm1_ne.2 hpm3_ne.1 hpm3_ne.2,
    hcos1024, hsinθ, hsinN, hsinPM1, hsinPM3]
  field_simp [hNR.ne', hpos_N.ne']

/-- Exact interval bound for the single edge bin `3/2 < φ ≤ 2` (`M ≥ 204`), preserving `m = 1`/`m = 3` cancellation. -/
theorem sinePhaseAmplitude_edge15_interval (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (φ : ℝ)
    (hlo : 3 / 2 < φ) (hhi : φ ≤ 2)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    let c := |Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β)|
    ∃ A B : ℝ,
      (31677 / 100000 : ℝ) * c / (φ ^ 2 - 1 / 4) ≤ A ∧
      A ≤ (31680 / 100000 : ℝ) * c / (φ ^ 2 - 1 / 4) ∧
      (9359 / 100000 : ℝ) * c / (φ ^ 2 - 9 / 4) ≤ B ∧
      B ≤ (9361 / 100000 : ℝ) * c / (φ ^ 2 - 9 / 4) ∧
      Complex.normSq (sinePhaseAmplitude M β a) ≤ (50001 / 100000 : ℝ) * (A - B) ^ 2 := by
  dsimp only
  set N := (2 ^ M : ℕ)
  set c := |Real.cos (Real.pi * (N : ℝ) * β)|
  have hc0 : 0 ≤ c := abs_nonneg _
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hca := cos_alpha2_bounds
  have hsa := sin_alpha2_bounds
  set A : ℝ := Real.cos alpha2 * Real.sin (Real.pi / 1024) * c /
    (1024 * Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024))
  set B : ℝ := Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) * c /
    (1024 * Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024))
  have hsin_small (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 7 / 2) :
      (99998 / 100000 : ℝ) * (Real.pi * u / 1024) ≤ Real.sin (Real.pi * u / 1024) ∧
      Real.sin (Real.pi * u / 1024) ≤ Real.pi * u / 1024 := by
    have hx0 : 0 < Real.pi * u / 1024 := by positivity
    have hx_hi : Real.pi * u / 1024 ≤ (3141593 / 1000000 : ℝ) * (7 / 2) / 1024 := by nlinarith
    have hsq : (Real.pi * u / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * (7 / 2) / 1024) ^ 2 :=
      pow_le_pow_left₀ hx0.le hx_hi 2
    have hfac : (99998 / 100000 : ℝ) ≤ 1 - (Real.pi * u / 1024) ^ 2 / 6 := by
      have : ((3141593 / 1000000 : ℝ) * (7 / 2) / 1024) ^ 2 / 6 ≤ 2 / 100000 := by norm_num
      linarith
    have hc := sin_ge_cubic (Real.pi * u / 1024) hx0.le
    exact ⟨by nlinarith, Real.sin_le hx0.le⟩
  have h1 := hsin_small 1 (by norm_num) (by norm_num)
  have h3 := hsin_small 3 (by norm_num) (by norm_num)
  have hp1 := hsin_small (φ + 1 / 2) (by linarith) (by linarith)
  have hm1 := hsin_small (φ - 1 / 2) (by linarith) (by linarith)
  have hp3 := hsin_small (φ + 3 / 2) (by linarith) (by linarith)
  have hm3 := hsin_small (φ - 3 / 2) (by linarith) (by linarith)
  simp only [mul_one] at h1
  rw [show Real.pi * 3 / 1024 = 3 * Real.pi / 1024 by ring] at h3
  have hd1_pos : 0 < Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) :=
    mul_pos (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ + 1 / 2) / 1024) by positivity])
      (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ - 1 / 2) / 1024) by nlinarith [Real.pi_pos]])
  have hd3_pos : 0 < Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) :=
    mul_pos (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ + 3 / 2) / 1024) by positivity])
      (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ - 3 / 2) / 1024) by nlinarith [Real.pi_pos]])
  have hq1_pos : 0 < φ ^ 2 - 1 / 4 := by nlinarith
  have hq3_pos : 0 < φ ^ 2 - 9 / 4 := by nlinarith
  have hprod1 : (φ + 1 / 2) * (φ - 1 / 2) = φ ^ 2 - 1 / 4 := by ring
  have hprod3 : (φ + 3 / 2) * (φ - 3 / 2) = φ ^ 2 - 9 / 4 := by ring
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · -- A ≥ (31677/100000) * c / (φ^2 - 1/4)
    have hnum_ge : (995184 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / 1024)) * c ≤
        Real.cos alpha2 * Real.sin (Real.pi / 1024) * c := by
      have h12 := mul_le_mul hca.1 h1.1 (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_right h12 hc0
    have hden_le : 1024 * Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) ≤
        Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 := by
      have h12 := mul_le_mul hp1.2 hm1.2 (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ - 1 / 2) / 1024) by nlinarith [Real.pi_pos]]) (by positivity)
      calc _ = 1024 * (Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024)) := by ring
        _ ≤ 1024 * ((Real.pi * (φ + 1 / 2) / 1024) * (Real.pi * (φ - 1 / 2) / 1024)) :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 := by rw [← hprod1]; ring
    have hnum_nn : 0 ≤ (995184 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / 1024)) * c := by positivity
    have hden_pos : 0 < 1024 * Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) := by
      have hp1_pos : 0 < Real.sin (Real.pi * (φ + 1 / 2) / 1024) := by linarith [hp1.1, show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ + 1 / 2) / 1024) by positivity]
      have hm1_pos : 0 < Real.sin (Real.pi * (φ - 1 / 2) / 1024) := by linarith [hm1.1, show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ - 1 / 2) / 1024) by nlinarith [Real.pi_pos]]
      positivity
    have hdiv := div_le_div₀ (le_trans hnum_nn hnum_ge) hnum_ge hden_pos hden_le
    refine le_trans ?_ hdiv
    rw [show (995184 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / 1024)) * c / (Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024) =
        ((995184 / 1000000 : ℝ) * (99998 / 100000 : ℝ) / Real.pi) * c / (φ ^ 2 - 1 / 4) by
      field_simp [Real.pi_pos.ne', hq1_pos.ne']]
    have hkc : (31677 / 100000 : ℝ) ≤ (995184 / 1000000 : ℝ) * (99998 / 100000 : ℝ) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkc hc0) hq1_pos.le
  · -- A ≤ (31680/100000) * c / (φ^2 - 1/4)
    have hnum_le : Real.cos alpha2 * Real.sin (Real.pi / 1024) * c ≤
        (995185 / 1000000 : ℝ) * (Real.pi / 1024) * c := by
      have h12 := mul_le_mul hca.2 h1.2 (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi / 1024) by positivity]) (by norm_num)
      exact mul_le_mul_of_nonneg_right h12 hc0
    have hden_ge : (99998 / 100000 : ℝ) ^ 2 * Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ≤
        1024 * Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) := by
      have h12 := mul_le_mul hp1.1 hm1.1 (by nlinarith [Real.pi_pos]) (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ + 1 / 2) / 1024) by positivity])
      calc _ = 1024 * (((99998 / 100000 : ℝ) * (Real.pi * (φ + 1 / 2) / 1024)) *
            ((99998 / 100000 : ℝ) * (Real.pi * (φ - 1 / 2) / 1024))) := by rw [← hprod1]; ring
        _ ≤ 1024 * (Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024)) :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = _ := by ring
    refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans ?_
    rw [show (995185 / 1000000 : ℝ) * (Real.pi / 1024) * c /
        ((99998 / 100000 : ℝ) ^ 2 * Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024) =
        ((995185 / 1000000 : ℝ) / ((99998 / 100000 : ℝ) ^ 2 * Real.pi)) * c / (φ ^ 2 - 1 / 4) by
      field_simp [Real.pi_pos.ne', hq1_pos.ne']]
    have hkc : (995185 / 1000000 : ℝ) / ((99998 / 100000 : ℝ) ^ 2 * Real.pi) ≤ 31680 / 100000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkc hc0) hq1_pos.le
  · -- B ≥ (9359/100000) * c / (φ^2 - 9/4)
    have hnum_ge : (98017 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / 1024)) * c ≤
        Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) * c := by
      have h12 := mul_le_mul hsa.1 h3.1 (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_right h12 hc0
    have hden_le : 1024 * Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) ≤
        Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 := by
      have h12 := mul_le_mul hp3.2 hm3.2 (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ - 3 / 2) / 1024) by nlinarith [Real.pi_pos]]) (by positivity)
      calc _ = 1024 * (Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024)) := by ring
        _ ≤ 1024 * ((Real.pi * (φ + 3 / 2) / 1024) * (Real.pi * (φ - 3 / 2) / 1024)) :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 := by rw [← hprod3]; ring
    have hnum_nn : 0 ≤ (98017 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / 1024)) * c := by positivity
    have hden_pos : 0 < 1024 * Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by
      have hp3_pos : 0 < Real.sin (Real.pi * (φ + 3 / 2) / 1024) := by linarith [hp3.1, show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ + 3 / 2) / 1024) by positivity]
      have hm3_pos : 0 < Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by linarith [hm3.1, show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ - 3 / 2) / 1024) by nlinarith [Real.pi_pos]]
      positivity
    have hdiv := div_le_div₀ (le_trans hnum_nn hnum_ge) hnum_ge hden_pos hden_le
    refine le_trans ?_ hdiv
    rw [show (98017 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / 1024)) * c / (Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024) =
        (3 * (98017 / 1000000 : ℝ) * (99998 / 100000 : ℝ) / Real.pi) * c / (φ ^ 2 - 9 / 4) by
      field_simp [Real.pi_pos.ne', hq3_pos.ne']]
    have hkc : (9359 / 100000 : ℝ) ≤ 3 * (98017 / 1000000 : ℝ) * (99998 / 100000 : ℝ) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkc hc0) hq3_pos.le
  · -- B ≤ (9361/100000) * c / (φ^2 - 9/4)
    have hnum_le : Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) * c ≤
        (98018 / 1000000 : ℝ) * (3 * Real.pi / 1024) * c := by
      have h12 := mul_le_mul hsa.2 h3.2 (by linarith [show 0 < (99998 / 100000 : ℝ) * (3 * Real.pi / 1024) by positivity]) (by norm_num)
      exact mul_le_mul_of_nonneg_right h12 hc0
    have hden_ge : (99998 / 100000 : ℝ) ^ 2 * Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ≤
        1024 * Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by
      have h12 := mul_le_mul hp3.1 hm3.1 (by nlinarith [Real.pi_pos]) (by linarith [show 0 < (99998 / 100000 : ℝ) * (Real.pi * (φ + 3 / 2) / 1024) by positivity])
      calc _ = 1024 * (((99998 / 100000 : ℝ) * (Real.pi * (φ + 3 / 2) / 1024)) *
            ((99998 / 100000 : ℝ) * (Real.pi * (φ - 3 / 2) / 1024))) := by rw [← hprod3]; ring
        _ ≤ 1024 * (Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024)) :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = _ := by ring
    refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans ?_
    rw [show (98018 / 1000000 : ℝ) * (3 * Real.pi / 1024) * c /
        ((99998 / 100000 : ℝ) ^ 2 * Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024) =
        (3 * (98018 / 1000000 : ℝ) / ((99998 / 100000 : ℝ) ^ 2 * Real.pi)) * c / (φ ^ 2 - 9 / 4) by
      field_simp [Real.pi_pos.ne', hq3_pos.ne']]
    have hkc : 3 * (98018 / 1000000 : ℝ) / ((99998 / 100000 : ℝ) ^ 2 * Real.pi) ≤ 9361 / 100000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hkc hc0) hq3_pos.le
  · -- normSq ≤ (50001/100000) * (A - B)^2
    rw [sinePhaseAmplitude_closed_form M hM β a φ hlo (by linarith) hφ]
    have hNsin : (3141591 / 1000000 : ℝ) * φ ≤ (N : ℝ) * Real.sin (Real.pi * φ / N) := by
      have hu : φ / N ≤ 1 / 2 ^ 20 := by
        rw [div_le_iff₀ hNR]
        have : (2 : ℝ) ^ 20 * 2 ≤ (2 : ℝ) ^ 204 := by norm_num
        nlinarith
      have h := sin_pi_mul_ge_sharp (φ / N) (by positivity) hu
      have hm := mul_le_mul_of_nonneg_left h hNR.le
      rw [show Real.pi * (φ / N) = Real.pi * φ / N by ring] at hm
      calc (3141591 / 1000000 : ℝ) * φ = (N : ℝ) * ((3141591 / 1000000 : ℝ) * (φ / N)) := by field_simp [hNR.ne']
        _ ≤ _ := hm
    have hnum_phi : Real.sin (Real.pi * φ / 1024) ≤ (3141593 / 1000000 : ℝ) * φ / 1024 :=
      (Real.sin_le (by positivity)).trans (by nlinarith)
    have hsin_phi_nn : 0 ≤ Real.sin (Real.pi * φ / 1024) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have hfac_eq :
        Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 /
          (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
        (Real.cos alpha2 * Real.sin (Real.pi / 1024) /
          (Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024)) -
         Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) /
          (Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024))) ^ 2 =
        (1024 ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2)) *
          (A - B) ^ 2 := by
      have hc2 : Real.cos (Real.pi * (N : ℝ) * β) ^ 2 = c ^ 2 := (sq_abs _).symm
      dsimp only [A, B]; rw [hc2]; ring
    rw [hfac_eq]
    have hratio : 1024 ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 /
        (2 * ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2) ≤ 50001 / 100000 := by
      have htop : 1024 ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * φ) ^ 2 := by
        have h1 : 1024 * Real.sin (Real.pi * φ / 1024) ≤ (3141593 / 1000000 : ℝ) * φ := by linarith
        have := pow_le_pow_left₀ (by positivity) h1 2
        linarith [show (1024 * Real.sin (Real.pi * φ / 1024)) ^ 2 = 1024 ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 by ring]
      have hbot : 2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2 ≤ 2 * ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hNsin 2; linarith
      have hφ_pos : 0 < φ := by linarith
      refine (div_le_div₀ (by positivity) htop (by positivity) hbot).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : ((3141593 / 1000000 : ℝ) * φ) ^ 2 ≤ (50001 / 100000 : ℝ) * (2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2) := by
        nlinarith [sq_pos_of_pos hφ_pos]
      exact this
    exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)

/-- Pole-free endpoint bound for `3/2 ≤ φ ≤ 3/2 + 1/1024` (`M ≥ 204`). -/
theorem sinePhaseAmplitude_edge15_end (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (φ : ℝ)
    (hlo : 3 / 2 ≤ φ) (hhi : φ ≤ 3 / 2 + 1 / 1024)
    (hc : |Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β)| ≤ Real.pi * (φ - 3 / 2))
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    Complex.normSq (sinePhaseAmplitude M β a) ≤ 4806 / 1000000 := by
  by_cases heq : φ = 3 / 2
  · subst heq
    set N := (2 ^ M : ℕ)
    set B := 2 ^ (M - 10)
    have hM10 : 10 ≤ M := by omega
    have hNpos : 0 < N := pow_pos (by decide) M
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hNB : N = 1024 * B := by
      have : 2 ^ M = 2 ^ 10 * 2 ^ (M - 10) := by rw [← pow_add, Nat.add_sub_cancel' hM10]
      simpa [N, B] using this
    have hNBR : (N : ℝ) = 1024 * (B : ℝ) := by exact_mod_cast hNB
    have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
      have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
      exact_mod_cast this
    set θ := (B : ℝ) * (β - (a : ℝ) / N)
    set ω := eigenvalue (β - (a : ℝ) / N)
    have hωB : ω ^ B = eigenvalue θ := by unfold ω θ; rw [eigenvalue_pow_eq_eigenvalue_mul]
    have hrel : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∃ k : ℤ,
        (N : ℝ) * β - (a : ℝ) = sgn * (3 / 2 : ℝ) + (k : ℝ) * (N : ℝ) := by
      rcases hφ with h | h
      · unfold phiR at h; split_ifs at h
        · exact ⟨-1, Or.inr rfl, 0, by linarith⟩
        · exact ⟨-1, Or.inr rfl, 1, by linarith⟩
      · unfold phiL at h; split_ifs at h
        · exact ⟨1, Or.inl rfl, 0, by linarith⟩
        · exact ⟨1, Or.inl rfl, -1, by linarith⟩
    obtain ⟨sgn, hsgn, k, hrel⟩ := hrel
    have hθ : θ = sgn * (3 / 2048 : ℝ) + ((k * B : ℤ) : ℝ) := by
      unfold θ
      have h1 : (N : ℝ) * (β - (a : ℝ) / N) = (N : ℝ) * β - (a : ℝ) := by field_simp [hNR.ne']
      have h2 : (1024 : ℝ) * ((B : ℝ) * (β - (a : ℝ) / N)) = sgn * (3 / 2 : ℝ) + (k : ℝ) * (1024 * (B : ℝ)) := by
        rw [← mul_assoc, ← hNBR, h1, hrel, hNBR]
      push_cast; linarith
    have hneg1_sq : ∀ m : ℤ, ((-1 : ℝ) ^ m) ^ 2 = 1 := fun m => by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    have hsin_sq_shift : ∀ (u : ℝ) (m : ℤ), Real.sin (u + (m : ℝ) * Real.pi) ^ 2 = Real.sin u ^ 2 := fun u m => by
      rw [Real.sin_add_int_mul_pi, mul_pow, hneg1_sq, one_mul]
    have hsinN : Real.sin (Real.pi * (β - (a : ℝ) / N)) ^ 2 = Real.sin (Real.pi * (3 / 2) / N) ^ 2 := by
      have harg : Real.pi * (β - (a : ℝ) / N) = sgn * (Real.pi * (3 / 2) / N) + (k : ℝ) * Real.pi := by
        have h1 : (N : ℝ) * (β - (a : ℝ) / N) = sgn * (3 / 2 : ℝ) + (k : ℝ) * (N : ℝ) := by
          rw [← hrel]; field_simp [hNR.ne']
        have h2 : β - (a : ℝ) / N = sgn * (3 / 2 : ℝ) / N + (k : ℝ) := by
          field_simp [hNR.ne'] at h1 ⊢; linarith
        rw [h2]; ring
      rw [harg, hsin_sq_shift]; rcases hsgn with rfl | rfl <;> simp
    have hsinθ : Real.sin (Real.pi * θ) ^ 2 = Real.sin (Real.pi * (3 / 2) / 1024) ^ 2 := by
      rw [hθ, show Real.pi * (sgn * (3 / 2048 : ℝ) + ((k * B : ℤ) : ℝ)) =
        sgn * (Real.pi * (3 / 2) / 1024) + ((k * B : ℤ) : ℝ) * Real.pi by ring, hsin_sq_shift]
      rcases hsgn with rfl | rfl <;> simp
    have hpos_N : 0 < Real.sin (Real.pi * (3 / 2) / N) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
        have h1 : (3 / 2 : ℝ) / N ≤ 1 / 2 := (div_le_iff₀ hNR).mpr (by linarith [show (3 : ℝ) ≤ 2 ^ 204 by norm_num])
        have h2 : Real.pi * (3 / 2) / N = Real.pi * ((3 / 2 : ℝ) / N) := by ring
        nlinarith [Real.pi_pos])
    have hω_ne : ω ≠ 1 := by
      intro h1
      have h0 := normSq_eigenvalue_sub_one (β - (a : ℝ) / N)
      change Complex.normSq (ω - 1) = _ at h0
      rw [h1, sub_self, Complex.normSq_zero, hsinN] at h0
      have : 0 < 4 * Real.sin (Real.pi * (3 / 2) / N) ^ 2 := by positivity
      linarith
    have hfac := sinePhaseAmplitude_factor M hM10 β a
    change sinePhaseAmplitude M β a = ((N : ℂ)⁻¹) * sineW (ω ^ B) * geomB B ω at hfac
    rw [hfac, hωB, geomB, geom_sum_eq hω_ne, hωB]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast,
      Complex.normSq_div, normSq_eigenvalue_sub_one, normSq_eigenvalue_sub_one,
      sineW_at_3half θ sgn hsgn (k * B) hθ, hsinθ, hsinN]
    have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
      have := Real.pi_lt_d6; norm_num at this ⊢; linarith
    have hsa := sin_alpha2_bounds
    have hNsin : (3141591 / 1000000 : ℝ) * (3 / 2) ≤ (N : ℝ) * Real.sin (Real.pi * (3 / 2) / N) := by
      have hu : (3 / 2 : ℝ) / N ≤ 1 / 2 ^ 20 := by
        rw [div_le_iff₀ hNR]
        have : (2 : ℝ) ^ 20 * (3 / 2) ≤ (2 : ℝ) ^ 204 := by norm_num
        nlinarith
      have h := sin_pi_mul_ge_sharp ((3 / 2 : ℝ) / N) (by positivity) hu
      have hm := mul_le_mul_of_nonneg_left h hNR.le
      rw [show Real.pi * ((3 / 2 : ℝ) / N) = Real.pi * (3 / 2) / N by ring] at hm
      calc (3141591 / 1000000 : ℝ) * (3 / 2) = (N : ℝ) * ((3141591 / 1000000 : ℝ) * ((3 / 2 : ℝ) / N)) := by field_simp [hNR.ne']
        _ ≤ _ := hm
    have htop : 1024 * Real.sin (Real.pi * (3 / 2) / 1024) ≤ (3141593 / 1000000 : ℝ) * (3 / 2) := by
      have := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi * (3 / 2) / 1024); nlinarith
    have htop_nn : 0 ≤ 1024 * Real.sin (Real.pi * (3 / 2) / 1024) :=
      mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))
    have hsq_top : (1024 * Real.sin (Real.pi * (3 / 2) / 1024)) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * (3 / 2)) ^ 2 :=
      pow_le_pow_left₀ htop_nn htop 2
    have hsq_bot : ((3141591 / 1000000 : ℝ) * (3 / 2)) ^ 2 ≤ ((N : ℝ) * Real.sin (Real.pi * (3 / 2) / N)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hNsin 2
    have hre : ((N : ℝ) * N)⁻¹ * ((1 / 2 : ℝ) * Real.sin alpha2 ^ 2 * 1024 ^ 2) *
        (4 * Real.sin (Real.pi * (3 / 2) / 1024) ^ 2 / (4 * Real.sin (Real.pi * (3 / 2) / N) ^ 2)) =
        (1 / 2 : ℝ) * Real.sin alpha2 ^ 2 *
          ((1024 * Real.sin (Real.pi * (3 / 2) / 1024)) ^ 2 / ((N : ℝ) * Real.sin (Real.pi * (3 / 2) / N)) ^ 2) := by
      field_simp [hNR.ne', hpos_N.ne']
    rw [hre]
    have hrat : (1024 * Real.sin (Real.pi * (3 / 2) / 1024)) ^ 2 / ((N : ℝ) * Real.sin (Real.pi * (3 / 2) / N)) ^ 2 ≤
        10001 / 10000 := by
      refine (div_le_div₀ (by positivity) hsq_top (by positivity) hsq_bot).trans ?_
      norm_num
    have hsa2 : Real.sin alpha2 ^ 2 ≤ (98018 / 1000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsa.2 2
    nlinarith
  · have hlt : 3 / 2 < φ := lt_of_le_of_ne hlo (Ne.symm heq)
    obtain ⟨A, B, hAlo, hAhi, hBlo, hBhi, hns⟩ :=
      sinePhaseAmplitude_edge15_interval M hM β a φ hlt (by linarith) hφ
    have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
      have := Real.pi_lt_d6; norm_num at this ⊢; linarith
    have hc0 : 0 ≤ |Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β)| := abs_nonneg _
    have hA0 : 0 ≤ A := by
      have : 0 < φ ^ 2 - 1 / 4 := by nlinarith
      exact le_trans (by positivity) hAlo
    have hB0 : 0 ≤ B := by
      have : 0 < φ ^ 2 - 9 / 4 := by nlinarith
      exact le_trans (by positivity) hBlo
    have hA_ub : A ≤ 9803 / 100000 := by
      have h1 : 0 < φ ^ 2 - 1 / 4 := by nlinarith
      have h2 : 2 ≤ φ ^ 2 - 1 / 4 := by nlinarith
      have h3 : (31680 / 100000 : ℝ) * |Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β)| / (φ ^ 2 - 1 / 4) ≤ 9803 / 100000 := by
        rw [div_le_iff₀ h1]; nlinarith
      linarith
    have hB_ub : B ≤ 9803 / 100000 := by
      have h1 : 0 < φ ^ 2 - 9 / 4 := by nlinarith
      have h2 : φ ^ 2 - 9 / 4 = (φ - 3 / 2) * (φ + 3 / 2) := by ring
      have h3 : (9361 / 100000 : ℝ) * |Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β)| / (φ ^ 2 - 9 / 4) ≤ 9803 / 100000 := by
        rw [div_le_iff₀ h1, h2]
        have hu : 0 < φ - 3 / 2 := by linarith
        have h4 : (9361 / 100000 : ℝ) * (Real.pi * (φ - 3 / 2)) ≤ (9803 / 100000 : ℝ) * ((φ - 3 / 2) * (φ + 3 / 2)) := by
          nlinarith
        nlinarith
      linarith
    have hab : (A - B) ^ 2 ≤ (9803 / 100000 : ℝ) ^ 2 := by nlinarith
    nlinarith

/-- Rational 2-mode envelope for `φ ≥ 2`. -/
def g2Hi (φ : ℝ) : ℝ :=
  (9962 / 10000 : ℝ) / (φ ^ 2 - 1 / 4) - (2940 / 10000 : ℝ) / (φ ^ 2 - 9 / 4)

/-- Sharp 2-mode small-range pointwise bound (`2 ≤ φ ≤ 17`, `M ≥ 204`). -/
theorem sinePhaseAmplitude_small2_bound (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (φ : ℝ)
    (hlo : 2 ≤ φ) (hhi : φ ≤ 17)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    Complex.normSq (sinePhaseAmplitude M β a) ≤
      (50662 / 1000000 : ℝ) * Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 * g2Hi φ ^ 2 := by
  set N := (2 ^ M : ℕ)
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  rw [sinePhaseAmplitude_closed_form M hM β a φ (by linarith) (by linarith) hφ]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hca := cos_alpha2_bounds
  have hsa := sin_alpha2_bounds
  have hsin_lb (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 35 / 2) :
      (314000 / 100000 : ℝ) * (u / 1024) ≤ Real.sin (Real.pi * u / 1024) := by
    have hx0 : 0 ≤ Real.pi * u / 1024 := by positivity
    have hx_le : Real.pi * u / 1024 ≤ (3141593 / 1000000 : ℝ) * (35 / 2) / 1024 := by nlinarith
    have hx_ge : (3141592 / 1000000 : ℝ) * (u / 1024) ≤ Real.pi * u / 1024 := by nlinarith
    have hc := sin_ge_cubic (Real.pi * u / 1024) hx0
    have hsq : (Real.pi * u / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * (35 / 2) / 1024) ^ 2 :=
      pow_le_pow_left₀ hx0 hx_le 2
    have hfac : (99951 / 100000 : ℝ) ≤ 1 - (Real.pi * u / 1024) ^ 2 / 6 := by
      have : ((3141593 / 1000000 : ℝ) * (35 / 2) / 1024) ^ 2 / 6 ≤ 49 / 100000 := by norm_num
      linarith
    have hprod : (Real.pi * u / 1024) * (99951 / 100000 : ℝ) ≤
        Real.pi * u / 1024 - (Real.pi * u / 1024) ^ 3 / 6 := by nlinarith
    have hcoef : (314000 / 100000 : ℝ) ≤ (3141592 / 1000000 : ℝ) * (99951 / 100000 : ℝ) := by norm_num
    nlinarith
  have hsin_lb3 (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 37 / 2) :
      (3139 / 1000 : ℝ) * (u / 1024) ≤ Real.sin (Real.pi * u / 1024) := by
    have hx0 : 0 ≤ Real.pi * u / 1024 := by positivity
    have hx_le : Real.pi * u / 1024 ≤ (3141593 / 1000000 : ℝ) * (37 / 2) / 1024 := by nlinarith
    have hx_ge : (3141592 / 1000000 : ℝ) * (u / 1024) ≤ Real.pi * u / 1024 := by nlinarith
    have hc := sin_ge_cubic (Real.pi * u / 1024) hx0
    have hsq : (Real.pi * u / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * (37 / 2) / 1024) ^ 2 :=
      pow_le_pow_left₀ hx0 hx_le 2
    have hfac : (99945 / 100000 : ℝ) ≤ 1 - (Real.pi * u / 1024) ^ 2 / 6 := by
      have : ((3141593 / 1000000 : ℝ) * (37 / 2) / 1024) ^ 2 / 6 ≤ 55 / 100000 := by norm_num
      linarith
    have hprod : (Real.pi * u / 1024) * (99945 / 100000 : ℝ) ≤
        Real.pi * u / 1024 - (Real.pi * u / 1024) ^ 3 / 6 := by nlinarith
    have hcoef : (3139 / 1000 : ℝ) ≤ (3141592 / 1000000 : ℝ) * (99945 / 100000 : ℝ) := by norm_num
    nlinarith
  have hq1_pos : 0 < φ ^ 2 - 1 / 4 := by nlinarith
  have hq3_pos : 0 < φ ^ 2 - 9 / 4 := by nlinarith
  have hpm1 : (φ + 1 / 2) * (φ - 1 / 2) = φ ^ 2 - 1 / 4 := by ring
  have hpm3 : (φ + 3 / 2) * (φ - 3 / 2) = φ ^ 2 - 9 / 4 := by ring
  set T1 : ℝ := Real.cos alpha2 * Real.sin (Real.pi / 1024) /
    (Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024))
  set T3 : ℝ := Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) /
    (Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024))
  -- T1 upper bound: ≤ (1024 / π) * (9962/10000) / (φ^2 - 1/4)
  have hT1_hi : T1 ≤ (1024 / Real.pi) * ((9962 / 10000 : ℝ) / (φ ^ 2 - 1 / 4)) := by
    have hnum : Real.cos alpha2 * Real.sin (Real.pi / 1024) ≤ (995185 / 1000000 : ℝ) * (Real.pi / 1024) :=
      mul_le_mul hca.2 (Real.sin_le (by positivity))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)) (by norm_num)
    have hsp := hsin_lb (φ + 1 / 2) (by linarith) (by linarith)
    have hsm := hsin_lb (φ - 1 / 2) (by linarith) (by linarith)
    have hden : ((314000 / 100000 : ℝ) ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2) ≤
        Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) := by
      have h12 := mul_le_mul hsp hsm (by nlinarith) (by linarith [show 0 < (314000 / 100000 : ℝ) * ((φ + 1 / 2) / 1024) by positivity])
      calc _ = ((314000 / 100000 : ℝ) * ((φ + 1 / 2) / 1024)) * ((314000 / 100000 : ℝ) * ((φ - 1 / 2) / 1024)) := by
            rw [← hpm1]; ring
        _ ≤ _ := h12
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    have heq : (995185 / 1000000 : ℝ) * (Real.pi / 1024) / ((314000 / 100000 : ℝ) ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2) =
        (1024 / Real.pi) * (((995185 / 1000000 : ℝ) * Real.pi ^ 2 / (314000 / 100000 : ℝ) ^ 2) / (φ ^ 2 - 1 / 4)) := by
      field_simp [Real.pi_pos.ne', hq1_pos.ne']
    rw [heq]
    have hkc : (995185 / 1000000 : ℝ) * Real.pi ^ 2 / (314000 / 100000 : ℝ) ^ 2 ≤ 9962 / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      have : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
      nlinarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq1_pos.le) (by positivity)
  -- T3 lower bound: ≥ (1024 / π) * (2940/10000) / (φ^2 - 9/4)
  have hT3_lo : (1024 / Real.pi) * ((2940 / 10000 : ℝ) / (φ ^ 2 - 9 / 4)) ≤ T3 := by
    have hs3 : (99998 / 100000 : ℝ) * (3 * Real.pi / 1024) ≤ Real.sin (3 * Real.pi / 1024) := by
      have hx0 : 0 < 3 * Real.pi / 1024 := by positivity
      have hx_hi : 3 * Real.pi / 1024 ≤ 3 * (3141593 / 1000000 : ℝ) / 1024 := by linarith
      have hsq : (3 * Real.pi / 1024) ^ 2 ≤ (3 * (3141593 / 1000000 : ℝ) / 1024) ^ 2 :=
        pow_le_pow_left₀ hx0.le hx_hi 2
      have hfac : (99998 / 100000 : ℝ) ≤ 1 - (3 * Real.pi / 1024) ^ 2 / 6 := by
        have : (3 * (3141593 / 1000000 : ℝ) / 1024) ^ 2 / 6 ≤ 2 / 100000 := by norm_num
        linarith
      have hc := sin_ge_cubic (3 * Real.pi / 1024) hx0.le
      nlinarith
    have hnum : (98017 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / 1024)) ≤
        Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) :=
      mul_le_mul hsa.1 hs3 (by positivity) (by linarith)
    have hp3_pos : 0 < Real.sin (Real.pi * (φ + 3 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hm3_pos : 0 < Real.sin (Real.pi * (φ - 3 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hden : Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) ≤
        Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2 := by
      have h12 := mul_le_mul (Real.sin_le (x := Real.pi * (φ + 3 / 2) / 1024) (by positivity))
        (Real.sin_le (x := Real.pi * (φ - 3 / 2) / 1024) (by nlinarith [Real.pi_pos]))
        hm3_pos.le (by positivity)
      calc _ ≤ (Real.pi * (φ + 3 / 2) / 1024) * (Real.pi * (φ - 3 / 2) / 1024) := h12
        _ = Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2 := by rw [← hpm3]; ring
    have hdiv := div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp3_pos hm3_pos) hden
    refine le_trans ?_ hdiv
    have heq : (98017 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / 1024)) /
        (Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2) =
        (1024 / Real.pi) * ((3 * (98017 / 1000000 : ℝ) * (99998 / 100000 : ℝ)) / (φ ^ 2 - 9 / 4)) := by
      field_simp [Real.pi_pos.ne', hq3_pos.ne']
    rw [heq]
    have hkc : (2940 / 10000 : ℝ) ≤ 3 * (98017 / 1000000 : ℝ) * (99998 / 100000 : ℝ) := by norm_num
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq3_pos.le) (by positivity)
  -- Show T1 ≥ T3 on [2, 17] so 0 ≤ T1 - T3
  have hT_nn : 0 ≤ T1 - T3 := by
    have hs1 : (99998 / 100000 : ℝ) * (Real.pi / 1024) ≤ Real.sin (Real.pi / 1024) := by
      have hc := sin_ge_cubic (Real.pi / 1024) (by positivity)
      have hx_hi : Real.pi / 1024 ≤ (3141593 / 1000000 : ℝ) / 1024 := by linarith
      have hsq : (Real.pi / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) / 1024) ^ 2 := pow_le_pow_left₀ (by positivity) hx_hi 2
      have : ((3141593 / 1000000 : ℝ) / 1024) ^ 2 / 6 ≤ 2 / 100000 := by norm_num
      nlinarith
    have hp1_pos : 0 < Real.sin (Real.pi * (φ + 1 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hm1_pos : 0 < Real.sin (Real.pi * (φ - 1 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hT1_lo : (1024 / Real.pi) * ((9950 / 10000 : ℝ) / (φ ^ 2 - 1 / 4)) ≤ T1 := by
      have hnum : (995184 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / 1024)) ≤
          Real.cos alpha2 * Real.sin (Real.pi / 1024) := mul_le_mul hca.1 hs1 (by positivity) (by linarith)
      have hden : Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) ≤
          Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 := by
        have h12 := mul_le_mul (Real.sin_le (x := Real.pi * (φ + 1 / 2) / 1024) (by positivity))
          (Real.sin_le (x := Real.pi * (φ - 1 / 2) / 1024) (by nlinarith [Real.pi_pos]))
          hm1_pos.le (by positivity)
        calc _ ≤ (Real.pi * (φ + 1 / 2) / 1024) * (Real.pi * (φ - 1 / 2) / 1024) := h12
          _ = Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 := by rw [← hpm1]; ring
      refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp1_pos hm1_pos) hden)
      rw [show (995184 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / 1024)) /
          (Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2) =
          (1024 / Real.pi) * (((995184 / 1000000 : ℝ) * (99998 / 100000 : ℝ)) / (φ ^ 2 - 1 / 4)) by
        field_simp [Real.pi_pos.ne', hq1_pos.ne']]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq1_pos.le) (by positivity)
    have hT3_hi : T3 ≤ (1024 / Real.pi) * ((2950 / 10000 : ℝ) / (φ ^ 2 - 9 / 4)) := by
      have hnum : Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) ≤ (98018 / 1000000 : ℝ) * (3 * Real.pi / 1024) :=
        mul_le_mul hsa.2 (Real.sin_le (by positivity))
          (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)) (by norm_num)
      have hsp := hsin_lb3 (φ + 3 / 2) (by linarith) (by linarith)
      have hsm := hsin_lb3 (φ - 3 / 2) (by linarith) (by linarith)
      have hden : (3139 / 1000 : ℝ) ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2 ≤
          Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by
        have h12 := mul_le_mul hsp hsm (by nlinarith) (by linarith [show 0 < (3139 / 1000 : ℝ) * ((φ + 3 / 2) / 1024) by positivity])
        calc _ = ((3139 / 1000 : ℝ) * ((φ + 3 / 2) / 1024)) * ((3139 / 1000 : ℝ) * ((φ - 3 / 2) / 1024)) := by
              rw [← hpm3]; ring
          _ ≤ _ := h12
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
      rw [show (98018 / 1000000 : ℝ) * (3 * Real.pi / 1024) / ((3139 / 1000 : ℝ) ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2) =
          (1024 / Real.pi) * ((3 * (98018 / 1000000 : ℝ) * Real.pi ^ 2 / (3139 / 1000 : ℝ) ^ 2) / (φ ^ 2 - 9 / 4)) by
        field_simp [Real.pi_pos.ne', hq3_pos.ne']]
      have hkc : 3 * (98018 / 1000000 : ℝ) * Real.pi ^ 2 / (3139 / 1000 : ℝ) ^ 2 ≤ 2950 / 10000 := by
        rw [div_le_iff₀ (by positivity)]
        have : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
        nlinarith
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq3_pos.le) (by positivity)
    have hdiff_nn : (2950 / 10000 : ℝ) / (φ ^ 2 - 9 / 4) ≤ (9950 / 10000 : ℝ) / (φ ^ 2 - 1 / 4) := by
      rw [div_le_div_iff₀ hq3_pos hq1_pos]; nlinarith
    have := mul_le_mul_of_nonneg_left hdiff_nn (by positivity : (0 : ℝ) ≤ 1024 / Real.pi)
    linarith
  have hdiff_le : T1 - T3 ≤ (1024 / Real.pi) * g2Hi φ := by
    unfold g2Hi; linarith
  have hsq_le : (T1 - T3) ^ 2 ≤ ((1024 / Real.pi) * g2Hi φ) ^ 2 :=
    pow_le_pow_left₀ hT_nn hdiff_le 2
  have hNsin : (3141591 / 1000000 : ℝ) * φ ≤ (N : ℝ) * Real.sin (Real.pi * φ / N) := by
    have hu : φ / N ≤ 1 / 2 ^ 20 := by
      rw [div_le_iff₀ hNR]
      have : (2 : ℝ) ^ 20 * 17 ≤ (2 : ℝ) ^ 204 := by norm_num
      nlinarith
    have h := sin_pi_mul_ge_sharp (φ / N) (by positivity) hu
    have hm := mul_le_mul_of_nonneg_left h hNR.le
    rw [show Real.pi * (φ / N) = Real.pi * φ / N by ring] at hm
    calc (3141591 / 1000000 : ℝ) * φ = (N : ℝ) * ((3141591 / 1000000 : ℝ) * (φ / N)) := by field_simp [hNR.ne']
      _ ≤ _ := hm
  have hnum2 : Real.sin (Real.pi * φ / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * φ / 1024) ^ 2 := by
    have h0 : 0 ≤ Real.sin (Real.pi * φ / 1024) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    exact pow_le_pow_left₀ h0 ((Real.sin_le (by positivity)).trans (by nlinarith)) 2
  have houter : Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
      (1024 / Real.pi) ^ 2 ≤ 50662 / 1000000 := by
    have hbot : 2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hNsin 2
      linarith [show ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 = (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 by ring]
    have hdiv := div_le_div₀ (by positivity) hnum2 (by positivity) hbot
    have hφ_pos : 0 < φ := by linarith
    have hpi2 : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
    have hstep := mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ (1024 / Real.pi) ^ 2)
    refine hstep.trans ?_
    rw [show ((3141593 / 1000000 : ℝ) * φ / 1024) ^ 2 / (2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2) * (1024 / Real.pi) ^ 2 =
        (3141593 / 1000000 : ℝ) ^ 2 / (2 * (3141591 / 1000000 : ℝ) ^ 2 * Real.pi ^ 2) by
      field_simp [hφ_pos.ne', Real.pi_pos.ne']]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcs_nn : 0 ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 *
      Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) by positivity)
  calc _ ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) * ((1024 / Real.pi) * g2Hi φ) ^ 2 := h1
    _ = (Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
          (1024 / Real.pi) ^ 2) * (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * g2Hi φ ^ 2) := by ring
    _ ≤ (50662 / 1000000 : ℝ) * (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * g2Hi φ ^ 2) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = _ := by ring

/-- Medium-range 2-mode pointwise bound (`16 ≤ φ ≤ 64`, `M ≥ 204`). -/
theorem sinePhaseAmplitude_med2_bound (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (φ : ℝ)
    (hlo : 16 ≤ φ) (hhi : φ ≤ 64)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    Complex.normSq (sinePhaseAmplitude M β a) ≤
      (26 / 1000 : ℝ) * Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 / (φ ^ 2 - 1 / 4) ^ 2 := by
  set N := (2 ^ M : ℕ)
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  rw [sinePhaseAmplitude_closed_form M hM β a φ (by linarith) (by linarith) hφ]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hca := cos_alpha2_bounds
  have hsa := sin_alpha2_bounds
  have hsin_lb (u : ℝ) (hu0 : 0 < u) (hu : u ≤ 131 / 2) :
      (312 / 100 : ℝ) * (u / 1024) ≤ Real.sin (Real.pi * u / 1024) := by
    have hx0 : 0 ≤ Real.pi * u / 1024 := by positivity
    have hx_le : Real.pi * u / 1024 ≤ (3141593 / 1000000 : ℝ) * (131 / 2) / 1024 := by nlinarith
    have hx_ge : (3141592 / 1000000 : ℝ) * (u / 1024) ≤ Real.pi * u / 1024 := by nlinarith
    have hc := sin_ge_cubic (Real.pi * u / 1024) hx0
    have hsq : (Real.pi * u / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * (131 / 2) / 1024) ^ 2 :=
      pow_le_pow_left₀ hx0 hx_le 2
    have hfac : (9932 / 10000 : ℝ) ≤ 1 - (Real.pi * u / 1024) ^ 2 / 6 := by
      have : ((3141593 / 1000000 : ℝ) * (131 / 2) / 1024) ^ 2 / 6 ≤ 68 / 10000 := by norm_num
      linarith
    have hprod : (Real.pi * u / 1024) * (9932 / 10000 : ℝ) ≤
        Real.pi * u / 1024 - (Real.pi * u / 1024) ^ 3 / 6 := by nlinarith
    have hcoef : (312 / 100 : ℝ) ≤ (3141592 / 1000000 : ℝ) * (9932 / 10000 : ℝ) := by norm_num
    nlinarith
  have hq1_pos : 0 < φ ^ 2 - 1 / 4 := by nlinarith
  have hq3_pos : 0 < φ ^ 2 - 9 / 4 := by nlinarith
  have hpm1 : (φ + 1 / 2) * (φ - 1 / 2) = φ ^ 2 - 1 / 4 := by ring
  have hpm3 : (φ + 3 / 2) * (φ - 3 / 2) = φ ^ 2 - 9 / 4 := by ring
  set T1 : ℝ := Real.cos alpha2 * Real.sin (Real.pi / 1024) /
    (Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024))
  set T3 : ℝ := Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) /
    (Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024))
  have hT1_hi : T1 ≤ (1024 / Real.pi) * ((101 / 100 : ℝ) / (φ ^ 2 - 1 / 4)) := by
    have hnum : Real.cos alpha2 * Real.sin (Real.pi / 1024) ≤ (995185 / 1000000 : ℝ) * (Real.pi / 1024) :=
      mul_le_mul hca.2 (Real.sin_le (by positivity))
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)) (by norm_num)
    have hsp := hsin_lb (φ + 1 / 2) (by linarith) (by linarith)
    have hsm := hsin_lb (φ - 1 / 2) (by linarith) (by linarith)
    have hden : (312 / 100 : ℝ) ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 ≤
        Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) := by
      have h12 := mul_le_mul hsp hsm (by nlinarith) (by linarith [show 0 < (312 / 100 : ℝ) * ((φ + 1 / 2) / 1024) by positivity])
      calc _ = ((312 / 100 : ℝ) * ((φ + 1 / 2) / 1024)) * ((312 / 100 : ℝ) * ((φ - 1 / 2) / 1024)) := by
            rw [← hpm1]; ring
        _ ≤ _ := h12
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show (995185 / 1000000 : ℝ) * (Real.pi / 1024) / ((312 / 100 : ℝ) ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2) =
        (1024 / Real.pi) * (((995185 / 1000000 : ℝ) * Real.pi ^ 2 / (312 / 100 : ℝ) ^ 2) / (φ ^ 2 - 1 / 4)) by
      field_simp [Real.pi_pos.ne', hq1_pos.ne']]
    have hkc : (995185 / 1000000 : ℝ) * Real.pi ^ 2 / (312 / 100 : ℝ) ^ 2 ≤ 101 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      have : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
      nlinarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq1_pos.le) (by positivity)
  have hT3_lo : (1024 / Real.pi) * ((294 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) ≤ T3 := by
    have hs3 : (99998 / 100000 : ℝ) * (3 * Real.pi / 1024) ≤ Real.sin (3 * Real.pi / 1024) := by
      have hc := sin_ge_cubic (3 * Real.pi / 1024) (by positivity)
      have hx_hi : 3 * Real.pi / 1024 ≤ 3 * (3141593 / 1000000 : ℝ) / 1024 := by linarith
      have hsq : (3 * Real.pi / 1024) ^ 2 ≤ (3 * (3141593 / 1000000 : ℝ) / 1024) ^ 2 := pow_le_pow_left₀ (by positivity) hx_hi 2
      have : (3 * (3141593 / 1000000 : ℝ) / 1024) ^ 2 / 6 ≤ 2 / 100000 := by norm_num
      nlinarith
    have hnum : (98017 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / 1024)) ≤
        Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) := mul_le_mul hsa.1 hs3 (by positivity) (by linarith)
    have hp3_pos : 0 < Real.sin (Real.pi * (φ + 3 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hm3_pos : 0 < Real.sin (Real.pi * (φ - 3 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hden : Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) ≤
        Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 := by
      have h12 := mul_le_mul (Real.sin_le (x := Real.pi * (φ + 3 / 2) / 1024) (by positivity))
        (Real.sin_le (x := Real.pi * (φ - 3 / 2) / 1024) (by nlinarith [Real.pi_pos]))
        hm3_pos.le (by positivity)
      have hle : φ ^ 2 - 9 / 4 ≤ φ ^ 2 - 1 / 4 := by linarith
      calc _ ≤ (Real.pi * (φ + 3 / 2) / 1024) * (Real.pi * (φ - 3 / 2) / 1024) := h12
        _ = Real.pi ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2 := by rw [← hpm3]; ring
        _ ≤ Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg _)) (by positivity)
    refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp3_pos hm3_pos) hden)
    rw [show (98017 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (3 * Real.pi / 1024)) /
        (Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2) =
        (1024 / Real.pi) * ((3 * (98017 / 1000000 : ℝ) * (99998 / 100000 : ℝ)) / (φ ^ 2 - 1 / 4)) by
      field_simp [Real.pi_pos.ne', hq1_pos.ne']]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq1_pos.le) (by positivity)
  have hT_nn : 0 ≤ T1 - T3 := by
    have hs1 : (99998 / 100000 : ℝ) * (Real.pi / 1024) ≤ Real.sin (Real.pi / 1024) := by
      have hc := sin_ge_cubic (Real.pi / 1024) (by positivity)
      have hx_hi : Real.pi / 1024 ≤ (3141593 / 1000000 : ℝ) / 1024 := by linarith
      have hsq : (Real.pi / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) / 1024) ^ 2 := pow_le_pow_left₀ (by positivity) hx_hi 2
      have : ((3141593 / 1000000 : ℝ) / 1024) ^ 2 / 6 ≤ 2 / 100000 := by norm_num
      nlinarith
    have hp1_pos : 0 < Real.sin (Real.pi * (φ + 1 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hm1_pos : 0 < Real.sin (Real.pi * (φ - 1 / 2) / 1024) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hT1_lo : (1024 / Real.pi) * ((99 / 100 : ℝ) / (φ ^ 2 - 1 / 4)) ≤ T1 := by
      have hnum : (995184 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / 1024)) ≤
          Real.cos alpha2 * Real.sin (Real.pi / 1024) := mul_le_mul hca.1 hs1 (by positivity) (by linarith)
      have hden : Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) ≤
          Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 := by
        have h12 := mul_le_mul (Real.sin_le (x := Real.pi * (φ + 1 / 2) / 1024) (by positivity))
          (Real.sin_le (x := Real.pi * (φ - 1 / 2) / 1024) (by nlinarith [Real.pi_pos]))
          hm1_pos.le (by positivity)
        calc _ ≤ (Real.pi * (φ + 1 / 2) / 1024) * (Real.pi * (φ - 1 / 2) / 1024) := h12
          _ = Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2 := by rw [← hpm1]; ring
      refine le_trans ?_ (div_le_div₀ (le_trans (by positivity) hnum) hnum (mul_pos hp1_pos hm1_pos) hden)
      rw [show (995184 / 1000000 : ℝ) * ((99998 / 100000 : ℝ) * (Real.pi / 1024)) /
          (Real.pi ^ 2 * (φ ^ 2 - 1 / 4) / 1024 ^ 2) =
          (1024 / Real.pi) * (((995184 / 1000000 : ℝ) * (99998 / 100000 : ℝ)) / (φ ^ 2 - 1 / 4)) by
        field_simp [Real.pi_pos.ne', hq1_pos.ne']]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by norm_num) hq1_pos.le) (by positivity)
    have hT3_hi : T3 ≤ (1024 / Real.pi) * ((31 / 100 : ℝ) / (φ ^ 2 - 9 / 4)) := by
      have hnum : Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) ≤ (98018 / 1000000 : ℝ) * (3 * Real.pi / 1024) :=
        mul_le_mul hsa.2 (Real.sin_le (by positivity))
          (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)) (by norm_num)
      have hsp := hsin_lb (φ + 3 / 2) (by linarith) (by linarith)
      have hsm := hsin_lb (φ - 3 / 2) (by linarith) (by linarith)
      have hden : (312 / 100 : ℝ) ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2 ≤
          Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by
        have h12 := mul_le_mul hsp hsm (by nlinarith) (by linarith [show 0 < (312 / 100 : ℝ) * ((φ + 3 / 2) / 1024) by positivity])
        calc _ = ((312 / 100 : ℝ) * ((φ + 3 / 2) / 1024)) * ((312 / 100 : ℝ) * ((φ - 3 / 2) / 1024)) := by
              rw [← hpm3]; ring
          _ ≤ _ := h12
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
      rw [show (98018 / 1000000 : ℝ) * (3 * Real.pi / 1024) / ((312 / 100 : ℝ) ^ 2 * (φ ^ 2 - 9 / 4) / 1024 ^ 2) =
          (1024 / Real.pi) * ((3 * (98018 / 1000000 : ℝ) * Real.pi ^ 2 / (312 / 100 : ℝ) ^ 2) / (φ ^ 2 - 9 / 4)) by
        field_simp [Real.pi_pos.ne', hq3_pos.ne']]
      have hkc : 3 * (98018 / 1000000 : ℝ) * Real.pi ^ 2 / (312 / 100 : ℝ) ^ 2 ≤ 31 / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
        nlinarith
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkc hq3_pos.le) (by positivity)
    have hdiff_nn : (31 / 100 : ℝ) / (φ ^ 2 - 9 / 4) ≤ (99 / 100 : ℝ) / (φ ^ 2 - 1 / 4) := by
      rw [div_le_div_iff₀ hq3_pos hq1_pos]; nlinarith
    have := mul_le_mul_of_nonneg_left hdiff_nn (by positivity : (0 : ℝ) ≤ 1024 / Real.pi)
    linarith
  have hdiff_le : T1 - T3 ≤ (1024 / Real.pi) * ((716 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) := by
    have : (1024 / Real.pi) * ((101 / 100 : ℝ) / (φ ^ 2 - 1 / 4)) -
        (1024 / Real.pi) * ((294 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) =
        (1024 / Real.pi) * ((716 / 1000 : ℝ) / (φ ^ 2 - 1 / 4)) := by ring
    linarith
  have hsq_le : (T1 - T3) ^ 2 ≤ ((1024 / Real.pi) * ((716 / 1000 : ℝ) / (φ ^ 2 - 1 / 4))) ^ 2 :=
    pow_le_pow_left₀ hT_nn hdiff_le 2
  have hNsin : (3141591 / 1000000 : ℝ) * φ ≤ (N : ℝ) * Real.sin (Real.pi * φ / N) := by
    have hu : φ / N ≤ 1 / 2 ^ 20 := by
      rw [div_le_iff₀ hNR]
      have : (2 : ℝ) ^ 20 * 64 ≤ (2 : ℝ) ^ 204 := by norm_num
      nlinarith
    have h := sin_pi_mul_ge_sharp (φ / N) (by positivity) hu
    have hm := mul_le_mul_of_nonneg_left h hNR.le
    rw [show Real.pi * (φ / N) = Real.pi * φ / N by ring] at hm
    calc (3141591 / 1000000 : ℝ) * φ = (N : ℝ) * ((3141591 / 1000000 : ℝ) * (φ / N)) := by field_simp [hNR.ne']
      _ ≤ _ := hm
  have hnum2 : Real.sin (Real.pi * φ / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * φ / 1024) ^ 2 := by
    have h0 : 0 ≤ Real.sin (Real.pi * φ / 1024) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    exact pow_le_pow_left₀ h0 ((Real.sin_le (by positivity)).trans (by nlinarith)) 2
  have houter : Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
      ((1024 / Real.pi) * (716 / 1000 : ℝ)) ^ 2 ≤ 26 / 1000 := by
    have hbot : 2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hNsin 2
      linarith [show ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 = (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 by ring]
    have hdiv := div_le_div₀ (by positivity) hnum2 (by positivity) hbot
    have hφ_pos : 0 < φ := by linarith
    have hpi2 : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 2
    refine (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans ?_
    rw [show ((3141593 / 1000000 : ℝ) * φ / 1024) ^ 2 / (2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2) *
        ((1024 / Real.pi) * (716 / 1000 : ℝ)) ^ 2 =
        ((3141593 / 1000000 : ℝ) * (716 / 1000 : ℝ)) ^ 2 / (2 * (3141591 / 1000000 : ℝ) ^ 2 * Real.pi ^ 2) by
      field_simp [hφ_pos.ne', Real.pi_pos.ne']]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 *
      Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) by positivity)
  calc _ ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
        ((1024 / Real.pi) * ((716 / 1000 : ℝ) / (φ ^ 2 - 1 / 4))) ^ 2 := h1
    _ = (Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
          ((1024 / Real.pi) * (716 / 1000 : ℝ)) ^ 2) *
        (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 / (φ ^ 2 - 1 / 4) ^ 2) := by
          simp only [mul_pow, div_pow]; ring
    _ ≤ (26 / 1000 : ℝ) * (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 / (φ ^ 2 - 1 / 4) ^ 2) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = _ := by ring

/-- Far-medium 2-mode pointwise bound (`64 ≤ φ ≤ 512`, `M ≥ 204`). -/
theorem sinePhaseAmplitude_far2_bound (M : ℕ) (hM : 204 ≤ M) (β : ℝ) (a : ℕ) (φ : ℝ)
    (hlo : 64 ≤ φ) (hhi : φ ≤ 512)
    (hφ : φ = phiR (2 ^ M) ((2 ^ M : ℕ) * β) a ∨ φ = phiL (2 ^ M) ((2 ^ M : ℕ) * β) a) :
    Complex.normSq (sinePhaseAmplitude M β a) ≤
      (55 / 100 : ℝ) * Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 / (φ - 1 / 2) ^ 4 := by
  set N := (2 ^ M : ℕ)
  have hNbig : (2 ^ 204 : ℝ) ≤ (N : ℝ) := by
    have : 2 ^ 204 ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by linarith [show (0 : ℝ) < 2 ^ 204 by positivity]
  rw [sinePhaseAmplitude_closed_form M hM β a φ (by linarith) hhi hφ]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hca := cos_alpha2_bounds
  have hsa := sin_alpha2_bounds
  have hm_pos : 0 < φ - 1 / 2 := by linarith
  have hsm1 : 2 * ((φ - 1 / 2) / 1024) ≤ Real.sin (Real.pi * (φ - 1 / 2) / 1024) := by
    rw [show Real.pi * (φ - 1 / 2) / 1024 = Real.pi * ((φ - 1 / 2) / 1024) by ring]
    exact sin_jordan ((φ - 1 / 2) / 1024) (by linarith) (by linarith)
  have hsp1 : 2 * ((φ - 1 / 2) / 1024) ≤ Real.sin (Real.pi * (φ + 1 / 2) / 1024) := by
    by_cases h512 : φ + 1 / 2 ≤ 512
    · have hj := sin_jordan ((φ + 1 / 2) / 1024) (by linarith) (by linarith)
      rw [show Real.pi * ((φ + 1 / 2) / 1024) = Real.pi * (φ + 1 / 2) / 1024 by ring] at hj; linarith
    · rw [show Real.pi * (φ + 1 / 2) / 1024 = Real.pi - Real.pi * ((1023.5 - φ) / 1024) by ring, Real.sin_pi_sub]
      have hj := sin_jordan ((1023.5 - φ) / 1024) (by linarith) (by linarith); linarith
  have hsm3 : 2 * (98 / 100 : ℝ) * ((φ - 1 / 2) / 1024) ≤ Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by
    have hj := sin_jordan ((φ - 3 / 2) / 1024) (by linarith) (by linarith)
    rw [show Real.pi * ((φ - 3 / 2) / 1024) = Real.pi * (φ - 3 / 2) / 1024 by ring] at hj; linarith
  have hsp3 : 2 * (98 / 100 : ℝ) * ((φ - 1 / 2) / 1024) ≤ Real.sin (Real.pi * (φ + 3 / 2) / 1024) := by
    by_cases h512 : φ + 3 / 2 ≤ 512
    · have hj := sin_jordan ((φ + 3 / 2) / 1024) (by linarith) (by linarith)
      rw [show Real.pi * ((φ + 3 / 2) / 1024) = Real.pi * (φ + 3 / 2) / 1024 by ring] at hj; linarith
    · rw [show Real.pi * (φ + 3 / 2) / 1024 = Real.pi - Real.pi * ((1022.5 - φ) / 1024) by ring, Real.sin_pi_sub]
      have hj := sin_jordan ((1022.5 - φ) / 1024) (by linarith) (by linarith); linarith
  set T1 : ℝ := Real.cos alpha2 * Real.sin (Real.pi / 1024) /
    (Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024))
  set T3 : ℝ := Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) /
    (Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024))
  have hT1_nn : 0 ≤ T1 := div_nonneg
    (mul_nonneg (by linarith [hca.1]) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])))
    (mul_nonneg (by linarith) (by linarith))
  have hT3_nn : 0 ≤ T3 := div_nonneg
    (mul_nonneg (by linarith [hsa.1]) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])))
    (mul_nonneg (by linarith) (by linarith))
  have hT1_ub : T1 ≤ (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2 := by
    have hnum : Real.cos alpha2 * Real.sin (Real.pi / 1024) ≤ Real.pi / 1024 := by
      have h1 := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 1024)
      have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos] : Real.pi / 1024 ≤ Real.pi)
      nlinarith [hca.1, hca.2]
    have hden : 4 * ((φ - 1 / 2) / 1024) ^ 2 ≤
        Real.sin (Real.pi * (φ + 1 / 2) / 1024) * Real.sin (Real.pi * (φ - 1 / 2) / 1024) := by
      have := mul_le_mul hsp1 hsm1 (by positivity) (by linarith); linarith
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show Real.pi / 1024 / (4 * ((φ - 1 / 2) / 1024) ^ 2) = (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2 by
      field_simp [hm_pos.ne']]
  have hT3_ub : T3 ≤ (32 / 100 : ℝ) * (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2 := by
    have hnum : Real.sin alpha2 * Real.sin (3 * Real.pi / 1024) ≤ (3 / 10 : ℝ) * (Real.pi / 1024) := by
      have h1 := Real.sin_le (by positivity : (0 : ℝ) ≤ 3 * Real.pi / 1024)
      have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos] : 3 * Real.pi / 1024 ≤ Real.pi)
      nlinarith [hsa.1, hsa.2]
    have hden : 4 * (98 / 100 : ℝ) ^ 2 * ((φ - 1 / 2) / 1024) ^ 2 ≤
        Real.sin (Real.pi * (φ + 3 / 2) / 1024) * Real.sin (Real.pi * (φ - 3 / 2) / 1024) := by
      have := mul_le_mul hsp3 hsm3 (by positivity) (by linarith); linarith
    refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
    rw [show (3 / 10 : ℝ) * (Real.pi / 1024) / (4 * (98 / 100 : ℝ) ^ 2 * ((φ - 1 / 2) / 1024) ^ 2) =
        ((3 / 10 : ℝ) / (98 / 100 : ℝ) ^ 2) * (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2 by
      field_simp [hm_pos.ne']]
    have : (3 / 10 : ℝ) / (98 / 100 : ℝ) ^ 2 ≤ 32 / 100 := by norm_num
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (sq_nonneg _)
  have hsq_le : (T1 - T3) ^ 2 ≤ ((132 / 100 : ℝ) * (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2) ^ 2 := by
    have habs : |T1 - T3| ≤ (132 / 100 : ℝ) * (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2 := by
      rw [abs_le]; constructor <;> linarith [show (132 / 100 : ℝ) * (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2 =
        (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2 + (32 / 100 : ℝ) * (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2 by ring]
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hNsin : (3141591 / 1000000 : ℝ) * φ ≤ (N : ℝ) * Real.sin (Real.pi * φ / N) := by
    have hu : φ / N ≤ 1 / 2 ^ 20 := by
      rw [div_le_iff₀ hNR]
      have : (2 : ℝ) ^ 20 * 512 ≤ (2 : ℝ) ^ 204 := by norm_num
      nlinarith
    have h := sin_pi_mul_ge_sharp (φ / N) (by positivity) hu
    have hm := mul_le_mul_of_nonneg_left h hNR.le
    rw [show Real.pi * (φ / N) = Real.pi * φ / N by ring] at hm
    calc (3141591 / 1000000 : ℝ) * φ = (N : ℝ) * ((3141591 / 1000000 : ℝ) * (φ / N)) := by field_simp [hNR.ne']
      _ ≤ _ := hm
  have hnum2 : Real.sin (Real.pi * φ / 1024) ^ 2 ≤ ((3141593 / 1000000 : ℝ) * φ / 1024) ^ 2 := by
    have h0 : 0 ≤ Real.sin (Real.pi * φ / 1024) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    exact pow_le_pow_left₀ h0 ((Real.sin_le (by positivity)).trans (by nlinarith)) 2
  have houter : Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
      ((132 / 100 : ℝ) * (1024 * Real.pi / 4)) ^ 2 ≤ 55 / 100 := by
    have hbot : 2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hNsin 2
      linarith [show ((N : ℝ) * Real.sin (Real.pi * φ / N)) ^ 2 = (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2 by ring]
    have hdiv := div_le_div₀ (by positivity) hnum2 (by positivity) hbot
    have hφ_pos : 0 < φ := by linarith
    have hpi2 : Real.pi ^ 2 ≤ (3141593 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
    refine (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans ?_
    rw [show ((3141593 / 1000000 : ℝ) * φ / 1024) ^ 2 / (2 * ((3141591 / 1000000 : ℝ) * φ) ^ 2) *
        ((132 / 100 : ℝ) * (1024 * Real.pi / 4)) ^ 2 =
        (3141593 / 1000000 : ℝ) ^ 2 * (132 / 100 : ℝ) ^ 2 * Real.pi ^ 2 / (32 * (3141591 / 1000000 : ℝ) ^ 2) by
      field_simp [hφ_pos.ne']; ring]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 *
      Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) by positivity)
  calc _ ≤ Real.cos (Real.pi * (N : ℝ) * β) ^ 2 * Real.sin (Real.pi * φ / 1024) ^ 2 /
        (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
        ((132 / 100 : ℝ) * (1024 * Real.pi / 4) / (φ - 1 / 2) ^ 2) ^ 2 := h1
    _ = (Real.sin (Real.pi * φ / 1024) ^ 2 / (2 * (N : ℝ) ^ 2 * Real.sin (Real.pi * φ / N) ^ 2) *
          ((132 / 100 : ℝ) * (1024 * Real.pi / 4)) ^ 2) *
        (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 / (φ - 1 / 2) ^ 4) := by
          rw [div_pow, show ((φ - 1 / 2) ^ 2) ^ 2 = (φ - 1 / 2) ^ 4 by ring]; ring
    _ ≤ (55 / 100 : ℝ) * (Real.cos (Real.pi * (N : ℝ) * β) ^ 2 / (φ - 1 / 2) ^ 4) :=
        mul_le_mul_of_nonneg_right houter (by positivity)
    _ = _ := by ring

/-! ### Part 4: Summing small & medium tails -/

theorem sum_range_inv_fourth (R : ℝ) (hR : 1 < R) (M : ℕ) :
    ∑ k ∈ range M, 1 / (R + k) ^ 4 ≤ 1 / (3 * (R - 1) ^ 3) - 1 / (3 * (R - 1 + M) ^ 3) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hx : 1 < R + M := by linarith
    have hstep : 1 / (R + M) ^ 4 ≤
        1 / (3 * (R - 1 + M) ^ 3) - 1 / (3 * (R - 1 + ((M + 1 : ℕ) : ℝ)) ^ 3) := by
      set x := R + M
      have hx1 : 0 < x - 1 := by linarith
      have hx0 : 0 < x := by linarith
      have hre : R - 1 + ((M + 1 : ℕ) : ℝ) = x := by push_cast; dsimp [x]; ring
      have hre2 : R - 1 + M = x - 1 := by dsimp [x]; ring
      rw [hre, hre2, div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : (1 * (3 * x ^ 3) - 3 * (x - 1) ^ 3 * 1) * x ^ 4 -
          1 * (3 * (x - 1) ^ 3 * (3 * x ^ 3)) = 3 * x ^ 3 * (6 * x ^ 2 - 8 * x + 3) := by ring
      have hq : 0 < 6 * x ^ 2 - 8 * x + 3 := by nlinarith [sq_nonneg (x - 2 / 3)]
      have hpos : 0 < 3 * x ^ 3 * (6 * x ^ 2 - 8 * x + 3) := mul_pos (by positivity) hq
      linarith
    linarith

theorem sum_inv_fourth_ge (S : Finset ℕ) (φ : ℕ → ℝ) (R : ℝ) (hR : 3 / 2 < R)
    (hφ : ∀ a ∈ S, R ≤ φ a)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, |φ a - φ b| < 1 → a = b) :
    ∑ a ∈ S, 1 / (φ a - 1 / 2) ^ 4 ≤ 1 / (3 * (R - 3 / 2) ^ 3) := by
  set g : ℕ → ℕ := fun a => ⌊φ a - R⌋₊
  have hinj : Set.InjOn g S := by
    intro a ha b hb hab
    have h1 := Nat.floor_le (sub_nonneg.mpr (hφ a ha))
    have h2 := Nat.lt_floor_add_one (φ a - R)
    have h3 := Nat.floor_le (sub_nonneg.mpr (hφ b hb))
    have h4 := Nat.lt_floor_add_one (φ b - R)
    dsimp only [g] at hab; rw [hab] at h1 h2
    exact hsep a ha b hb (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h1 : ∑ a ∈ S, 1 / (φ a - 1 / 2) ^ 4 ≤ ∑ a ∈ S, 1 / ((R - 1 / 2) + g a) ^ 4 := by
    apply Finset.sum_le_sum; intro a ha
    have hfl : (g a : ℝ) ≤ φ a - R := Nat.floor_le (sub_nonneg.mpr (hφ a ha))
    have h0 : 0 < (R - 1 / 2) + g a := by linarith [Nat.cast_nonneg (α := ℝ) (g a)]
    exact one_div_le_one_div_of_le (pow_pos h0 4) (pow_le_pow_left₀ h0.le (by linarith) 4)
  have h2 : ∑ a ∈ S, 1 / ((R - 1 / 2) + g a) ^ 4 = ∑ k ∈ S.image g, 1 / ((R - 1 / 2) + k) ^ 4 := by
    rw [Finset.sum_image hinj]
  have h3 : ∑ k ∈ S.image g, 1 / ((R - 1 / 2) + k) ^ 4 ≤
      ∑ k ∈ range (S.sup g + 1), 1 / ((R - 1 / 2) + k) ^ 4 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup ha))
    · intro k _ _; positivity
  have h4 := sum_range_inv_fourth (R - 1 / 2) (by linarith) (S.sup g + 1)
  have h5 : 0 ≤ 1 / (3 * (R - 1 / 2 - 1 + ((S.sup g + 1 : ℕ) : ℝ)) ^ 3) := by
    have : (0 : ℝ) ≤ ((S.sup g + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have : 0 < R - 1 / 2 - 1 + ((S.sup g + 1 : ℕ) : ℝ) := by linarith
    positivity
  have hre : R - 1 / 2 - 1 = R - 3 / 2 := by ring
  rw [hre] at h4 h5
  linarith

theorem inv_sq_quarter_tele_key (a : ℝ) (ha : 0 < a) :
    1 / (3 * a ^ 3) - (1 / (a * (a + 1)) ^ 2 + 1 / (3 * (a + 1) ^ 3)) =
      1 / (3 * a ^ 3 * (a + 1) ^ 3) := by
  have hb : 0 < a + 1 := by linarith
  have h1 : (a * (a + 1)) ^ 2 ≠ 0 := by positivity
  have h2 : 3 * (a + 1) ^ 3 ≠ 0 := by positivity
  have h3 : 3 * a ^ 3 ≠ 0 := by positivity
  have h4 : 3 * a ^ 3 * (a + 1) ^ 3 ≠ 0 := by positivity
  rw [div_add_div _ _ h1 h2, div_sub_div _ _ h3 (mul_ne_zero h1 h2), div_eq_div_iff (mul_ne_zero h3 (mul_ne_zero h1 h2)) h4]
  ring

theorem inv_sq_quarter_tele (x : ℝ) (hx : 1 / 2 < x) :
    1 / (x ^ 2 - 1 / 4) ^ 2 + 1 / (3 * (x + 1 / 2) ^ 3) ≤ 1 / (3 * (x - 1 / 2) ^ 3) := by
  have ha : 0 < x - 1 / 2 := by linarith
  have e : x ^ 2 - 1 / 4 = (x - 1 / 2) * (x - 1 / 2 + 1) := by ring
  have e2 : x + 1 / 2 = x - 1 / 2 + 1 := by ring
  have hd := inv_sq_quarter_tele_key (x - 1 / 2) ha
  have hp : 0 ≤ 1 / (3 * (x - 1 / 2) ^ 3 * (x - 1 / 2 + 1) ^ 3) := by
    have : 0 < x - 1 / 2 + 1 := by linarith
    positivity
  rw [e, e2]; linarith

theorem sum_range_quarter_tele (R : ℝ) (hR : 1 / 2 < R) (K : ℕ) :
    ∑ k ∈ range K, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 + 1 / (3 * (R - 1 / 2 + K) ^ 3) ≤
      1 / (3 * (R - 1 / 2) ^ 3) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := inv_sq_quarter_tele (R + n) (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have e1 : R + (n : ℝ) + 1 / 2 = R - 1 / 2 + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have e2 : R + (n : ℝ) - 1 / 2 = R - 1 / 2 + (n : ℝ) := by ring
    rw [e1, e2] at h
    linarith

theorem sum_small_tail (S : Finset ℕ) (φ : ℕ → ℝ) (R : ℝ) (K : ℕ)
    (hR : 1 < R)
    (hφ : ∀ a ∈ S, R ≤ φ a ∧ φ a < R + K)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, |φ a - φ b| < 1 → a = b) :
    ∑ a ∈ S, 1 / (φ a ^ 2 - 1 / 4) ^ 2 ≤ ∑ k ∈ range K, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 := by
  set g : ℕ → ℕ := fun a => ⌊φ a - R⌋₊
  have hinj : Set.InjOn g S := by
    intro a ha b hb hab
    have h1 := Nat.floor_le (sub_nonneg.mpr (hφ a ha).1)
    have h2 := Nat.lt_floor_add_one (φ a - R)
    have h3 := Nat.floor_le (sub_nonneg.mpr (hφ b hb).1)
    have h4 := Nat.lt_floor_add_one (φ b - R)
    dsimp only [g] at hab; rw [hab] at h1 h2
    exact hsep a ha b hb (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h1 : ∑ a ∈ S, 1 / (φ a ^ 2 - 1 / 4) ^ 2 ≤ ∑ a ∈ S, 1 / ((R + g a) ^ 2 - 1 / 4) ^ 2 := by
    apply Finset.sum_le_sum; intro a ha
    have hfl : (g a : ℝ) ≤ φ a - R := Nat.floor_le (sub_nonneg.mpr (hφ a ha).1)
    have h0 : 0 < R + g a := by linarith [Nat.cast_nonneg (α := ℝ) (g a)]
    have hpos : 0 < (R + g a) ^ 2 - 1 / 4 := by nlinarith
    have hle : (R + g a) ^ 2 - 1 / 4 ≤ φ a ^ 2 - 1 / 4 := by nlinarith
    exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hle 2)
  have h2 : ∑ a ∈ S, 1 / ((R + g a) ^ 2 - 1 / 4) ^ 2 =
      ∑ k ∈ S.image g, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 := by rw [Finset.sum_image hinj]
  have h3 : ∑ k ∈ S.image g, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 ≤
      ∑ k ∈ range K, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      rw [mem_range]
      exact Nat.floor_lt (sub_nonneg.mpr (hφ a ha).1) |>.mpr (by linarith [(hφ a ha).2])
    · intro k _ _; positivity
  linarith

theorem inv_sq_quarter_anti {R x : ℝ} (hR : 1 < R) (hx : R ≤ x) :
    1 / (x ^ 2 - 1 / 4) ^ 2 ≤ 1 / (R ^ 2 - 1 / 4) ^ 2 := by
  have h0 : 0 < R ^ 2 - 1 / 4 := by nlinarith
  have h1 : R ^ 2 - 1 / 4 ≤ x ^ 2 - 1 / 4 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le h1 2)

theorem sum_le_single_bound (S : Finset ℕ) (g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcard : ∀ a ∈ S, ∀ b ∈ S, a = b) (hg : ∀ a ∈ S, g a ≤ B) : ∑ a ∈ S, g a ≤ B := by
  rcases S.eq_empty_or_nonempty with h | ⟨a0, ha0⟩
  · simp [h, hB]
  · have hS : S = {a0} := by
      ext b; constructor
      · intro hb; rw [Finset.mem_singleton]; exact hcard b hb a0 ha0
      · intro hb; rw [Finset.mem_singleton] at hb; rw [hb]; exact ha0
    rw [hS, Finset.sum_singleton]; exact hg a0 (hS ▸ Finset.mem_singleton_self a0)

/-! ### Part 4b: Exact grid sum & 2-mode circular mass bound -/

theorem sum_small_exact (S : Finset ℕ) (φ g : ℕ → ℝ) (R : ℝ) (K : ℕ) (f : ℝ → ℝ)
    (hφ : ∀ a ∈ S, R ≤ φ a ∧ φ a < R + K)
    (hgrid : ∀ a ∈ S, ∃ z : ℤ, φ a - R = (z : ℝ))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, |φ a - φ b| < 1 → a = b)
    (hf0 : ∀ k ∈ range K, 0 ≤ f (R + k))
    (hg : ∀ a ∈ S, g a ≤ f (φ a)) :
    ∑ a ∈ S, g a ≤ ∑ k ∈ range K, f (R + k) := by
  set idx : ℕ → ℕ := fun a => ⌊φ a - R⌋₊
  have hEq : ∀ a ∈ S, φ a = R + (idx a : ℝ) := by
    intro a ha
    obtain ⟨z, hz⟩ := hgrid a ha
    have hz0 : (0 : ℤ) ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) := by linarith [(hφ a ha).1]
      exact_mod_cast this
    have hfl : idx a = z.toNat := by
      dsimp only [idx]; rw [hz]
      have hz' : (z : ℝ) = ((z.toNat : ℕ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz0).symm
      rw [hz', Nat.floor_natCast]
    have hcast : ((idx a : ℕ) : ℝ) = (z : ℝ) := by rw [hfl]; exact_mod_cast Int.toNat_of_nonneg hz0
    linarith
  have hinj : Set.InjOn idx S := by
    intro a ha b hb hab
    have h1 := hEq a ha; have h2 := hEq b hb
    rw [hab] at h1
    exact hsep a ha b hb (by rw [h1, h2, sub_self, abs_zero]; norm_num)
  have h1 : ∑ a ∈ S, g a ≤ ∑ a ∈ S, f (R + (idx a : ℝ)) :=
    Finset.sum_le_sum (fun a ha => by rw [← hEq a ha]; exact hg a ha)
  have h2 : ∑ a ∈ S, f (R + (idx a : ℝ)) = ∑ k ∈ S.image idx, f (R + k) :=
    (Finset.sum_image (f := fun k : ℕ => f (R + (k : ℝ))) hinj).symm
  have h3 : ∑ k ∈ S.image idx, f (R + k) ≤ ∑ k ∈ range K, f (R + k) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      rw [mem_range]
      exact (Nat.floor_lt (sub_nonneg.mpr (hφ a ha).1)).mpr (by linarith [(hφ a ha).2])
    · intro k hk _; exact hf0 k hk
  linarith

/-- Master two-sided circular mass lower bound for the 2-mode `α = π/32` window (`M ≥ 204`).
Splits out the single leading bin (`φ = R1` on the right, `φ = R2` on the left) so both `rad = 1`
(pole-free edge at `2 - t`) and `rad = 2` (`3 ± t`) share one unified theorem. -/
theorem sine_circular_mass_two_2mode (M : ℕ) (hM : 204 ≤ M) (β : ℝ)
    (m1 m2 : ℕ) (K1 K2 : ℕ) (E1 E2 : ℝ)
    (hR1_lo : 3 / 2 ≤ (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)))
    (hR2_lo : 3 / 2 ≤ (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)))
    (hK1 : 1 ≤ K1) (hK2 : 1 ≤ K2)
    (hR1_hi : (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) + K1 ≤ 17)
    (hR2_hi : (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) + K2 ≤ 17)
    (hM1 : 16 ≤ (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) + K1)
    (hM2 : 16 ≤ (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) + K2)
    (hE1_nn : 0 ≤ E1) (hE2_nn : 0 ≤ E2)
    (hE1 : ∀ a ∈ range (2 ^ M), phiR (2 ^ M) (((2 ^ M : ℕ) : ℝ) * β) a =
        (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) →
        Complex.normSq (sinePhaseAmplitude M β a) ≤ E1)
    (hE2 : ∀ a ∈ range (2 ^ M), phiL (2 ^ M) (((2 ^ M : ℕ) : ℝ) * β) a =
        (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β)) →
        Complex.normSq (sinePhaseAmplitude M β a) ≤ E2) :
    let R1 := (m1 : ℝ) - (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β))
    let R2 := (m2 : ℝ) + (((2 ^ M : ℕ) : ℝ) * β - round (((2 ^ M : ℕ) : ℝ) * β))
    1 - (E1 + E2 + Real.cos (Real.pi * ((2 ^ M : ℕ) : ℝ) * β) ^ 2 *
        ((50662 / 1000000 : ℝ) *
          ((∑ k ∈ range (K1 - 1), g2Hi (R1 + 1 + k) ^ 2) +
           (∑ k ∈ range (K2 - 1), g2Hi (R2 + 1 + k) ^ 2)) +
          64 / 10000000) + 49 / 10000000) ≤
      ∑ a ∈ range (2 ^ M),
        if phiR (2 ^ M) ((2 ^ M : ℕ) * β) a < R1 ∨ phiL (2 ^ M) ((2 ^ M : ℕ) * β) a < R2
        then Complex.normSq (sinePhaseAmplitude M β a) else 0 := by
  classical
  dsimp only
  set N := 2 ^ M
  set c := ((N : ℕ) : ℝ) * β
  set r0 : ℤ := round c
  set σ : ℝ := c - (r0 : ℝ)
  set R1 : ℝ := (m1 : ℝ) - σ
  set R2 : ℝ := (m2 : ℝ) + σ
  set cs := Real.cos (Real.pi * (N : ℝ) * β) ^ 2
  have hcs0 : 0 ≤ cs := sq_nonneg _
  have hM10 : 10 ≤ M := by omega
  have hgridR : ∀ a : ℕ, ∃ z : ℤ, phiR N c a - R1 = (z : ℝ) := by
    intro a; unfold phiR; dsimp only [R1, σ]
    split_ifs
    · exact ⟨(a : ℤ) - r0 - (m1 : ℤ), by push_cast; ring⟩
    · exact ⟨(N : ℤ) + (a : ℤ) - r0 - (m1 : ℤ), by push_cast; ring⟩
  have hgridL : ∀ a : ℕ, ∃ z : ℤ, phiL N c a - R2 = (z : ℝ) := by
    intro a; unfold phiL; dsimp only [R2, σ]
    split_ifs
    · exact ⟨r0 - (a : ℤ) - (m2 : ℤ), by push_cast; ring⟩
    · exact ⟨(N : ℤ) + r0 - (a : ℤ) - (m2 : ℤ), by push_cast; ring⟩
  let RSs := (range N).filter (fun a => R1 ≤ phiR N c a ∧ phiR N c a < R1 + K1)
  let RSm := (range N).filter (fun a => R1 + K1 ≤ phiR N c a ∧ phiR N c a ≤ 512)
  let LSs := (range N).filter (fun a => R2 ≤ phiL N c a ∧ phiL N c a < R2 + K2)
  let LSm := (range N).filter (fun a => R2 + K2 ≤ phiL N c a ∧ phiL N c a ≤ 512)
  have hRSs : ∑ a ∈ RSs, Complex.normSq (sinePhaseAmplitude M β a) ≤
      E1 + (50662 / 1000000 : ℝ) * cs * ∑ k ∈ range (K1 - 1), g2Hi (R1 + 1 + k) ^ 2 := by
    let S0 := RSs.filter (fun a => phiR N c a < R1 + 1)
    let S1 := RSs.filter (fun a => ¬ phiR N c a < R1 + 1)
    have hsplit := (Finset.sum_filter_add_sum_filter_not RSs (fun a => phiR N c a < R1 + 1)
      (fun a => Complex.normSq (sinePhaseAmplitude M β a))).symm
    have hb0 : ∑ a ∈ S0, Complex.normSq (sinePhaseAmplitude M β a) ≤ E1 := by
      apply sum_le_single_bound S0 _ E1 hE1_nn
      · intro a ha b hb
        have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
        have ha'' := Finset.mem_filter.mp ha'.1; have hb'' := Finset.mem_filter.mp hb'.1
        exact phiR_sep N c a b (mem_range.mp ha''.1) (mem_range.mp hb''.1)
          (abs_lt.mpr ⟨by linarith [ha''.2.1, hb'.2], by linarith [hb''.2.1, ha'.2]⟩)
      · intro a ha
        have ha' := Finset.mem_filter.mp ha
        have ha'' := Finset.mem_filter.mp ha'.1
        obtain ⟨z, hz⟩ := hgridR a
        have hz0 : (0 : ℤ) ≤ z := by
          have : (0 : ℝ) ≤ (z : ℝ) := by linarith [ha''.2.1]
          exact_mod_cast this
        have hz1 : z < 1 := by
          have : (z : ℝ) < 1 := by linarith [ha'.2]
          exact_mod_cast this
        have hzeq : z = 0 := by omega
        have hph : phiR N c a = R1 := by rw [hzeq, Int.cast_zero] at hz; linarith
        exact hE1 a ha''.1 hph
    have hb1 : ∑ a ∈ S1, Complex.normSq (sinePhaseAmplitude M β a) ≤
        (50662 / 1000000 : ℝ) * cs * ∑ k ∈ range (K1 - 1), g2Hi (R1 + 1 + k) ^ 2 := by
      have hsum := sum_small_exact S1 (phiR N c) (fun a => Complex.normSq (sinePhaseAmplitude M β a))
        (R1 + 1) (K1 - 1) (fun x => (50662 / 1000000 : ℝ) * cs * g2Hi x ^ 2)
        (fun a ha => by
          have ha' := Finset.mem_filter.mp ha; have ha'' := Finset.mem_filter.mp ha'.1
          refine ⟨not_lt.mp ha'.2, ?_⟩
          rw [Nat.cast_sub hK1]; push_cast; linarith [ha''.2.2])
        (fun a _ => by obtain ⟨z, hz⟩ := hgridR a; exact ⟨z - 1, by push_cast; linarith⟩)
        (fun a ha b hb => phiR_sep N c a b (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
          (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1))
        (fun k _ => by positivity)
        (fun a ha => by
          have ha' := Finset.mem_filter.mp ha; have ha'' := Finset.mem_filter.mp ha'.1
          have hge : R1 + 1 ≤ phiR N c a := not_lt.mp ha'.2
          exact sinePhaseAmplitude_small2_bound M hM β a (phiR N c a) (by linarith) (by linarith [ha''.2.2]) (Or.inl rfl))
      rw [← Finset.mul_sum] at hsum; exact hsum
    linarith
  have hLSs : ∑ a ∈ LSs, Complex.normSq (sinePhaseAmplitude M β a) ≤
      E2 + (50662 / 1000000 : ℝ) * cs * ∑ k ∈ range (K2 - 1), g2Hi (R2 + 1 + k) ^ 2 := by
    let S0 := LSs.filter (fun a => phiL N c a < R2 + 1)
    let S1 := LSs.filter (fun a => ¬ phiL N c a < R2 + 1)
    have hsplit := (Finset.sum_filter_add_sum_filter_not LSs (fun a => phiL N c a < R2 + 1)
      (fun a => Complex.normSq (sinePhaseAmplitude M β a))).symm
    have hb0 : ∑ a ∈ S0, Complex.normSq (sinePhaseAmplitude M β a) ≤ E2 := by
      apply sum_le_single_bound S0 _ E2 hE2_nn
      · intro a ha b hb
        have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
        have ha'' := Finset.mem_filter.mp ha'.1; have hb'' := Finset.mem_filter.mp hb'.1
        exact phiL_sep N c a b (mem_range.mp ha''.1) (mem_range.mp hb''.1)
          (abs_lt.mpr ⟨by linarith [ha''.2.1, hb'.2], by linarith [hb''.2.1, ha'.2]⟩)
      · intro a ha
        have ha' := Finset.mem_filter.mp ha
        have ha'' := Finset.mem_filter.mp ha'.1
        obtain ⟨z, hz⟩ := hgridL a
        have hz0 : (0 : ℤ) ≤ z := by
          have : (0 : ℝ) ≤ (z : ℝ) := by linarith [ha''.2.1]
          exact_mod_cast this
        have hz1 : z < 1 := by
          have : (z : ℝ) < 1 := by linarith [ha'.2]
          exact_mod_cast this
        have hzeq : z = 0 := by omega
        have hph : phiL N c a = R2 := by rw [hzeq, Int.cast_zero] at hz; linarith
        exact hE2 a ha''.1 hph
    have hb1 : ∑ a ∈ S1, Complex.normSq (sinePhaseAmplitude M β a) ≤
        (50662 / 1000000 : ℝ) * cs * ∑ k ∈ range (K2 - 1), g2Hi (R2 + 1 + k) ^ 2 := by
      have hsum := sum_small_exact S1 (phiL N c) (fun a => Complex.normSq (sinePhaseAmplitude M β a))
        (R2 + 1) (K2 - 1) (fun x => (50662 / 1000000 : ℝ) * cs * g2Hi x ^ 2)
        (fun a ha => by
          have ha' := Finset.mem_filter.mp ha; have ha'' := Finset.mem_filter.mp ha'.1
          refine ⟨not_lt.mp ha'.2, ?_⟩
          rw [Nat.cast_sub hK2]; push_cast; linarith [ha''.2.2])
        (fun a _ => by obtain ⟨z, hz⟩ := hgridL a; exact ⟨z - 1, by push_cast; linarith⟩)
        (fun a ha b hb => phiL_sep N c a b (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
          (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1))
        (fun k _ => by positivity)
        (fun a ha => by
          have ha' := Finset.mem_filter.mp ha; have ha'' := Finset.mem_filter.mp ha'.1
          have hge : R2 + 1 ≤ phiL N c a := not_lt.mp ha'.2
          exact sinePhaseAmplitude_small2_bound M hM β a (phiL N c a) (by linarith) (by linarith [ha''.2.2]) (Or.inr rfl))
      rw [← Finset.mul_sum] at hsum; exact hsum
    linarith
  have hRSm : ∑ a ∈ RSm, Complex.normSq (sinePhaseAmplitude M β a) ≤ (32 / 10000000 : ℝ) * cs := by
    let RSa := RSm.filter (fun a => phiR N c a ≤ 64)
    let RSb := RSm.filter (fun a => ¬ phiR N c a ≤ 64)
    have hsplit := Finset.sum_filter_add_sum_filter_not RSm (fun a => phiR N c a ≤ 64)
      (fun a => Complex.normSq (sinePhaseAmplitude M β a))
    have hA : ∑ a ∈ RSa, Complex.normSq (sinePhaseAmplitude M β a) ≤ (26 / 1000 : ℝ) * cs * (1 / (3 * (16 - 1 / 2 : ℝ) ^ 3)) := by
      have hpt : ∀ a ∈ RSa, Complex.normSq (sinePhaseAmplitude M β a) ≤
          ((26 / 1000 : ℝ) * cs) * (1 / (phiR N c a ^ 2 - 1 / 4) ^ 2) := by
        intro a ha
        have h64 := (Finset.mem_filter.mp ha).2
        have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h := sinePhaseAmplitude_med2_bound M hM β a (phiR N c a) (by linarith [hd.1]) h64 (Or.inl rfl)
        linarith [show ((26 / 1000 : ℝ) * cs) * (1 / (phiR N c a ^ 2 - 1 / 4) ^ 2) =
          (26 / 1000 : ℝ) * cs / (phiR N c a ^ 2 - 1 / 4) ^ 2 by ring]
      have hsum := sum_small_tail RSa (phiR N c) 16 49 (by norm_num)
        (fun a ha => ⟨by linarith [(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1],
          by have := (Finset.mem_filter.mp ha).2; push_cast; linarith⟩)
        (fun a ha b hb => phiR_sep N c a b (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
          (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1))
      have htele := sum_range_quarter_tele 16 (by norm_num) 49
      have hpos : 0 ≤ 1 / (3 * ((16 : ℝ) - 1 / 2 + ((49 : ℕ) : ℝ)) ^ 3) := by positivity
      have hsum2 : ∑ a ∈ RSa, 1 / (phiR N c a ^ 2 - 1 / 4) ^ 2 ≤ 1 / (3 * (16 - 1 / 2 : ℝ) ^ 3) := by linarith
      calc _ ≤ ((26 / 1000 : ℝ) * cs) * ∑ a ∈ RSa, 1 / (phiR N c a ^ 2 - 1 / 4) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum2 (by positivity)
    have hB : ∑ a ∈ RSb, Complex.normSq (sinePhaseAmplitude M β a) ≤ (55 / 100 : ℝ) * cs * (1 / (3 * (64 - 3 / 2 : ℝ) ^ 3)) := by
      have hpt : ∀ a ∈ RSb, Complex.normSq (sinePhaseAmplitude M β a) ≤
          ((55 / 100 : ℝ) * cs) * (1 / (phiR N c a - 1 / 2) ^ 4) := by
        intro a ha
        have hgt : 64 < phiR N c a := lt_of_not_ge (Finset.mem_filter.mp ha).2
        have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h := sinePhaseAmplitude_far2_bound M hM β a (phiR N c a) hgt.le hd.2 (Or.inl rfl)
        linarith [show ((55 / 100 : ℝ) * cs) * (1 / (phiR N c a - 1 / 2) ^ 4) =
          (55 / 100 : ℝ) * cs / (phiR N c a - 1 / 2) ^ 4 by ring]
      have hsum := sum_inv_fourth_ge RSb (phiR N c) 64 (by norm_num)
        (fun a ha => by have := (Finset.mem_filter.mp ha).2; push_neg at this; linarith)
        (fun a ha b hb => phiR_sep N c a b (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
          (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1))
      calc _ ≤ ((55 / 100 : ℝ) * cs) * ∑ a ∈ RSb, 1 / (phiR N c a - 1 / 2) ^ 4 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hc : (26 / 1000 : ℝ) * (1 / (3 * (16 - 1 / 2 : ℝ) ^ 3)) + (55 / 100 : ℝ) * (1 / (3 * (64 - 3 / 2 : ℝ) ^ 3)) ≤ 32 / 10000000 := by
      norm_num
    rw [← hsplit]; nlinarith
  have hLSm : ∑ a ∈ LSm, Complex.normSq (sinePhaseAmplitude M β a) ≤ (32 / 10000000 : ℝ) * cs := by
    let LSa := LSm.filter (fun a => phiL N c a ≤ 64)
    let LSb := LSm.filter (fun a => ¬ phiL N c a ≤ 64)
    have hsplit := Finset.sum_filter_add_sum_filter_not LSm (fun a => phiL N c a ≤ 64)
      (fun a => Complex.normSq (sinePhaseAmplitude M β a))
    have hA : ∑ a ∈ LSa, Complex.normSq (sinePhaseAmplitude M β a) ≤ (26 / 1000 : ℝ) * cs * (1 / (3 * (16 - 1 / 2 : ℝ) ^ 3)) := by
      have hpt : ∀ a ∈ LSa, Complex.normSq (sinePhaseAmplitude M β a) ≤
          ((26 / 1000 : ℝ) * cs) * (1 / (phiL N c a ^ 2 - 1 / 4) ^ 2) := by
        intro a ha
        have h64 := (Finset.mem_filter.mp ha).2
        have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h := sinePhaseAmplitude_med2_bound M hM β a (phiL N c a) (by linarith [hd.1]) h64 (Or.inr rfl)
        linarith [show ((26 / 1000 : ℝ) * cs) * (1 / (phiL N c a ^ 2 - 1 / 4) ^ 2) =
          (26 / 1000 : ℝ) * cs / (phiL N c a ^ 2 - 1 / 4) ^ 2 by ring]
      have hsum := sum_small_tail LSa (phiL N c) 16 49 (by norm_num)
        (fun a ha => ⟨by linarith [(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1],
          by have := (Finset.mem_filter.mp ha).2; push_cast; linarith⟩)
        (fun a ha b hb => phiL_sep N c a b (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
          (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1))
      have htele := sum_range_quarter_tele 16 (by norm_num) 49
      have hpos : 0 ≤ 1 / (3 * ((16 : ℝ) - 1 / 2 + ((49 : ℕ) : ℝ)) ^ 3) := by positivity
      have hsum2 : ∑ a ∈ LSa, 1 / (phiL N c a ^ 2 - 1 / 4) ^ 2 ≤ 1 / (3 * (16 - 1 / 2 : ℝ) ^ 3) := by linarith
      calc _ ≤ ((26 / 1000 : ℝ) * cs) * ∑ a ∈ LSa, 1 / (phiL N c a ^ 2 - 1 / 4) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum2 (by positivity)
    have hB : ∑ a ∈ LSb, Complex.normSq (sinePhaseAmplitude M β a) ≤ (55 / 100 : ℝ) * cs * (1 / (3 * (64 - 3 / 2 : ℝ) ^ 3)) := by
      have hpt : ∀ a ∈ LSb, Complex.normSq (sinePhaseAmplitude M β a) ≤
          ((55 / 100 : ℝ) * cs) * (1 / (phiL N c a - 1 / 2) ^ 4) := by
        intro a ha
        have hgt : 64 < phiL N c a := lt_of_not_ge (Finset.mem_filter.mp ha).2
        have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have h := sinePhaseAmplitude_far2_bound M hM β a (phiL N c a) hgt.le hd.2 (Or.inr rfl)
        linarith [show ((55 / 100 : ℝ) * cs) * (1 / (phiL N c a - 1 / 2) ^ 4) =
          (55 / 100 : ℝ) * cs / (phiL N c a - 1 / 2) ^ 4 by ring]
      have hsum := sum_inv_fourth_ge LSb (phiL N c) 64 (by norm_num)
        (fun a ha => by have := (Finset.mem_filter.mp ha).2; push_neg at this; linarith)
        (fun a ha b hb => phiL_sep N c a b (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
          (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1))
      calc _ ≤ ((55 / 100 : ℝ) * cs) * ∑ a ∈ LSb, 1 / (phiL N c a - 1 / 2) ^ 4 := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hc : (26 / 1000 : ℝ) * (1 / (3 * (16 - 1 / 2 : ℝ) ^ 3)) + (55 / 100 : ℝ) * (1 / (3 * (64 - 3 / 2 : ℝ) ^ 3)) ≤ 32 / 10000000 := by
      norm_num
    rw [← hsplit]; nlinarith
  have hfar := sinePhaseAmplitude_far_tail29 M (by omega) β
  have hcov (a : ℕ) :
      (if ¬ (phiR N c a < R1 ∨ phiL N c a < R2) then Complex.normSq (sinePhaseAmplitude M β a) else 0) ≤
      (if R1 ≤ phiR N c a ∧ phiR N c a < R1 + K1 then Complex.normSq (sinePhaseAmplitude M β a) else 0) +
      (if R1 + K1 ≤ phiR N c a ∧ phiR N c a ≤ 512 then Complex.normSq (sinePhaseAmplitude M β a) else 0) +
      (if R2 ≤ phiL N c a ∧ phiL N c a < R2 + K2 then Complex.normSq (sinePhaseAmplitude M β a) else 0) +
      (if R2 + K2 ≤ phiL N c a ∧ phiL N c a ≤ 512 then Complex.normSq (sinePhaseAmplitude M β a) else 0) +
      (if 512 < phiR N c a ∧ 512 < phiL N c a then Complex.normSq (sinePhaseAmplitude M β a) else 0) := by
    have ha0 : 0 ≤ Complex.normSq (sinePhaseAmplitude M β a) := Complex.normSq_nonneg _
    by_cases hb : ¬ (phiR N c a < R1 ∨ phiL N c a < R2)
    · rw [if_pos hb]
      have hr : R1 ≤ phiR N c a := le_of_not_gt (fun h => hb (Or.inl h))
      have hl : R2 ≤ phiL N c a := le_of_not_gt (fun h => hb (Or.inr h))
      by_cases h1 : phiR N c a < R1 + K1
      · rw [if_pos ⟨hr, h1⟩]; split_ifs <;> linarith
      · rw [if_neg (fun h => h1 h.2)]
        by_cases h2 : phiR N c a ≤ 512
        · rw [if_pos ⟨le_of_not_gt h1, h2⟩]; split_ifs <;> linarith
        · rw [if_neg (fun h => h2 h.2)]
          by_cases h3 : phiL N c a < R2 + K2
          · rw [if_pos ⟨hl, h3⟩]; split_ifs <;> linarith
          · rw [if_neg (fun h => h3 h.2)]
            by_cases h4 : phiL N c a ≤ 512
            · rw [if_pos ⟨le_of_not_gt h3, h4⟩]; split_ifs <;> linarith
            · rw [if_neg (fun h => h4 h.2), if_pos ⟨lt_of_not_ge h2, lt_of_not_ge h4⟩]; linarith
    · rw [if_neg hb]; split_ifs <;> linarith
  have hbad : (∑ a ∈ range N,
      if ¬ (phiR N c a < R1 ∨ phiL N c a < R2) then Complex.normSq (sinePhaseAmplitude M β a) else 0) ≤
      E1 + E2 + cs * ((50662 / 1000000 : ℝ) *
          ((∑ k ∈ range (K1 - 1), g2Hi (R1 + 1 + k) ^ 2) +
           (∑ k ∈ range (K2 - 1), g2Hi (R2 + 1 + k) ^ 2)) +
          64 / 10000000) + 49 / 10000000 := by
    have hsum := Finset.sum_le_sum (fun a (_ : a ∈ range N) => hcov a)
    simp only [Finset.sum_add_distrib] at hsum
    have h1 := hRSs; simp only [RSs, Finset.sum_filter] at h1
    have h2 := hRSm; simp only [RSm, Finset.sum_filter] at h2
    have h3 := hLSs; simp only [LSs, Finset.sum_filter] at h3
    have h4 := hLSm; simp only [LSm, Finset.sum_filter] at h4
    linarith
  have htot : (∑ a ∈ range N,
      if phiR N c a < R1 ∨ phiL N c a < R2 then Complex.normSq (sinePhaseAmplitude M β a) else 0) +
    (∑ a ∈ range N,
      if ¬ (phiR N c a < R1 ∨ phiL N c a < R2) then Complex.normSq (sinePhaseAmplitude M β a) else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    convert sinePhaseAmplitude_parseval M hM10 β using 1
    apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
  linarith

/-! ### Part 5: Rational small-sum evaluators and Left/Right axis box bounds -/

def smallSumQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | K + 1, R => smallSumQ K R + 1 / ((R + K) ^ 2 - 1 / 4) ^ 2

theorem smallSum_cast (K : ℕ) (R : ℚ) :
    ∑ k ∈ range K, 1 / (((R : ℝ) + k) ^ 2 - 1 / 4) ^ 2 = ((smallSumQ K R : ℚ) : ℝ) := by
  induction K with
  | zero => simp [smallSumQ]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, smallSumQ]
    push_cast; rfl

theorem smallSum_antitone (K : ℕ) (R R' : ℝ) (h1 : 1 < R) (hle : R ≤ R') :
    ∑ k ∈ range K, 1 / ((R' + k) ^ 2 - 1 / 4) ^ 2 ≤ ∑ k ∈ range K, 1 / ((R + k) ^ 2 - 1 / 4) ^ 2 := by
  apply Finset.sum_le_sum; intro k _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpos : 0 < (R + k) ^ 2 - 1 / 4 := by nlinarith
  have hsq : (R + k) ^ 2 - 1 / 4 ≤ (R' + k) ^ 2 - 1 / 4 := by nlinarith
  exact one_div_le_one_div_of_le (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le hsq 2)

theorem cos_sq_eq_abs_round (c : ℝ) :
    Real.cos (Real.pi * c) ^ 2 = Real.cos (Real.pi * |c - round c|) ^ 2 := by
  have h1 : Real.pi * c = Real.pi * (c - round c) + (round c : ℝ) * Real.pi := by ring
  have hsq : ((-1 : ℝ) ^ round c) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  rw [h1, Real.cos_add_int_mul_pi, mul_pow, hsq, one_mul]
  rcases le_or_gt 0 (c - round c) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, mul_neg, Real.cos_neg]


theorem order_not_dvd_of_ne_zero (Q : Point) (d : ℕ) (hn : Q ≠ 0) (hd : Q = d • G) :
    ¬ order ∣ d := by
  rintro ⟨m, rfl⟩
  apply hn
  rw [hd, mul_comm, mul_smul, generator_nsmul_eq_zero, nsmul_zero]

end
end ShorECDLP.Entrant.SineBounds
end

/-! ### Wave 8B: 5-neighbor zero-T readout (`Readout5`) -/
section
namespace ShorECDLP.Entrant.Readout5
open Quantum ShorECDLP.Challenge ShorECDLP.Entrant.RoundedReadout ShorECDLP.Entrant.NeighborReadout
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def suffix5 (n start width : Nat) (bits : Vector (Fin start) width) :
    Straight n start (start + 2 + 14 * width) :=
  let c := initialCursor bits
  let q := c.lift (2 * (2 * width))
  castFinish (by omega)
    ((constantStep n start).append
      ((positiveWords n 2 (start + 2) width c).append
        ((complementStep n q).append
          (negativeWords n 2 (start + 2 + 2 * (2 * width) + 2 * width) width q.next))))

def wordAt5 {start width : Nat} (bits : Vector (Fin start) width) (j : ℤ) : Vector Nat width :=
  if j = 0 then bits.map Fin.val
  else if j = 1 then sumPositions (start + 2) width
  else if j = 2 then sumPositions (start + 2 + 2 * width) width
  else if j = -1 then sumPositions (start + 2 + 8 * width) width
  else if j = -2 then sumPositions (start + 2 + 12 * width) width
  else bits.map Fin.val

theorem wordAt5_lt {start width : Nat} (bits : Vector (Fin start) width) (j : ℤ)
    (x : Nat) (hx : x ∈ (wordAt5 bits j).toList) : x < start + 2 + 14 * width := by
  unfold wordAt5 at hx
  split_ifs at hx
  · simp only [Vector.toList_map, List.mem_map] at hx
    obtain ⟨k, _, rfl⟩ := hx
    have hk := k.isLt; omega
  · have h := sumPositions_bound (start + 2) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 2 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 8 * width) width x hx; omega
  · have h := sumPositions_bound (start + 2 + 12 * width) width x hx; omega
  · simp only [Vector.toList_map, List.mem_map] at hx
    obtain ⟨k, _, rfl⟩ := hx
    have hk := k.isLt; omega

attribute [local irreducible] positiveWords negativeWords incrementStep complementStep

theorem suffix5_wellFormed (n start width : Nat) (bits : Vector (Fin start) width) :
    (suffix5 n start width bits).WellFormed := by
  unfold suffix5
  rw [castFinish_wellFormed]
  apply straight_append_wellFormed _ _ (constantStep_wellFormed _ _)
  apply straight_append_wellFormed _ _ (positiveWords_wellFormed _ _ _ _ _)
  exact straight_append_wellFormed _ _ (complementStep_wellFormed _ _)
    (negativeWords_wellFormed _ _ _ _ _)

theorem suffix5_slots (n start width : Nat) (bits : Vector (Fin start) width) :
    (suffix5 n start width bits).gateSlots = 7 + 49 * width := by
  simp only [suffix5, castFinish_gateSlots, Straight.gateSlots_append,
    constantStep_slots, positiveWords_slots, complementStep_slots, negativeWords_slots]
  ring

theorem suffix5_t (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((suffix5 n start width bits).instantiate read history).tCount = 0 := by
  unfold suffix5
  rw [castFinish_instantiate]
  apply Readout56.append_t_zero _ _ read (constantStep_t _ _ _)
  intro h
  apply Readout56.append_t_zero _ _ read (positiveWords_t _ _ _ _ _ _)
  intro h
  exact Readout56.append_t_zero _ _ read (complementStep_t _ _ _)
    (negativeWords_t _ _ _ _ _ _) h

theorem suffix5_support (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((suffix5 n start width bits).instantiate read history).wires ⊆ [0, 1] := by
  unfold suffix5
  rw [castFinish_instantiate]
  apply outer_append_support _ _ read history ([0, 1] : List Wire) (constantStep_support _ _ _ _)
  intro h
  apply outer_append_support _ _ read h ([0, 1] : List Wire) (positiveWords_support _ _ _ _ _ _ _)
  intro h
  exact outer_append_support _ _ read h ([0, 1] : List Wire) (complementStep_support _ _ _ _)
    (fun hh => negativeWords_support _ _ _ _ _ _ hh)


theorem residue_suffix5 (n start width : Nat) (bits : Vector (Fin start) width) :
    AndGadget.residue (suffix5 n start width bits) = 0 := by
  simp [suffix5, AndGadget.residue_cast, AndGadget.residue_append,
    ApproximatePhase34.residue_positive, ApproximatePhase34.residue_negative,
    ApproximatePhase34.residue_complement]
  rfl

theorem positive_word_mod_gen (w b i : Nat) :
    (i + b) % 2 ^ w = ((((b : Nat) : ℤ) + (i : ℤ)) % (2 ^ w : Nat)).toNat := by
  simp only [← Int.natCast_add, ← Int.natCast_mod, Int.toNat_natCast, Nat.add_comm]

theorem negative_word_mod_gen (w b i : Nat) (hb : b < 2 ^ w) :
    2 ^ w - 1 - (i + (2 ^ w - 1 - b)) % 2 ^ w =
      ((((b : Nat) : ℤ) - (i : ℤ)) % (2 ^ w : Nat)).toNat := by
  set N := 2 ^ w
  have hN : 0 < N := pow_pos (by decide) w
  set r := (i + (N - 1 - b)) % N
  have hr : r < N := Nat.mod_lt _ hN
  have hdiv : N * ((i + (N - 1 - b)) / N) + r = i + (N - 1 - b) := Nat.div_add_mod _ _
  have hdivZ : (N : ℤ) * (((i + (N - 1 - b)) / N : Nat) : ℤ) + (r : ℤ) =
      (i : ℤ) + ((N - 1 - b : Nat) : ℤ) := by exact_mod_cast hdiv
  have hnb : ((N - 1 - b : Nat) : ℤ) = (N : ℤ) - 1 - (b : ℤ) := by omega
  have hnr : ((N - 1 - r : Nat) : ℤ) = (N : ℤ) - 1 - (r : ℤ) := by omega
  have hmod : ((b : ℤ) - (i : ℤ)) % (N : ℤ) = ((N - 1 - r : Nat) : ℤ) := by
    have hsub : (b : ℤ) - (i : ℤ) =
        ((N - 1 - r : Nat) : ℤ) + (N : ℤ) * (-(((i + (N - 1 - b)) / N : Nat) : ℤ)) := by
      linarith
    rw [hsub, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod, Int.toNat_natCast]

theorem suffix5_branch (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (ψ : State) (hψ : SupportedOn CleanReadout ψ) (b : InstrumentBranch)
    (hb : b ∈ ((suffix5 n start width bits).instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) :
    b.kraus ψ = ψ ∧
      (∀ i : Fin 2, readWord (List.ofFn history ++ b.history)
        (sumPositions (start + 2 + i.val * (2 * width)) width).toList =
        some ((i.val + 1 + inputValue bits history) % 2 ^ width)) ∧
      (∀ i : Fin 2, readWord (List.ofFn history ++ b.history)
        (sumPositions (start + 2 + 6 * width + i.val * (4 * width) + 2 * width) width).toList =
        some (2 ^ width - 1 - ((i.val + 1 + (2 ^ width - 1 - inputValue bits history)) % 2 ^ width))) := by
  unfold suffix5 at hb
  rw [castFinish_instantiate] at hb
  obtain ⟨h₁, a, u, ha, hu, he₁, rfl⟩ := straight_append_branch _ _ read history b hb
  have han : a.kraus ψ ≠ 0 := by
    intro h; apply hn; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hc := constantStep_branch n start read history ψ hψ a ha han
  have hun : u.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hc.1] using hn
  have hcarr := initial_carry bits history h₁ (he₁.trans (by rw [hc.2]))
  have hval := initial_value bits history h₁ a.history he₁
  obtain ⟨h₂, p, v, hp, hv, he₂, rfl⟩ := straight_append_branch _ _ read h₁ u hu
  have hpn : p.kraus ψ ≠ 0 := by
    intro h; apply hun; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hpos := positiveWords_branch n 2 (start + 2) width (initialCursor bits)
    read h₁ hcarr ψ hψ p hp hpn
  have hvn : v.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hpos.1] using hun
  let q := (initialCursor bits).lift (2 * (2 * width))
  have hqc : h₂ q.carry = true := (lift_carry (initialCursor bits) _ h₁ h₂ p.history he₂).trans hcarr
  have hqv : cursorValue q h₂ = inputValue bits history :=
    (lift_value (initialCursor bits) _ h₁ h₂ p.history he₂).trans hval
  obtain ⟨h₃, c, t, hc', ht, he₃, rfl⟩ := straight_append_branch _ _ read h₂ v hv
  have hcn : c.kraus ψ ≠ 0 := by
    intro h; apply hvn; simp only [InstrumentBranch.seq, LinearMap.comp_apply, h, map_zero]
  have hcomp := complementStep_post n q read h₂ hqc ψ hψ c hc' hcn h₃ he₃
  have htn : t.kraus ψ ≠ 0 := by
    simpa only [InstrumentBranch.seq, LinearMap.comp_apply, hcomp.1] using hvn
  have hneg := negativeWords_branch n 2 (start + 2 + 2 * (2 * width) + 2 * width) width q.next
    read h₃ hcomp.2.1 ψ hψ t ht htn
  have hfull₁ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₁ ++ (p.seq (c.seq t)).history := by
    rw [he₁]; simp only [InstrumentBranch.seq, List.append_assoc]
  have hfull₂ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₂ ++ (c.seq t).history := by
    rw [hfull₁, he₂]; simp only [InstrumentBranch.seq, List.append_assoc]
  have hfull₃ : List.ofFn history ++ (a.seq (p.seq (c.seq t))).history =
      List.ofFn h₃ ++ t.history := by
    rw [hfull₂, he₃]; simp only [InstrumentBranch.seq, List.append_assoc]
  refine ⟨by simp only [InstrumentBranch.seq, LinearMap.comp_apply, hc.1, hpos.1, hcomp.1, hneg.1], ?_, ?_⟩
  · intro i
    rw [hfull₂, readWord_append_left (List.ofFn h₂) (c.seq t).history _ (by
      intro j hj
      have hj' := sumPositions_bound (start + 2 + i.val * (2 * width)) width j hj
      have hi := i.isLt
      have hmul : i.val * (2 * width) ≤ 2 * width := by nlinarith
      simp only [List.length_ofFn]
      omega), he₂]
    simpa only [hval] using hpos.2 i
  · intro i
    rw [hfull₃]
    have hidx : start + 2 + 6 * width + i.val * (4 * width) + 2 * width =
        start + 2 + 2 * (2 * width) + 2 * width + i.val * (4 * width) + 2 * width := by ring
    rw [hidx]
    simpa only [hcomp.2.2, hqv] using hneg.2 i

theorem suffix5_reads (n start width : Nat) (bits : Vector (Fin start) width)
    (read : ConstantBit n → Bool) (history : Fin start → Bool)
    (ψ : State) (hψ : SupportedOn CleanReadout ψ) (b : InstrumentBranch)
    (hb : b ∈ ((suffix5 n start width bits).instantiate read history).run)
    (hn : b.kraus ψ ≠ 0) (j : ℤ) (hj : -2 ≤ j ∧ j ≤ 2) :
    b.kraus ψ = ψ ∧
      readWord (List.ofFn history ++ b.history) (wordAt5 bits j).toList =
        some ((((inputValue bits history : Nat) : ℤ) + j) % (2 ^ width : Nat)).toNat := by
  have hs := suffix5_branch n start width bits read history ψ hψ b hb hn
  refine ⟨hs.1, ?_⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = -1 ∨ j = -2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp only [wordAt5, ↓reduceIte]
    rw [readWord_append_left (List.ofFn history) b.history _ (by
      intro i hi
      simp only [Vector.toList_map, List.mem_map] at hi
      obtain ⟨k, _, rfl⟩ := hi
      simpa only [List.length_ofFn] using k.isLt), input_read]
    congr 1
    simpa only [Nat.zero_add, Int.natCast_zero, Nat.mod_eq_of_lt (input_lt bits history)] using
      (positive_word_mod_gen width (inputValue bits history) 0)
  · simp only [wordAt5, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
    have h := hs.2.1 ⟨0, by decide⟩
    simp only [Nat.zero_mul, Nat.add_zero] at h
    rw [h, positive_word_mod_gen]
    rfl
  · simp only [wordAt5, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte]
    have h := hs.2.1 ⟨1, by decide⟩
    simp only [Nat.one_mul] at h
    rw [h, positive_word_mod_gen]
    rfl
  · simp only [wordAt5, show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
      show (-1 : ℤ) ≠ 2 by decide, ↓reduceIte]
    have h := hs.2.2 ⟨0, by decide⟩
    have hidx : start + 2 + 6 * width + 0 * (4 * width) + 2 * width = start + 2 + 8 * width := by ring
    rw [hidx] at h
    rw [h, negative_word_mod_gen width _ 1 (input_lt bits history)]
    rfl
  · simp only [wordAt5, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide,
      show (-2 : ℤ) ≠ 2 by decide, show (-2 : ℤ) ≠ -1 by decide, ↓reduceIte]
    have h := hs.2.2 ⟨1, by decide⟩
    have hidx : start + 2 + 6 * width + 1 * (4 * width) + 2 * width = start + 2 + 12 * width := by ring
    rw [hidx] at h
    rw [h, negative_word_mod_gen width _ 2 (input_lt bits history)]
    rfl

end
end ShorECDLP.Entrant.Readout5
end

/-! ### Wave 8B: 13-trial `(L = 256, R = 206)` sine recovery lower bound (`≥ 9926 / 10000`) -/
section
namespace ShorECDLP.Entrant.SineBounds
open Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open ShorECDLP.Entrant.SineCircuit ShorECDLP.Entrant.WindowMassSharpProof
open ShorECDLP.Entrant.NeighborReadout ShorECDLP.Entrant.SinAverage ShorECDLP.Entrant.SinAverage261
open ShorECDLP.Paper2607_13816 ShorECDLP.Quantum.OrderFinding ShorECDLP.Quantum.PhaseEstimation
open Finset
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 300
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

def neighborWord (m b : ℕ) (j : ℤ) : ℕ := ((((b : ℤ) + j) % (2 ^ m : ℕ))).toNat

def goodNeighbor (m r radius : ℕ) (k : Fin r) (x : Fin (2 ^ m)) : Prop :=
  ∃ j : ℤ, -(radius : ℤ) ≤ j ∧ j ≤ (radius : ℤ) ∧ neighborWord m x.val j = (reducedPeak r m k).val

theorem goodNeighbor_mono {m r rad1 rad2 : ℕ} (hle : rad1 ≤ rad2) {k : Fin r} {x : Fin (2 ^ m)}
    (h : goodNeighbor m r rad1 k x) : goodNeighbor m r rad2 k x := by
  obtain ⟨j, h1, h2, hj⟩ := h
  exact ⟨j, by omega, by omega, hj⟩

theorem neighbor_coverage_gen (m r radius : ℕ) (hr : 0 < r) (k : Fin r) (x : Fin (2 ^ m))
    (hc : phiR (2 ^ m) (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) x.val <
        ((radius + 1 : ℕ) : ℝ) -
          (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r))) ∨
      phiL (2 ^ m) (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)) x.val <
        ((radius + 1 : ℕ) : ℝ) +
          (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r) - round (((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)))) :
    goodNeighbor m r radius k x := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  set c : ℝ := ((2 ^ m : ℕ) : ℝ) * ((k.val : ℝ) / r)
  set mm : ℤ := round c
  have hround := abs_le.mp (abs_sub_round c)
  have hkr : (k.val : ℝ) / r < 1 := (div_lt_one hrR).mpr (by exact_mod_cast k.isLt)
  have hc0 : 0 ≤ c := by positivity
  have hcN : c < ((2 ^ m : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    dsimp only [c]; nlinarith
  have hx0 : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
  have hxN : (x.val : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast x.isLt
  have hrad : (1 : ℝ) ≤ ((radius + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) radius]
  obtain ⟨z, hz1, hz2⟩ : ∃ z : ℤ, -((radius + 1 : ℕ) : ℝ) <
      (mm : ℝ) - ((x.val : ℝ) + z * ((2 ^ m : ℕ) : ℝ)) ∧
      (mm : ℝ) - ((x.val : ℝ) + z * ((2 ^ m : ℕ) : ℝ)) < ((radius + 1 : ℕ) : ℝ) := by
    rcases hc with hc | hc
    · unfold phiR at hc
      split_ifs at hc with h
      · exact ⟨0, by simp only [Int.cast_zero, zero_mul, add_zero]; linarith,
          by simp only [Int.cast_zero, zero_mul, add_zero]; linarith [hround.1, hround.2, hrad]⟩
      · exact ⟨1, by simp only [Int.cast_one, one_mul]; linarith,
          by simp only [Int.cast_one, one_mul]; linarith [hround.1, hround.2, hrad]⟩
    · unfold phiL at hc
      split_ifs at hc with h
      · exact ⟨0, by simp only [Int.cast_zero, zero_mul, add_zero]; linarith [hround.1, hround.2, hrad],
          by simp only [Int.cast_zero, zero_mul, add_zero]; linarith⟩
      · exact ⟨-1, by simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; linarith [hround.1, hround.2, hrad],
          by simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; linarith⟩
  set j : ℤ := mm - ((x.val : ℤ) + z * ((2 ^ m : ℕ) : ℤ))
  have hjR : (j : ℝ) = (mm : ℝ) - ((x.val : ℝ) + z * ((2 ^ m : ℕ) : ℝ)) := by
    dsimp only [j]; push_cast; ring
  have hj1 : -((radius + 1 : ℕ) : ℤ) < j := by
    exact_mod_cast (show -((radius + 1 : ℕ) : ℝ) < (j : ℝ) by rw [hjR]; exact hz1)
  have hj2 : j < ((radius + 1 : ℕ) : ℤ) := by
    exact_mod_cast (show (j : ℝ) < ((radius + 1 : ℕ) : ℝ) by rw [hjR]; exact hz2)
  refine ⟨j, by omega, by omega, ?_⟩
  have he : mm = (reducedPeakRaw r m k : ℤ) := by
    have hc' : c = ((2 ^ m * k.val : ℕ) : ℝ) / r := by dsimp only [c]; push_cast; ring
    rw [show mm = round c from rfl, hc', ShorECDLP.Entrant.RoundedReadout.round_nat_ratio _ r hr]
    simp only [reducedPeakRaw, Nat.mul_assoc]
  have hmod : (reducedPeakRaw r m k : ℤ) % (2 ^ m : ℕ) = ((x.val : ℤ) + j) % (2 ^ m : ℕ) := by
    rw [← he]
    dsimp only [j]
    rw [show (x.val : ℤ) + (mm - ((x.val : ℤ) + z * ((2 ^ m : ℕ) : ℤ))) =
      mm + (-z) * ((2 ^ m : ℕ) : ℤ) by ring, Int.add_mul_emod_self_right]
  have ht := congrArg Int.toNat hmod
  simpa only [neighborWord, reducedPeak, ← Int.natCast_mod, Int.toNat_natCast] using ht.symm

def sineNeighborMass (m r radius : ℕ) (k : Fin r) : ℝ := by
  classical
  exact ∑ x : Fin (2 ^ m), if goodNeighbor m r radius k x then
    Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) else 0

theorem sineNeighborMass_mono (m r rad1 rad2 : ℕ) (hle : rad1 ≤ rad2) (k : Fin r) :
    sineNeighborMass m r rad1 k ≤ sineNeighborMass m r rad2 k := by
  classical
  unfold sineNeighborMass
  apply Finset.sum_le_sum; intro x _
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (goodNeighbor_mono hle h1)).elim
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem sineNeighborMass_le_one (m : ℕ) (hm : 10 ≤ m) (r radius : ℕ) (k : Fin r) :
    sineNeighborMass m r radius k ≤ 1 := by
  classical
  unfold sineNeighborMass
  calc ∑ x : Fin (2 ^ m), (if goodNeighbor m r radius k x then
        Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) else 0)
      ≤ ∑ x : Fin (2 ^ m), Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) x.val) := by
        apply Finset.sum_le_sum; intro x _
        split_ifs
        · exact le_rfl
        · exact Complex.normSq_nonneg _
    _ = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun a => Complex.normSq (sinePhaseAmplitude m ((k.val : ℝ) / r) a))]
        exact sinePhaseAmplitude_parseval m hm _

theorem nearestNumerator_reducedPeak_256 (k : Fin order) :
    ShorECDLP.Challenge.nearestNumerator order 256 (reducedPeak order 256 k).val = k.val := by
  have hord_lt : order < 2 ^ 256 := by norm_num [order]
  have hord_pos : 0 < order := order_prime.pos
  have hk_lt : k.val < order := k.isLt
  have hraw_lt : reducedPeakRaw order 256 k < 2 ^ 256 := by
    unfold reducedPeakRaw
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have : k.val + 1 ≤ order := hk_lt
    nlinarith
  have hval : (reducedPeak order 256 k).val = reducedPeakRaw order 256 k := by
    simp only [reducedPeak, Nat.mod_eq_of_lt hraw_lt]
  rw [hval]
  set m := reducedPeakRaw order 256 k
  have h1 : 2 * order * m ≤ 2 * 2 ^ 256 * k.val + order := by
    have h := Nat.div_mul_le_self (2 * 2 ^ 256 * k.val + order) (2 * order)
    dsimp only [m, reducedPeakRaw]
    linarith
  have h2 : 2 * 2 ^ 256 * k.val + order < 2 * order * (m + 1) := by
    have h := Nat.lt_mul_div_succ (2 * 2 ^ 256 * k.val + order) (by omega : 0 < 2 * order)
    dsimp only [m, reducedPeakRaw]
    linarith
  unfold ShorECDLP.Challenge.nearestNumerator
  have hNpos : 0 < 2 * 2 ^ 256 := by positivity
  have hlo : 2 * 2 ^ 256 * k.val ≤ 2 * order * m + 2 ^ 256 := by linarith
  have hhi : 2 * order * m + 2 ^ 256 < 2 * 2 ^ 256 * (k.val + 1) := by linarith
  have hd1 : k.val ≤ (2 * order * m + 2 ^ 256) / (2 * 2 ^ 256) :=
    (Nat.le_div_iff_mul_le hNpos).mpr (by linarith)
  have hd2 : (2 * order * m + 2 ^ 256) / (2 * 2 ^ 256) < k.val + 1 :=
    (Nat.div_lt_iff_lt_mul hNpos).mpr (by linarith)
  omega

def params256 : DecoderParams := ⟨256, 206, by decide, by decide, by decide, by decide⟩

def offsets13 : List (ℤ × ℤ) :=
  [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1),
   (-2, 0), (2, 0), (0, -2), (0, 2)]

theorem offsets13_length : offsets13.length = 13 := rfl

theorem offsets13_bounds : ∀ p ∈ offsets13, (-2 ≤ p.1 ∧ p.1 ≤ 2) ∧ (-2 ≤ p.2 ∧ p.2 ≤ 2) := by
  decide

def pairRecovered256 (d a b : ℕ) : Bool :=
  decide (∃ p ∈ offsets13, (d : ZMod order) ∈
    fixedCandidates params256 (neighborWord 256 a p.1) (neighborWord 206 b p.2))

theorem pairRecovered256_of_pair (d : ℕ) (k : Fin order) (hk : k.val ≠ 0)
    (a : Fin (2 ^ 256)) (b : Fin (2 ^ 206)) (i j : ℤ)
    (hp : (i, j) ∈ offsets13)
    (ha : neighborWord 256 a.val i = (reducedPeak order 256 k).val)
    (hb : neighborWord 206 b.val j = (reducedPeak order 206 ⟨d * k.val % order, Nat.mod_lt _ order_prime.pos⟩).val) :
    pairRecovered256 d a.val b.val = true := by
  classical
  haveI : Fact (Nat.Prime order) := ⟨order_prime⟩
  have hk0 : ((k.val : ℕ) : ZMod order) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hk (Nat.eq_zero_of_dvd_of_lt h k.isLt)
  apply decide_eq_true
  refine ⟨(i, j), hp, ?_⟩
  unfold fixedCandidates
  apply Finset.mem_image.mpr
  refine ⟨d * k.val % order, ?_, ?_⟩
  · change d * k.val % order ∈ wrappedNumeratorCandidates order 206 (neighborWord 206 b.val j)
    rw [hb]
    exact reducedPeak_mem_candidates order 206 _
  · change ((d * k.val % order : ℕ) : ZMod order) *
        (ShorECDLP.Challenge.nearestNumerator order 256 (neighborWord 256 a.val i) : ZMod order)⁻¹ = d
    rw [ha, nearestNumerator_reducedPeak_256 k]
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    field_simp

theorem decoder_budget256 : 13 * (2 * (order / 2 ^ 206 + 2)) ≤ 56 * (2 ^ 49 + 2) := by
  norm_num [order]

end
end ShorECDLP.Entrant.SineBounds
end
