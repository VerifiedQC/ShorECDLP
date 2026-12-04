import ShorECDLP.Submission.«2607_13816».Challenge.O3bMass
import ShorECDLP.Submission.«2607_13816».Challenge.O3bPunctured
import ShorECDLP.Submission.«2607_13816».Challenge.A3SuccessBoundSharp
import ShorECDLP.Submission.«2607_13816».Challenge.A3IdealDistribution

/-!
# B1.10g, part 1: O3b's success from the two counts

For every eligible key, O3b's protected accepted mass is at least 99/100 once two counts are known
(`o3bEntry_success_of_counts`):
- the O rows: at most 128 of the 2^16 first digits load the point at infinity (`o3bORowMass Q ≤ 128`);
- the bad words outside the O rows (`o3bBadMass Q`): at most 2^457 for every key, and at most 2^280 when the key has an O row.

B1.10d proves both counts (R30); `Challenge/O3bCertificate.lean` bridges its definitions to these and assembles the certificate.

The chain, for `Q = d • G`, `Q ≠ 0`:
1. B1.10c: O3b's accepted mass ≥ that of its part outside the O rows (`o3bEntry_accepted_ge_off`, from R33's flag).
2. R31's `punct_assembly4` with `G`/`D` A3's exact state outside/on the O rows and `B` O3b's part outside them:
   - `htot`, `horth`: R33's `a3Exact_total`, `a3Exact_off_on`, `a3Exact_split`;
   - `hD`: R33's `a3Exact_ORow_mass` with the O-row count (`2^-16·n_O ≤ 2^-9`, or 0 without O rows);
   - `hL`: `9983/10000 ≤` A3's accepted mass (`a3Exact_accepted_ge`: R32's `a3AcceptedMass_ge_sharp` through R18's
     `a3Entry_accepted_mass` and R33's `a3Entry_accepted_kernel`);
   - `hB`: R33's `o3b_perturbation_le` with the bad-word count (`2·2^-200`, or `2·2^-23` without O rows).
3. R31's numeric instances: `punct_numeric_oRow` (`t = 2^-100`) or `punct_numeric_noORow` (`t = 2^-11`).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

noncomputable section

attribute [local instance low] Classical.propDecidable
attribute [local irreducible] fourierOutcomes

/-! ## The two counts -/

/-- The number of O-row first digits, as a real sum. -/
def o3bORowMass (Q : Point) : ℝ :=
  ((fourierOutcomes 16).map (fun input => if O3bORow Q input then (1:ℝ) else 0)).sum

/-- The number of bad words outside the O rows, as a real sum over the `2^480` words. -/
def o3bBadMass (Q : Point) : ℝ :=
  o3bInSum (fun input iL iR => if ¬ O3bORow Q input ∧ O3bBad Q input iL iR then 1 else 0)

/-! ## The exact reference -/

/-- A3's accepted mass in kernel form is at least 9983/10000 (R32 through R18 and R33). -/
theorem a3Exact_accepted_ge (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G) :
    (9983:ℝ) / 10000 ≤ o3bOutSum (fun bl br lp rp =>
      if o3bAccept Q bl br lp rp then normSq (a3KernelState bl br lp rp (a3ExactKet Q)) else 0) := by
  have hQ : order • Q = 0 := by rw [hd, smul_comm, generator_nsmul_eq_zero, nsmul_zero]
  rw [← a3Entry_accepted_kernel Q hQ hn, a3Entry_accepted_mass Q d hn hd]
  exact a3AcceptedMass_ge_sharp Q d hn hd

/-- B1.10c at the level of accepted masses: O3b's accepted mass is at least that of its part outside the O rows. -/
theorem o3bEntry_accepted_ge_off (Q : Point) (hQ : order • Q = 0) :
    o3bOutSum (fun bl br lp rp =>
        if o3bAccept Q bl br lp rp then normSq (a3KernelState bl br lp rp (o3bOff Q (o3bWalkKet Q))) else 0) ≤
      Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  rw [o3bEntry_accepted_kernel Q hQ]
  apply o3bOutSum_mono
  intro bl br lp rp
  split_ifs
  · exact o3bBranch_flag Q bl br lp rp
  · exact le_refl 0

/-! ## Powers of two -/

private theorem o3bs_pow_cancel (a b : ℕ) : ((1:ℝ) / 2) ^ (a + b) * 2 ^ b = 1 / 2 ^ a := by
  have hb : ((1:ℝ) / 2) ^ b * 2 ^ b = 1 := by
    rw [← mul_pow, show ((1:ℝ) / 2 * 2) = 1 by norm_num, one_pow]
  rw [pow_add, mul_assoc, hb, mul_one, div_pow, one_pow]

/-- The perturbation bound in the form of R31's instances: `2·2^-480·#bad ≤ 2·2^-a` when `#bad ≤ 2^(480 − a)`. -/
private theorem o3bs_bad_le (Q : Point) (a b : ℕ) (hab : a + b = 480) (h : o3bBadMass Q ≤ 2 ^ b) :
    2 * ((1:ℝ) / 2) ^ 480 * o3bBadMass Q ≤ 2 * (1 / 2 ^ a) := by
  rw [← hab, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← o3bs_pow_cancel a b]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ## The success bound -/

/-- **O3b's success from the counts** (B1.10g): for every eligible key with at most 128 O-row first digits, at most
`2^457` bad words outside the O rows, and at most `2^280` of them when the key has an O row, the protected decoder
accepts O3b's round with probability at least 99/100. -/
theorem o3bEntry_success_of_counts (Q : Point) (d : Nat) (hn : Q ≠ 0) (hd : Q = d • G)
    (hO : o3bORowMass Q ≤ 128) (hbad : o3bBadMass Q ≤ 2 ^ 457)
    (hbadO : o3bORowMass Q ≠ 0 → o3bBadMass Q ≤ 2 ^ 280) :
    (99:ℝ) / 100 ≤ Instrument.bornMass ((o3bEntry.instantiate Q).run.filter
      (fun b => (verifiedCandidate o3bLayout Q b.history).isSome)) (ket zeroBasisState) := by
  have hQ : order • Q = 0 := by rw [hd, smul_comm, generator_nsmul_eq_zero, nsmul_zero]
  -- The four families of R31's assembly on the outputs `(bl, br, lp, rp)`.
  let acc := o3bAccept Q
  let Gs := fun bl br lp rp => a3KernelState bl br lp rp (o3bOff Q (a3ExactKet Q))
  let Ds := fun bl br lp rp => a3KernelState bl br lp rp (o3bOn Q (a3ExactKet Q))
  let Bs := fun bl br lp rp => a3KernelState bl br lp rp (o3bOff Q (o3bWalkKet Q))
  have hsum : ∀ bl br lp rp, Gs bl br lp rp + Ds bl br lp rp = a3KernelState bl br lp rp (a3ExactKet Q) :=
    fun bl br lp rp => a3Exact_off_on Q bl br lp rp
  have htot : o3bOutSum (fun bl br lp rp => normSq (Gs bl br lp rp + Ds bl br lp rp)) ≤ 1 := by
    simp only [hsum]
    exact (a3Exact_total Q).le
  have horth : o3bOutSum (fun bl br lp rp => normSq (Gs bl br lp rp + Ds bl br lp rp)) =
      o3bOutSum (fun bl br lp rp => normSq (Gs bl br lp rp)) +
        o3bOutSum (fun bl br lp rp => normSq (Ds bl br lp rp)) :=
    a3Exact_split Q
  have hL : (9983:ℝ) / 10000 ≤ o3bOutSum (fun bl br lp rp =>
      if acc bl br lp rp then normSq (Gs bl br lp rp + Ds bl br lp rp) else 0) := by
    simp only [hsum]
    exact a3Exact_accepted_ge Q d hn hd
  have hDm : o3bOutSum (fun bl br lp rp => normSq (Ds bl br lp rp)) = ((1:ℝ) / 2) ^ 16 * o3bORowMass Q :=
    a3Exact_ORow_mass Q
  have hP : o3bOutSum (fun bl br lp rp => normSq (Bs bl br lp rp - Gs bl br lp rp)) ≤
      2 * ((1:ℝ) / 2) ^ 480 * o3bBadMass Q :=
    o3b_perturbation_le Q hQ hn
  have hoff := o3bEntry_accepted_ge_off Q hQ
  by_cases h0 : o3bORowMass Q = 0
  · -- No O row: `ε = 0`, `ε' = 2^-23`, `t = 2^-11`.
    have hD : o3bOutSum (fun bl br lp rp => normSq (Ds bl br lp rp)) ≤ 0 := by
      rw [hDm, h0, mul_zero]
    have hB : o3bOutSum (fun bl br lp rp => normSq (Bs bl br lp rp - Gs bl br lp rp)) ≤ 2 * (1 / 2 ^ 23) :=
      hP.trans (o3bs_bad_le Q 23 457 rfl hbad)
    have h := punct_assembly4 (fourierOutcomes 9) (fourierOutcomes 7) (outputPaths a3LeftAdditionOrder)
      (outputPaths (List.finRange 13)) acc Gs Ds Bs ((9983:ℝ) / 10000) 0 (1 / 2 ^ 23) (1 / 2 ^ 11)
      (by positivity) (by norm_num) htot horth hD hL hB
    exact le_trans punct_numeric_noORow (h.trans hoff)
  · -- An O row: `ε = 2^-9`, `ε' = 2^-200`, `t = 2^-100`.
    have hD : o3bOutSum (fun bl br lp rp => normSq (Ds bl br lp rp)) ≤ 1 / 2 ^ 9 := by
      rw [hDm]
      calc ((1:ℝ) / 2) ^ 16 * o3bORowMass Q ≤ ((1:ℝ) / 2) ^ 16 * 128 :=
            mul_le_mul_of_nonneg_left hO (by positivity)
        _ = 1 / 2 ^ 9 := by norm_num
    have hB : o3bOutSum (fun bl br lp rp => normSq (Bs bl br lp rp - Gs bl br lp rp)) ≤ 2 * (1 / 2 ^ 200) :=
      hP.trans (o3bs_bad_le Q 200 280 rfl (hbadO h0))
    have h := punct_assembly4 (fourierOutcomes 9) (fourierOutcomes 7) (outputPaths a3LeftAdditionOrder)
      (outputPaths (List.finRange 13)) acc Gs Ds Bs ((9983:ℝ) / 10000) (1 / 2 ^ 9) (1 / 2 ^ 200) (1 / 2 ^ 100)
      (by positivity) (by norm_num) htot horth hD hL hB
    exact le_trans punct_numeric_oRow (h.trans hoff)

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
