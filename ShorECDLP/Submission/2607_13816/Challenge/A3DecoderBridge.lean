import ShorECDLP.Submission.«2607_13816».Challenge.A3Round
import ShorECDLP.Submission.«2607_13816».Challenge.ActualPair
import ShorECDLP.Submission.«2607_13816».Window.Total
import ShorECDLP.Submission.«2607_13816».OrderFinding.OffsetPair

/-!
# The A3 decoder bridge (A3.1b)

`Challenge/DecoderBridge.lean` identifies the protected `wrappedShift` decoder at `legacyDecoderParams`
(⟨256, 208⟩) with `reducedShiftCandidates` (`fixedCandidates_legacy_eq`, `wrappedPairAccept_legacy_iff`).
This file does the same for any params ⟨n, q⟩ with a right register of `q + t` bits whose top `q` bits are
declared, and so for the A3 params `a3DecoderParams` = ⟨265, 203⟩ with `t = 12` (`Challenge/A3Round.lean`):

* `fixedCandidates_eq_a3Candidates`: the protected candidates on the full left word and the declared right word
  `y / 2^t` are `a3Candidates order n q t (x, y)` (by `rfl` after substituting the precisions);
* `wrappedPairAccept_iff_a3Candidates`: for `Q = d • G` the protected accept bit is the A3.1a event
  `(d : ZMod order) ∈ a3Candidates order n q t (x, y)`;
* `a3AcceptedMass_eq`: summed against the offset law, the accepted mass at ⟨265, 203⟩ is
  `a3CoverageMass order 265 203 12 d φ`, for every offset `φ`;
* `readWord_drop` and `fixedPairAccept_a3`: on a history whose fine words read `x` (265 bits) and `y` (215 bits),
  the A3 trial (`a3Positions 0`, which declares `(a3RightFine 0).drop 12`) evaluates `wrappedPairAccept` at
  `x` and `y / 2^12`.

`a3Candidates_zero` checks that the A3 candidates with no extra bits are the legacy `reducedShiftCandidates`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open Quantum ShorECDLP.Challenge Secp256k1
open scoped BigOperators

/-- The A3 candidates with `t = 0` extra bits are the legacy reduced-shift candidates. -/
theorem a3Candidates_zero (r n m : Nat) (out : Fin (2^n) × Fin (2^m)) :
    a3Candidates r n m 0 out = reducedShiftCandidates r n m out := by
  simp only [a3Candidates, reducedShiftCandidates, a3RightWord, pow_zero, Nat.div_one]

/-- The protected candidates at ⟨n, q⟩ on the left word and the declared right word are the A3.1a candidates. -/
theorem fixedCandidates_eq_a3Candidates (params : DecoderParams) (n q t : Nat)
    (hn : params.leftBits = n) (hq : params.rightBits = q) (out : Fin (2^n) × Fin (2^(q+t))) :
    fixedCandidates params out.1.val (a3RightWord t out.2.val) = a3Candidates order n q t out := by
  subst hn
  subst hq
  rfl

/-- The protected accept bit at ⟨n, q⟩ is the A3.1a event, for every public key `Q = d • G`. -/
theorem wrappedPairAccept_iff_a3Candidates (params : DecoderParams) (n q t : Nat)
    (hn : params.leftBits = n) (hq : params.rightBits = q)
    (Q : Point) (d : Nat) (hQd : Q = d • G) (out : Fin (2^n) × Fin (2^(q+t))) :
    wrappedPairAccept params Q out.1.val (a3RightWord t out.2.val) = true ↔
      (d : ZMod order) ∈ a3Candidates order n q t out := by
  classical
  rw [wrappedPairAccept, fixedCandidates_eq_a3Candidates params n q t hn hq out]
  simp only [List.find?_isSome, Finset.mem_toList, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, hcQ⟩
    have he := (secpCandidate_correct Q d hQd c).mp hcQ
    exact he ▸ hc
  · intro hm
    exact ⟨(d : ZMod order), hm, (secpCandidate_correct Q d hQd _).mpr rfl⟩

/-- At the A3 params the protected candidates read the declared right word `y / 2^12`. -/
theorem fixedCandidates_a3_eq (out : Fin (2^265) × Fin (2^215)) :
    fixedCandidates a3DecoderParams out.1.val (out.2.val / 2^12) = a3Candidates order 265 203 12 out :=
  fixedCandidates_eq_a3Candidates a3DecoderParams 265 203 12 rfl rfl out

/-- At the A3 params the protected accept bit is the A3.1a event. -/
theorem wrappedPairAccept_a3_iff (Q : Point) (d : Nat) (hQd : Q = d • G) (out : Fin (2^265) × Fin (2^215)) :
    wrappedPairAccept a3DecoderParams Q out.1.val (out.2.val / 2^12) = true ↔
      (d : ZMod order) ∈ a3Candidates order 265 203 12 out :=
  wrappedPairAccept_iff_a3Candidates a3DecoderParams 265 203 12 rfl rfl Q d hQd out

/-- Summed against the offset law, the accepted mass of the protected decoder at ⟨265, 203⟩ is the A3 coverage
mass, for every offset `φ`. -/
theorem a3AcceptedMass_eq (Q : Point) (d : Nat) (hQd : Q = d • G) (φ : ℝ) :
    ∑ out : Fin (2^265) × Fin (2^215),
      (if wrappedPairAccept a3DecoderParams Q out.1.val (out.2.val / 2^12) = true
        then offsetPairMass order 265 215 d φ out else 0) =
      a3CoverageMass order 265 203 12 d φ := by
  unfold a3CoverageMass
  apply Finset.sum_congr rfl
  intro out _
  exact if_congr (wrappedPairAccept_a3_iff Q d hQd out) rfl rfl

/-! ## The read words of the A3 trial -/

/-- Reading the positions after the first `t` gives the full word divided by `2^t`. -/
theorem readWord_drop (history : List Bool) (ps : List Nat) (t w : Nat)
    (hw : readWord history ps = some w) : readWord history (ps.drop t) = some (w / 2^t) := by
  induction t generalizing ps w with
  | zero => simpa using hw
  | succ t ih =>
    cases ps with
    | nil =>
      simp only [readWord, Option.some.injEq] at hw
      subst hw
      simp [readWord]
    | cons i rest =>
      cases hb : history[i]? with
      | none => simp [readWord, hb] at hw
      | some bit =>
        cases hr : readWord history rest with
        | none => simp [readWord, hb, hr] at hw
        | some w' =>
          simp only [readWord, hb, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at hw
          rw [List.drop_succ_cons, ih rest w' hr, pow_succ', ← Nat.div_div_eq_div_mul]
          congr 2
          cases bit <;> simp at hw <;> omega

/-- The A3 trial's accept bit on a history whose 265 left records read `x` and whose 215 right fine records
read `y`: the protected decoder sees `x` and the declared word `y / 2^12`. -/
theorem fixedPairAccept_a3 (Q : Point) (history : List Bool) (x y : Nat)
    (hx : readWord history (a3LeftFine 0) = some x) (hy : readWord history (a3RightFine 0) = some y) :
    fixedPairAccept (a3Positions 0).left.toList (a3Positions 0).right.toList
        (wrappedPairAccept a3DecoderParams Q) history =
      wrappedPairAccept a3DecoderParams Q x (y / 2^12) := by
  have hl : (a3Positions 0).left.toList = a3LeftFine 0 := by
    simp only [a3Positions, Vector.toList, List.toList_toArray]
  have hr : (a3Positions 0).right.toList = (a3RightFine 0).drop 12 := by
    simp only [a3Positions, Vector.toList, List.toList_toArray]
  rw [hl, hr, fixedPairAccept, hx, readWord_drop history _ 12 y hy]
  rfl

end ShorECDLP.Paper2607_13816.ChallengeMigration
