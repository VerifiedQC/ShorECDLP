import ShorECDLP.Submission.«2607_13816».Challenge.A3IdealDistribution
import ShorECDLP.Submission.«2607_13816».Challenge.B1Parseval

/-!
# B1.9f, first part (R28): the regrouping lemma

The semiclassical Fourier transform of one axis is per bit, with feed-forward from the axis's whole
history. So the amplitude of the axis's recorded bits depends only on the bit sequence, not on how
the bits are grouped into banks (windows). This file states that at three levels.

1. **Recorded bits and Kraus maps** (the instrument). Splitting one bank's wires `L ++ R` into two
   consecutive banks, the second with its prior extended by the first bank's records (newest first),
   gives the same instrument: the same records `bl ++ br`, the same Kraus maps, in the same order
   (`semiclassicalFourier_append_run`, `fourierProgram_split_run`). For any grouping `wss` of the
   wires, `fourierBanks` (one bank per group, priors threaded) has the instrument of one bank on
   `wss.flatten` (`fourierBanks_run`).
2. **Amplitudes** (`windowFourierAmplitude`, the product of the per-window `fourierBitAmplitude`s
   with the prior threaded from window to window). Any two groupings with the same flattened input
   and output words have the same amplitude, for every prior (`windowFourierAmplitude_regroup`).
   The closed form for any prior is the full kernel times the prior's history phase
   (`windowFourierAmplitude_closed`); a last window's prior is all earlier outputs
   (`windowFourierAmplitude_snoc`).
3. **Instances.**
   - On the 265 left bits: O3s's grouping (16 windows of 16 bits, then the split window's 9 bits,
     whose prior is the 256 earlier bits) and O3's grouping (A3, R18: the first block's 9 bits with
     prior [], then 16 windows of 16) have the same amplitude for every input word, output word and
     prior (`o3s_o3_left_regroup`), the 265-bit kernel at prior [] (`o3sLeftWindows_kernel`,
     `o3LeftWindows_kernel`). The right axis is 7 + 13·16 bits in both (`axisRightWindows_kernel`).
   - The coefficient of O3s's coherent sum (first window, 15 left windows, the split window's two
     halves with the left prior and the right offset, 13 right windows with their offsets) is the
     right side of A3's `a3Weight_kernel` at O3s's register words (`o3sWeight_kernel`). The input
     sum and the output sum regroup as the two register words (`o3s_inputs_regroup`,
     `o3s_outputs_regroup`), as A3's do (`a3_inputs_regroup`, `sum_outputPaths`).

The split block's own factorization with a non-empty left prior is in `Challenge/O3sRegroupSplit.lean`.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1
open Quantum.PhaseEstimation Quantum.OrderFinding

noncomputable section

attribute [local irreducible] fourierOutcomes

/-! ## 1. One bank split in two: the same instrument -/

/-- The instrument of a Fourier bank on `L ++ R` is the bank on `L` followed by the bank on `R`,
whose prior is extended by `L`'s recorded bits (newest first): the same records, the same Kraus
maps, in the same order. -/
theorem semiclassicalFourier_append_run (dir : PhaseDir) (L R : List Wire) (prior : List Bool) :
    (semiclassicalFourier dir (L ++ R) prior).run =
      (semiclassicalFourier dir L prior).run.flatMap (fun b =>
        (semiclassicalFourier dir R (b.history.reverse ++ prior)).run.map (fun c => b.seq c)) := by
  rw [semiclassicalFourier_run dir (L ++ R) prior, semiclassicalFourier_run dir L prior,
    List.length_append, fourierOutcomes_append, List.map_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro bl hbl
  rw [semiclassicalFourier_run, List.map_map, List.map_map]
  apply List.map_congr_left
  intro br _
  simp only [Function.comp_apply, InstrumentBranch.seq]
  rw [fourierBranch_append dir L R prior bl br ((fourierOutcomes_mem _ _).mp hbl)]

/-- The prior of the second half of a split bank: the first half's `k` records, newest first, then
the old prior. R0's `nextBankPrior` is the case of 16 records after a window's arithmetic. -/
def splitBankPrior {start : Nat} (k : Nat) (prior : List (Fin start)) : List (Fin (start + k)) :=
  (List.ofFn (fun i : Fin k => (⟨start + i.val, by omega⟩ : Fin (start + k)))).reverse ++
    prior.map (fun i => ⟨i.val, by omega⟩)

theorem splitBankPrior_map {start : Nat} (k : Nat) (prior : List (Fin start))
    (history : Fin start → Bool) (bits : List Bool) (hl : bits.length = k) :
    (splitBankPrior k prior).map (historyAfter (start + k) history bits) =
      bits.reverse ++ prior.map history := by
  simp only [splitBankPrior, List.map_append, List.map_reverse, List.map_ofFn, List.map_map]
  congr 1
  · congr 1
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Function.comp_apply]
      rw [historyAfter_new _ _ _ (by simp)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getD_eq_getElem _ false h2
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    exact historyAfter_old _ _ _ i.isLt

/-- **Splitting one bank** (the program level). A Fourier bank on `L ++ R` has the instrument of the
bank on `L` followed by the bank on `R` whose prior is extended by `L`'s records. -/
theorem fourierProgram_split_run (n : Nat) (dir : PhaseDir) (L R : List Wire) (start : Nat)
    (prior : List (Fin start)) (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((fourierProgram n dir (L ++ R) start prior).instantiate read history).run =
      (((fourierProgram n dir L start prior).append
          (fourierProgram n dir R (start + L.length) (splitBankPrior L.length prior))).instantiate
        read history).run := by
  rw [straight_append_run_history, fourierProgram_run n dir (L ++ R) start prior read history,
    fourierProgram_run n dir L start prior read history, semiclassicalFourier_append_run]
  apply List.flatMap_congr
  intro b hb
  have hl : b.history.length = L.length := by
    rw [semiclassicalFourier_run] at hb
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hb
    exact (fourierOutcomes_mem _ _).mp hbs
  rw [fourierProgram_run, splitBankPrior_map _ _ _ _ hl]

/-- Consecutive Fourier banks on the wire groups `wss` of one axis, each bank's prior extended by the
records of the banks before it (newest first). -/
def fourierBanks (n : Nat) (dir : PhaseDir) :
    (wss : List (List Wire)) → (start : Nat) → List (Fin start) →
      Straight n start (start + wss.flatten.length)
  | [], _, _ => .done
  | ws :: wss, start, prior =>
      castFinish (by simp only [List.flatten_cons, List.length_append]; omega)
        ((fourierProgram n dir ws start prior).append
          (fourierBanks n dir wss (start + ws.length) (splitBankPrior ws.length prior)))

/-- **Any grouping** (the program level): the banks on `wss` with threaded priors have the instrument
of one bank on `wss.flatten`. -/
theorem fourierBanks_run (n : Nat) (dir : PhaseDir) (wss : List (List Wire)) (start : Nat)
    (prior : List (Fin start)) (read : ConstantBit n → Bool) (history : Fin start → Bool) :
    ((fourierBanks n dir wss start prior).instantiate read history).run =
      ((fourierProgram n dir wss.flatten start prior).instantiate read history).run := by
  induction wss generalizing start prior history with
  | nil => rfl
  | cons ws wss ih =>
    rw [fourierBanks, castFinish_instantiate, straight_append_run_history, List.flatten_cons,
      fourierProgram_split_run, straight_append_run_history]
    apply List.flatMap_congr
    intro b _
    rw [ih]

/-! ## 2. Amplitudes: any grouping, any prior -/

/-- The amplitude of consecutive window lists: the second list's prior is extended by all outputs of
the first (newest first). -/
theorem windowFourierAmplitude_append (dir : PhaseDir) (W₁ W₂ : List (List Bool × List Bool))
    (prior : List Bool) :
    windowFourierAmplitude dir (W₁ ++ W₂) prior =
      windowFourierAmplitude dir W₁ prior *
        windowFourierAmplitude dir W₂ ((W₁.map Prod.snd).flatten.reverse ++ prior) := by
  induction W₁ generalizing prior with
  | nil => simp [windowFourierAmplitude]
  | cons w W₁ ih =>
    obtain ⟨input, output⟩ := w
    simp only [List.cons_append, windowFourierAmplitude, ih, List.map_cons, List.flatten_cons,
      List.reverse_append, List.append_assoc]
    ring

/-- The last window of an axis: its prior is all earlier outputs of the axis, newest first. -/
theorem windowFourierAmplitude_snoc (dir : PhaseDir) (W : List (List Bool × List Bool))
    (xs bs prior : List Bool) :
    windowFourierAmplitude dir (W ++ [(xs, bs)]) prior =
      windowFourierAmplitude dir W prior *
        fourierBitAmplitude dir xs ((W.map Prod.snd).flatten.reverse ++ prior) bs := by
  rw [windowFourierAmplitude_append]
  simp [windowFourierAmplitude]

theorem windows_snd_flatten_length (W : List (List Bool × List Bool))
    (hl : ∀ w ∈ W, w.2.length = w.1.length) :
    (W.map Prod.snd).flatten.length = (W.map Prod.fst).flatten.length := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rw [hl w (by simp), ih (fun v hv => hl v (List.mem_cons_of_mem w hv))]

/-- **The regrouping lemma.** Two groupings of an axis into windows with the same flattened input
word and the same flattened output word have the same amplitude, for every prior. -/
theorem windowFourierAmplitude_regroup (dir : PhaseDir) (W W' : List (List Bool × List Bool))
    (prior : List Bool) (hl : ∀ w ∈ W, w.2.length = w.1.length)
    (hl' : ∀ w ∈ W', w.2.length = w.1.length)
    (hin : (W.map Prod.fst).flatten = (W'.map Prod.fst).flatten)
    (hout : (W.map Prod.snd).flatten = (W'.map Prod.snd).flatten) :
    windowFourierAmplitude dir W prior = windowFourierAmplitude dir W' prior := by
  rw [windowFourierAmplitude_flatten dir W prior hl, windowFourierAmplitude_flatten dir W' prior hl',
    hin, hout]

/-- The closed form for any prior: the full kernel on the flattened words times the prior's
history phase (`windowFourierAmplitude_kernel` is the case of the empty prior). -/
theorem windowFourierAmplitude_closed (dir : PhaseDir) (W : List (List Bool × List Bool))
    (prior : List Bool) (hl : ∀ w ∈ W, w.2.length = w.1.length) :
    windowFourierAmplitude dir W prior =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (W.map Prod.fst).flatten.length) *
        dyadicFourierKernel dir (W.map Prod.fst).flatten.length
          (fourierWordMSB (W.map Prod.fst).flatten) (fourierWordLSB (W.map Prod.snd).flatten) *
        fourierHistoryPhase dir prior ((W.map Prod.fst).flatten.length + 1)
          (fourierWordMSB (W.map Prod.fst).flatten) := by
  rw [windowFourierAmplitude_flatten dir W prior hl,
    fourierBitAmplitude_eq dir _ prior _ (windows_snd_flatten_length W hl)]

/-! ## 3. Instances on the bit words: O3s's and O3's groupings -/

/-- `k` consecutive chunks of `w` elements, from the front. -/
def bitChunks {α : Type} (w : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | k + 1, xs => xs.take w :: bitChunks w k (xs.drop w)

theorem bitChunks_length {α : Type} (w k : Nat) (xs : List α) : (bitChunks w k xs).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => simp [bitChunks, ih]

theorem bitChunks_flatten {α : Type} (w k : Nat) (xs : List α) :
    (bitChunks w k xs).flatten = xs.take (w * k) := by
  induction k generalizing xs with
  | zero => simp [bitChunks]
  | succ k ih =>
    rw [bitChunks, List.flatten_cons, ih, show w * (k + 1) = w + w * k by ring, List.take_add]

theorem bitChunks_mem_length {α : Type} (w k : Nat) (xs : List α) (h : w * k ≤ xs.length) :
    ∀ c ∈ bitChunks w k xs, c.length = w := by
  induction k generalizing xs with
  | zero => simp [bitChunks]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [List.length_take]
      omega
    · exact ih (xs.drop w) (by rw [List.length_drop]; omega) c hc

/-- The pairs (input bits, output bits) of an axis cut into `k` windows of `w` bits. -/
def chunkPairs (w k : Nat) (xs ys : List Bool) : List (List Bool × List Bool) :=
  (bitChunks w k xs).zip (bitChunks w k ys)

theorem chunkPairs_fst (w k : Nat) (xs ys : List Bool) :
    (chunkPairs w k xs ys).map Prod.fst = bitChunks w k xs := by
  rw [chunkPairs, List.map_fst_zip (by rw [bitChunks_length, bitChunks_length])]

theorem chunkPairs_snd (w k : Nat) (xs ys : List Bool) :
    (chunkPairs w k xs ys).map Prod.snd = bitChunks w k ys := by
  rw [chunkPairs, List.map_snd_zip (by rw [bitChunks_length, bitChunks_length])]

theorem chunkPairs_lengths (w k : Nat) (xs ys : List Bool) (hx : w * k ≤ xs.length)
    (hy : w * k ≤ ys.length) : ∀ p ∈ chunkPairs w k xs ys, p.2.length = p.1.length := by
  intro p hp
  have hz := List.of_mem_zip hp
  rw [bitChunks_mem_length w k ys hy p.2 hz.2, bitChunks_mem_length w k xs hx p.1 hz.1]

/-- O3s's left axis on its 265 bits (`xs` the input word, most significant first; `ys` the output
word, in measurement order): 16 windows of 16 bits (the first window and the 15 left additions),
then the split window's 9 bits. -/
def o3sLeftWindows (xs ys : List Bool) : List (List Bool × List Bool) :=
  chunkPairs 16 16 xs ys ++ [(xs.drop 256, ys.drop 256)]

/-- O3's left axis (A3, R18): the first block's 9 bits with prior [], then 16 windows of 16 bits. -/
def o3LeftWindows (xs ys : List Bool) : List (List Bool × List Bool) :=
  (xs.take 9, ys.take 9) :: chunkPairs 16 16 (xs.drop 9) (ys.drop 9)

/-- The right axis of both layouts on its 215 bits: the 7 bits of the split bank with prior []
(O3s's middle bank, O3's first block), then 13 windows of 16 bits. -/
def axisRightWindows (xs ys : List Bool) : List (List Bool × List Bool) :=
  (xs.take 7, ys.take 7) :: chunkPairs 16 13 (xs.drop 7) (ys.drop 7)

theorem o3sLeftWindows_fst (xs ys : List Bool) :
    ((o3sLeftWindows xs ys).map Prod.fst).flatten = xs := by
  simp only [o3sLeftWindows, List.map_append, chunkPairs_fst, List.flatten_append,
    bitChunks_flatten, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  exact List.take_append_drop 256 xs

theorem o3sLeftWindows_snd (xs ys : List Bool) :
    ((o3sLeftWindows xs ys).map Prod.snd).flatten = ys := by
  simp only [o3sLeftWindows, List.map_append, chunkPairs_snd, List.flatten_append,
    bitChunks_flatten, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  exact List.take_append_drop 256 ys

theorem take_drop_window (xs : List Bool) (a b : Nat) (hx : xs.length = a + b) :
    xs.take a ++ (xs.drop a).take b = xs := by
  rw [← List.take_add]
  exact List.take_of_length_le (le_of_eq hx)

theorem o3LeftWindows_fst (xs ys : List Bool) (hx : xs.length = 265) :
    ((o3LeftWindows xs ys).map Prod.fst).flatten = xs := by
  simp only [o3LeftWindows, List.map_cons, chunkPairs_fst, List.flatten_cons, bitChunks_flatten]
  exact take_drop_window xs 9 (16 * 16) hx

theorem o3LeftWindows_snd (xs ys : List Bool) (hy : ys.length = 265) :
    ((o3LeftWindows xs ys).map Prod.snd).flatten = ys := by
  simp only [o3LeftWindows, List.map_cons, chunkPairs_snd, List.flatten_cons, bitChunks_flatten]
  exact take_drop_window ys 9 (16 * 16) hy

theorem axisRightWindows_fst (xs ys : List Bool) (hx : xs.length = 215) :
    ((axisRightWindows xs ys).map Prod.fst).flatten = xs := by
  simp only [axisRightWindows, List.map_cons, chunkPairs_fst, List.flatten_cons, bitChunks_flatten]
  exact take_drop_window xs 7 (16 * 13) hx

theorem axisRightWindows_snd (xs ys : List Bool) (hy : ys.length = 215) :
    ((axisRightWindows xs ys).map Prod.snd).flatten = ys := by
  simp only [axisRightWindows, List.map_cons, chunkPairs_snd, List.flatten_cons, bitChunks_flatten]
  exact take_drop_window ys 7 (16 * 13) hy

theorem o3sLeftWindows_lengths (xs ys : List Bool) (hx : xs.length = 265) (hy : ys.length = 265) :
    ∀ w ∈ o3sLeftWindows xs ys, w.2.length = w.1.length := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact chunkPairs_lengths 16 16 xs ys (by omega) (by omega) w hw
  · rw [List.mem_singleton.mp hw]
    simp only [List.length_drop, hx, hy]

theorem o3LeftWindows_lengths (xs ys : List Bool) (hx : xs.length = 265) (hy : ys.length = 265) :
    ∀ w ∈ o3LeftWindows xs ys, w.2.length = w.1.length := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · simp only [List.length_take, hx, hy]
  · exact chunkPairs_lengths 16 16 _ _ (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega) w hw

theorem axisRightWindows_lengths (xs ys : List Bool) (hx : xs.length = 215) (hy : ys.length = 215) :
    ∀ w ∈ axisRightWindows xs ys, w.2.length = w.1.length := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · simp only [List.length_take, hx, hy]
  · exact chunkPairs_lengths 16 13 _ _ (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega) w hw

/-- **O3s against O3, left axis.** For every 265-bit input word `xs`, output word `ys` and prior,
O3s's grouping (16 windows of 16 bits, then 9) and O3's grouping (9 bits, then 16 windows of 16)
have the same amplitude. -/
theorem o3s_o3_left_regroup (dir : PhaseDir) (xs ys : List Bool) (hx : xs.length = 265)
    (hy : ys.length = 265) (prior : List Bool) :
    windowFourierAmplitude dir (o3sLeftWindows xs ys) prior =
      windowFourierAmplitude dir (o3LeftWindows xs ys) prior :=
  windowFourierAmplitude_regroup dir _ _ prior (o3sLeftWindows_lengths xs ys hx hy)
    (o3LeftWindows_lengths xs ys hx hy)
    ((o3sLeftWindows_fst xs ys).trans (o3LeftWindows_fst xs ys hx).symm)
    ((o3sLeftWindows_snd xs ys).trans (o3LeftWindows_snd xs ys hy).symm)

/-- In O3s's grouping the split window's 9 bits have the 256 earlier output bits as prior
(newest first). -/
theorem o3sLeftWindows_split (dir : PhaseDir) (xs ys prior : List Bool) :
    windowFourierAmplitude dir (o3sLeftWindows xs ys) prior =
      windowFourierAmplitude dir (chunkPairs 16 16 xs ys) prior *
        fourierBitAmplitude dir (xs.drop 256) ((ys.take 256).reverse ++ prior) (ys.drop 256) := by
  rw [o3sLeftWindows, windowFourierAmplitude_snoc, chunkPairs_snd, bitChunks_flatten]

/-- O3s's left axis at prior [] is the 265-bit kernel. -/
theorem o3sLeftWindows_kernel (dir : PhaseDir) (xs ys : List Bool) (hx : xs.length = 265)
    (hy : ys.length = 265) :
    windowFourierAmplitude dir (o3sLeftWindows xs ys) List.nil =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 265) *
        dyadicFourierKernel dir 265 (fourierWordMSB xs) (fourierWordLSB ys) := by
  rw [windowFourierAmplitude_kernel dir _ (o3sLeftWindows_lengths xs ys hx hy),
    o3sLeftWindows_fst, o3sLeftWindows_snd, hx]

/-- O3's left axis at prior [] is the same 265-bit kernel. -/
theorem o3LeftWindows_kernel (dir : PhaseDir) (xs ys : List Bool) (hx : xs.length = 265)
    (hy : ys.length = 265) :
    windowFourierAmplitude dir (o3LeftWindows xs ys) List.nil =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 265) *
        dyadicFourierKernel dir 265 (fourierWordMSB xs) (fourierWordLSB ys) := by
  rw [windowFourierAmplitude_kernel dir _ (o3LeftWindows_lengths xs ys hx hy),
    o3LeftWindows_fst xs ys hx, o3LeftWindows_snd xs ys hy, hx]

/-- The right axis (both layouts) at prior [] is the 215-bit kernel. -/
theorem axisRightWindows_kernel (dir : PhaseDir) (xs ys : List Bool) (hx : xs.length = 215)
    (hy : ys.length = 215) :
    windowFourierAmplitude dir (axisRightWindows xs ys) List.nil =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 215) *
        dyadicFourierKernel dir 215 (fourierWordMSB xs) (fourierWordLSB ys) := by
  rw [windowFourierAmplitude_kernel dir _ (axisRightWindows_lengths xs ys hx hy),
    axisRightWindows_fst xs ys hx, axisRightWindows_snd xs ys hy, hx]

/-! ## 4. The coefficient and the sums of O3s's coherent sum

The window weights of R0/B1 (`axisInputWeight`) and A3 (`a3InputWeight`) are products over a window
path `lp` along bank inputs `iL` (each in `streamAddress` order); both reduce to
`windowFourierAmplitude` on the pairs `(lp.zip iL).map (fun p => (p.2.reverse, p.1.2))`
(`axisInputWeight_amplitude`, `a3InputWeight_amplitude`). -/

/-- R0's and B1's window weight is A3's with the unit bank phase. -/
theorem axisInputWeight_eq_a3InputWeight (windows : List (OddWindow × List Bool))
    (prior : List Bool) (inputs : List (List Bool)) :
    axisInputWeight windows prior inputs = a3InputWeight (fun _ _ => 1) windows prior inputs := by
  induction windows generalizing prior inputs with
  | nil => cases inputs <;> rfl
  | cons w windows ih =>
    obtain ⟨w, output⟩ := w
    cases inputs with
    | nil => rfl
    | cons input inputs =>
      simp only [axisInputWeight, a3InputWeight, ih, mul_one]

theorem pathPairs_fst {ι : Type} (lp : List (ι × List Bool)) (iL : List (List Bool))
    (hl : iL.length = lp.length) :
    ((lp.zip iL).map (fun p => (p.2.reverse, p.1.2))).map Prod.fst = iL.map List.reverse := by
  rw [List.map_map, show (Prod.fst ∘ fun p : (ι × List Bool) × List Bool => (p.2.reverse, p.1.2)) =
    List.reverse ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip (by omega)]

theorem pathPairs_snd {ι : Type} (lp : List (ι × List Bool)) (iL : List (List Bool))
    (hl : iL.length = lp.length) :
    ((lp.zip iL).map (fun p => (p.2.reverse, p.1.2))).map Prod.snd = lp.map Prod.snd := by
  rw [List.map_map, show (Prod.snd ∘ fun p : (ι × List Bool) × List Bool => (p.2.reverse, p.1.2)) =
    Prod.snd ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip (by omega)]

theorem pathPairs_lengths {ι : Type} (lp : List (ι × List Bool)) (iL : List (List Bool))
    (hlp2 : ∀ q ∈ lp, q.2.length = 16) (hbL : ∀ i ∈ iL, i.length = 16) :
    ∀ w ∈ (lp.zip iL).map (fun p => (p.2.reverse, p.1.2)), w.2.length = w.1.length := by
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  have hz := List.of_mem_zip hp
  simp only [List.length_reverse, hlp2 p.1 hz.1, hbL p.2 hz.2]

theorem reversed_inputs_length (iL : List (List Bool)) (hbL : ∀ i ∈ iL, i.length = 16) :
    (iL.map List.reverse).flatten.length = 16 * iL.length := by
  rw [fixed_windows_flatten_length 16 _ (fun j hj => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj
    simpa only [List.length_reverse] using hbL y hy), List.length_map]

/-- **O3s's left axis along its windows.** The first window (prior []), the left windows `lp` along
their bank inputs `iL`, and the split window's left bits `splitIn` with all earlier left outputs as
prior (newest first) together carry the full kernel of the axis. -/
theorem o3sLeft_amplitude {ι : Type} (dir : PhaseDir) (firstIn firstOut : List Bool)
    (hf : firstOut.length = firstIn.length) (lp : List (ι × List Bool)) (iL : List (List Bool))
    (hlL : iL.length = lp.length) (hlp2 : ∀ q ∈ lp, q.2.length = 16)
    (hbL : ∀ i ∈ iL, i.length = 16) (splitIn bl : List Bool) (hs : bl.length = splitIn.length) :
    fourierBitAmplitude dir firstIn.reverse List.nil firstOut *
        windowFourierAmplitude dir ((lp.zip iL).map (fun p => (p.2.reverse, p.1.2)))
          firstOut.reverse *
        fourierBitAmplitude dir splitIn (firstOut ++ (lp.map Prod.snd).flatten).reverse bl =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (firstIn.length + 16 * lp.length + splitIn.length)) *
        dyadicFourierKernel dir (firstIn.length + 16 * lp.length + splitIn.length)
          (fourierWordMSB (firstIn.reverse ++ (iL.map List.reverse).flatten ++ splitIn))
          (fourierWordLSB (firstOut ++ (lp.map Prod.snd).flatten ++ bl)) := by
  set pairs := (lp.zip iL).map (fun p => (p.2.reverse, p.1.2)) with hpairs
  have hpf : pairs.map Prod.fst = iL.map List.reverse := pathPairs_fst lp iL hlL
  have hps : pairs.map Prod.snd = lp.map Prod.snd := pathPairs_snd lp iL hlL
  have hpl : ∀ w ∈ pairs, w.2.length = w.1.length := pathPairs_lengths lp iL hlp2 hbL
  have hW : ∀ w ∈ (firstIn.reverse, firstOut) :: (pairs ++ [(splitIn, bl)]),
      w.2.length = w.1.length := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp only [List.length_reverse, hf]
    · rcases List.mem_append.mp hw with hw | hw
      · exact hpl w hw
      · rw [List.mem_singleton.mp hw]
        exact hs
  have hfst : (((firstIn.reverse, firstOut) :: (pairs ++ [(splitIn, bl)])).map Prod.fst).flatten =
      firstIn.reverse ++ (iL.map List.reverse).flatten ++ splitIn := by
    simp only [List.map_cons, List.map_append, List.map_nil, List.flatten_cons, List.flatten_append,
      List.flatten_nil, List.append_nil, hpf, List.append_assoc]
  have hsnd : (((firstIn.reverse, firstOut) :: (pairs ++ [(splitIn, bl)])).map Prod.snd).flatten =
      firstOut ++ (lp.map Prod.snd).flatten ++ bl := by
    simp only [List.map_cons, List.map_append, List.map_nil, List.flatten_cons, List.flatten_append,
      List.flatten_nil, List.append_nil, hps, List.append_assoc]
  have hlen : (firstIn.reverse ++ (iL.map List.reverse).flatten ++ splitIn).length =
      firstIn.length + 16 * lp.length + splitIn.length := by
    rw [List.length_append, List.length_append, List.length_reverse,
      reversed_inputs_length iL hbL, hlL]
  have hprior : (pairs.map Prod.snd).flatten.reverse ++ (firstOut.reverse ++ List.nil) =
      (firstOut ++ (lp.map Prod.snd).flatten).reverse := by
    rw [hps, List.append_nil, List.reverse_append]
  have h := windowFourierAmplitude_kernel dir ((firstIn.reverse, firstOut) :: (pairs ++ [(splitIn, bl)])) hW
  rw [hfst, hsnd, hlen, windowFourierAmplitude, windowFourierAmplitude_snoc, hprior,
    List.append_nil] at h
  rw [← h, mul_assoc]

/-- **O3s's coefficient.** Along fixed outputs (the first window's `firstOut`, the left path `lp`,
the split window's `bl` and `br`, the right path `rp`) and bank inputs (`firstIn`, `iL`, the split
window's `input`, `iR`), the product of O3s's window weights — the first window, the 15 left
windows, the split window (its 9 left bits with the 256 earlier left bits as prior, the right offset
phase of axis indices 0..6, its 7 right bits with prior []), the 13 right windows with their offsets
— is the right side of A3's `a3Weight_kernel` at O3s's register words: the 265-bit and 215-bit
kernels and the right offset `e^{2πi·φ₂·b}`. -/
theorem o3sWeight_kernel {ι : Type} (firstIn firstOut : List Bool) (hfi : firstIn.length = 16)
    (hfo : firstOut.length = 16) (lp : List (ι × List Bool)) (hlpl : lp.length = 15)
    (hlp2 : ∀ q ∈ lp, q.2.length = 16) (iL : List (List Bool)) (hlL : iL.length = lp.length)
    (hbL : ∀ i ∈ iL, i.length = 16) (input : List Bool) (hi : input.length = 16)
    (bl br : List Bool) (hbl : bl.length = 9) (hbr : br.length = 7)
    (rp : List (Fin 13 × List Bool)) (hrpf : rp.map Prod.fst = List.finRange 13)
    (hrp2 : ∀ q ∈ rp, q.2.length = 16) (iR : List (List Bool)) (hlR : iR.length = rp.length)
    (hbR : ∀ i ∈ iR, i.length = 16) :
    ((((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) *
          fourierBitAmplitude .inverse firstIn.reverse List.nil firstOut) *
        a3InputWeight (fun _ _ => 1) lp firstOut.reverse iL *
        (((((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 16) *
            (fourierBitAmplitude .inverse (input.reverse.take 9)
                (firstOut ++ (lp.map Prod.snd).flatten).reverse bl *
              (offsetWordPhase 12 (input.reverse.drop 9) 0 *
                fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br))) *
          a3InputWeight a3RightOffset rp br.reverse iR) =
      ((((((Real.sqrt 2)⁻¹:ℝ):ℂ)^265) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^215)) *
          (((((Real.sqrt 2)⁻¹:ℝ):ℂ)^265) * ((((Real.sqrt 2)⁻¹:ℝ):ℂ)^215))) *
        (dyadicFourierKernel .inverse 265
            (fourierWordMSB (firstIn.reverse ++ (iL.map List.reverse).flatten ++ input.reverse.take 9))
            (fourierWordLSB (firstOut ++ (lp.map Prod.snd).flatten ++ bl)) *
          (dyadicFourierKernel .inverse 215
              (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten))
              (fourierWordLSB (br ++ (rp.map Prod.snd).flatten)) *
            eigenvalue (a3RightPhase *
              (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten) : ℝ)))) := by
  set x : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hx
  have hrpl : rp.length = 13 := by rw [← List.length_map, hrpf]; simp
  have ht9 : (input.reverse.take 9).length = 9 := by simp [hi]
  have hd7 : (input.reverse.drop 9).length = 7 := by simp [hi]
  rw [a3InputWeight_amplitude _ lp _ iL hlL, a3InputWeight_amplitude _ rp _ iR hlR]
  have hone : ((lp.zip iL).map (fun p => (fun (_ : ι) (_ : List Bool) => (1:ℂ)) p.1.1 p.2)).prod = 1 := by
    simp
  have hrange : rp.map (fun p => p.1.val) = List.range' 0 rp.length := by
    rw [show (fun p : Fin 13 × List Bool => p.1.val) = (fun k : Fin 13 => k.val) ∘ Prod.fst from rfl,
      ← List.map_map, hrpf, List.map_coe_finRange_eq_range, hrpl, List.range_eq_range']
  rw [hone, offset_path_prod rp 0 hrange iR hlR hbR, Nat.mul_zero, Nat.add_zero]
  have hAL := o3sLeft_amplitude .inverse firstIn firstOut (by rw [hfo, hfi]) lp iL hlL hlp2 hbL
    (input.reverse.take 9) bl (by rw [hbl, ht9])
  rw [hfi, hlpl, ht9, show 16 + 16 * 15 + 9 = 265 from rfl] at hAL
  have hRf := pathPairs_fst rp iR hlR
  have hRs := pathPairs_snd rp iR hlR
  have hRl := pathPairs_lengths rp iR hrp2 hbR
  have hAR : fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br *
      windowFourierAmplitude .inverse ((rp.zip iR).map (fun p => (p.2.reverse, p.1.2))) br.reverse =
      x ^ 215 * dyadicFourierKernel .inverse 215
        (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten))
        (fourierWordLSB (br ++ (rp.map Prod.snd).flatten)) := by
    have h := windowFourierAmplitude_kernel .inverse
      ((input.reverse.drop 9, br) :: (rp.zip iR).map (fun p => (p.2.reverse, p.1.2)))
      (by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · simp [hd7, hbr]
        · exact hRl w hw)
    simp only [List.map_cons, List.flatten_cons, hRf, hRs, windowFourierAmplitude,
      List.append_nil] at h
    rw [h, List.length_append, hd7, reversed_inputs_length iR hbR, hlR, hrpl]
  have hoff : offsetWordPhase 12 (input.reverse.drop 9) 0 *
      offsetWordPhase 12 (iR.map List.reverse).flatten 7 =
      eigenvalue (a3RightPhase *
        (fourierWordMSB (input.reverse.drop 9 ++ (iR.map List.reverse).flatten) : ℝ)) := by
    rw [← a3RightPhase_eigenvalue _ (by
        rw [List.length_append, hd7, reversed_inputs_length iR hbR, hlR, hrpl]),
      offsetWordPhase_append, hd7]
  rw [hlpl, hrpl]
  calc _ = x ^ 16 * x ^ (16 * 15) * x ^ 16 * x ^ (16 * 13) *
        (fourierBitAmplitude .inverse firstIn.reverse List.nil firstOut *
          windowFourierAmplitude .inverse ((lp.zip iL).map (fun p => (p.2.reverse, p.1.2)))
            firstOut.reverse *
          fourierBitAmplitude .inverse (input.reverse.take 9)
            (firstOut ++ (lp.map Prod.snd).flatten).reverse bl) *
        (fourierBitAmplitude .inverse (input.reverse.drop 9) List.nil br *
          windowFourierAmplitude .inverse ((rp.zip iR).map (fun p => (p.2.reverse, p.1.2)))
            br.reverse) *
        (offsetWordPhase 12 (input.reverse.drop 9) 0 *
          offsetWordPhase 12 (iR.map List.reverse).flatten 7) := by
        ring
    _ = _ := by
      rw [hAL, hAR, hoff]
      ring

/-- **O3s's input sum regroups as the two register values** (MSB first): the first window's 16
inputs, the 15 left windows' inputs and the split window's 9 left inputs form the 265-bit left
value; the split window's 7 right inputs and the 13 right windows' inputs the 215-bit right value
(A3's `a3_inputs_regroup` for O3's order). -/
theorem o3s_inputs_regroup {M : Type} [AddCommMonoid M] (f : List Bool → List Bool → M) :
    ((fourierOutcomes 16).map (fun firstIn =>
      ((axisInputWords 15).map (fun iL =>
        ((fourierOutcomes 16).map (fun input =>
          ((axisInputWords 13).map (fun iR =>
            f (firstIn.reverse ++ (iL.map List.reverse).flatten ++ input.reverse.take 9)
              (input.reverse.drop 9 ++ (iR.map List.reverse).flatten))).sum)).sum)).sum)).sum =
      ((fourierOutcomes 265).map (fun xL =>
        ((fourierOutcomes 215).map (fun xR => f xL xR)).sum)).sum := by
  -- the split window's input and the right windows' inputs, after a fixed left prefix `p`
  have hsplit (p : List Bool) :
      ((fourierOutcomes 16).map (fun input =>
        ((axisInputWords 13).map (fun iR =>
          f (p ++ input.reverse.take 9)
            (input.reverse.drop 9 ++ (iR.map List.reverse).flatten))).sum)).sum =
      ((fourierOutcomes 9).map (fun u =>
        ((fourierOutcomes 7).map (fun v =>
          ((fourierOutcomes (16 * 13)).map (fun c => f (p ++ u) (v ++ c))).sum)).sum)).sum := by
    rw [sum_outcomes_reverse 16, show (16:Nat) = 9 + 7 from rfl, sum_outcomes_append 9 7]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u hu
    have hl := (fourierOutcomes_mem 9 u).mp hu
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    rw [List.reverse_reverse, List.take_left' hl, List.drop_left' hl]
    exact sum_axisInputWords_flat 13 (fun c => f (p ++ u) (v ++ c))
  calc _ = ((fourierOutcomes 16).map (fun firstIn =>
          ((axisInputWords 15).map (fun iL =>
            ((fourierOutcomes 9).map (fun u =>
              ((fourierOutcomes 7).map (fun v =>
                ((fourierOutcomes (16 * 13)).map (fun c =>
                  f (firstIn.reverse ++ (iL.map List.reverse).flatten ++ u)
                    (v ++ c))).sum)).sum)).sum)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro firstIn _
        apply congrArg List.sum
        apply List.map_congr_left
        intro iL _
        exact hsplit _
    _ = ((fourierOutcomes 16).map (fun a =>
          ((fourierOutcomes (16 * 15)).map (fun b =>
            ((fourierOutcomes 9).map (fun u =>
              ((fourierOutcomes 7).map (fun v =>
                ((fourierOutcomes (16 * 13)).map (fun c =>
                  f (a ++ b ++ u) (v ++ c))).sum)).sum)).sum)).sum)).sum := by
        conv_lhs => rw [sum_outcomes_reverse 16]
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        rw [List.reverse_reverse]
        exact sum_axisInputWords_flat 15 (fun b => ((fourierOutcomes 9).map (fun u =>
          ((fourierOutcomes 7).map (fun v =>
            ((fourierOutcomes (16 * 13)).map (fun c => f (a ++ b ++ u) (v ++ c))).sum)).sum)).sum)
    _ = _ := by
        symm
        rw [show (265:Nat) = 16 + 16 * 15 + 9 from rfl, sum_outcomes_append (16 + 16 * 15) 9,
          sum_outcomes_append 16 (16 * 15)]
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        apply congrArg List.sum
        apply List.map_congr_left
        intro b _
        apply congrArg List.sum
        apply List.map_congr_left
        intro u _
        exact sum_outcomes_append 7 (16 * 13) (fun xR => f (a ++ b ++ u) xR)

/-- **O3s's output sum regroups as the two output words**: the first window's 16 bits, the 15 left
windows' bits and the split window's 9 left bits form the 265-bit left word; the split window's 7
right bits and the 13 right windows' bits the 215-bit right word (A3's `sum_outputPaths`). -/
theorem o3s_outputs_regroup {ιL ιR M : Type} [AddCommMonoid M] (wsL : List ιL)
    (hL : wsL.length = 15) (wsR : List ιR) (hR : wsR.length = 13) (f : List Bool → List Bool → M) :
    ((fourierOutcomes 16).map (fun firstOut =>
      ((outputPaths wsL).map (fun lp =>
        ((fourierOutcomes 9).map (fun bl =>
          ((fourierOutcomes 7).map (fun br =>
            ((outputPaths wsR).map (fun rp =>
              f (firstOut ++ (lp.map Prod.snd).flatten ++ bl)
                (br ++ (rp.map Prod.snd).flatten))).sum)).sum)).sum)).sum)).sum =
      ((fourierOutcomes 265).map (fun yL =>
        ((fourierOutcomes 215).map (fun yR => f yL yR)).sum)).sum := by
  calc _ = ((fourierOutcomes 16).map (fun a =>
          ((fourierOutcomes (16 * 15)).map (fun b =>
            ((fourierOutcomes 9).map (fun u =>
              ((fourierOutcomes 7).map (fun v =>
                ((fourierOutcomes (16 * 13)).map (fun c =>
                  f (a ++ b ++ u) (v ++ c))).sum)).sum)).sum)).sum)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        have hl := sum_outputPaths wsL (fun b => ((fourierOutcomes 9).map (fun u =>
          ((fourierOutcomes 7).map (fun v =>
            ((fourierOutcomes (16 * 13)).map (fun c => f (a ++ b ++ u) (v ++ c))).sum)).sum)).sum)
        rw [hL] at hl
        rw [← hl]
        apply congrArg List.sum
        apply List.map_congr_left
        intro lp _
        apply congrArg List.sum
        apply List.map_congr_left
        intro u _
        apply congrArg List.sum
        apply List.map_congr_left
        intro v _
        have hr := sum_outputPaths wsR (fun c => f (a ++ (lp.map Prod.snd).flatten ++ u) (v ++ c))
        rw [hR] at hr
        exact hr
    _ = _ := by
        symm
        rw [show (265:Nat) = 16 + 16 * 15 + 9 from rfl, sum_outcomes_append (16 + 16 * 15) 9,
          sum_outcomes_append 16 (16 * 15)]
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        apply congrArg List.sum
        apply List.map_congr_left
        intro b _
        apply congrArg List.sum
        apply List.map_congr_left
        intro u _
        exact sum_outcomes_append 7 (16 * 13) (fun yR => f (a ++ b ++ u) yR)

/-! ## 5. Non-vacuity (AGENTS §6) -/

/-- The bit-level instances apply to actual words: 265-bit and 215-bit words exist. -/
theorem o3sRegroup_words_hyps :
    (List.replicate 265 false).length = 265 ∧ (List.replicate 215 false).length = 215 :=
  ⟨by rw [List.length_replicate], by rw [List.length_replicate]⟩

/-- The instances are not trivially zero: O3s's left-axis amplitude at prior [] is nonzero for every
pair of 265-bit words (so is O3's, by `o3s_o3_left_regroup`). -/
theorem o3sLeftWindows_kernel_ne_zero (dir : PhaseDir) (xs ys : List Bool) (hx : xs.length = 265)
    (hy : ys.length = 265) : windowFourierAmplitude dir (o3sLeftWindows xs ys) List.nil ≠ 0 := by
  rw [o3sLeftWindows_kernel dir xs ys hx hy]
  apply mul_ne_zero
  · apply pow_ne_zero
    simp
  · unfold dyadicFourierKernel phaseCoeff
    exact pow_ne_zero _ (Complex.exp_ne_zero _)

/-- The hypotheses of `o3sWeight_kernel` hold for actual lists (and so those of `o3sLeft_amplitude`,
which it applies). -/
theorem o3sWeight_kernel_hyps :
    ∃ (firstIn firstOut : List Bool) (lp : List (Unit × List Bool)) (iL : List (List Bool))
      (input bl br : List Bool) (rp : List (Fin 13 × List Bool)) (iR : List (List Bool)),
      firstIn.length = 16 ∧ firstOut.length = 16 ∧ lp.length = 15 ∧ (∀ q ∈ lp, q.2.length = 16) ∧
      iL.length = lp.length ∧ (∀ i ∈ iL, i.length = 16) ∧ input.length = 16 ∧ bl.length = 9 ∧
      br.length = 7 ∧ rp.map Prod.fst = List.finRange 13 ∧ (∀ q ∈ rp, q.2.length = 16) ∧
      iR.length = rp.length ∧ (∀ i ∈ iR, i.length = 16) := by
  refine ⟨List.replicate 16 false, List.replicate 16 false,
    List.replicate 15 ((), List.replicate 16 false), List.replicate 15 (List.replicate 16 false),
    List.replicate 16 false, List.replicate 9 false, List.replicate 7 false,
    (List.finRange 13).map (fun k => (k, List.replicate 16 false)),
    List.replicate 13 (List.replicate 16 false), ?_⟩
  simp [Function.comp_def]

/-- The hypotheses of `o3s_outputs_regroup` hold: index lists of lengths 15 and 13 exist. -/
theorem o3s_outputs_regroup_hyps :
    (List.replicate 15 ()).length = 15 ∧ (List.finRange 13).length = 13 := by
  simp

end
end ShorECDLP.Paper2607_13816.ChallengeMigration
