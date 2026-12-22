import ShorECDLP.Submission.Naive.Distributed.Round
import ShorECDLP.Submission.Naive.Challenge.Certificate

/-!
# 26-round 3-QPU distributed Shor entry and official certificates

Composes 26 independent rounds of `distributedRoundProgram` into
`distributedNaiveEntry`, defines the corresponding `distributedDecodeLayout`,
proves ≥ 99% end-to-end verified ECDLP recovery probability across all
non-identity secp256k1 public keys `Q = d • G`, and proves both
`DistributedCertificate` and `DistributedExtendedCertificate` against
`officialDistributedLimits`.
-/

namespace ShorECDLP.NaiveDistributed

open Classical
open ShorECDLP.Quantum ShorECDLP.Secp256k1 ShorECDLP.Distributed
open ShorECDLP.Challenge ShorECDLP.NaiveChallenge

noncomputable section

/-! ## 26-round repeated distributed program -/

def distributedRepeatFixed (a : DistributedCircuit) : Nat → DistributedCircuit
  | 0 => .done
  | n + 1 => a.seq (distributedRepeatFixed a n)

def distributedRepeatedProgram :
    (count cursor : Nat) → DistributedStraight 512 cursor (cursor + count * 209700)
  | 0, cursor => DistributedStraight.castFinish (by omega) .done
  | count + 1, cursor =>
    DistributedStraight.castFinish (by omega)
      ((distributedRoundProgram cursor).append
        (distributedRepeatedProgram count (cursor + 209700)))

theorem distributedRepeatedProgram_instantiate (count cursor : Nat)
    (read : ConstantBit 512 → Bool) (history : Fin cursor → Bool) :
    (distributedRepeatedProgram count cursor).instantiate read history =
      distributedRepeatFixed (distributedRoundNative read) count := by
  induction count generalizing cursor with
  | zero =>
    simp [distributedRepeatedProgram, DistributedStraight.instantiate_castFinish,
      DistributedStraight.instantiate, distributedRepeatFixed]
  | succ count ih =>
    rw [distributedRepeatedProgram, DistributedStraight.instantiate_castFinish,
      distributedStraight_append_constant _ _ read
        (distributedRepeatFixed (distributedRoundNative read) count)
        (fun h => ih (cursor + 209700) h),
      distributedRoundProgram_instantiate]
    rfl

attribute [local irreducible] distributedRoundProgram distributedQpus naivePowerTable
  DistributedStraight.Placed

theorem distributedRepeatedProgram_placed (count cursor : Nat) :
    (distributedRepeatedProgram count cursor).Placed distributedQpus := by
  induction count generalizing cursor with
  | zero =>
    rw [distributedRepeatedProgram, DistributedStraight.placed_castFinish]
    unfold DistributedStraight.Placed
    trivial
  | succ count ih =>
    simp only [distributedRepeatedProgram, DistributedStraight.placed_castFinish]
    exact DistributedStraight.placed_append
      (distributedRoundProgram_placed cursor) (ih (cursor + 209700))

theorem distributedRepeatedProgram_networkPlaced (count cursor : Nat) :
    (distributedRepeatedProgram count cursor).NetworkPlaced
      distributedQpus .ring distributedCommPorts := by
  induction count generalizing cursor with
  | zero =>
    rw [distributedRepeatedProgram, DistributedStraight.networkPlaced_castFinish]
    unfold DistributedStraight.NetworkPlaced
    trivial
  | succ count ih =>
    simp only [distributedRepeatedProgram, DistributedStraight.networkPlaced_castFinish]
    exact DistributedStraight.networkPlaced_append
      (distributedRoundProgram_networkPlaced cursor) (ih (cursor + 209700))

theorem distributedRepeatedProgram_crossQpuCbits_le (count cursor : Nat)
    (mo : Fin cursor → Option Nat) :
    (distributedRepeatedProgram count cursor).crossQpuCbits distributedQpus mo ≤ count * 2048 := by
  induction count generalizing cursor with
  | zero =>
    rw [distributedRepeatedProgram, DistributedStraight.crossQpuCbits_castFinish]
    exact Nat.zero_le _
  | succ count ih =>
    simp only [distributedRepeatedProgram, DistributedStraight.crossQpuCbits_castFinish]
    have h1 := DistributedStraight.crossQpuCbits_append_le distributedQpus mo
      (distributedRoundProgram cursor) (distributedRepeatedProgram count (cursor + 209700))
    have h2 := distributedRoundProgram_crossQpuCbits_le cursor mo
    have h3 := ih (cursor + 209700)
      (DistributedStraight.recordOwners distributedQpus mo (distributedRoundProgram cursor))
    omega

theorem distributedRepeatedProgram_gateSlots_le (count cursor : Nat) :
    (distributedRepeatedProgram count cursor).gateSlots ≤ count * 139264031910912 := by
  induction count generalizing cursor with
  | zero =>
    simp only [distributedRepeatedProgram, DistributedStraight.gateSlots_castFinish,
      DistributedStraight.gateSlots, Nat.zero_mul, le_refl]
  | succ count ih =>
    have h1 := distributedRoundProgram_gateSlots_le cursor
    have h2 := ih (cursor + 209700)
    simp only [distributedRepeatedProgram, DistributedStraight.gateSlots_castFinish,
      DistributedStraight.gateSlots_append]
    omega

theorem distributedRepeatedProgram_eprSlots (count cursor : Nat) :
    (distributedRepeatedProgram count cursor).eprSlots = count * 1024 := by
  induction count generalizing cursor with
  | zero =>
    simp only [distributedRepeatedProgram, DistributedStraight.eprSlots_castFinish,
      DistributedStraight.eprSlots, Nat.zero_mul]
  | succ count ih =>
    simp only [distributedRepeatedProgram, DistributedStraight.eprSlots_castFinish,
      DistributedStraight.eprSlots_append, distributedRoundProgram_eprSlots, ih]
    omega

theorem distributedRepeatedProgram_tSlots (count cursor : Nat) :
    (distributedRepeatedProgram count cursor).tSlots = count * 343001514760448 := by
  induction count generalizing cursor with
  | zero =>
    simp only [distributedRepeatedProgram, DistributedStraight.tSlots_castFinish,
      DistributedStraight.tSlots, Nat.zero_mul]
  | succ count ih =>
    simp only [distributedRepeatedProgram, DistributedStraight.tSlots_castFinish,
      DistributedStraight.tSlots_append, distributedRoundProgram_tSlots, ih]
    omega

/-! ## Submitted distributed entry and decoder layout -/

def distributedNaiveEntry : DistributedEntry where
  qpus := distributedQpus
  topology := .ring
  commPorts := distributedCommPorts
  coefficients := naivePowerTable
  finalCursor := 0 + 26 * 209700
  program := DistributedStraight.castTable naivePowerTable_length.symm
    (distributedRepeatedProgram 26 0)

def distributedTrialPositions (t : Fin 26) : TrialPositions repeatedDecoderParams where
  left := ⟨(List.range' (t.val * 209700 + 2048) 256).toArray, by simp [repeatedDecoderParams]⟩
  right := ⟨(List.range' (t.val * 209700 + 2304) 256).toArray, by simp [repeatedDecoderParams]⟩

def distributedDecodeLayout : DecodeLayout where
  kind := .nearestPair
  params := repeatedDecoderParams
  trials := List.ofFn distributedTrialPositions
  trials_le := by simp

def distributedNaiveBounds : DistributedBounds where
  tModel := 8918039383771648
  realisticTModel := 8918039823181944
  allGates := 3620864829683712
  entanglement := 26624
  crossQpuCbits := 53248
  numQpus := 3
  totalQubits := 207140
  maxQubitsPerQpu := 206624
  maxCommQubitsPerQpu := 513
  measurements := 5452200

def distributedNaiveExtendedBounds : ExtendedBounds :=
  ⟨1274005626253092, 3620864829683712⟩

/-! ## Entry instantiation, placement, and resource bounds -/

theorem distributedNaiveEntry_instantiate (Q : Point) :
    distributedNaiveEntry.instantiate Q =
      distributedRepeatFixed (distributedRoundNative (readConstant naivePowerCoefficient Q)) 26 := by
  dsimp only [DistributedEntry.instantiate, distributedNaiveEntry]
  rw [DistributedStraight.instantiate_castTable, naivePowerTable_read,
    distributedRepeatedProgram_instantiate]

theorem distributedNaiveEntry_placed :
    distributedNaiveEntry.program.Placed distributedNaiveEntry.qpus := by
  dsimp only [distributedNaiveEntry]
  rw [DistributedStraight.placed_castTable]
  exact distributedRepeatedProgram_placed 26 0

theorem distributedNaiveEntry_networkPlaced :
    distributedNaiveEntry.program.NetworkPlaced
      distributedNaiveEntry.qpus distributedNaiveEntry.topology distributedNaiveEntry.commPorts := by
  dsimp only [distributedNaiveEntry]
  rw [DistributedStraight.networkPlaced_castTable]
  exact distributedRepeatedProgram_networkPlaced 26 0

theorem distributedNaiveEntry_crossQpuCbits_le :
    distributedNaiveEntry.program.crossQpuCbits distributedNaiveEntry.qpus Fin.elim0 ≤ 53248 := by
  dsimp only [distributedNaiveEntry]
  rw [DistributedStraight.crossQpuCbits_castTable]
  exact (distributedRepeatedProgram_crossQpuCbits_le 26 0 Fin.elim0).trans (by decide)

theorem distributedRepeatFixed_realisticTCount_le (a : DistributedCircuit) (n : Nat) :
    (distributedRepeatFixed a n).realisticTCount ≤ n * a.realisticTCount := by
  have hseq : ∀ (x y : DistributedCircuit),
      (x.seq y).realisticTCount ≤ x.realisticTCount + y.realisticTCount := by
    intro x y
    induction x with
    | done => simp [DistributedCircuit.seq, DistributedCircuit.realisticTCount]
    | unitary _ _ ih => simp only [DistributedCircuit.seq, DistributedCircuit.realisticTCount]; omega
    | xMeasureReset _ _ _ ihf iht => simp only [DistributedCircuit.seq, DistributedCircuit.realisticTCount]; omega
    | epr _ _ _ ih => simp only [DistributedCircuit.seq, DistributedCircuit.realisticTCount]; exact ih
  induction n with
  | zero => simp [distributedRepeatFixed, DistributedCircuit.realisticTCount]
  | succ n ih =>
    simp only [distributedRepeatFixed]
    have h1 := hseq a (distributedRepeatFixed a n)
    have hmul : (n + 1) * a.realisticTCount = n * a.realisticTCount + a.realisticTCount :=
      Nat.succ_mul _ _
    omega

attribute [local irreducible] distributedRepeatedProgram

theorem distributedNaiveEntry_gateSlots_le :
    distributedNaiveEntry.program.gateSlots ≤ 3620864829683712 := by
  dsimp only [distributedNaiveEntry]
  rw [DistributedStraight.gateSlots_castTable]
  exact (distributedRepeatedProgram_gateSlots_le 26 0).trans (by decide)

theorem distributedNaiveEntry_eprSlots :
    distributedNaiveEntry.program.eprSlots = 26624 := by
  dsimp only [distributedNaiveEntry]
  rw [DistributedStraight.eprSlots_castTable, distributedRepeatedProgram_eprSlots]

theorem distributedNaiveEntry_tSlots :
    distributedNaiveEntry.program.tSlots = 8918039383771648 := by
  dsimp only [distributedNaiveEntry]
  rw [DistributedStraight.tSlots_castTable, distributedRepeatedProgram_tSlots]

/-! ## Independent 26-round repetition probability for distributed circuits -/

private theorem dist_norm_smul (c : ℂ) (ψ : State) : normSq (c • ψ) = Complex.normSq c * normSq ψ := by
  unfold normSq
  rw [inner_smul_smul, ← Complex.normSq_eq_conj_mul_self]
  simp

private theorem dist_mass_smul (I : Instrument) (c : ℂ) (ψ : State) :
    Instrument.bornMass I (c • ψ) = Complex.normSq c * Instrument.bornMass I ψ := by
  unfold Instrument.bornMass
  simp only [map_smul, dist_norm_smul]
  rw [List.sum_map_mul_left]

private theorem dist_mass_seq_product (I J : Instrument)
    (hI : ∀ b ∈ I, b.kraus (ket zeroBasisState) =
      (b.kraus (ket zeroBasisState)) zeroBasisState • ket zeroBasisState) :
    Instrument.bornMass (Instrument.seq I J) (ket zeroBasisState) =
      Instrument.bornMass I (ket zeroBasisState) * Instrument.bornMass J (ket zeroBasisState) := by
  induction I with
  | nil => simp [Instrument.seq, Instrument.bornMass]
  | cons b I ih =>
    have hb := hI b List.mem_cons_self
    have ht := ih (fun c hc => hI c (List.mem_cons_of_mem _ hc))
    have hm : Instrument.bornMass (J.map b.seq) (ket zeroBasisState) =
        normSq (b.kraus (ket zeroBasisState)) * Instrument.bornMass J (ket zeroBasisState) := by
      calc
        _ = Instrument.bornMass J (b.kraus (ket zeroBasisState)) := by
          simp only [Instrument.bornMass, List.map_map]; rfl
        _ = _ := by rw [hb, dist_mass_smul, dist_norm_smul, normSq_ket, mul_one]
    simp only [Instrument.seq, List.flatMap_cons, Instrument.bornMass, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, add_mul] at *
    exact congrArg₂ (· + ·) hm ht

private theorem dist_filter_pair (I J : Instrument) (p q z : InstrumentBranch → Bool)
    (hz : ∀ b ∈ I, ∀ c ∈ J, z (b.seq c) = (p b && q c)) :
    (Instrument.seq I J).filter z = Instrument.seq (I.filter p) (J.filter q) := by
  induction I with
  | nil => rfl
  | cons b I ih =>
    have hm : (J.map b.seq).filter z = if p b then (J.filter q).map b.seq else [] := by
      rw [List.filter_map]
      have he : J.filter (z ∘ b.seq) = J.filter (fun c => p b && q c) := by
        apply List.filter_congr
        intro c hc
        exact hz b List.mem_cons_self c hc
      rw [he]
      cases p b <;> simp
    have ht := ih (fun b hb c hc => hz b (List.mem_cons_of_mem _ hb) c hc)
    unfold Instrument.seq at ht
    cases hp : p b <;> simp [Instrument.seq, List.filter_append, hm, hp, ht]

private theorem dist_mass_complement (I : Instrument) (p : InstrumentBranch → Bool) (ψ : State) :
    Instrument.bornMass (I.filter p) ψ + Instrument.bornMass (I.filter (fun b => !p b)) ψ =
      Instrument.bornMass I ψ := by
  induction I with
  | nil => simp [Instrument.bornMass]
  | cons b I ih => cases h : p b <;> simp [Instrument.bornMass, h] at * <;> linarith

private theorem distributedRepeatFixed_total (a : DistributedCircuit)
    (hI : ∀ b ∈ a.run, b.kraus (ket zeroBasisState) =
      (b.kraus (ket zeroBasisState)) zeroBasisState • ket zeroBasisState)
    (hM : Instrument.bornMass a.run (ket zeroBasisState) = 1) (n : Nat) :
    Instrument.bornMass (distributedRepeatFixed a n).run (ket zeroBasisState) = 1 := by
  induction n with
  | zero => simp [distributedRepeatFixed, DistributedCircuit.run, Instrument.bornMass, normSq_ket]
  | succ n ih =>
    rw [distributedRepeatFixed, DistributedCircuit.run_seq, dist_mass_seq_product _ _ hI,
      hM, ih, mul_one]

private theorem distributedRepeatFixedFailed_mass (a : DistributedCircuit) (width : Nat)
    (accept : List Bool → Bool)
    (hLen : ∀ b ∈ a.run, b.history.length = width)
    (hI : ∀ b ∈ a.run, b.kraus (ket zeroBasisState) =
      (b.kraus (ket zeroBasisState)) zeroBasisState • ket zeroBasisState) (n : Nat) :
    Instrument.bornMass ((distributedRepeatFixed a n).run.filter
      (fun b => repeatFailed width accept n b.history)) (ket zeroBasisState) =
      (Instrument.bornMass (a.run.filter (fun b => !accept b.history)) (ket zeroBasisState)) ^ n := by
  induction n with
  | zero =>
    simp [distributedRepeatFixed, repeatFailed, DistributedCircuit.run,
      Instrument.bornMass, normSq_ket]
  | succ n ih =>
    rw [distributedRepeatFixed, DistributedCircuit.run_seq]
    rw [dist_filter_pair _ _ (fun b => !accept b.history)
      (fun b => repeatFailed width accept n b.history) _ (by
        intro b hb c _
        simp [repeatFailed, InstrumentBranch.seq, ← hLen b hb])]
    rw [dist_mass_seq_product _ _ (fun b hb => hI b (List.mem_filter.mp hb).1), ih, pow_succ]
    exact mul_comm _ _

theorem distributedRepeatFixedSuccess_mass (a : DistributedCircuit) (width : Nat)
    (accept : List Bool → Bool)
    (hLen : ∀ b ∈ a.run, b.history.length = width)
    (hI : ∀ b ∈ a.run, b.kraus (ket zeroBasisState) =
      (b.kraus (ket zeroBasisState)) zeroBasisState • ket zeroBasisState)
    (hM : Instrument.bornMass a.run (ket zeroBasisState) = 1) (n : Nat) :
    Instrument.bornMass ((distributedRepeatFixed a n).run.filter
      (fun b => !repeatFailed width accept n b.history)) (ket zeroBasisState) =
      independentRetrySuccessProbability
        (Instrument.bornMass (a.run.filter (fun b => accept b.history)) (ket zeroBasisState)) n := by
  have hm := dist_mass_complement a.run (fun b => accept b.history) (ket zeroBasisState)
  rw [hM] at hm
  have hf := distributedRepeatFixedFailed_mass a width accept hLen hI n
  have hc := dist_mass_complement (distributedRepeatFixed a n).run
    (fun b => repeatFailed width accept n b.history) (ket zeroBasisState)
  rw [distributedRepeatFixed_total a hI hM n, hf] at hc
  have he : Instrument.bornMass (a.run.filter (fun b => !accept b.history)) (ket zeroBasisState) =
      1 - Instrument.bornMass (a.run.filter (fun b => accept b.history)) (ket zeroBasisState) := by
    linarith
  rw [he] at hc
  unfold independentRetrySuccessProbability
  linarith

theorem distributedRepeatFixed_history_length (a : DistributedCircuit) (width : Nat)
    (hLen : ∀ b ∈ a.run, b.history.length = width) (n : Nat)
    (b : InstrumentBranch) (hb : b ∈ (distributedRepeatFixed a n).run) :
    b.history.length = n * width := by
  induction n generalizing b with
  | zero =>
    simp [distributedRepeatFixed, DistributedCircuit.run] at hb
    subst b
    simp
  | succ n ih =>
    rw [distributedRepeatFixed, DistributedCircuit.run_seq] at hb
    obtain ⟨first, hf, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp hb
    simp [InstrumentBranch.seq, hLen first hf, ih rest hr, Nat.succ_mul, Nat.add_comm]

/-! ## End-to-end verified decoding success -/

def distributedRepeatedSuccess (d : Nat) (history : List Bool) : Bool :=
  !repeatFailed 209700 (fun bits => naiveEvent d ((bits.drop 2048).take 512)) 26 history

theorem distributedRepeatedSuccess_iff (d : Nat) (history : List Bool) :
    distributedRepeatedSuccess d history = true ↔
      ∃ t : Fin 26, naiveEvent d ((history.drop (t.val * 209700 + 2048)).take 512) = true := by
  rw [distributedRepeatedSuccess, repeatFailed_success_iff]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    simpa only [List.drop_take, List.drop_drop, List.take_take,
      show min 512 (209700 - 2048) = 512 from rfl] using h
  · rintro ⟨t, h⟩
    refine ⟨t.val, t.isLt, ?_⟩
    simpa only [List.drop_take, List.drop_drop, List.take_take,
      show min 512 (209700 - 2048) = 512 from rfl] using h

theorem distributedTrialPositions_read (history : List Bool) (hl : history.length = 5452200)
    (t : Fin 26) :
    readWord history (distributedTrialPositions t).left.toList =
      some (bitsValue ((history.drop (t.val * 209700 + 2048)).take 256)) ∧
    readWord history (distributedTrialPositions t).right.toList =
      some (bitsValue ((history.drop (t.val * 209700 + 2304)).take 256)) := by
  have ht := t.isLt
  simp only [distributedTrialPositions, Vector.toList, List.toList_toArray]
  exact ⟨readWord_range history _ _ (by omega), readWord_range history _ _ (by omega)⟩

theorem distributed_success_verified (Q : Point) (d : Nat) (hd : Q = d • G)
    (history : List Bool) (hl : history.length = 5452200)
    (hs : distributedRepeatedSuccess d history = true) :
    (verifiedCandidate distributedDecodeLayout Q history).isSome = true := by
  obtain ⟨t, ht⟩ := (distributedRepeatedSuccess_iff d history).mp hs
  obtain ⟨ha, hb⟩ := distributedTrialPositions_read history hl t
  have hrec : recoveredPair d
      (bitsValue ((history.drop (t.val * 209700 + 2048)).take 256))
      (bitsValue ((history.drop (t.val * 209700 + 2304)).take 256)) = true := by
    simpa only [naiveEvent, pairEvent, List.take_take, List.drop_take, List.drop_drop,
      Nat.min_eq_left (by omega : 256 ≤ 512), show 512 - 256 = 256 from rfl,
      show t.val * 209700 + 2048 + 256 = t.val * 209700 + 2304 from by omega] using ht
  have hcand : (d : ZMod order) ∈ candidates distributedDecodeLayout history := by
    apply List.mem_flatMap.mpr
    refine ⟨distributedTrialPositions t, List.mem_ofFn.mpr ⟨t, rfl⟩, ?_⟩
    change (d : ZMod order) ∈ decodeTrial .nearestPair repeatedDecoderParams history
      (distributedTrialPositions t)
    simp only [decodeTrial, ha, hb, nearestPairCandidates, repeatedDecoderParams, ↓reduceIte]
    rw [of_decide_eq_true hrec]
    simp
  have he : (d : ZMod order).val • G = Q := by
    rw [hd, ZMod.val_natCast]
    exact nsmul_mod_order G (by simpa using dlogPoint_order 1) d
  unfold verifiedCandidate
  exact List.find?_isSome.mpr ⟨_, hcand, by simpa using he⟩

theorem distributedNaiveEntry_verified_success (Q : Point) (d : Nat)
    (hd : Q = d • G) (hn : Q ≠ 0) :
    (99 / 100 : ℝ) ≤ Instrument.bornMass
      ((distributedNaiveEntry.instantiate Q).run.filter
        (fun b => (verifiedCandidate distributedDecodeLayout Q b.history).isSome))
      (ket zeroBasisState) := by
  have hrep : (99 / 100 : ℝ) ≤ Instrument.bornMass
      ((distributedNaiveEntry.instantiate Q).run.filter
        (fun b => distributedRepeatedSuccess d b.history))
      (ket zeroBasisState) := by
    rw [distributedNaiveEntry_instantiate Q]
    simp only [distributedRepeatedSuccess]
    rw [distributedRepeatFixedSuccess_mass _ 209700 _
      (distributedRoundNative_history_length _)
      (distributedRoundNative_zero _)
      (distributedRoundNative_total _) 26]
    rw [distributedRoundNative_eventMass Q d hd]
    have hp := naiveObserved_success Q d hd hn
    calc
      (99 / 100 : ℝ) ≤ independentRetrySuccessProbability (41 / 250) 26 := by
        simpa [independentRetrySuccessProbability, naive_bound_value, naive_trialCount_value] using
          bitcoinECDLPSubmission.trialCount_correct
      _ ≤ _ := independentRetrySuccessProbability_mono 26 hp.2 hp.1
  apply hrep.trans
  apply bornMass_filter_mono
  intro b hb hs
  rw [distributedNaiveEntry_instantiate Q] at hb
  have hl : b.history.length = 5452200 := by
    have := distributedRepeatFixed_history_length _ 209700
      (distributedRoundNative_history_length _) 26 b hb
    omega
  exact distributed_success_verified Q d hd b.history hl hs

/-! ## Official distributed certificates -/

theorem distributedNaiveEntry_certificate :
    DistributedCertificate officialDistributedLimits distributedDecodeLayout
      distributedNaiveEntry distributedNaiveBounds where
  gateBudget := distributedNaiveEntry_gateSlots_le.trans (by decide)
  recordBudget := by simp only [distributedNaiveEntry, officialDistributedLimits]; norm_num
  tableBudget := by
    simpa only [distributedNaiveEntry, naivePowerTable_length] using
      (by decide : 512 ≤ officialDistributedLimits.coefficientRows)
  candidateBudget := by
    simp only [distributedDecodeLayout, List.length_ofFn, decoderCandidateLimit,
      officialDistributedLimits, budget55]
    norm_num
  entanglementBudget := by
    rw [distributedNaiveEntry_eprSlots]
    decide
  qpuBudget := by
    simp only [distributedNaiveEntry, distributedQpus_length, officialDistributedLimits]
    norm_num
  maxQubitsBudget := by
    simp only [distributedNaiveEntry, distributedQpus_peak, officialDistributedLimits]
    norm_num
  maxCommBudget := by
    simp only [distributedNaiveEntry, distributedCommPorts_peak, officialDistributedLimits]
    norm_num
  qpusNonempty := distributedQpus_nonempty
  qpusAllNonempty := distributedQpus_all_nonempty
  qpusDisjoint := distributedQpus_nodup
  commPortsAligned := by
    simp only [distributedNaiveEntry, distributedCommPorts_length, distributedQpus_length]
  commPortsSubset := distributedCommPorts_subset
  placed := distributedNaiveEntry_networkPlaced
  commBounds := by
    simp only [distributedNaiveEntry, distributedCommPorts_peak, distributedNaiveBounds]
    norm_num
  cbitBounds := distributedNaiveEntry_crossQpuCbits_le
  resources := by
    intro Q
    let read := readConstant distributedNaiveEntry.coefficients.get Q
    dsimp only [distributedResources, distributedNaiveBounds]
    have hq : distributedNaiveEntry.qpus.length ≤ 3 := by
      simp [distributedNaiveEntry, distributedQpus_length]
    have htot : totalQubits distributedNaiveEntry.qpus ≤ 207140 := by
      simp [distributedNaiveEntry, distributedQpus_total]
    have hp : peakQubits distributedNaiveEntry.qpus ≤ 206624 := by
      simp [distributedNaiveEntry, distributedQpus_peak]
    have ht : (distributedNaiveEntry.instantiate Q).tCount ≤ 8918039383771648 :=
      (DistributedStraight.tCount_le distributedNaiveEntry.program read Fin.elim0).trans
        (by rw [distributedNaiveEntry_tSlots])
    have hrt : (distributedNaiveEntry.instantiate Q).realisticTCount ≤ 8918039823181944 := by
      rw [distributedNaiveEntry_instantiate Q]
      have h1 := distributedRepeatFixed_realisticTCount_le
        (distributedRoundNative (readConstant naivePowerCoefficient Q)) 26
      have h2 := distributedRoundNative_realisticTCount_le Q
      omega
    have hg : (distributedNaiveEntry.instantiate Q).allGateCount ≤ 3620864829683712 :=
      (DistributedStraight.allGateCount_le distributedNaiveEntry.program read Fin.elim0).trans
        distributedNaiveEntry_gateSlots_le
    have he : (distributedNaiveEntry.instantiate Q).entanglementCount ≤ 26624 := by
      dsimp only [DistributedEntry.instantiate]
      rw [DistributedStraight.entanglementCount_eq distributedNaiveEntry.program read Fin.elim0,
        distributedNaiveEntry_eprSlots]
    have hm : (distributedNaiveEntry.instantiate Q).measurementCount ≤ 5452200 := by
      dsimp only [DistributedEntry.instantiate]
      rw [DistributedStraight.measurementCount distributedNaiveEntry.program read Fin.elim0]
      simp [distributedNaiveEntry]
    exact ⟨hq, htot, hp, ht, hrt, hg, he, hm⟩
  success := fun Q d hn hd => distributedNaiveEntry_verified_success Q d hd hn

theorem distributedNaiveEntry_extended_certificate :
    DistributedExtendedCertificate officialDistributedLimits distributedDecodeLayout
      distributedNaiveEntry distributedNaiveBounds distributedNaiveExtendedBounds :=
  distributedNaiveEntry_certificate.extend

end
end ShorECDLP.NaiveDistributed
