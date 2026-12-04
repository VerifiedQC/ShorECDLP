import ShorECDLP.Submission.«2607_13816».Challenge.C2Transfer
import ShorECDLP.Submission.«2607_13816».Challenge.HistoryExecution
import ShorECDLP.Framework.Quantum.AdaptiveDisjoint
import ShorECDLP.Framework.Quantum.AdaptiveFrame
import ShorECDLP.Framework.Quantum.CleanRelabel

/-!
# B3b, part 2: the generic transfer for an early read of an untouched flag

Design: `research/notes/B3-design.md` §3.3 (revision 2) and the independent instrument check of
`research/notes/review-B3-rev2.md`; task D-028.

The old program runs a block `F`, then `L`, `R` and a tail `T`. The new program runs `F` with the flag wire `f`
relabeled onto a borrowed wire `β` (`relabelStraight (Equiv.swap f β) F`), reads `β` in the Z basis (`H β`, then the
framework's X-measure/reset), and then runs `L'`, `R'`, `T'`.

* **The Z-read** (`b3b_bornMass_zread`). For a program `A` that never names `f`, each branch commutes with
  `xResetKraus f m ∘ H f` (`branch_reset_commute`, `branch_H_commute`), and the two outcomes keep the total mass
  (`normSq_xResetKraus_false_add_true`). This is the review's parallelogram identity: the old terminal X-read of `f`
  and the early Z-read give the same two summed masses.
* **The tails** (`b3b_bornMass_tail`). A well-formed tail keeps total mass, so an event that ignores the tail's
  records sees only the prefix. The old tail may read `f`; the new one need not.
* **The cursor shift** (`b3b_outerAxis_run`). `outerAxis` over windows whose instrument does not depend on the
  cursor or history (`hws`) has the same instrument at any two cursors whose prior lists read the same bits. An
  arbitrary `OuterWindow` can change its gates with the cursor (`B3Rev2Review.cursorCounterexample`); the premise
  `hws` excludes it. `b3b_closedWindow_run` and `b3b_offsetWindow_run` discharge it for closed windows and for
  closed windows followed by literal offset gates.
* **The transfer** (`b3b_transfer`). If `L'`, `R'` read like `L`, `R` one cursor later, `L` and `R` avoid `f`, `F`
  avoids `β`, the input is clean on `f` and `β`, and the events agree on histories with one inserted bit after `F`,
  the new accepted mass equals the old one. Every branch is compared, zero-weight branches included.
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge

/-! ## Instrument bookkeeping -/

/-- The Born mass of a filtered instrument, as a sum over all branches. -/
theorem b3b_bornMass_filter (I : Instrument) (P : InstrumentBranch → Bool) (ψ : State) :
    Instrument.bornMass (I.filter P) ψ = (I.map (fun b => if P b then normSq (b.kraus ψ) else 0)).sum := by
  induction I with
  | nil => rfl
  | cons b I ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
    cases P b
    · simp
    · simp [Instrument.bornMass]

/-- A branch-prefixed flat map: each prefix branch acts first and prefixes its history. -/
theorem b3b_bornMass_flatMap (I : Instrument) (F : InstrumentBranch → Instrument) (E : List Bool → Bool)
    (ψ : State) :
    Instrument.bornMass ((I.flatMap (fun b => (F b).map (fun c => b.seq c))).filter (fun b => E b.history)) ψ =
      (I.map (fun b => Instrument.bornMass ((F b).filter (fun c => E (b.history ++ c.history))) (b.kraus ψ))).sum := by
  induction I with
  | nil => rfl
  | cons b I ih =>
    rw [List.flatMap_cons, List.filter_append, c2_bornMass_append, ih, List.map_cons, List.sum_cons]
    congr 1
    refine c2_bornMass_filter_map (F b) (fun c => b.seq c) b.history b.kraus ?_ ?_ E ψ
    · intro c; rfl
    · intro c; rfl

/-- **An appended program**: the prefix's branches, each continued by the suffix at the history it produced. -/
theorem b3b_bornMass_append {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (E : List Bool → Bool) (ψ : State) :
    Instrument.bornMass (((p.append q).instantiate read h).run.filter (fun b => E b.history)) ψ =
      ((p.instantiate read h).run.map (fun b => Instrument.bornMass
        ((q.instantiate read (historyAfter m h b.history)).run.filter (fun c => E (b.history ++ c.history)))
        (b.kraus ψ))).sum := by
  rw [straight_append_run_history]
  exact b3b_bornMass_flatMap _ _ E ψ

/-- **A well-formed tail keeps total mass.** If the event ignores the tail's records, only the prefix counts. -/
theorem b3b_bornMass_tail {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) (hq : q.WellFormed)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (E Ē : List Bool → Bool)
    (hE : ∀ b ∈ (p.instantiate read h).run, ∀ t, E (b.history ++ t) = Ē b.history) (ψ : State) :
    Instrument.bornMass (((p.append q).instantiate read h).run.filter (fun b => E b.history)) ψ =
      Instrument.bornMass ((p.instantiate read h).run.filter (fun b => Ē b.history)) ψ := by
  rw [b3b_bornMass_append, b3b_bornMass_filter]
  congr 1
  apply List.map_congr_left
  intro b hb
  have hc : (q.instantiate read (historyAfter m h b.history)).run.filter (fun c => E (b.history ++ c.history)) =
      (q.instantiate read (historyAfter m h b.history)).run.filter (fun _ => Ē b.history) :=
    List.filter_congr (fun c _ => hE b hb c.history)
  rw [hc]
  cases Ē b.history
  · rw [c2_filter_const_false]
    simp [Instrument.bornMass]
  · rw [c2_filter_const_true,
      AdaptiveCircuit.run_preservesBornMass _ (Straight.instantiate_wellFormed _ _ _ hq)]
    simp

/-! ## The Z-read of an untouched wire -/

/-- Each branch of a program that never names `f` commutes with the Z-read of `f`: an H, then the framework's
X-measure/reset with outcome `m`. -/
theorem b3b_branch_zread (A : AdaptiveCircuit) (f : Wire) (hf : f ∉ A.wires) (b : InstrumentBranch)
    (hb : b ∈ A.run) (m : Bool) (ψ : State) :
    b.kraus (xResetKraus f m (applyGate (.H f) ψ)) = xResetKraus f m (applyGate (.H f) (b.kraus ψ)) := by
  rw [A.branch_reset_commute f m hf b hb, A.branch_H_commute f hf b hb]

/-- The two outcomes of a Z-read keep the total mass. -/
theorem b3b_normSq_zread (f : Wire) (ψ : State) :
    normSq (xResetKraus f false (applyGate (.H f) ψ)) + normSq (xResetKraus f true (applyGate (.H f) ψ)) =
      normSq ψ := by
  rw [normSq_xResetKraus_false_add_true]
  exact applyGate_preservesNormSq (.H f) trivial ψ

/-- **The marginalization identity** (design §3.3, the review's parallelogram identity). For a program that never
names `f`, any event's mass on the two Z-read outcomes sums to its mass on the unread state. -/
theorem b3b_bornMass_zread (A : AdaptiveCircuit) (f : Wire) (hf : f ∉ A.wires) (P : InstrumentBranch → Bool)
    (ψ : State) :
    Instrument.bornMass (A.run.filter P) (xResetKraus f false (applyGate (.H f) ψ)) +
        Instrument.bornMass (A.run.filter P) (xResetKraus f true (applyGate (.H f) ψ)) =
      Instrument.bornMass (A.run.filter P) ψ := by
  rw [b3b_bornMass_filter, b3b_bornMass_filter, b3b_bornMass_filter, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [b3b_branch_zread A f hf b hb, b3b_branch_zread A f hf b hb]
  cases P b
  · simp
  · simp only [if_true]
    exact b3b_normSq_zread f (b.kraus ψ)

/-- The relabeled Z-read: reading `β` after the swap `f ↔ β` is reading `f`, when the state is clean on `β`. -/
theorem b3b_relabel_zread (f β : Wire) (hfβ : f ≠ β) (m : Bool) (φ : State)
    (hφ : SupportedOn (fun σ => σ β = false) φ) :
    xResetKraus β m (Quantum.run [.H β] (relabelState (Equiv.swap f β) φ)) =
      xResetKraus f m (applyGate (.H f) φ) := by
  have hσf : Equiv.swap f β f = β := Equiv.swap_apply_left f β
  have h1 : applyGate (.H β) (relabelState (Equiv.swap f β) φ) =
      relabelState (Equiv.swap f β) (applyGate (.H f) φ) := by
    have h := applyGate_relabel (Equiv.swap f β) (.H f) φ
    rw [show Gate.relabel (Equiv.swap f β) (.H f) = .H β by simp only [Gate.relabel, hσf]] at h
    exact h
  have h2 := xResetKraus_relabel (Equiv.swap f β) f m (applyGate (.H f) φ)
  rw [hσf] at h2
  rw [Quantum.run_singleton, h1, h2]
  apply relabelState_clean (Equiv.swap f β) ([f, β] : List Wire)
  · intro w hw
    rw [Equiv.symm_swap] at hw ⊢
    by_cases hwf : w = f
    · subst w; simp
    · by_cases hwβ : w = β
      · subst w; simp
      · exact (hw (Equiv.swap_apply_of_ne_of_ne hwf hwβ)).elim
  · intro σ hσ
    have hf : σ f = false := xResetKraus_clean f m _ σ hσ
    have hβ : σ β = false := by
      have hH : SupportedOn (fun τ => τ β = false) (applyGate (.H f) φ) := by
        have h := c2_run_clean [.H f] β (by simp [circuitWires, gateWires, Ne.symm hfβ]) hφ
        rwa [Quantum.run_singleton] at h
      exact c2_xResetKraus_clean f β hfβ m hH σ hσ
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hf
    · exact hβ

/-! ## Instruments that do not depend on the cursor -/

theorem b3b_run_unitary_congr (c : Circuit) (A A' : AdaptiveCircuit) (h : A'.run = A.run) :
    (AdaptiveCircuit.unitary c A').run = (AdaptiveCircuit.unitary c A).run := by
  simp only [AdaptiveCircuit.run, h]

theorem b3b_prepareOuterBank_run {n s s' e e' : Nat} (ws : List Wire) (p : Straight n s e)
    (p' : Straight n s' e') (read : ConstantBit n → Bool) (h : Fin s → Bool) (h' : Fin s' → Bool)
    (hp : (p'.instantiate read h').run = (p.instantiate read h).run) :
    ((prepareOuterBank ws p').instantiate read h').run = ((prepareOuterBank ws p).instantiate read h).run := by
  induction ws with
  | nil => exact hp
  | cons w ws ih => exact b3b_run_unitary_congr _ _ _ ih

/-- Two appends have the same instrument when the prefixes do and each suffix does at the history its prefix
branch produced. -/
theorem b3b_append_run {n s m e s' m' e' : Nat} (p : Straight n s m) (q : Straight n m e)
    (p' : Straight n s' m') (q' : Straight n m' e') (read : ConstantBit n → Bool)
    (h : Fin s → Bool) (h' : Fin s' → Bool)
    (hp : (p'.instantiate read h').run = (p.instantiate read h).run)
    (hq : ∀ b ∈ (p.instantiate read h).run,
      (q'.instantiate read (historyAfter m' h' b.history)).run = (q.instantiate read (historyAfter m h b.history)).run) :
    ((p'.append q').instantiate read h').run = ((p.append q).instantiate read h).run := by
  rw [straight_append_run_history, straight_append_run_history, hp]
  apply List.flatMap_congr
  intro b hb
  rw [hq b hb]

/-- A Fourier bank depends on its history only through its prior bits. -/
theorem b3b_fourier_run {n : Nat} (dir : PhaseDir) (ws : List Wire) {s s' : Nat} (prior : List (Fin s))
    (prior' : List (Fin s')) (read : ConstantBit n → Bool) (h : Fin s → Bool) (h' : Fin s' → Bool)
    (hp : prior'.map h' = prior.map h) :
    ((fourierProgram n dir ws s' prior').instantiate read h').run =
      ((fourierProgram n dir ws s prior).instantiate read h).run := by
  rw [fourierProgram_run, fourierProgram_run, hp]

theorem b3b_bankPrior_map {s : Nat} (count : Nat) (prior : List (Fin s)) (h : Fin s → Bool) (bits : List Bool) :
    (bankPrior count prior).map (historyAfter (s + count) h bits) = prior.map h := by
  simp only [bankPrior, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  exact historyAfter_old h bits _ i.isLt

theorem b3b_nextBankPrior_map {s : Nat} (count : Nat) (prior : List (Fin s)) (h : Fin s → Bool)
    (bits bits' : List Bool) (hl : bits'.length = 16) :
    (nextBankPrior count prior).map (historyAfter (s + count + 16) (historyAfter (s + count) h bits) bits') =
      bits'.reverse ++ prior.map h := by
  rw [nextBankPrior_map_historyAfter count prior _ bits' hl]
  congr 1
  apply List.map_congr_left
  intro i _
  exact historyAfter_old h bits _ i.isLt

/-- **The composed cursor shift** (design §3.4.3 for the installed axes). An axis over windows whose instrument
depends neither on the cursor nor on the history has the same instrument at two cursors whose prior lists read the
same bits. -/
theorem b3b_outerAxis_run {n : Nat} (wires : Vector Wire 16) (read : ConstantBit n → Bool)
    (ws : List (OuterWindow n))
    (hws : ∀ w ∈ ws, ∀ (s s' : Nat) (h : Fin s → Bool) (h' : Fin s' → Bool),
      ((w.program s').instantiate read h').run = ((w.program s).instantiate read h).run)
    (c c' : Nat) (prior : List (Fin c)) (prior' : List (Fin c')) (h : Fin c → Bool) (h' : Fin c' → Bool)
    (hp : prior'.map h' = prior.map h) :
    ((outerAxis wires ws c' prior').instantiate read h').run = ((outerAxis wires ws c prior).instantiate read h).run := by
  induction ws generalizing c c' with
  | nil => rfl
  | cons w ws ih =>
    simp only [outerAxis, castFinish_instantiate]
    apply b3b_append_run
    · exact b3b_prepareOuterBank_run _ _ _ read h h' (hws w List.mem_cons_self c c' h h')
    · intro b _
      apply b3b_append_run
      · rw [castFinish_instantiate, castFinish_instantiate]
        apply b3b_fourier_run
        rw [b3b_bankPrior_map, b3b_bankPrior_map, hp]
      · intro f hf
        rw [castFinish_instantiate] at hf
        have hl := (fourierProgram_branch n .inverse wires.toList _ _ read _ f hf).1
        have hl' : f.history.length = 16 := by simpa using hl
        apply ih (fun v hv => hws v (List.mem_cons_of_mem w hv))
        rw [b3b_nextBankPrior_map _ _ _ _ _ hl', b3b_nextBankPrior_map _ _ _ _ _ hl', hp]

/-- A closed window's instrument depends neither on the cursor nor on the history (`closedWindow_run`). -/
theorem b3b_closedWindow_run {n count : Nat} (p : Straight n 0 count) (read : ConstantBit n → Bool)
    (s s' : Nat) (h : Fin s → Bool) (h' : Fin s' → Bool) :
    (((closedWindow p).program s').instantiate read h').run = (((closedWindow p).program s).instantiate read h).run := by
  rw [closedWindow_run, closedWindow_run]

theorem b3b_literalGates_instantiate {n s e : Nat} (gs : List Gate) (next : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    (literalGates gs next).instantiate read h =
      gs.foldr (fun g a => AdaptiveCircuit.unitary [g] a) (next.instantiate read h) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [literalGates, List.foldr_cons, Straight.instantiate, TemplateGate.instantiate, ih]

/-- The offset gates as one fixed circuit: they read no record. -/
def b3bOffsetCircuit (t : Nat) : List Wire → Nat → AdaptiveCircuit
  | [], _ => .done
  | w :: ws, i => (offsetGates t i w).foldr (fun g a => AdaptiveCircuit.unitary [g] a) (b3bOffsetCircuit t ws (i+1))

theorem b3b_offsetPhases_instantiate {n c : Nat} (t : Nat) (ws : List Wire) (i : Nat)
    (read : ConstantBit n → Bool) (h : Fin c → Bool) :
    (offsetPhases t ws i (.done : Straight n c c)).instantiate read h = b3bOffsetCircuit t ws i := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => simp only [offsetPhases, b3bOffsetCircuit, b3b_literalGates_instantiate, ih]

/-- A window followed by literal offset gates keeps a cursor-free instrument. -/
theorem b3b_offsetWindow_run {n : Nat} (t i : Nat) (wires : List Wire) (W : OuterWindow n)
    (read : ConstantBit n → Bool)
    (hW : ∀ (s s' : Nat) (h : Fin s → Bool) (h' : Fin s' → Bool),
      ((W.program s').instantiate read h').run = ((W.program s).instantiate read h).run)
    (s s' : Nat) (h : Fin s → Bool) (h' : Fin s' → Bool) :
    (((offsetWindow t i wires W).program s').instantiate read h').run =
      (((offsetWindow t i wires W).program s).instantiate read h).run := by
  show (((W.program s').append (offsetPhases t wires i .done)).instantiate read h').run =
    (((W.program s).append (offsetPhases t wires i .done)).instantiate read h).run
  apply b3b_append_run _ _ _ _ read h h' (hW s s' h h')
  intro b _
  rw [b3b_offsetPhases_instantiate, b3b_offsetPhases_instantiate]

/-! ## The suffix and the transfer -/

/-- **The suffix after the read.** On each Z-read outcome `m`, the new suffix `L'; R'; T'` at the history extended
by `m` sees the old suffix's prefix instrument (`hL`, `hR`); the tails only keep mass; and the two outcomes sum back
to the old mass (`b3b_bornMass_zread`), with `L` and `R` avoiding `f`. -/
theorem b3b_suffix {n a bL bR e bL' bR' e' : Nat} (read : ConstantBit n → Bool) (f : Wire)
    (L : Straight n a bL) (R : Straight n bL bR) (T : Straight n bR e)
    (L' : Straight n (a+1) bL') (R' : Straight n bL' bR') (T' : Straight n bR' e')
    (hT : T.WellFormed) (hT' : T'.WellFormed)
    (hLf : ∀ h, f ∉ (L.instantiate read h).wires) (hRf : ∀ h, f ∉ (R.instantiate read h).wires)
    (hL : ∀ (h : Fin a → Bool) (m : Bool), (L'.instantiate read (Fin.lastCases m h)).run = (L.instantiate read h).run)
    (hR : ∀ (h : Fin a → Bool) (m : Bool) (bits : List Bool), bits.length = bL - a →
      (R'.instantiate read (historyAfter bL' (Fin.lastCases m h) bits)).run =
        (R.instantiate read (historyAfter bL h bits)).run)
    (E E' : List Bool → Bool)
    (hE : ∀ l₂ l₃ t t' : List Bool, ∀ m : Bool, l₂.length = bL - a → l₃.length = bR - bL →
      E' (m :: (l₂ ++ (l₃ ++ t'))) = E (l₂ ++ (l₃ ++ t)))
    (H : Fin a → Bool) (φ : State) :
    Instrument.bornMass (((L'.append (R'.append T')).instantiate read (Fin.lastCases false H)).run.filter
          (fun c => E' (false :: c.history))) (xResetKraus f false (applyGate (.H f) φ)) +
        Instrument.bornMass (((L'.append (R'.append T')).instantiate read (Fin.lastCases true H)).run.filter
          (fun c => E' (true :: c.history))) (xResetKraus f true (applyGate (.H f) φ)) =
      Instrument.bornMass (((L.append (R.append T)).instantiate read H).run.filter (fun c => E c.history)) φ := by
  -- the common inner instrument, read through the old event with an empty tail
  let J : InstrumentBranch → Instrument := fun x =>
    (R.instantiate read (historyAfter bL H x.history)).run.filter (fun y => E (x.history ++ (y.history ++ [])))
  have hEt : ∀ l₂ l₃ t : List Bool, l₂.length = bL - a → l₃.length = bR - bL →
      E (l₂ ++ (l₃ ++ t)) = E (l₂ ++ (l₃ ++ [])) := by
    intro l₂ l₃ t h₂ h₃
    rw [← hE l₂ l₃ t ([] : List Bool) false h₂ h₃, hE l₂ l₃ ([] : List Bool) ([] : List Bool) false h₂ h₃]
  -- one outcome of the read
  have hnew : ∀ m : Bool, ∀ ψ : State,
      Instrument.bornMass (((L'.append (R'.append T')).instantiate read (Fin.lastCases m H)).run.filter
          (fun c => E' (m :: c.history))) ψ =
        ((L.instantiate read H).run.map (fun x => Instrument.bornMass (J x) (x.kraus ψ))).sum := by
    intro m ψ
    rw [b3b_bornMass_append L' (R'.append T') read (Fin.lastCases m H) (fun l => E' (m :: l)) ψ, hL H m]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hxl : x.history.length = bL - a := straight_history_length L read H x hx
    have hRr := hR H m x.history hxl
    rw [b3b_bornMass_tail R' T' hT' read _ (fun l => E' (m :: (x.history ++ l)))
      (fun l => E (x.history ++ (l ++ []))) ?_ _]
    · rw [hRr]
    · intro y hy t
      rw [hRr] at hy
      have hyl : y.history.length = bR - bL := straight_history_length R read _ y hy
      show E' (m :: (x.history ++ (y.history ++ t))) = E (x.history ++ (y.history ++ []))
      exact hE x.history y.history ([] : List Bool) t m hxl hyl
  rw [hnew false, hnew true, ← List.sum_map_add]
  rw [b3b_bornMass_append L (R.append T) read H E φ]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hxl : x.history.length = bL - a := straight_history_length L read H x hx
  rw [b3b_branch_zread _ f (hLf H) x hx false φ, b3b_branch_zread _ f (hLf H) x hx true φ,
    b3b_bornMass_zread _ f (hRf _) _ (x.kraus φ)]
  rw [b3b_bornMass_tail R T hT read _ (fun l => E (x.history ++ l)) (fun l => E (x.history ++ (l ++ [])))]
  intro y hy t
  have hyl : y.history.length = bR - bL := straight_history_length R read _ y hy
  exact hEt x.history y.history t hxl hyl

/-- **The B3b transfer** (design §3.3, generic). The new program, with the flag `f` of `F` relabeled onto `β`,
Z-read right after `F`, and the suffix one cursor later, has the same accepted mass as the old program, for any
input clean on `f` and `β`, provided the events agree on histories with one inserted bit after `F` (`hE`). -/
theorem b3b_transfer {n s a bL bR e bL' bR' e' : Nat} (read : ConstantBit n → Bool) (f β : Wire) (hfβ : f ≠ β)
    (F : Straight n s a) (L : Straight n a bL) (R : Straight n bL bR) (T : Straight n bR e)
    (L' : Straight n (a+1) bL') (R' : Straight n bL' bR') (T' : Straight n bR' e')
    (hT : T.WellFormed) (hT' : T'.WellFormed) (h₀ : Fin s → Bool)
    (hFβ : β ∉ (F.instantiate read h₀).wires)
    (hLf : ∀ h, f ∉ (L.instantiate read h).wires) (hRf : ∀ h, f ∉ (R.instantiate read h).wires)
    (hL : ∀ (h : Fin a → Bool) (m : Bool), (L'.instantiate read (Fin.lastCases m h)).run = (L.instantiate read h).run)
    (hR : ∀ (h : Fin a → Bool) (m : Bool) (bits : List Bool), bits.length = bL - a →
      (R'.instantiate read (historyAfter bL' (Fin.lastCases m h) bits)).run =
        (R.instantiate read (historyAfter bL h bits)).run)
    (E E' : List Bool → Bool)
    (hE : ∀ l₁ l₂ l₃ t t' : List Bool, ∀ m : Bool, l₁.length = a - s → l₂.length = bL - a →
      l₃.length = bR - bL → E' (l₁ ++ m :: (l₂ ++ (l₃ ++ t'))) = E (l₁ ++ (l₂ ++ (l₃ ++ t))))
    (ψ : State) (hψ : SupportedOn (fun σ => σ f = false ∧ σ β = false) ψ) :
    Instrument.bornMass ((((relabelStraight (Equiv.swap f β) F).append
        (.gate (.literal (.H β)) (.measure β (L'.append (R'.append T'))))).instantiate read h₀).run.filter
          (fun b => E' b.history)) ψ =
      Instrument.bornMass (((F.append (L.append (R.append T))).instantiate read h₀).run.filter
          (fun b => E b.history)) ψ := by
  have hψc : SupportedOn (Clean [f, β]) ψ := by
    intro σ hσ w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (hψ σ hσ).1
    · exact (hψ σ hσ).2
  have hsw : ∀ w, (Equiv.swap f β).symm.symm w ≠ w → w ∈ [f, β] ∧ (Equiv.swap f β).symm.symm w ∈ [f, β] := by
    intro w hw
    rw [Equiv.symm_symm] at hw ⊢
    by_cases hwf : w = f
    · subst w; simp
    · by_cases hwβ : w = β
      · subst w; simp
      · exact (hw (Equiv.swap_apply_of_ne_of_ne hwf hwβ)).elim
  rw [b3b_bornMass_append F _ read h₀ E ψ, b3b_bornMass_append _ _ read h₀ E' ψ, relabelStraight_instantiate,
    AdaptiveCircuit.run_relabel, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b hb
  have hbl : b.history.length = a - s := straight_history_length F read h₀ b hb
  -- the relabeled branch acts on the clean input as the relabeling of the old branch
  have hin : relabelState (Equiv.swap f β).symm ψ = ψ :=
    relabelState_clean (Equiv.swap f β).symm ([f, β] : List Wire) hsw ψ hψc
  have hφβ : SupportedOn (fun σ => σ β = false) (b.kraus ψ) :=
    AdaptiveCircuit.branch_frame _ β false hFβ b hb ψ (fun σ hσ => (hψ σ hσ).2)
  show Instrument.bornMass (((Straight.gate (.literal (.H β)) (.measure β (L'.append (R'.append T')))).instantiate
      read (historyAfter a h₀ b.history)).run.filter (fun c => E' (b.history ++ c.history)))
      (relabelState (Equiv.swap f β) (b.kraus (relabelState (Equiv.swap f β).symm ψ))) = _
  rw [hin]
  refine (c2_bornMass_unitary [.H β] _ (fun l => E' (b.history ++ l)) _).trans ?_
  refine (c2_bornMass_measure β _ _ (fun l => E' (b.history ++ l)) _).trans ?_
  rw [b3b_relabel_zread f β hfβ false _ hφβ, b3b_relabel_zread f β hfβ true _ hφβ]
  exact b3b_suffix read f L R T L' R' T' hT hT' hLf hRf hL hR (fun l => E (b.history ++ l))
    (fun l => E' (b.history ++ l))
    (fun l₂ l₃ t t' m h₂ h₃ => hE b.history l₂ l₃ t t' m hbl h₂ h₃) _ (b.kraus ψ)

end ShorECDLP.Paper2607_13816.ChallengeMigration
