import ShorECDLP.Submission.Entrant.MainA
import ShorECDLP.Submission.Entrant.StackBase

-- Entrant/Corners.lean
section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! Merged corner writes for C and its negation: one shared table traversal per addition (see the submission note).
Record-shift transport, in-place corner semantics, scratch-level row and ledgers. -/


/-! Record-shift transport.

If a reference program `A ++ B ++ C₀ ++ pad(n) ++ E` has the same final state for every record
list, and a block `B'` agrees with `B` (for every record list) on every state reachable after `A`,
then `A ++ B' ++ C₀ ++ pad(n') ++ E` has that same final state for every record list. The padding
wire is shown clean from the reference's record-independence alone. -/

namespace ShorECDLP.Entrant.RecordShift
open ECDSAAdd

/-- Missing records read as `false`, so trailing `false` records are inert. -/
theorem run_pad_false (p : Program) (l : List Bool) (k : Nat) (s : State) :
    run p (l ++ List.replicate k false) s = run p l s := by
  induction p generalizing l k s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X t => exact ih l k _
    | CX c t => exact ih l k _
    | CCX a b t => exact ih l k _
    | measureX t c₀ c₁ =>
      cases l with
      | nil =>
        cases k with
        | zero => rfl
        | succ k =>
          change run p (List.replicate k false) (measureAndCorrect t c₀ c₁ false s) =
            run p ([]) (measureAndCorrect t c₀ c₁ false s)
          simpa using ih ([]) k (measureAndCorrect t c₀ c₁ false s)
      | cons b l => exact ih l k _

/-- Exactly `k` records, padding with `false`. -/
def fit (l : List Bool) (k : Nat) : List Bool := l.take k ++ List.replicate (k - (l.take k).length) false

theorem fit_length (l : List Bool) (k : Nat) : (fit l k).length = k := by
  simp only [fit, List.length_append, List.length_replicate, List.length_take]
  omega

theorem run_fit (p : Program) (l : List Bool) (s : State) :
    run p (fit l (measurementCount p)) s = run p l s := by
  rw [fit, run_pad_false, run_take]

theorem run_no_records' (p : Program) (hm : measurementCount p = 0) (m : List Bool) (s : State) :
    run p m s = run p ([]) s := by
  rw [← run_take p m s, hm, List.take_zero]

theorem run_append' (p q : Program) (m : List Bool) (s : State) :
    run (p ++ q) m s = run q (m.drop (measurementCount p)) (run p m s) := by
  rw [run_append, run_take]

theorem gates_phase (p : Program) (hp : measurementCount p = 0) (m : List Bool) (s : State) :
    (run p m s).phase = s.phase := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X t => exact ih (by simpa [measurementCount] using hp) _
    | CX c t => exact ih (by simpa [measurementCount] using hp) _
    | CCX a b t => exact ih (by simpa [measurementCount] using hp) _
    | measureX t c₀ c₁ => simp [measurementCount] at hp

def pad (q : Wire) (n : Nat) : Program := List.replicate n (.measureX q ([]) ([]))


theorem pad_clean (q : Wire) (n : Nat) (m : List Bool) (s : State) (h : s.basis q = false) :
    run (pad q n) m s = s := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    have he : (measureAndCorrect q ([]) ([]) (m.headD false) s) = s := by
      apply State.extensionality
      · simp [measureAndCorrect, correct, h]
      · funext w
        by_cases hw : w = q
        · subst hw; simp [measureAndCorrect, correct, writeBit, h]
        · simp [measureAndCorrect, correct, writeBit, hw]
    change run (pad q n) m.tail (measureAndCorrect q ([]) ([]) (m.headD false) s) = s
    rw [he]; exact ih _

/-- One record decides the phase kick of a dirty padding wire. -/
theorem pad_first (q : Wire) (n : Nat) (β : Bool) (s : State) :
    run (pad q (n+1)) ([β]) s = ⟨s.phase ^^ (β && s.basis q), writeBit s.basis q false⟩ := by
  change run (pad q n) ([]) (measureAndCorrect q ([]) ([]) β s) = _
  rw [pad_clean q n _ _ (by simp [measureAndCorrect, correct, writeBit])]
  simp [measureAndCorrect, correct]

theorem run_split (X Y : Program) (l rest : List Bool) (hl : l.length = measurementCount X) (s : State) :
    run (X ++ Y) (l ++ rest) s = run Y rest (run X l s) := by
  rw [run_append, List.take_left' hl, List.drop_left' hl]

theorem shift_padding (A B B' C₀ E : Program) (q : Wire) (n n' : Nat) (hn : 0 < n)
    (hE : measurementCount E = 0)
    (s₀ t : State)
    (href : ∀ m, run (A ++ B ++ C₀ ++ pad q n ++ E) m s₀ = t)
    (hB : ∀ mA mB mB', run B' mB' (run A mA s₀) = run B mB (run A mA s₀)) :
    ∀ m, run (A ++ B' ++ C₀ ++ pad q n' ++ E) m s₀ = t := by
  -- the reference read on an explicitly laid-out record list
  have layout : ∀ (mA mB mC mP : List Bool),
      run (A ++ B ++ C₀ ++ pad q n ++ E)
        (fit mA (measurementCount A) ++ (fit mB (measurementCount B) ++ (fit mC (measurementCount C₀) ++ mP))) s₀ =
        run E ([]) (run (pad q n) mP (run C₀ mC (run B mB (run A mA s₀)))) := by
    intro mA mB mC mP
    simp only [List.append_assoc]
    rw [run_split _ _ _ _ (fit_length _ _), run_fit, run_split _ _ _ _ (fit_length _ _), run_fit,
      run_split _ _ _ _ (fit_length _ _), run_fit, run_append', run_no_records' E hE]
  -- the padding wire is clean on every reachable state
  have clean : ∀ mA mB mC, (run C₀ mC (run B mB (run A mA s₀))).basis q = false := by
    intro mA mB mC
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := (layout mA mB mC ([true])).symm.trans (href _)
    have h0 := (layout mA mB mC ([false])).symm.trans (href _)
    rw [pad_first] at h1 h0
    have p1 := congrArg State.phase h1
    have p0 := congrArg State.phase h0
    rw [gates_phase E hE] at p1 p0
    have := p1.trans p0.symm
    simp only [Bool.true_and, Bool.false_and, Bool.xor_false] at this
    revert this
    cases (run C₀ mC (run B mB (run A mA s₀))).phase <;>
      cases (run C₀ mC (run B mB (run A mA s₀))).basis q <;> simp
  intro m
  simp only [List.append_assoc]
  rw [run_append' A, run_append' B', run_append' C₀, run_append' (pad q n'), run_no_records' E hE,
    hB m ([]) _, pad_clean q n' _ _ (clean m ([]) _)]
  have r := (layout m ([]) (m.drop (measurementCount A + measurementCount B')) ([])).symm.trans (href _)
  rw [pad_clean q n _ _ (clean m ([]) _)] at r
  simpa only [List.drop_drop, Nat.add_comm] using r

end ShorECDLP.Entrant.RecordShift


/-! In-place semantics of the merged `C`/`-C` corner block.

The reference corner block (`thirdCorners`) writes `C` under `infinitySelect ⊕ doubleSelect` and
`-C` under `genericSelect ⊕ equalNegY`, with two controlled table traversals. `fourCorners` writes
`C` once under `infinitySelect ⊕ doubleSelect ⊕ genericSelect ⊕ equalNegY`. The `-C` corner is
recovered with controlled `y`-negations: the existing negation is controlled by
`equalNegY ⊕ genericSelect`, and one more negation under `equalNegY` follows the shared write. -/

namespace ShorECDLP.Entrant.WEX
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
noncomputable section
set_option maxHeartbeats 4000000

/-- The `y`-negation controlled by `equalNegY`. -/
def negH (L : ControlledPointLayout) : Program :=
  (negateYLayout L).program L.core.equalNegY ECDSAAdd.p SquareReduction.c

/-- One table write of `C` serving the `C` and `-C` corners. -/
def fourWrite (L : ControlledPointLayout) (C : Point) : Program :=
  [.CX L.infinitySelect L.doubleSelect, .CX L.genericSelect L.doubleSelect,
    .CX L.core.equalNegY L.doubleSelect] ++ maskedPointConstant L.doubleSelect L.point C ++
  [.CX L.core.equalNegY L.doubleSelect, .CX L.genericSelect L.doubleSelect,
    .CX L.infinitySelect L.doubleSelect]

/-- Merged corner block: two negations, the doubled point, and one shared `C` write. -/
def fourCorners (L : ControlledPointLayout) (C : Point) : Program :=
  [.CX L.genericSelect L.core.equalNegY] ++ negH L ++ [.CX L.genericSelect L.core.equalNegY] ++
  ([.CX L.doubleSelect L.core.equalNegY] ++ maskedPointConstant L.core.equalNegY L.point (C+C) ++
    [.CX L.doubleSelect L.core.equalNegY]) ++
  fourWrite L C ++ negH L

theorem negH_counts (L : ControlledPointLayout) (hw : L.Widths) :
    toffoliCount (negH L) = 1022 ∧ measurementCount (negH L) = 1022 := by
  have widths := negateYLayout_widths L hw
  exact negate_256_counts (negateYLayout L) L.core.equalNegY ECDSAAdd.p SquareReduction.c
    widths.2 widths.1

/-! ### Small run facts -/





theorem point_flag_away (L : ControlledPointLayout) (hn : L.wires.Nodup) (q : Wire)
    (hq : q ∈ L.inPlaceFlags) : q ∉ PointAddLayout.pointWires L.point := by
  intro bad
  have h := List.nodup_iff_count.mp (L.dialogUsed_nodup hn) q
  have hb := List.count_pos_iff.mpr bad
  have hf := List.count_pos_iff.mpr hq
  simp only [dialogUsedWires, List.count_append] at h
  omega

theorem point_pool_away (L : ControlledPointLayout) (hn : L.wires.Nodup) (q : Wire)
    (hq : q ∈ L.dialogPool) : q ∉ PointAddLayout.pointWires L.point := by
  intro bad
  have h := List.nodup_iff_count.mp (L.dialogUsed_nodup hn) q
  have hb := List.count_pos_iff.mpr bad
  have hf := List.count_pos_iff.mpr hq
  simp only [dialogUsedWires, List.count_append] at h
  omega

theorem point_nodup' (L : ControlledPointLayout) (hn : L.wires.Nodup) :
    (PointAddLayout.pointWires L.point).Nodup :=
  (L.dialogUsed_nodup hn).of_append_left.of_append_left.of_append_left

theorem flags_distinct (L : ControlledPointLayout) (hn : L.wires.Nodup) :
    L.infinitySelect ≠ L.doubleSelect ∧ L.genericSelect ≠ L.doubleSelect ∧
      L.core.equalNegY ≠ L.doubleSelect ∧ L.genericSelect ≠ L.core.equalNegY ∧
      L.doubleSelect ≠ L.core.equalNegY := by
  have sep := dialogFlag_separation (L := L) hn
  simp only [inPlaceFlags, List.nodup_cons, List.mem_cons, not_or] at sep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp_all




/-! ### The controlled negation -/

theorem negH_aux (L : ControlledPointLayout) (hw : L.Widths) (s : State)
    (hclean : ECDSAAdd.regValue L.dialogPool s.basis = 0) (q : Wire)
    (hq : q ∈ (negateYLayout L).work ++ [(negateYLayout L).cin, (negateYLayout L).zero]) :
    s.basis q = false := by
  rw [negateYLayout_pool L hw] at hq
  exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hclean q (List.mem_of_mem_take hq)

theorem negH_effect (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (s : State) (m : List Bool) (hY : ECDSAAdd.regValue L.point.y s.basis < ECDSAAdd.p)
    (hclean : ECDSAAdd.regValue L.dialogPool s.basis = 0) :
    (run (negH L) m s).phase = s.phase ∧
    ECDSAAdd.regValue L.point.y (run (negH L) m s).basis =
      (if s.basis L.core.equalNegY then (ECDSAAdd.p - ECDSAAdd.regValue L.point.y s.basis) % ECDSAAdd.p
        else ECDSAAdd.regValue L.point.y s.basis) ∧
    ∀ q, q ∉ L.point.y → (run (negH L) m s).basis q = s.basis q := by
  have width := negateYLayout_widths L hw
  have aux := negH_aux L hw s hclean
  exact (negateYLayout L).program_correct L.core.equalNegY (negateYLayout_nodup L hw hn) width.2
    (by rw [width.1]; decide) ECDSAAdd.p SquareReduction.c (ECDSAAdd.regValue L.point.y s.basis)
    (by rw [width.1]; norm_num [ECDSAAdd.p, SquareReduction.c]) (by norm_num [SquareReduction.c]) hY
    s m rfl ((ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun q hq => aux q (by simp [hq])))
    (aux _ (by simp)) (aux _ (by simp))

theorem pool_not_y (L : ControlledPointLayout) (hn : L.wires.Nodup) (q : Wire)
    (hq : q ∈ L.dialogPool) : q ∉ L.point.y := fun hy =>
  point_pool_away L hn q hq (by simp [PointAddLayout.pointWires, hy])

theorem negH_clean (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (s : State) (m : List Bool) (hY : ECDSAAdd.regValue L.point.y s.basis < ECDSAAdd.p)
    (hclean : ECDSAAdd.regValue L.dialogPool s.basis = 0) :
    ECDSAAdd.regValue L.dialogPool (run (negH L) m s).basis = 0 := by
  have e := negH_effect L hw hn s m hY hclean
  rw [ECDSAAdd.Arithmetic.regValue_zero] at hclean ⊢
  intro q hq
  rw [e.2.2 q (pool_not_y L hn q hq)]
  exact hclean q hq




/-! ### Per-block behaviour on the corner states -/

theorem run_free_left (p q : Program) (hp : measurementCount p = 0) (m : List Bool) (s : State) :
    run (p ++ q) m s = run q m (run p ([]) s) := by
  rw [run_append, hp, List.take_zero, List.drop_zero]

theorem run_free_right (p q : Program) (hq : measurementCount q = 0) (m : List Bool) (s : State) :
    run (p ++ q) m s = run q ([]) (run p m s) := by
  rw [run_append, run_no_records q hq, run_take]

theorem cx_state (c t : Wire) (m : List Bool) (s : State) :
    run [.CX c t] m s = ⟨s.phase, writeBit s.basis t (s.basis t ^^ s.basis c)⟩ := rfl

theorem writeBit_other (b : BasisState) (t w : Wire) (v : Bool) (h : w ≠ t) :
    writeBit b t v w = b w := by
  simp [writeBit, Function.update, h]

theorem writeBit_same (b : BasisState) (t : Wire) (v : Bool) : writeBit b t v t = v := by
  simp [writeBit]

theorem writeBit_twice (b : BasisState) (t : Wire) (v w : Bool) :
    writeBit (writeBit b t v) t w = writeBit b t w := by
  funext q; by_cases h : q = t <;> simp [writeBit, Function.update, h]


/-- A selector sandwich: `pre` toggles `t` by `X`, the mask runs under `t`, `post` toggles back. -/
theorem selector_effect (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (t : Wire) (ht : t ∈ L.inPlaceFlags) (C : Point) (s : State) (X : Bool)
    (pre post : Program)
    (hpre : run pre ([]) s = ⟨s.phase, writeBit s.basis t (s.basis t ^^ X)⟩)
    (hpost : ∀ u : State, (∀ q ∈ L.inPlaceFlags, q ≠ t → u.basis q = s.basis q) →
      run post ([]) u = ⟨u.phase, writeBit u.basis t (u.basis t ^^ X)⟩) :
    PointEffect L.point ((s.basis t ^^ X) && pointFinite C)
      (if (s.basis t ^^ X) then pointX C else 0) (if (s.basis t ^^ X) then pointY C else 0) s
      (run post ([]) (run (maskedPointConstant t L.point C) ([]) (run pre ([]) s))) := by
  have hpoint := point_nodup' L hn
  have htp := point_flag_away L hn t ht
  have hs1t : (run pre ([]) s).basis t = (s.basis t ^^ X) := by
    rw [hpre]; exact writeBit_same _ _ _
  have hs1o : ∀ w, w ≠ t → (run pre ([]) s).basis w = s.basis w := by
    intro w hwt; rw [hpre]; exact writeBit_other _ _ _ _ hwt
  have hs1p : (run pre ([]) s).phase = s.phase := by rw [hpre]
  have e := maskedPointConstant_correct t L.point C hpoint htp hw.inputX hw.inputY (run pre ([]) s) ([])
  rw [hs1t] at e
  generalize hu : run (maskedPointConstant t L.point C) ([]) (run pre ([]) s) = u at e
  have hut : u.basis t = (s.basis t ^^ X) := (e.outside t htp).trans hs1t
  have hflags : ∀ q ∈ L.inPlaceFlags, q ≠ t → u.basis q = s.basis q := fun q hq hqt =>
    (e.outside q (point_flag_away L hn q hq)).trans (hs1o q hqt)
  have hfin := hpost u hflags
  have hpost_t : (run post ([]) u).basis t = s.basis t := by
    rw [hfin]; simp only [writeBit_same, hut, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hpost_o : ∀ w, w ≠ t → (run post ([]) u).basis w = u.basis w := by
    intro w hwt; rw [hfin]; exact writeBit_other _ _ _ _ hwt
  have hft : L.point.finite ≠ t := fun h => htp (h ▸ by simp [PointAddLayout.pointWires])
  have hxt : ∀ w ∈ L.point.x, w ≠ t := fun w hw' h => htp (h ▸ by simp [PointAddLayout.pointWires, hw'])
  have hyt : ∀ w ∈ L.point.y, w ≠ t := fun w hw' h => htp (h ▸ by simp [PointAddLayout.pointWires, hw'])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin]; exact e.phase.trans hs1p
  · intro w hw'
    by_cases hwt : w = t
    · subst hwt; exact hpost_t
    · rw [hpost_o w hwt]; exact (e.outside w hw').trans (hs1o w hwt)
  · rw [hpost_o _ hft, e.finite, hs1o _ hft]
  · have h1 : ECDSAAdd.regValue L.point.x (run post ([]) u).basis = ECDSAAdd.regValue L.point.x u.basis :=
      ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw' => hpost_o w (hxt w hw'))
    have h2 : ECDSAAdd.regValue L.point.x (run pre ([]) s).basis = ECDSAAdd.regValue L.point.x s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw' => hs1o w (hxt w hw'))
    rw [h1, e.x, h2]
  · have h1 : ECDSAAdd.regValue L.point.y (run post ([]) u).basis = ECDSAAdd.regValue L.point.y u.basis :=
      ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw' => hpost_o w (hyt w hw'))
    have h2 : ECDSAAdd.regValue L.point.y (run pre ([]) s).basis = ECDSAAdd.regValue L.point.y s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw' => hs1o w (hyt w hw'))
    rw [h1, e.y, h2]


theorem three_cx_run (a b c t : Wire) (ha : a ≠ t) (hb : b ≠ t) (hc : c ≠ t) (m : List Bool) (s : State) :
    run [.CX a t, .CX b t, .CX c t] m s =
      ⟨s.phase, writeBit s.basis t (((s.basis t ^^ s.basis a) ^^ s.basis b) ^^ s.basis c)⟩ := by
  change (⟨s.phase, writeBit (writeBit (writeBit s.basis t (s.basis t ^^ s.basis a)) t
      (writeBit s.basis t (s.basis t ^^ s.basis a) t ^^ writeBit s.basis t (s.basis t ^^ s.basis a) b)) t
      (writeBit (writeBit s.basis t (s.basis t ^^ s.basis a)) t
        (writeBit s.basis t (s.basis t ^^ s.basis a) t ^^ writeBit s.basis t (s.basis t ^^ s.basis a) b) t ^^
       writeBit (writeBit s.basis t (s.basis t ^^ s.basis a)) t
        (writeBit s.basis t (s.basis t ^^ s.basis a) t ^^ writeBit s.basis t (s.basis t ^^ s.basis a) b) c)⟩ : State) = _
  simp only [writeBit_same, writeBit_twice, writeBit_other _ _ _ _ hb, writeBit_other _ _ _ _ hc]

/-- Run-level shape of the shared write. -/
theorem fourWrite_shape (L : ControlledPointLayout) (C : Point) (n : List Bool) (s : State) :
    run (fourWrite L C) n s =
      run [.CX L.core.equalNegY L.doubleSelect, .CX L.genericSelect L.doubleSelect,
          .CX L.infinitySelect L.doubleSelect] ([])
        (run (maskedPointConstant L.doubleSelect L.point C) ([])
          (run [.CX L.infinitySelect L.doubleSelect, .CX L.genericSelect L.doubleSelect,
            .CX L.core.equalNegY L.doubleSelect] ([]) s)) := by
  rw [fourWrite, run_free_right _ _ rfl, run_free_left _ _ rfl,
    run_no_records _ (maskedPointConstant_counts _ _ _).2]

/-- The shared write XORs `C` under `doubleSelect ⊕ infinitySelect ⊕ genericSelect ⊕ equalNegY`. -/
theorem fourWrite_effect (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (C : Point) (n : List Bool) (s : State) :
    let X := ((s.basis L.doubleSelect ^^ s.basis L.infinitySelect) ^^ s.basis L.genericSelect) ^^
      s.basis L.core.equalNegY
    PointEffect L.point (X && pointFinite C) (if X then pointX C else 0) (if X then pointY C else 0) s
      (run (fourWrite L C) n s) := by
  intro X
  have d := flags_distinct L hn
  have key := selector_effect L hw hn L.doubleSelect (by simp [inPlaceFlags]) C s
    ((s.basis L.infinitySelect ^^ s.basis L.genericSelect) ^^ s.basis L.core.equalNegY)
    ([.CX L.infinitySelect L.doubleSelect, .CX L.genericSelect L.doubleSelect,
      .CX L.core.equalNegY L.doubleSelect] : Program)
    ([.CX L.core.equalNegY L.doubleSelect, .CX L.genericSelect L.doubleSelect,
      .CX L.infinitySelect L.doubleSelect] : Program)
    (by rw [three_cx_run _ _ _ _ d.1 d.2.1 d.2.2.1]; simp only [Bool.xor_assoc])
    (by
      intro u hu
      rw [three_cx_run _ _ _ _ d.2.2.1 d.2.1 d.1,
        hu _ (by simp [inPlaceFlags]) d.1, hu _ (by simp [inPlaceFlags]) d.2.1,
        hu _ (by simp [inPlaceFlags]) d.2.2.1]
      cases u.basis L.doubleSelect <;> cases s.basis L.infinitySelect <;>
        cases s.basis L.genericSelect <;> cases s.basis L.core.equalNegY <;> rfl)
  have hX : (s.basis L.doubleSelect ^^ ((s.basis L.infinitySelect ^^ s.basis L.genericSelect) ^^
      s.basis L.core.equalNegY)) = X := by simp only [X, Bool.xor_assoc]
  rw [hX] at key
  rw [fourWrite_shape]
  exact key

/-- The doubled-point block XORs `C+C` under `equalNegY ⊕ doubleSelect`. -/
theorem zblock_effect (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (C : Point) (n : List Bool) (s : State) :
    PointEffect L.point ((s.basis L.core.equalNegY ^^ s.basis L.doubleSelect) && pointFinite (C+C))
      (if (s.basis L.core.equalNegY ^^ s.basis L.doubleSelect) then pointX (C+C) else 0)
      (if (s.basis L.core.equalNegY ^^ s.basis L.doubleSelect) then pointY (C+C) else 0) s
      (run ([.CX L.doubleSelect L.core.equalNegY] ++ maskedPointConstant L.core.equalNegY L.point (C+C) ++
        [.CX L.doubleSelect L.core.equalNegY]) n s) := by
  have d := flags_distinct L hn
  have key := selector_effect L hw hn L.core.equalNegY (by simp [inPlaceFlags]) (C+C) s
    (s.basis L.doubleSelect) ([.CX L.doubleSelect L.core.equalNegY] : Program)
    ([.CX L.doubleSelect L.core.equalNegY] : Program)
    rfl
    (by intro u hu; rw [cx_state, hu _ (by simp [inPlaceFlags]) d.2.2.2.2])
  rw [run_free_right _ _ rfl, run_free_left _ _ rfl,
    run_no_records _ (maskedPointConstant_counts _ _ _).2]
  exact key

/-- Two states agreeing on phase, on all non-point wires and on the three point fields are equal. -/
theorem point_state_eq (L : ControlledPointLayout) (t u : State) (hp : t.phase = u.phase)
    (ho : ∀ w ∉ PointAddLayout.pointWires L.point, t.basis w = u.basis w)
    (hf : t.basis L.point.finite = u.basis L.point.finite)
    (hx : ECDSAAdd.regValue L.point.x t.basis = ECDSAAdd.regValue L.point.x u.basis)
    (hy : ECDSAAdd.regValue L.point.y t.basis = ECDSAAdd.regValue L.point.y u.basis) : t = u := by
  apply State.extensionality _ _ hp
  funext w
  by_cases hfw : w = L.point.finite
  · subst w; exact hf
  by_cases hxm : w ∈ L.point.x
  · exact Bridge.regValue_bits L.point.x _ _ (by simpa only [Bridge.regValueB_eq] using hx) w hxm
  by_cases hym : w ∈ L.point.y
  · exact Bridge.regValue_bits L.point.y _ _ (by simpa only [Bridge.regValueB_eq] using hy) w hym
  apply ho
  simpa only [PointAddLayout.pointWires, List.mem_cons, List.mem_append, not_or] using ⟨⟨hfw, hxm⟩, hym⟩

/-- Append one more mask to a point effect. -/
theorem effect_mask_step (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    {F : Bool} {X Y : Nat} {s t : State} (h : PointEffect L.point F X Y s t)
    (c : Wire) (hc : c ∈ L.inPlaceFlags) (P : Point) :
    PointEffect L.point (F ^^ (s.basis c && pointFinite P)) (X ^^^ (if s.basis c then pointX P else 0))
      (Y ^^^ (if s.basis c then pointY P else 0)) s (run (maskedPointConstant c L.point P) ([]) t) := by
  have e := maskedPointConstant_correct c L.point P (point_nodup' L hn) (point_flag_away L hn c hc)
    hw.inputX hw.inputY t ([])
  rw [h.outside c (point_flag_away L hn c hc)] at e
  exact h.trans e

theorem effect_refl (L : ControlledPointLayout) (s : State) : PointEffect L.point false 0 0 s s :=
  ⟨rfl, fun _ _ => rfl, by simp, by simp, by simp⟩

/-- The reference corner block as one point effect. -/
theorem dialogCorners_effect (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (C : Point) (s : State) :
    let O := s.basis L.infinitySelect
    let D := s.basis L.doubleSelect
    let I := s.basis L.genericSelect
    let H := s.basis L.core.equalNegY
    PointEffect L.point
      (((((((false ^^ (O && pointFinite C)) ^^ (D && pointFinite C)) ^^ (D && pointFinite (C+C))) ^^
        (I && pointFinite (-C))) ^^ (H && pointFinite (-(C+C)))) ^^ (H && pointFinite (-C))))
      ((((((0 ^^^ (if O then pointX C else 0)) ^^^ (if D then pointX C else 0)) ^^^
        (if D then pointX (C+C) else 0)) ^^^ (if I then pointX (-C) else 0)) ^^^
        (if H then pointX (-(C+C)) else 0)) ^^^ (if H then pointX (-C) else 0))
      ((((((0 ^^^ (if O then pointY C else 0)) ^^^ (if D then pointY C else 0)) ^^^
        (if D then pointY (C+C) else 0)) ^^^ (if I then pointY (-C) else 0)) ^^^
        (if H then pointY (-(C+C)) else 0)) ^^^ (if H then pointY (-C) else 0))
      s (run (pointDialogCorners L C) ([]) s) := by
  intro O D I H
  have e0 := effect_refl L s
  have e1 := effect_mask_step L hw hn e0 L.infinitySelect (by simp [inPlaceFlags]) C
  have e2 := effect_mask_step L hw hn e1 L.doubleSelect (by simp [inPlaceFlags]) C
  have e3 := effect_mask_step L hw hn e2 L.doubleSelect (by simp [inPlaceFlags]) (C+C)
  have e4 := effect_mask_step L hw hn e3 L.genericSelect (by simp [inPlaceFlags]) (-C)
  have e5 := effect_mask_step L hw hn e4 L.core.equalNegY (by simp [inPlaceFlags]) (-(C+C))
  have e6 := effect_mask_step L hw hn e5 L.core.equalNegY (by simp [inPlaceFlags]) (-C)
  have hrun : run (pointDialogCorners L C) ([]) s =
      run (maskedPointConstant L.core.equalNegY L.point (-C)) ([])
       (run (maskedPointConstant L.core.equalNegY L.point (-(C+C))) ([])
        (run (maskedPointConstant L.genericSelect L.point (-C)) ([])
         (run (maskedPointConstant L.doubleSelect L.point (C+C)) ([])
          (run (maskedPointConstant L.doubleSelect L.point C) ([])
           (run (maskedPointConstant L.infinitySelect L.point C) ([]) s))))) := by
    simp only [pointDialogCorners, pointInPlaceCorners, dialogExceptionPoint, run_append,
      maskedPointConstant_counts, measurementCount_append, List.take_nil, List.drop_nil, Nat.add_zero]
  rw [hrun]
  exact e6


/-- The doubled-point block of `fourCorners`. -/
def zblock (L : ControlledPointLayout) (C : Point) : Program :=
  [.CX L.doubleSelect L.core.equalNegY] ++ maskedPointConstant L.core.equalNegY L.point (C+C) ++
    [.CX L.doubleSelect L.core.equalNegY]

theorem fourCorners_split (L : ControlledPointLayout) (C : Point) (m : List Bool) (st : State) :
    ∃ m1 m2 : List Bool, run (fourCorners L C) m st =
      run (negH L) m2 (run (fourWrite L C) ([]) (run (zblock L C) ([])
        (run [.CX L.genericSelect L.core.equalNegY] ([])
          (run (negH L) m1 (run [.CX L.genericSelect L.core.equalNegY] ([]) st))))) := by
  have h5 : measurementCount (fourWrite L C) = 0 := by
    simp [fourWrite, measurementCount_append, maskedPointConstant_counts, measurementCount]
  have h4 : measurementCount (zblock L C) = 0 := by
    simp [zblock, measurementCount_append, maskedPointConstant_counts, measurementCount]
  refine ⟨m.take (measurementCount ([.CX L.genericSelect L.core.equalNegY] ++ negH L ++
      [.CX L.genericSelect L.core.equalNegY] ++ zblock L C ++ fourWrite L C)),
    m.drop (measurementCount ([.CX L.genericSelect L.core.equalNegY] ++ negH L ++
      [.CX L.genericSelect L.core.equalNegY] ++ zblock L C ++ fourWrite L C)), ?_⟩
  change run ([.CX L.genericSelect L.core.equalNegY] ++ negH L ++
      [.CX L.genericSelect L.core.equalNegY] ++ zblock L C ++ fourWrite L C ++ negH L) m st = _
  rw [run_append, run_free_right _ _ h5, run_free_right _ _ h4, run_free_right _ _ rfl,
    run_free_left _ _ rfl]

theorem flag_not_pool (L : ControlledPointLayout) (hn : L.wires.Nodup) (q : Wire)
    (hq : q ∈ L.inPlaceFlags) : q ∉ L.dialogPool := by
  intro bad
  have h := List.nodup_iff_count.mp (L.dialogUsed_nodup hn) q
  have hb := List.count_pos_iff.mpr bad
  have hf := List.count_pos_iff.mpr hq
  simp only [dialogUsedWires, List.count_append] at h
  omega


/-- On every corner state, the merged block equals the reference mask chain. -/
theorem fourCorners_eq (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (C : Point) (st : State)
    (hY : ECDSAAdd.regValue L.point.y st.basis < ECDSAAdd.p)
    (hclean : ECDSAAdd.regValue L.dialogPool st.basis = 0)
    (hH : st.basis L.core.equalNegY = true → Holds.holds st.basis L.point (-(C+C)))
    (hI : st.basis L.genericSelect = true → Holds.holds st.basis L.point (-C))
    (hHx : st.basis L.core.equalNegY = true → st.basis L.infinitySelect = false ∧
      st.basis L.doubleSelect = false ∧ st.basis L.genericSelect = false)
    (hIx : st.basis L.genericSelect = true → st.basis L.infinitySelect = false ∧
      st.basis L.doubleSelect = false)
    (hYout : ECDSAAdd.regValue L.point.y (run (pointDialogCorners L C) ([]) st).basis < ECDSAAdd.p)
    (m : List Bool) :
    run (fourCorners L C) m st = run (pointDialogCorners L C) ([]) st := by
  obtain ⟨m1, m2, hsplit⟩ := fourCorners_split L C m st
  rw [hsplit]
  have d := flags_distinct L hn
  have pH := point_flag_away L hn L.core.equalNegY (by simp [inPlaceFlags])
  have pI := point_flag_away L hn L.genericSelect (by simp [inPlaceFlags])
  have hHy : L.core.equalNegY ∉ L.point.y := fun h => pH (by simp [PointAddLayout.pointWires, h])
  have hIy : L.genericSelect ∉ L.point.y := fun h => pI (by simp [PointAddLayout.pointWires, h])
  have hHpool := flag_not_pool L hn L.core.equalNegY (by simp [inPlaceFlags])
  have hfy : L.point.finite ∉ L.point.y := fun h =>
    (List.nodup_cons.mp (point_nodup' L hn)).1 (List.mem_append_right _ h)
  have hxy : ∀ w ∈ L.point.x, w ∉ L.point.y := fun w hw' =>
    List.disjoint_left.mp (List.nodup_append'.mp (List.nodup_cons.mp (point_nodup' L hn)).2).2.2 hw'
  have notY : ∀ w, w ∉ PointAddLayout.pointWires L.point → w ∉ L.point.y := fun w hw' h =>
    hw' (by simp [PointAddLayout.pointWires, h])
  -- s1: equalNegY ^= genericSelect
  generalize hs1 : run [.CX L.genericSelect L.core.equalNegY] ([]) st = s1
  rw [cx_state] at hs1
  have s1p : s1.phase = st.phase := by rw [← hs1]
  have s1H : s1.basis L.core.equalNegY = (st.basis L.core.equalNegY ^^ st.basis L.genericSelect) := by
    rw [← hs1]; exact writeBit_same _ _ _
  have s1o : ∀ w, w ≠ L.core.equalNegY → s1.basis w = st.basis w := by
    intro w hwH; rw [← hs1]; exact writeBit_other _ _ _ _ hwH
  have s1y : ECDSAAdd.regValue L.point.y s1.basis = ECDSAAdd.regValue L.point.y st.basis :=
    ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw' => s1o w (fun h => hHy (h ▸ hw')))
  have s1c : ECDSAAdd.regValue L.dialogPool s1.basis = 0 := by
    rw [ECDSAAdd.Arithmetic.regValue_zero] at hclean ⊢
    intro w hw'; rw [s1o w (fun h => hHpool (h ▸ hw'))]; exact hclean w hw'
  -- s2: first negation
  generalize hs2 : run (negH L) m1 s1 = s2
  have e2 := negH_effect L hw hn s1 m1 (s1y ▸ hY) s1c
  rw [hs2, s1H, s1y] at e2
  -- s3: restore equalNegY
  generalize hs3 : run [.CX L.genericSelect L.core.equalNegY] ([]) s2 = s3
  rw [cx_state] at hs3
  have s3p : s3.phase = st.phase := by rw [← hs3]; exact e2.1.trans s1p
  have s3o : ∀ w, w ∉ L.point.y → s3.basis w = st.basis w := by
    intro w hwy
    rw [← hs3]
    dsimp only
    by_cases hwH : w = L.core.equalNegY
    · subst hwH
      rw [writeBit_same, e2.2.2 _ hHy, e2.2.2 _ hIy, s1H, s1o _ d.2.2.2.1]
      cases st.basis L.core.equalNegY <;> cases st.basis L.genericSelect <;> rfl
    · rw [writeBit_other _ _ _ _ hwH, e2.2.2 w hwy, s1o w hwH]
  have s3y : ECDSAAdd.regValue L.point.y s3.basis = ECDSAAdd.regValue L.point.y s2.basis := by
    rw [← hs3]
    exact ECDSAAdd.Arithmetic.regValue_congr _ _ _
      (fun w hw' => writeBit_other _ _ _ _ (fun h => hHy (h ▸ hw')))
  -- s4, s5: the two mask blocks
  have e4 := zblock_effect L hw hn C ([]) s3
  have e5 := fourWrite_effect L hw hn C ([]) (run (zblock L C) ([]) s3)
  change PointEffect _ _ _ _ _ (run (zblock L C) ([]) s3) at e4
  generalize hs4 : run (zblock L C) ([]) s3 = s4 at e4 e5
  generalize hs5 : run (fourWrite L C) ([]) s4 = s5 at e5
  have flag4 : ∀ q ∈ L.inPlaceFlags, s4.basis q = st.basis q := fun q hq =>
    (e4.outside q (point_flag_away L hn q hq)).trans (s3o q (notY q (point_flag_away L hn q hq)))
  rw [flag4 _ (by simp [inPlaceFlags]), flag4 _ (by simp [inPlaceFlags]),
    flag4 _ (by simp [inPlaceFlags]), flag4 _ (by simp [inPlaceFlags])] at e5
  rw [s3o _ hHy, s3o _ (notY _ (point_flag_away L hn _ (by simp [inPlaceFlags])))] at e4
  have out5 : ∀ w ∉ PointAddLayout.pointWires L.point, s5.basis w = st.basis w := fun w hw' =>
    ((e5.outside w hw').trans (e4.outside w hw')).trans (s3o w (notY w hw'))
  have c5 : ECDSAAdd.regValue L.dialogPool s5.basis = 0 := by
    rw [ECDSAAdd.Arithmetic.regValue_zero] at hclean ⊢
    intro w hw'; rw [out5 w (point_pool_away L hn w hw')]; exact hclean w hw'
  -- the reference
  have eT := dialogCorners_effect L hw hn C st
  generalize hT : run (pointDialogCorners L C) ([]) st = T at eT hYout
  have f5 : s5.basis L.point.finite = ((st.basis L.point.finite ^^
      ((st.basis L.core.equalNegY ^^ st.basis L.doubleSelect) && pointFinite (C+C))) ^^
      ((((st.basis L.doubleSelect ^^ st.basis L.infinitySelect) ^^ st.basis L.genericSelect) ^^
        st.basis L.core.equalNegY) && pointFinite C)) := by
    rw [e5.finite, e4.finite, s3o _ hfy]
  have x5 : ECDSAAdd.regValue L.point.x s5.basis = (ECDSAAdd.regValue L.point.x st.basis ^^^
      (if (st.basis L.core.equalNegY ^^ st.basis L.doubleSelect) then pointX (C+C) else 0)) ^^^
      (if (((st.basis L.doubleSelect ^^ st.basis L.infinitySelect) ^^ st.basis L.genericSelect) ^^
        st.basis L.core.equalNegY) then pointX C else 0) := by
    rw [e5.x, e4.x, ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw' => s3o w (hxy w hw'))]
  have y5 : ECDSAAdd.regValue L.point.y s5.basis = (ECDSAAdd.regValue L.point.y s2.basis ^^^
      (if (st.basis L.core.equalNegY ^^ st.basis L.doubleSelect) then pointY (C+C) else 0)) ^^^
      (if (((st.basis L.doubleSelect ^^ st.basis L.infinitySelect) ^^ st.basis L.genericSelect) ^^
        st.basis L.core.equalNegY) then pointY C else 0) := by
    rw [e5.y, e4.y, s3y]
  rw [e2.2.1] at y5
  -- final comparison, by the corner case
  have finish : ∀ (hy5 : ECDSAAdd.regValue L.point.y s5.basis < ECDSAAdd.p)
      (hf : s5.basis L.point.finite = T.basis L.point.finite)
      (hx : ECDSAAdd.regValue L.point.x s5.basis = ECDSAAdd.regValue L.point.x T.basis)
      (hy : ECDSAAdd.regValue L.point.y (run (negH L) m2 s5).basis = ECDSAAdd.regValue L.point.y T.basis),
      run (negH L) m2 s5 = T := by
    intro hy5 hf hx hy
    have e6 := negH_effect L hw hn s5 m2 hy5 c5
    apply point_state_eq L _ _ ?_ ?_ ?_ ?_ hy
    · rw [e6.1, e5.phase, e4.phase, s3p, eT.phase]
    · intro w hw'; rw [e6.2.2 w (notY w hw'), out5 w hw', eT.outside w hw']
    · rw [e6.2.2 _ hfy, hf]
    · rw [← hx]; exact ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw' => e6.2.2 w (hxy w hw'))
  have s5H : s5.basis L.core.equalNegY = st.basis L.core.equalNegY := out5 _ pH
  have xx : ∀ a b : Nat, a ^^^ (a ^^^ b) = b := fun a b => by
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have lc : ∀ a b c : Nat, a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := fun a b c => by
    rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]
  dsimp only at eT
  cases hIv : st.basis L.genericSelect <;> cases hHv : st.basis L.core.equalNegY
  · -- ordinary, infinity and doubling corners: no negation is enabled
    rw [hIv, hHv] at f5 x5 y5 eT
    rw [hHv] at s5H
    have hyT : ECDSAAdd.regValue L.point.y s5.basis = ECDSAAdd.regValue L.point.y T.basis := by
      rw [y5, eT.y]
      cases st.basis L.doubleSelect <;> cases st.basis L.infinitySelect <;>
        simp [Nat.xor_assoc, xx, lc, Nat.xor_comm]
    have hy5 := hyT ▸ hYout
    refine finish hy5 ?_ ?_ ?_
    · rw [f5, eT.finite]
      cases st.basis L.doubleSelect <;> cases st.basis L.infinitySelect <;>
        cases pointFinite C <;> cases pointFinite (C+C) <;> simp
    · rw [x5, eT.x]
      cases st.basis L.doubleSelect <;> cases st.basis L.infinitySelect <;>
        simp [Nat.xor_assoc, xx, lc, Nat.xor_comm]
    · rw [(negH_effect L hw hn s5 m2 hy5 c5).2.1, s5H]
      simpa using hyT
  · -- the exception corner `-(C+C)`
    obtain ⟨hO, hD, _⟩ := hHx hHv
    have hv := (point_holds _ _ _).mp (hH hHv)
    rw [hIv, hHv, hO, hD] at f5 x5 y5 eT
    rw [hHv] at s5H
    have hy5v : ECDSAAdd.regValue L.point.y s5.basis = pointY C := by
      rw [y5, hv.2.2, pointY_neg_twice_mod]
      simp [Nat.xor_self]
    have hy5 : ECDSAAdd.regValue L.point.y s5.basis < ECDSAAdd.p := hy5v ▸ (point_coordinates_lt C).2
    refine finish hy5 ?_ ?_ ?_
    · rw [f5, eT.finite, hv.1, ECDSAAdd.ShorPort.pointFinite_neg, ECDSAAdd.ShorPort.pointFinite_neg]
      cases pointFinite C <;> cases pointFinite (C+C) <;> simp
    · rw [x5, eT.x, hv.2.1, ECDSAAdd.ShorPort.pointX_neg, ECDSAAdd.ShorPort.pointX_neg]
      simp [Nat.xor_assoc, xx]
    · rw [(negH_effect L hw hn s5 m2 hy5 c5).2.1, s5H, hy5v, eT.y, hv.2.2]
      simp [Nat.xor_assoc, xx, pointY_neg_mod]
  · -- the inverse corner `-C`
    obtain ⟨hO, hD⟩ := hIx hIv
    have hv := (point_holds _ _ _).mp (hI hIv)
    rw [hIv, hHv, hO, hD] at f5 x5 y5 eT
    rw [hHv] at s5H
    have hy5v : ECDSAAdd.regValue L.point.y s5.basis = 0 := by
      rw [y5, hv.2.2, pointY_neg_twice_mod]
      simp [Nat.xor_self]
    have hy5 : ECDSAAdd.regValue L.point.y s5.basis < ECDSAAdd.p := by
      rw [hy5v]; norm_num [ECDSAAdd.p]
    refine finish hy5 ?_ ?_ ?_
    · rw [f5, eT.finite, hv.1, ECDSAAdd.ShorPort.pointFinite_neg]
      cases pointFinite C <;> simp
    · rw [x5, eT.x, hv.2.1, ECDSAAdd.ShorPort.pointX_neg]
      simp [Nat.xor_self]
    · rw [(negH_effect L hw hn s5 m2 hy5 c5).2.1, s5H, hy5v, eT.y, hv.2.2]
      simp [Nat.xor_self]
  · exact absurd hIv (by rw [(hHx hHv).2.2]; decide)


/-- On the boundary state of the corner block, the merged corners agree with the reference corners
for all record lists. -/
theorem fourCorners_second [DecidableEq Point] (L : ControlledPointLayout) (hw : L.Widths)
    (hn : L.wires.Nodup) (R C : Point) (hc : C ≠ 0) (b : Bool) (f : BasisState)
    (ho : f L.infinitySelect = dialogInfinity b R)
    (hd : f L.doubleSelect = dialogDouble b R C)
    (hi : f L.genericSelect = dialogInversePoint b R C)
    (hh : f L.core.equalNegY = dialogException b R C)
    (st : State) (hs : PointDialogBoundary L (if dialogOrdinary b R C then R+C else R) b f st.basis)
    (m m' : List Bool) :
    run (fourCorners L C) m st = run (secondCorners L C) m' st := by
  have flag : ∀ q ∈ L.inPlaceFlags, st.basis q = f q := hs.flags
  have hO := (flag _ (by simp [inPlaceFlags])).trans ho
  have hD := (flag _ (by simp [inPlaceFlags])).trans hd
  have hIf := (flag _ (by simp [inPlaceFlags])).trans hi
  have hHf := (flag _ (by simp [inPlaceFlags])).trans hh
  have values := (point_holds _ _ _).mp hs.point
  have hY : ECDSAAdd.regValue L.point.y st.basis < ECDSAAdd.p := by
    rw [values.2.2]; exact (point_coordinates_lt _).2
  have hclean := hs.clean
  -- the exceptional corners keep the register at `R`
  have ordFalse : ∀ (h : dialogOrdinary b R C = false), Holds.holds st.basis L.point R := by
    intro h; have hp := hs.point; rw [h] at hp; simpa using hp
  have hHR : st.basis L.core.equalNegY = true → b = true ∧ dialogExceptionEnabled C ∧
      R = dialogExceptionPoint C := by
    intro hb
    have := hHf.symm.trans hb
    simp only [dialogException, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hIR : st.basis L.genericSelect = true → b = true ∧ R = -C := by
    intro hb
    have := hIf.symm.trans hb
    simp only [dialogInversePoint, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  have hcorner : st.basis L.core.equalNegY = true → Holds.holds st.basis L.point (-(C+C)) := by
    intro hb
    obtain ⟨hb', _, hR⟩ := hHR hb
    have hG : dialogOrdinary b R C = false := by
      apply Bool.eq_false_iff.mpr
      intro hg
      exact ((dialogOrdinary_true b R C hc).mp hg).2.2.2.2 hR
    simpa only [hR, dialogExceptionPoint] using ordFalse hG
  have hInv : st.basis L.genericSelect = true → Holds.holds st.basis L.point (-C) := by
    intro hb
    obtain ⟨hb', hR⟩ := hIR hb
    have hG : dialogOrdinary b R C = false := by
      apply Bool.eq_false_iff.mpr
      intro hg
      exact ((dialogOrdinary_true b R C hc).mp hg).2.2.2.1 hR
    simpa only [hR] using ordFalse hG
  have hHx : st.basis L.core.equalNegY = true → st.basis L.infinitySelect = false ∧
      st.basis L.doubleSelect = false ∧ st.basis L.genericSelect = false := by
    intro hb
    obtain ⟨hb', ⟨e0, eC, eN⟩, hR⟩ := hHR hb
    refine ⟨?_, ?_, ?_⟩
    · rw [hO]; simp [dialogInfinity, hR, e0]
    · rw [hD]; simp [dialogDouble, hR, eC]
    · rw [hIf]; simp [dialogInversePoint, hR, eN]
  have hIx : st.basis L.genericSelect = true → st.basis L.infinitySelect = false ∧
      st.basis L.doubleSelect = false := by
    intro hb
    obtain ⟨hb', hR⟩ := hIR hb
    refine ⟨?_, ?_⟩
    · rw [hO]; simp [dialogInfinity, hR, hc]
    · rw [hD, dialogDouble, hR]
      by_cases h : C = -C
      · have h0 : decide (C ≠ -C) = false := decide_eq_false (fun hne => hne h)
        rw [h0]; simp
      · have h' : -C ≠ C := fun e => h e.symm
        simp [h']
  -- the reference output is a valid point
  have href := singleRowCorners_eq L hw hn C st hY hclean hcorner ([])
  have hb := singleRowCorners_boundary L hw hn R C hc b f ho hd hi hh st ([]) hs
  have hYout : ECDSAAdd.regValue L.point.y (run (pointDialogCorners L C) ([]) st).basis < ECDSAAdd.p := by
    rw [← href]
    rw [((point_holds _ _ _).mp hb.2.point).2.2]
    exact (point_coordinates_lt _).2
  rw [← secondCorners_run L hn C m' st, singleRowCorners_eq L hw hn C st hY hclean hcorner m']
  exact fourCorners_eq L hw hn C st hY hclean hcorner hInv hHx hIx hYout m

end
end ShorECDLP.Entrant.WEX

/-! ## Scratch-level merged corners and the row transport -/

namespace ShorECDLP.Entrant.WEX
open ShorECDLP.Challenge ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Secp256k1 ECDSAAdd.ShorPort
open ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Arithmetic.CompressedPointDialog
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem fourCorners_third [DecidableEq Point] (L : ControlledPointLayout) (hw : L.Widths)
    (hn : L.wires.Nodup) (R C : Point) (hc : C ≠ 0) (b : Bool) (f : BasisState)
    (ho : f L.infinitySelect = dialogInfinity b R)
    (hd : f L.doubleSelect = dialogDouble b R C)
    (hi : f L.genericSelect = dialogInversePoint b R C)
    (hh : f L.core.equalNegY = dialogException b R C)
    (st : State) (hs : PointDialogBoundary L (if dialogOrdinary b R C then R+C else R) b f st.basis)
    (m m' : List Bool) :
    run (fourCorners L C) m st = run (thirdCorners L C) m' st := by
  rw [thirdCorners_run L hw hn C m' st]
  exact fourCorners_second L hw hn R C hc b f ho hd hi hh st hs m m'

def scrNegE : Program := [.CX streamLayout.genericSelect streamLayout.core.equalNegY]
def scrW1 : Program := [.CX streamLayout.infinitySelect streamLayout.doubleSelect,
  .CX streamLayout.genericSelect streamLayout.doubleSelect, .CX streamLayout.core.equalNegY streamLayout.doubleSelect]
def scrW2 : Program := [.CX streamLayout.core.equalNegY streamLayout.doubleSelect,
  .CX streamLayout.genericSelect streamLayout.doubleSelect, .CX streamLayout.infinitySelect streamLayout.doubleSelect]

/-- Merged corners, doubled point read from the output scratch. -/
def scrECorners (rows : Nat → Fin 32768) : WCode 32768 :=
  wLiteral scrNegE ++ wLiteral scrNegP ++ wLiteral scrNegE ++
  wLiteral scrSw1 ++ wLiteral (ccxList streamLayout.core.equalNegY scrDWires scrDTargets) ++ wLiteral scrSw1 ++
  wLiteral scrW1 ++
  wPoint streamLayout.doubleSelect streamLayout.point (wBit rows .infinity) (wFields rows .x) (wFields rows .y) ++
  wLiteral scrW2 ++ wLiteral scrNegP

/-- Merged corners, doubled point read by a table lookup (instantiation bridge only). -/
def scrFCorners (rows : Nat → Fin 32768) : WCode 32768 :=
  wLiteral scrNegE ++ wLiteral scrNegP ++ wLiteral scrNegE ++
  wLiteral scrSw1 ++ sfxDp rows ++ wLiteral scrSw1 ++
  wLiteral scrW1 ++
  wPoint streamLayout.doubleSelect streamLayout.point (wBit rows .infinity) (wFields rows .x) (wFields rows .y) ++
  wLiteral scrW2 ++ wLiteral scrNegP

private theorem scrFCorners_reassoc (negE negP sw1 w1 w2 m1 m2 : Program) :
    negE ++ negP ++ negE ++ sw1 ++ m1 ++ sw1 ++ w1 ++ m2 ++ w2 ++ negP =
      negE ++ negP ++ negE ++ (sw1 ++ m1 ++ sw1) ++ (w1 ++ m2 ++ w2) ++ negP := by
  simp only [List.append_assoc]

theorem scrFCorners_inst (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (address : Nat) (C : Point)
    (h : RowReads read (rows address) C) :
    (specialize (scrFCorners rows) address).instantiate read = fourCorners streamLayout C := by
  have hxl : streamLayout.point.x.length = 256 := streamLayout_widths.inputX
  have hyl : streamLayout.point.y.length = 256 := streamLayout_widths.inputY
  have fC : read (bitRef (rows address) .infinity 0) = !pointFinite C := by
    rw [h.bit _ 0 (by decide), infinity_bit]
  have fD : read (bitRef (rows address) .doubleInfinity 0) = !pointFinite (C+C) := by
    rw [h.bit _ 0 (by decide), doubleInfinity_bit]
  have xC := fieldBits_reads h .x _ (field_x C)
  have yC := fieldBits_reads h .y _ (field_y C)
  have xD := fieldBits_reads h .doubleX _ (field_doubleX C)
  have yD := fieldBits_reads h .doubleY _ (field_doubleY C)
  rw [← hxl] at xC xD
  rw [← hyl] at yC yD
  have hnp : scrNegP = negH streamLayout := rfl
  simp only [scrFCorners, sfxDp, specialize_append, specialize_point, specialize_literal,
    wBit, wFields, Tmpl.instantiate_append, Tmpl.instantiate_lit,
    maskedPointT_inst read _ streamLayout.point _ _ _ C fC xC yC,
    maskedPointT_inst read _ streamLayout.point _ _ _ (C+C) fD xD yD]
  rw [hnp, fourCorners, fourWrite]
  exact scrFCorners_reassoc scrNegE (negH streamLayout) scrSw1 scrW1 scrW2 _ _

theorem scrFCorners_inst2 (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (a : Nat) :
    (specialize (scrFCorners rows) a).instantiate read =
      scrNegE ++ (scrNegP ++ (scrNegE ++ (scrSw1 ++ (cBits streamLayout.core.equalNegY scrDTargets
        (portBits read (scrShortBits rows) a ++ portBits read (scrDExtraBits rows) a) ++ (scrSw1 ++ (scrW1 ++
        (cBits streamLayout.doubleSelect scrDTargets (portBits read (scrCPorts rows) a) ++ (scrW2 ++ scrNegP)))))))) := by
  have e0 : sfxDp rows = [.lookup (some streamLayout.core.equalNegY) (scrDPointPorts rows)] := rfl
  have e1 : wPoint streamLayout.doubleSelect streamLayout.point (wBit rows .infinity) (wFields rows .x) (wFields rows .y) =
      [.lookup (some streamLayout.doubleSelect) (scrCPorts rows)] := rfl
  have hD := scrDPointPorts_targets rows
  have hB := scrDPointPorts_bits read rows a
  simp only [scrFCorners, e0, e1, specialize_append, Tmpl.instantiate_append, specialize_literal, Tmpl.instantiate_lit,
    scr_lookup_some_inst, hD, hB, scrCPorts, scr_point_targets, List.append_assoc]

theorem scrECorners_inst (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (a : Nat) :
    (specialize (scrECorners rows) a).instantiate read =
      scrNegE ++ (scrNegP ++ (scrNegE ++ (scrSw1 ++ (ccxList streamLayout.core.equalNegY scrDWires scrDTargets ++
        (scrSw1 ++ (scrW1 ++
        (cBits streamLayout.doubleSelect scrDTargets (portBits read (scrCPorts rows) a) ++ (scrW2 ++ scrNegP)))))))) := by
  have e1 : wPoint streamLayout.doubleSelect streamLayout.point (wBit rows .infinity) (wFields rows .x) (wFields rows .y) =
      [.lookup (some streamLayout.doubleSelect) (scrCPorts rows)] := rfl
  simp only [scrECorners, e1, specialize_append, Tmpl.instantiate_append, specialize_literal, Tmpl.instantiate_lit,
    scr_lookup_some_inst, scrCPorts, scr_point_targets, List.append_assoc]

theorem scrE_flags :
    (∀ q ∈ ECDSAAdd.wires scrNegE, q ∈ [streamLayout.control, streamLayout.core.generic, streamLayout.infinitySelect,
      streamLayout.doubleSelect, streamLayout.genericSelect, streamLayout.core.equalNegY]) ∧
    (∀ q ∈ ECDSAAdd.wires scrW1, q ∈ [streamLayout.control, streamLayout.core.generic, streamLayout.infinitySelect,
      streamLayout.doubleSelect, streamLayout.genericSelect, streamLayout.core.equalNegY]) ∧
    (∀ q ∈ ECDSAAdd.wires scrW2, q ∈ [streamLayout.control, streamLayout.core.generic, streamLayout.infinitySelect,
      streamLayout.doubleSelect, streamLayout.genericSelect, streamLayout.core.equalNegY]) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro q hq <;>
    simp [scrNegE, scrW1, scrW2, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hq ⊢ <;>
    tauto

theorem scrE_cornerSim (S : List Wire) (K kD kC : List Bool) (hS : S = scrAllWires)
    (hmapD : scrDWires.map (xMask S K) = kD) :
    ScrSim S K
      (scrNegE ++ (scrNegP ++ (scrNegE ++ (scrSw1 ++ (ccxList streamLayout.core.equalNegY scrDWires scrDTargets ++
        (scrSw1 ++ (scrW1 ++ (cBits streamLayout.doubleSelect scrDTargets kC ++ (scrW2 ++ scrNegP)))))))))
      (scrNegE ++ (scrNegP ++ (scrNegE ++ (scrSw1 ++ (cBits streamLayout.core.equalNegY scrDTargets kD ++
        (scrSw1 ++ (scrW1 ++ (cBits streamLayout.doubleSelect scrDTargets kC ++ (scrW2 ++ scrNegP))))))))) := by
  subst hS
  have hneg := scrD_negSim K
  have hs := scrD_swSim K
  have fl := scrE_flags
  have hE := ScrSim.disjoint scrAllWires K scrNegE (fun w hw' => scrAll_flag_avoid w hw' _ fl.1)
  have hW1 := ScrSim.disjoint scrAllWires K scrW1 (fun w hw' => scrAll_flag_avoid w hw' _ fl.2.1)
  have hW2 := ScrSim.disjoint scrAllWires K scrW2 (fun w hw' => scrAll_flag_avoid w hw' _ fl.2.2)
  have hcc := scrD_ccxSim K kD hmapD
  have hC := scrD_cbitsSim K kC streamLayout.doubleSelect
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  exact hE.append (hneg.append (hE.append (hs.1.append (hcc.append (hs.1.append (hW1.append (hC.append
    (hW2.append hneg))))))))

/-- In-place middle comparisons shared by both suffixes. -/
def midIP (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (a : Nat) : Program :=
  pointDialogGenericFlag streamLayout ++
    (xBits scrPairTargets (portBits read (scrPairBits rows (wBit rows .y)) a) ++ (scrP1 ++
      ((xBits scrPairTargets (portBits read (scrPairBits rows (wBit rows .y)) a) ++ [.X (yLow streamLayout)]) ++
      (xBits scrShortTargets (portBits read (scrShortBits rows) a) ++
        (scrP2 ++ xBits scrShortTargets (portBits read (scrShortBits rows) a))))))

/-- Flag clears before the padding. -/
def tail0 : Program :=
  zeroFlag streamLayout.point.finite streamLayout.control streamLayout.genericSelect ++
    ([.CX streamLayout.control streamLayout.core.equalX] ++ [.CX streamLayout.control streamLayout.core.double])

theorem scrE_sim (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (a : Nat) :
    ScrSim scrAllWires ((portBits read (scrPairBits rows (wBit rows .y)) a ++ portBits read (scrShortBits rows) a) ++
        portBits read (scrDExtraBits rows) a)
      ((scrNegE ++ (scrNegP ++ (scrNegE ++ (scrSw1 ++ (ccxList streamLayout.core.equalNegY scrDWires scrDTargets ++
        (scrSw1 ++ (scrW1 ++ (cBits streamLayout.doubleSelect scrDTargets (portBits read (scrCPorts rows) a) ++
          (scrW2 ++ scrNegP))))))))) ++
       (pointDialogGenericFlag streamLayout ++
       (cxList scrPairWires scrPairTargets ++ (scrP1 ++ ((cxList scrPairWires scrPairTargets ++ [.X (yLow streamLayout)]) ++
        (cxList scrShortWires scrShortTargets ++ (scrP2 ++ cxList scrShortWires scrShortTargets)))))))
      ((scrNegE ++ (scrNegP ++ (scrNegE ++ (scrSw1 ++ (cBits streamLayout.core.equalNegY scrDTargets
        (portBits read (scrShortBits rows) a ++ portBits read (scrDExtraBits rows) a) ++
        (scrSw1 ++ (scrW1 ++ (cBits streamLayout.doubleSelect scrDTargets (portBits read (scrCPorts rows) a) ++
          (scrW2 ++ scrNegP))))))))) ++ midIP read rows a) := by
  have hm := scrD_maps read rows a
  exact (scrE_cornerSim _ _ _ _ rfl hm.2.2).append (scrD_midSim _ _ _ _ rfl hm.1 hm.2.1)

/-- Output half with the merged corners; the padding drops by the 1,022 extra negation records. -/
def portSuffixCodeE (rows : Nat → Fin 32768) : WCode 32768 :=
  [.lookup none (scrDPorts rows)] ++ scrECorners rows ++ wLiteral (pointDialogGenericFlag streamLayout) ++
  scrDMiddle ++ [.lookup none (scrDPorts rows)] ++
  wLiteral (zeroFlag streamLayout.point.finite streamLayout.control streamLayout.genericSelect) ++
  wLiteral ([.CX streamLayout.control streamLayout.core.equalX]) ++
  wLiteral ([.CX streamLayout.control streamLayout.core.double]) ++
  wLiteral (Arith.padding (streamLayout.core.poolWire 0) 50694)

theorem portSuffixE_inst (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (a : Nat) :
    (specialize (portSuffixCodeE rows) a).instantiate read =
      xBits scrAllWires ((portBits read (scrPairBits rows (wBit rows .y)) a ++ portBits read (scrShortBits rows) a) ++
        portBits read (scrDExtraBits rows) a) ++
      ((specialize (scrECorners rows) a).instantiate read ++ (pointDialogGenericFlag streamLayout ++
       (cxList scrPairWires scrPairTargets ++ (scrP1 ++ ((cxList scrPairWires scrPairTargets ++ [.X (yLow streamLayout)]) ++
        (cxList scrShortWires scrShortTargets ++ (scrP2 ++ cxList scrShortWires scrShortTargets))))))) ++
      xBits scrAllWires ((portBits read (scrPairBits rows (wBit rows .y)) a ++ portBits read (scrShortBits rows) a) ++
        portBits read (scrDExtraBits rows) a) ++
      (zeroFlag streamLayout.point.finite streamLayout.control streamLayout.genericSelect ++
        ([.CX streamLayout.control streamLayout.core.equalX] ++ ([.CX streamLayout.control streamLayout.core.double] ++
          Arith.padding (streamLayout.core.poolWire 0) 50694))) := by
  simp only [portSuffixCodeE, scrDMiddle, specialize_append, Tmpl.instantiate_append, scr_lookup_inst, specialize_literal,
    Tmpl.instantiate_lit, scr_chain_inst, scrDPorts_targets, scrDPorts_bits, List.append_assoc]

theorem portSuffixE_inplace (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (a : Nat) (C : Point)
    (row : RowReads read (rows a) C) (m : List Bool) (s : State) (hs : ∀ w ∈ scrAllWires, s.basis w = false) :
    run ((specialize (portSuffixCodeE rows) a).instantiate read) m s =
      run (fourCorners streamLayout C ++ midIP read rows a ++ tail0 ++
        Arith.padding (streamLayout.core.poolWire 0) 50694) m s := by
  rw [portSuffixE_inst, scrECorners_inst, scr_sandwich_append _ _ _ _ _ (scrE_sim read rows a) m s hs,
    ← scrFCorners_inst2, scrFCorners_inst read rows a C row]
  simp only [tail0, List.append_assoc]

theorem portSuffixD_inplace (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (a : Nat) (C : Point)
    (row : RowReads read (rows a) C) (m : List Bool) (s : State) (hs : ∀ w ∈ scrAllWires, s.basis w = false) :
    run ((specialize (portSuffixCodeD rows) a).instantiate read) m s =
      run (thirdCorners streamLayout C ++ midIP read rows a ++ tail0 ++
        Arith.padding (streamLayout.core.poolWire 0) 51716) m s := by
  rw [portSuffixD_inst, scrDCorners_inst, scr_sandwich_append _ _ _ _ _ (scrD_sim read rows a) m s hs]
  have eC : scrNegP ++ (scrSw1 ++ (cBits streamLayout.core.equalNegY scrDTargets
        (portBits read (scrShortBits rows) a ++ portBits read (scrDExtraBits rows) a) ++ (scrSw1 ++ (scrSw2 ++
        (cBits streamLayout.doubleSelect scrDTargets (portBits read (scrCPorts rows) a) ++ (scrSw2 ++ (scrSw3 ++
        (cBits streamLayout.core.equalNegY scrDTargets (portBits read (scrNPorts rows) a) ++ scrSw3)))))))) =
      thirdCorners streamLayout C := by
    rw [← scrCorners_inst2, scrCorners_inst read rows a C row]
  rw [eC]
  simp only [midIP, tail0, List.append_assoc]

def portFiniteE (rows : Nat → Fin 32768) : WCode 32768 :=
  portPrefixCode rows ++ wGeneric streamLayout rows ++ portSuffixCodeE rows

def portRowCodeE (rows : Nat → Fin 32768) : WCode 32768 :=
  wLiteral ([.X 838]) ++ portFiniteE rows ++ wLiteral ([.X 838])


theorem mid_replace (A B B' E : Program) (hE : measurementCount E = 0) (s : State)
    (h : ∀ k n, run B n (run A k s) = run B' n (run A k s)) (m : List Bool) :
    run (A ++ B ++ E) m s = run (A ++ B' ++ E) m s := by
  rw [RecordShift.run_append' (A ++ B), RecordShift.run_append' (A ++ B'),
    RecordShift.run_no_records' E hE (m.drop (measurementCount (A ++ B))),
    RecordShift.run_no_records' E hE (m.drop (measurementCount (A ++ B'))),
    RecordShift.run_append' A, RecordShift.run_append' A, h]

attribute [local irreducible] streamLayout ECDSAAdd.regValue ECDSAAdd.run in
theorem portRowE_of_3 (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (address : Nat)
    (R : Point) {cx cy : ECDSAAdd.Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (hr : RowReads read (rows address) (.some hc))
    (h₁ : cy ≠ -cy) (h₂ : exceptionBit (.some hc) = true)
    (hD : (.some hc : Point)+.some hc ≠ 0)
    (hDo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0)
    (s : BasisState) (hs : PointDialogBoundary streamLayout R true (fun _=>false) (flipInfinity s))
    (t : State) (href : ∀ m, run ((specialize (portRowCode3 rows) address).instantiate read) m ⟨false,s⟩ = t)
    (m : List Bool) :
    run ((specialize (portRowCodeE rows) address).instantiate read) m ⟨false,s⟩ = t := by
  classical
  have hw := streamLayout_widths
  have hn := streamLayout_nodup
  have hop := WEXUnlookup.row_opposite read rows address hc hr h₁
  have hpe := WEXUnlookup.prefixCode_equiv read streamLayout hw hn rows address hop
  have hpi := WEXUnlookup.referencePrefix_inst read streamLayout hw rows address hc hr h₁ h₂ hD hDo
  have hG : (specialize (wGeneric streamLayout rows) address).instantiate read = Arith.genericS streamLayout cx cy := by
    rw [specialize_generic]
    exact Arith.genericT_inst streamLayout hc hr
  have hclean0 : ∀ w ∈ scrWires, (⟨false, flipInfinity s⟩ : State).basis w = false :=
    fun w hw' => (regValue_zero _ _).mp hs.clean w (scrWires_pool w hw')
  let P0' := (specialize (portPrefixCode rows) address).instantiate read
  let P0 := (specialize (WEXUnlookup.prefixCode streamLayout rows) address).instantiate read
  let G0 := (specialize (wGeneric streamLayout rows) address).instantiate read
  let BD := (specialize (portSuffixCodeD rows) address).instantiate read
  let BE := (specialize (portSuffixCodeE rows) address).instantiate read
  let C : Point := .some hc
  have hC0 : C ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hc
  let O := dialogInfinity true R
  let D := dialogDouble true R C
  let I := dialogInversePoint true R C
  let H := dialogException true R C
  let Gf := dialogOrdinary true R C
  let E := true && decide (dialogExceptionEnabled C)
  let K := true && decide (cy≠-cy)
  have reads := dialogFlagState_read streamLayout hn O D I Gf E H K
  let A : Program := ([.X 838] : Program) ++ P0' ++ G0
  -- the semantic corner boundary after the prefix and the generic block
  have hbound : ∀ k, PointDialogBoundary streamLayout (if Gf then R + C else R) true
      (dialogFlagState streamLayout O D I Gf E H K) (run A k ⟨false,s⟩).basis := by
    intro k
    have h7 := Arith.boundary_genericS streamLayout hw hn R true (dialogFlagState streamLayout O D I Gf E H K) hc
      (fun hg => ((dialogOrdinary_true true R C hC0).mp (reads.2.2.2.1.symm.trans hg)).2)
    rw [reads.2.2.2.1] at h7
    have hP (k' : List Bool) : PointDialogBoundary streamLayout R true (dialogFlagState streamLayout O D I Gf E H K)
        (run P0 k' ⟨false, flipInfinity s⟩).basis := by
      have hb := (WEXUnlookup.prefixS_checked streamLayout hw hn R hc true ⟨false, flipInfinity s⟩ k' hs).2
      have he := hpe.2 k' ⟨false, flipInfinity s⟩
      rw [hpi] at he
      change PointDialogBoundary streamLayout R true (dialogFlagState streamLayout O D I Gf E H K)
        (run ((specialize (WEXUnlookup.prefixCode streamLayout rows) address).instantiate read) k' ⟨false, flipInfinity s⟩).basis
      rw [← he]
      exact hb
    obtain ⟨k1, k2, hA⟩ := portRun_split ([.X 838] : Program) P0' G0 ⟨false,s⟩ ⟨false, flipInfinity s⟩
      (fun n => flip_run _ n) k
    change PointDialogBoundary _ _ _ _ (run (([.X 838] : Program) ++ P0' ++ G0) k ⟨false,s⟩).basis
    rw [hA]
    have hpp : run P0' k2 ⟨false, flipInfinity s⟩ = run P0 k2 ⟨false, flipInfinity s⟩ :=
      portPrefix_run read rows address hop k2 _ hclean0
    rw [hpp]
    have hG' : G0 = Arith.genericS streamLayout cx cy := hG
    have hu := (h7 (run P0 k2 ⟨false, flipInfinity s⟩) k1 (hP _)).2
    rw [← hG'] at hu
    exact hu
  have hscr : ∀ k, ∀ w ∈ scrAllWires, (run A k ⟨false,s⟩).basis w = false := fun k w hw' =>
    (regValue_zero _ _).mp (hbound k).clean w (scrAll_pool w hw')
  have e3 : (specialize (portRowCode3 rows) address).instantiate read = A ++ BD ++ ([.X 838] : Program) := by
    simp only [portRowCode3, portFinite3, specialize_append, specialize_literal, Tmpl.instantiate_append,
      Tmpl.instantiate_lit, A, P0', G0, BD, List.append_assoc]
  have e4 : (specialize (portRowCodeE rows) address).instantiate read = A ++ BE ++ ([.X 838] : Program) := by
    simp only [portRowCodeE, portFiniteE, specialize_append, specialize_literal, Tmpl.instantiate_append,
      Tmpl.instantiate_lit, A, P0', G0, BE, List.append_assoc]
  have hX : measurementCount ([.X 838] : Program) = 0 := rfl
  -- both rows in their in-place form
  have r3 : ∀ m, run (A ++ thirdCorners streamLayout C ++ (midIP read rows address ++ tail0) ++
      RecordShift.pad (streamLayout.core.poolWire 0) 51716 ++ ([.X 838] : Program)) m ⟨false,s⟩ = t := by
    intro m
    rw [← href m, e3]
    have := mid_replace A BD (thirdCorners streamLayout C ++ midIP read rows address ++ tail0 ++
      Arith.padding (streamLayout.core.poolWire 0) 51716) ([.X 838] : Program) hX ⟨false,s⟩
      (fun k n => portSuffixD_inplace read rows address C hr n _ (hscr k)) m
    rw [this]
    simp only [RecordShift.pad, Arith.padding, List.append_assoc]
  have r4 := RecordShift.shift_padding A (thirdCorners streamLayout C) (fourCorners streamLayout C)
    (midIP read rows address ++ tail0) ([.X 838] : Program) (streamLayout.core.poolWire 0) 51716 50694
    (by norm_num) hX ⟨false,s⟩ t r3
    (fun mA mB mB' => fourCorners_third streamLayout hw hn R C hC0 true
      (dialogFlagState streamLayout O D I Gf E H K) reads.1 reads.2.1 reads.2.2.1 reads.2.2.2.2.2.1
      (run A mA ⟨false,s⟩) (hbound mA) mB' mB) m
  rw [e4, mid_replace A BE (fourCorners streamLayout C ++ midIP read rows address ++ tail0 ++
      Arith.padding (streamLayout.core.poolWire 0) 50694) ([.X 838] : Program) hX ⟨false,s⟩
      (fun k n => portSuffixE_inplace read rows address C hr n _ (hscr k)) m]
  rw [← r4]
  simp only [RecordShift.pad, Arith.padding, List.append_assoc]

/-- Any record-independent result of the frontier row transfers to the merged-corner row. -/
theorem portRowE_transport (a : Nat) (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (hQ : ShorECDLP.order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (s : BasisState) (hs : liveReady s) (t : ECDSAAdd.State)
    (href : ∀ m, ECDSAAdd.run ((specialize (normalizeW (portRowCode3 probeRows)) a).instantiate
      (readConstant coeffs Q)) m ⟨false,s⟩ = t) (m : List Bool) :
    ECDSAAdd.run ((specialize (normalizeW (portRowCodeE probeRows)) a).instantiate (readConstant coeffs Q)) m ⟨false,s⟩ = t := by
  rw [specialize_normalize_run]
  have href' : ∀ m, ECDSAAdd.run ((specialize (portRowCode3 probeRows) a).instantiate (readConstant coeffs Q))
      m ⟨false,s⟩ = t := fun m => by rw [← specialize_normalize_run]; exact href m
  let C := Single.Physical.tablePoint coeffs Q a
  have hC : C ≠ 0 := hn _
  have hord : ShorECDLP.order • C = 0 := Single.Physical.tablePoint_order coeffs Q hQ a
  obtain ⟨P,hP⟩ := hs.1.2
  have work : ECDSAAdd.regValue streamLayout.work s = 0 :=
    (regValue_zero _ _).mpr (fun w hw => hs.2.1 w (List.mem_append_left _ hw))
  have h838 : (838 : Wire) ∉ streamLayout.work := by
    intro hm; have h := streamWork_lower _ hm; norm_num at h
  have pool : ECDSAAdd.regValue streamLayout.work (flipInfinity s) = 0 :=
    (reg_update_outside _ _ _ _ h838).trans work
  have clean (w : Wire) (hw : w ∈ streamLayout.inPlaceFlags ++ streamLayout.dialogPool) :
      flipInfinity s w = false := (regValue_zero _ _).mp pool w (one_boundary_work_subset streamLayout hw)
  have initial : PointDialogBoundary streamLayout (Bridge.toB P) true (fun _=>false) (flipInfinity s) := by
    refine ⟨flipInfinity_holds s (Bridge.toB P) (StreamPoint.of_coordinates s P hs.1.1.1.1 hP),?_,?_,?_⟩
    · simpa [streamLayout_control,flipInfinity,ECDSAAdd.writeBit] using hs.1.1.1.2
    · intro w hw; exact clean w (by simp [hw])
    · exact (regValue_zero _ _).mpr (fun w hw => clean w (by simp [hw]))
  cases he : Bridge.toB C with
  | zero =>
    have hzero : C = 0 := congrArg ECDSAAdd.ShorPort.toA he
    exact (hC hzero).elim
  | @some cx cy hc =>
    have ce : C = toA (.some hc) := congrArg toA he
    have hr : RowReads (readConstant coeffs Q) (probeRows a) (.some hc) :=
      readConstant_rowReads coeffs Q _ _ ce
    have ho : ShorECDLP.order • (.some hc : Point) = 0 := by rw [← he]; exact hord
    have hp2 := torsion_unit_remainder_ne_zero (.some hc) ShorECDLP.order 2
      (WeierstrassCurve.Affine.Point.some_ne_zero hc) ho (by norm_num [ShorECDLP.order])
    have hp3 := torsion_unit_remainder_ne_zero (.some hc) ShorECDLP.order 3
      (WeierstrassCurve.Affine.Point.some_ne_zero hc) ho (by norm_num [ShorECDLP.order])
    have hd : (.some hc : Point)+.some hc ≠ 0 := by simpa only [two_nsmul] using hp2
    have ht : (.some hc : Point)+.some hc+.some hc ≠ 0 := by
      simpa only [show (3 : Nat) = 2+1 from rfl,succ_nsmul,two_nsmul] using hp3
    have en := enables_true hc hd ht
    have hdo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0 := by rw [nsmul_add,ho,zero_add]
    exact portRowE_of_3 (readConstant coeffs Q) probeRows a (Bridge.toB P) hc hr en.1 en.2 hd hdo s initial t href' m

end
end ShorECDLP.Entrant.WEX

/-! ## Ledgers of the merged-corner row -/

namespace ShorECDLP.Entrant.WEX
open ShorECDLP.Challenge ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Secp256k1 ECDSAAdd.ShorPort
open ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Arithmetic.CompressedPointDialog
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] Arith.padding

def sfxZ0 : WCode 32768 := wLiteral (zeroFlag streamLayout.point.finite streamLayout.control streamLayout.genericSelect) ++
  wLiteral ([.CX streamLayout.control streamLayout.core.equalX]) ++
  wLiteral ([.CX streamLayout.control streamLayout.core.double])
def sfxPadE : WCode 32768 := wLiteral (Arith.padding (streamLayout.core.poolWire 0) 50694)
def sfxPadD : WCode 32768 := wLiteral (Arith.padding (streamLayout.core.poolWire 0) 51716)

theorem suffixE_split (rows : Nat → Fin 32768) :
    portSuffixCodeE rows = sfxL rows ++ (scrECorners rows ++ (sfxF ++ (scrDMiddle ++ (sfxL rows ++ (sfxZ0 ++ sfxPadE))))) ∧
    portSuffixCodeD rows = sfxL rows ++ (scrDCorners rows ++ (sfxF ++ (scrDMiddle ++ (sfxL rows ++ (sfxZ0 ++ sfxPadD))))) := by
  constructor
  · simp only [portSuffixCodeE, sfxL, sfxF, sfxZ0, sfxPadE, List.append_assoc]
  · simp only [portSuffixCodeD, sfxL, sfxF, sfxZ0, sfxPadD, List.append_assoc]

theorem cornersE_split (rows : Nat → Fin 32768) :
    scrECorners rows = wLiteral scrNegE ++ (wLiteral scrNegP ++ (wLiteral scrNegE ++ (wLiteral scrSw1 ++
      (sfxCC ++ (wLiteral scrSw1 ++ (wLiteral scrW1 ++ ([.lookup (some streamLayout.doubleSelect) (scrCPorts rows)] ++
      (wLiteral scrW2 ++ wLiteral scrNegP)))))))) := by
  simp only [scrECorners, sfxCC, List.append_assoc]; rfl

theorem cornersD_split (rows : Nat → Fin 32768) :
    scrDCorners rows = wLiteral scrNegP ++ (wLiteral scrSw1 ++ (sfxCC ++ (wLiteral scrSw1 ++ (wLiteral scrSw2 ++
      ([.lookup (some streamLayout.doubleSelect) (scrCPorts rows)] ++ (wLiteral scrSw2 ++ (wLiteral scrSw3 ++
      ([.lookup (some streamLayout.core.equalNegY) (scrNPorts rows)] ++ wLiteral scrSw3)))))))) := by
  simp only [scrDCorners, sfxCC, scrNegP, scrSw1, scrSw2, scrSw3, List.append_assoc]; rfl

theorem suffixE_member (rows : Nat → Fin 32768) (i : WInstr 32768) (h : i ∈ portSuffixCodeE rows) :
    i = WInstr.literal scrNegE ∨ i = WInstr.literal scrW1 ∨ i = WInstr.literal scrW2 ∨
    i = WInstr.literal (Arith.padding (streamLayout.core.poolWire 0) 50694) ∨ i ∈ portSuffixCodeD rows := by
  have hs := suffixE_split rows
  rw [hs.1, cornersE_split] at h
  rw [hs.2, cornersD_split]
  simp only [List.mem_append, wLiteral, sfxPadE, sfxPadD, List.mem_singleton, List.mem_cons, List.not_mem_nil,
    or_false] at h ⊢
  tauto

theorem flag_literal_facts (p : ECDSAAdd.Program)
    (hw : ∀ q ∈ ECDSAAdd.wires p, q ∈ streamLayout.inPlaceFlags) (hp : GatePhysical p) :
    ECDSAAdd.wires p ⊆ streamLayout.dialogUsedWires.toFinset ∧ GatePhysical p ∧
      ECDSAAdd.wires p ⊆ sourceSupport.toFinset := by
  refine ⟨?_, hp, ?_⟩
  · intro q hq
    exact List.mem_toFinset.mpr (by simp [dialogUsedWires, hw q hq])
  · intro q hq
    exact List.mem_toFinset.mpr (streamFlagsPoint_source (List.mem_append_left _ (hw q hq)))

theorem cx_flags_physical (l : List (Wire × Wire)) (h : ∀ e ∈ l, e.1 ≠ e.2) :
    GatePhysical (l.map fun e => Instr.CX e.1 e.2) := by
  intro i hi
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hi
  simpa [ECDSAAdd.RecordedQuantum.PhysicalInstr] using h e he

theorem newLiteral_facts :
    (ECDSAAdd.wires scrNegE ⊆ streamLayout.dialogUsedWires.toFinset ∧ GatePhysical scrNegE ∧
      ECDSAAdd.wires scrNegE ⊆ sourceSupport.toFinset) ∧
    (ECDSAAdd.wires scrW1 ⊆ streamLayout.dialogUsedWires.toFinset ∧ GatePhysical scrW1 ∧
      ECDSAAdd.wires scrW1 ⊆ sourceSupport.toFinset) ∧
    (ECDSAAdd.wires scrW2 ⊆ streamLayout.dialogUsedWires.toFinset ∧ GatePhysical scrW2 ∧
      ECDSAAdd.wires scrW2 ⊆ sourceSupport.toFinset) := by
  have d := flags_distinct streamLayout streamLayout_nodup
  refine ⟨flag_literal_facts _ ?_ ?_, flag_literal_facts _ ?_ ?_, flag_literal_facts _ ?_ ?_⟩
  · intro q hq; simp [scrNegE, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hq; rcases hq with rfl | rfl <;> simp [inPlaceFlags]
  · exact cx_flags_physical [(streamLayout.genericSelect, streamLayout.core.equalNegY)] (by simpa using d.2.2.2.1)
  · intro q hq; simp [scrW1, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [inPlaceFlags]
  · exact cx_flags_physical [(streamLayout.infinitySelect, streamLayout.doubleSelect),
      (streamLayout.genericSelect, streamLayout.doubleSelect), (streamLayout.core.equalNegY, streamLayout.doubleSelect)]
      (by simp [d.1, d.2.1, d.2.2.1])
  · intro q hq; simp [scrW2, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [inPlaceFlags]
  · exact cx_flags_physical [(streamLayout.core.equalNegY, streamLayout.doubleSelect),
      (streamLayout.genericSelect, streamLayout.doubleSelect), (streamLayout.infinitySelect, streamLayout.doubleSelect)]
      (by simp [d.1, d.2.1, d.2.2.1])

theorem padE_facts :
    ECDSAAdd.wires (Arith.padding (streamLayout.core.poolWire 0) 50694) ⊆ streamLayout.dialogUsedWires.toFinset ∧
      GatePhysical (Arith.padding (streamLayout.core.poolWire 0) 50694) ∧
      ECDSAAdd.wires (Arith.padding (streamLayout.core.poolWire 0) 50694) ⊆ sourceSupport.toFinset := by
  have hq (q : Wire) (h : q ∈ ECDSAAdd.wires (Arith.padding (streamLayout.core.poolWire 0) 50694)) :
      q = streamLayout.core.poolWire 0 := by
    simpa only [Finset.mem_singleton] using Arith.padding_support _ _ h
  have hpool : streamLayout.core.poolWire 0 ∈ streamLayout.dialogPool :=
    ECDSAAdd.Frontier.Square5Placement.pool_member streamLayout streamLayout_widths 0 (by decide)
  refine ⟨?_, Arith.padding_physical _ _, ?_⟩
  · intro q h
    rw [hq q h]
    exact List.mem_toFinset.mpr (List.mem_append_right _ hpool)
  · intro q h
    rw [hq q h]
    apply List.mem_toFinset.mpr
    apply (sourceSupport_mem _).mpr
    right; decide +kernel

theorem lit_facts_placed (p : ECDSAAdd.Program)
    (h : ECDSAAdd.wires p ⊆ streamLayout.dialogUsedWires.toFinset) :
    PlacedPair windowBits windowPaths windowRoot (WInstr.literal (n := 32768) p) := by
  intro w hw hq
  exact window_reserved_outside_used w hw (List.mem_toFinset.mp (h hq))

theorem wlit_counts (p : ECDSAAdd.Program) :
    literalToffolis (wLiteral (n := 32768) p) = ECDSAAdd.toffoliCount p ∧
    literalRecords (wLiteral (n := 32768) p) = ECDSAAdd.measurementCount p ∧
    traversals (wLiteral (n := 32768) p) = 0 ∧
    literalSlotSum (wLiteral (n := 32768) p) = ECDSAAdd.Challenge.gateSlots p ∧
    portTotal (wLiteral (n := 32768) p) = 0 ∧
    literalToffolis (normalizeW (wLiteral (n := 32768) p)) =
      ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram p) := by
  refine ⟨?_, ?_, rfl, ?_, rfl, ?_⟩ <;> simp [wLiteral, literalToffolis, literalRecords, literalSlotSum,
    normalizeW, normalizeWInstr]

theorem lookup_counts (c : Option Wire) (ports : List (LookupPort 32768)) :
    literalToffolis ([.lookup c ports] : WCode 32768) = 0 ∧
    literalRecords ([.lookup c ports] : WCode 32768) = 0 ∧
    traversals ([.lookup c ports] : WCode 32768) = 1 ∧
    literalSlotSum ([.lookup c ports] : WCode 32768) = 0 ∧
    portTotal ([.lookup c ports] : WCode 32768) = ports.length ∧
    literalToffolis (normalizeW ([.lookup c ports] : WCode 32768)) = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp [portTotal]

theorem norm_zero (p : ECDSAAdd.Program) (h : ECDSAAdd.toffoliCount p = 0) :
    ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram p) = 0 :=
  Nat.le_zero.mp (h ▸ ECDSAAdd.Baselines.normalize_toffoli p)

theorem cornersE_counts (rows : Nat → Fin 32768) :
    literalToffolis (scrECorners rows) = literalToffolis (scrDCorners rows) + 1022 ∧
    literalRecords (scrECorners rows) = literalRecords (scrDCorners rows) + 1022 ∧
    traversals (scrECorners rows) + 1 = traversals (scrDCorners rows) ∧
    literalSlotSum (scrECorners rows) + 4 =
      literalSlotSum (scrDCorners rows) + ECDSAAdd.Challenge.gateSlots scrNegP + 8 ∧
    portTotal (scrECorners rows) + 513 = portTotal (scrDCorners rows) ∧
    literalToffolis (normalizeW (scrECorners rows)) ≤ literalToffolis (normalizeW (scrDCorners rows)) + 1022 := by
  have hn := negH_counts streamLayout streamLayout_widths
  change ECDSAAdd.toffoliCount scrNegP = 1022 ∧ ECDSAAdd.measurementCount scrNegP = 1022 at hn
  have hx : streamLayout.point.x.length = 256 := streamLayout_widths.inputX
  have hy : streamLayout.point.y.length = 256 := streamLayout_widths.inputY
  have hcl : (scrCPorts rows).length = 513 := by simp [scrCPorts, hx, hy]
  have hnl : (scrNPorts rows).length = 513 := by simp [scrNPorts, hx, hy]
  have hdw : scrDWires.length = 513 := by simp [scrDWires, scrShortWires_length, scrDExtraWires_length]
  have hdt : scrDTargets.length = 513 := by simp [scrDTargets, hx, hy]
  have hcc : ECDSAAdd.toffoliCount (ccxList streamLayout.core.equalNegY scrDWires scrDTargets) = 513 := by
    rw [ccxList_toffoli, hdw, hdt]; rfl
  have hcs : ECDSAAdd.Challenge.gateSlots (ccxList streamLayout.core.equalNegY scrDWires scrDTargets) = 513 := by
    rw [ccxList_slots, hdw, hdt]; rfl
  have hcr := ccxList_records streamLayout.core.equalNegY scrDWires scrDTargets
  have nP := ECDSAAdd.Baselines.normalize_toffoli scrNegP
  have nC := ECDSAAdd.Baselines.normalize_toffoli (ccxList streamLayout.core.equalNegY scrDWires scrDTargets)
  have tE : ECDSAAdd.toffoliCount scrNegE = 0 := rfl
  have tS1 : ECDSAAdd.toffoliCount scrSw1 = 0 := rfl
  have tS2 : ECDSAAdd.toffoliCount scrSw2 = 0 := rfl
  have tS3 : ECDSAAdd.toffoliCount scrSw3 = 0 := rfl
  have tW1 : ECDSAAdd.toffoliCount scrW1 = 0 := rfl
  have tW2 : ECDSAAdd.toffoliCount scrW2 = 0 := rfl
  have mE : ECDSAAdd.measurementCount scrNegE = 0 := rfl
  have mS1 : ECDSAAdd.measurementCount scrSw1 = 0 := rfl
  have mS2 : ECDSAAdd.measurementCount scrSw2 = 0 := rfl
  have mS3 : ECDSAAdd.measurementCount scrSw3 = 0 := rfl
  have mW1 : ECDSAAdd.measurementCount scrW1 = 0 := rfl
  have mW2 : ECDSAAdd.measurementCount scrW2 = 0 := rfl
  have gE : ECDSAAdd.Challenge.gateSlots scrNegE = 1 := rfl
  have gS1 : ECDSAAdd.Challenge.gateSlots scrSw1 = 1 := rfl
  have gS2 : ECDSAAdd.Challenge.gateSlots scrSw2 = 1 := rfl
  have gS3 : ECDSAAdd.Challenge.gateSlots scrSw3 = 1 := rfl
  have gW1 : ECDSAAdd.Challenge.gateSlots scrW1 = 3 := rfl
  have gW2 : ECDSAAdd.Challenge.gateSlots scrW2 = 3 := rfl
  have cc := wlit_counts (ccxList streamLayout.core.equalNegY scrDWires scrDTargets)
  rw [cornersE_split, cornersD_split]
  simp only [literalToffolis_append, literalRecords_append, traversals_append, literalSlotSum_append',
    portTotal_append', portLit_append, (wlit_counts _).1, (wlit_counts _).2.1, (wlit_counts _).2.2.1,
    (wlit_counts _).2.2.2.1, (wlit_counts _).2.2.2.2.1, (wlit_counts _).2.2.2.2.2,
    (lookup_counts _ _).1, (lookup_counts _ _).2.1, (lookup_counts _ _).2.2.1, (lookup_counts _ _).2.2.2.1,
    (lookup_counts _ _).2.2.2.2.1, (lookup_counts _ _).2.2.2.2.2, sfxCC,
    norm_zero _ tE, norm_zero _ tS1, norm_zero _ tS2, norm_zero _ tS3, norm_zero _ tW1, norm_zero _ tW2,
    tE, tS1, tS2, tS3, tW1, tW2, mE, mS1, mS2, mS3, mW1, mW2, gE, gS1, gS2, gS3, gW1, gW2,
    hn.1, hn.2, hcc, hcs, hcr, hcl, hnl]
  exact ⟨True.intro, True.intro, True.intro, by omega, True.intro, by omega⟩

theorem pad_counts_E :
    literalToffolis sfxPadE = 0 ∧ literalRecords sfxPadE = 50694 ∧ traversals sfxPadE = 0 ∧
    literalSlotSum sfxPadE = 50694 ∧ portTotal sfxPadE = 0 ∧ literalToffolis (normalizeW sfxPadE) = 0 := by
  have w := wlit_counts (Arith.padding (streamLayout.core.poolWire 0) 50694)
  have pc := Arith.padding_counts (streamLayout.core.poolWire 0) 50694
  have ps := Arith.padding_slots (streamLayout.core.poolWire 0) 50694
  unfold sfxPadE
  rw [w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2, pc.1, pc.2, ps, norm_zero _ pc.1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pad_counts_D :
    literalToffolis sfxPadD = 0 ∧ literalRecords sfxPadD = 51716 ∧ traversals sfxPadD = 0 ∧
    literalSlotSum sfxPadD = 51716 ∧ portTotal sfxPadD = 0 ∧ literalToffolis (normalizeW sfxPadD) = 0 := by
  have w := wlit_counts (Arith.padding (streamLayout.core.poolWire 0) 51716)
  have pc := Arith.padding_counts (streamLayout.core.poolWire 0) 51716
  have ps := Arith.padding_slots (streamLayout.core.poolWire 0) 51716
  unfold sfxPadD
  rw [w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2, pc.1, pc.2, ps, norm_zero _ pc.1]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

attribute [local irreducible] sfxPadE sfxPadD

theorem suffixE_counts (rows : Nat → Fin 32768) :
    literalToffolis (portSuffixCodeE rows) = literalToffolis (portSuffixCodeD rows) + 1022 ∧
    literalRecords (portSuffixCodeE rows) = literalRecords (portSuffixCodeD rows) ∧
    traversals (portSuffixCodeE rows) + 1 = traversals (portSuffixCodeD rows) ∧
    literalSlotSum (portSuffixCodeE rows) + 1026 =
      literalSlotSum (portSuffixCodeD rows) + ECDSAAdd.Challenge.gateSlots scrNegP + 8 ∧
    portTotal (portSuffixCodeE rows) + 513 = portTotal (portSuffixCodeD rows) ∧
    literalToffolis (normalizeW (portSuffixCodeE rows)) ≤ literalToffolis (normalizeW (portSuffixCodeD rows)) + 1022 := by
  have c := cornersE_counts rows
  have e := pad_counts_E
  have d := pad_counts_D
  have hs := suffixE_split rows
  rw [hs.1, hs.2]
  simp only [literalToffolis_append, literalRecords_append, traversals_append, literalSlotSum_append',
    portTotal_append', portLit_append, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2,
    d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩







theorem portE_nat_sub (a b : Nat) (h : a + 1 = b) (hb : b = 16) : a = 15 := by omega




theorem portE_records_arith (a b k : Nat) (ha : a = 1556899) (hb : b = 15) (l : Nat) (hl : l = k) :
    a + b * (2 ^ l - 1) = 1556899 + 15 * (2 ^ k - 1) := by
  subst ha hb hl
  rfl

theorem portE_records15 (a b l : Nat) (ha : a = 1556899) (hb : b = 15) (hl : l = 15) :
    a + b * (2 ^ l - 1) = 2048404 := by
  subst ha hb hl
  rfl





theorem portE_nat_count (a b b' t : Nat) (h : a + b + 16 * t ≤ 2164414 + 16 * t) (hb : b' ≤ b + 1022) :
    a + b' + 15 * t ≤ 2165436 + 15 * t := by omega





/-! ### The merged corners on top of the measured-clear entry prefix -/

def portFinite5 (rows : Nat → Fin 32768) : WCode 32768 :=
  portPrefixCode4 rows ++ wGeneric streamLayout rows ++ portSuffixCodeE rows

def portRowCode5 (rows : Nat → Fin 32768) : WCode 32768 :=
  wLiteral ([.X 838]) ++ portFinite5 rows ++ wLiteral ([.X 838])

theorem portRow5_run_eq (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (address : Nat)
    (s : BasisState) (hr : s windowRoot = true) (m : List Bool) :
    ECDSAAdd.run ((specialize (portRowCode5 rows) address).instantiate read) m ⟨false,s⟩ =
      ECDSAAdd.run ((specialize (portRowCodeE rows) address).instantiate read) m ⟨false,s⟩ := by
  let P' := (specialize (portPrefixCode4 rows) address).instantiate read
  let P := (specialize (portPrefixCode rows) address).instantiate read
  let R := (specialize (wGeneric streamLayout rows) address).instantiate read ++
    (specialize (portSuffixCodeE rows) address).instantiate read ++ ([.X 838] : ECDSAAdd.Program)
  have e1 : (specialize (portRowCode5 rows) address).instantiate read = ([.X 838] : ECDSAAdd.Program) ++ P' ++ R := by
    simp only [portRowCode5, portFinite5, specialize_append, specialize_literal, Tmpl.instantiate_append,
      Tmpl.instantiate_lit, P', R, List.append_assoc]
  have e2 : (specialize (portRowCodeE rows) address).instantiate read = ([.X 838] : ECDSAAdd.Program) ++ P ++ R := by
    simp only [portRowCodeE, portFiniteE, specialize_append, specialize_literal, Tmpl.instantiate_append,
      Tmpl.instantiate_lit, P, R, List.append_assoc]
  rw [e1, e2]
  apply portSuffix_middle _ _ _ _ (portPrefix4_records read rows address) ⟨false,s⟩
  intro k n
  rw [flip_run]
  apply portPrefix4_eq3 read rows address n
  change flipInfinity s windowRoot = true
  simpa [flipInfinity, ECDSAAdd.writeBit, Function.update, windowRoot] using hr

/-- Any record-independent result of the promoted row transfers to the merged-corner row. -/
theorem portRow5_transport (a : Nat) (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (hQ : ShorECDLP.order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (s : BasisState) (hs : liveReady s) (t : ECDSAAdd.State)
    (href : ∀ m, ECDSAAdd.run ((specialize (normalizeW (portRowCode4 probeRows)) a).instantiate
      (readConstant coeffs Q)) m ⟨false,s⟩ = t) (m : List Bool) :
    ECDSAAdd.run ((specialize (normalizeW (portRowCode5 probeRows)) a).instantiate (readConstant coeffs Q)) m ⟨false,s⟩ = t := by
  rw [specialize_normalize_run, portRow5_run_eq _ _ _ s hs.2.2 m, ← specialize_normalize_run]
  apply portRowE_transport a coeffs Q hQ hn s hs t _ m
  intro m'
  rw [specialize_normalize_run, ← portRow4_run_eq _ _ _ s hs.2.2 m', ← specialize_normalize_run]
  exact href m'

theorem portRow5_shape (rows : Nat → Fin 32768) :
    let H : WCode 32768 := portPrefixCode4 rows ++ wGeneric streamLayout rows
    let X : WCode 32768 := wLiteral ([.X 838])
    portRowCode5 rows = X ++ (H ++ portSuffixCodeE rows) ++ X ∧
    portRowCode4 rows = X ++ (H ++ portSuffixCodeD rows) ++ X := by
  dsimp only
  constructor
  · simp only [portRowCode5, portFinite5]
  · simp only [portRowCode4, portFinite4]

theorem portRow5_member (rows : Nat → Fin 32768) (i : WInstr 32768) (hi : i ∈ portRowCode5 rows) :
    i = WInstr.literal scrNegE ∨ i = WInstr.literal scrW1 ∨ i = WInstr.literal scrW2 ∨
    i = WInstr.literal (Arith.padding (streamLayout.core.poolWire 0) 50694) ∨ i ∈ portRowCode4 rows := by
  have hs := portRow5_shape rows
  dsimp only at hs
  rw [hs.1] at hi
  rw [hs.2]
  simp only [List.mem_append] at hi ⊢
  rcases hi with (hi | (hi | hi)) | hi
  · tauto
  · tauto
  · rcases suffixE_member rows i hi with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · tauto
  · tauto

theorem portRow5_measures (rows : Nat → Fin 32768) :
    literalToffolis (portRowCode5 rows) = literalToffolis (portRowCode4 rows) + 1022 ∧
    literalRecords (portRowCode5 rows) = literalRecords (portRowCode4 rows) ∧
    traversals (portRowCode5 rows) + 1 = traversals (portRowCode4 rows) ∧
    literalSlotSum (portRowCode5 rows) + 1026 =
      literalSlotSum (portRowCode4 rows) + ECDSAAdd.Challenge.gateSlots scrNegP + 8 ∧
    portTotal (portRowCode5 rows) + 513 = portTotal (portRowCode4 rows) ∧
    literalToffolis (normalizeW (portRowCode5 rows)) ≤ literalToffolis (normalizeW (portRowCode4 rows)) + 1022 := by
  have hs := portRow5_shape rows
  dsimp only at hs
  rw [hs.1, hs.2]
  have c := suffixE_counts rows
  simp only [literalToffolis_append, literalRecords_append, traversals_append, literalSlotSum_append',
    portTotal_append', portLit_append]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem portRow5_placed :
    ∀ i ∈ portRowCode5 probeRows, PlacedPair windowBits windowPaths windowRoot i := by
  intro i hi
  have f := newLiteral_facts
  rcases portRow5_member probeRows i hi with rfl | rfl | rfl | rfl | h
  · exact lit_facts_placed _ f.1.1
  · exact lit_facts_placed _ f.2.1.1
  · exact lit_facts_placed _ f.2.2.1
  · exact lit_facts_placed _ padE_facts.1
  · exact portRow4_placed probeRows i h

theorem portRow5_physical : ∀ p, WInstr.literal p ∈ portRowCode5 probeRows → GatePhysical p := by
  intro p hp
  have f := newLiteral_facts
  rcases portRow5_member probeRows _ hp with he | he | he | he | h
  · cases he; exact f.1.2.1
  · cases he; exact f.2.1.2.1
  · cases he; exact f.2.2.2.1
  · cases he; exact padE_facts.2.1
  · exact portRow4_physical p h

theorem portRow5_literal_source (p : ECDSAAdd.Program) (hp : WInstr.literal p ∈ portRowCode5 probeRows) :
    ECDSAAdd.wires p ⊆ sourceSupport.toFinset := by
  have f := newLiteral_facts
  rcases portRow5_member probeRows _ hp with he | he | he | he | h
  · cases he; exact f.1.2.2
  · cases he; exact f.2.1.2.2
  · cases he; exact f.2.2.2.2
  · cases he; exact padE_facts.2.2
  · exact portRow4_literal_source p h

theorem portRow5_traversals' : traversals (portRowCode5 probeRows) = 15 :=
  portE_nat_sub _ _ (portRow5_measures probeRows).2.2.1 portRow4_traversals'


theorem portRow5_literalRecords : literalRecords (portRowCode5 probeRows) = 1556899 :=
  (portRow5_measures probeRows).2.1.trans portRow4_literalRecords


theorem portRow5_sourceLookupOK : (normalizeW (portRowCode5 probeRows)).all sourceLookupOK = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  cases i with
  | literal p => rfl
  | lookup c ports =>
    rcases portRow5_member probeRows _ hi with he | he | he | he | h
    · cases he
    · cases he
    · cases he
    · cases he
    · exact List.all_eq_true.mp portRow4_sourceLookupOK _ (List.mem_map.mpr ⟨_, h, rfl⟩)

theorem portRow5_literal_slots_bound : literalSlotSum (portRowCode5 probeRows) ≤ 50021565 := by
  have h := (portRow5_measures probeRows).2.2.2.1
  have h4 := portRow4_literal_slots_bound
  have hn := negate_slots_bound streamLayout.core.equalNegY
  change ECDSAAdd.Challenge.gateSlots scrNegP ≤ 20000 at hn
  omega

theorem portRow5_portTotal : portTotal (portRowCode5 probeRows) ≤ 20000 := by
  have h := (portRow5_measures probeRows).2.2.2.2.1
  have h4 := portRow4_portTotal
  omega

theorem portRow5_count_upper (k : Nat) :
    2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram windowSignProgram) +
      literalToffolis (normalizeW (portRowCode5 probeRows)) + 15 * (2^k-1) ≤
      2165436 + 15 * (2^k-1) :=
  portE_nat_count _ _ _ _ (portRow4_count_upper k) (portRow5_measures probeRows).2.2.2.2.2

theorem portRow5_width_placed (k : Nat) (hk : k ≤ 15) :
    ∀ i ∈ portRowCode5 probeRows, PlacedPair (widthBits k) windowPaths windowRoot i := by
  intro i hi
  have hp := portRow5_placed i hi
  cases i with
  | literal p =>
    intro w hw
    exact hp w ((List.Sublist.cons₂ windowRoot (width_sublist k hk)).subset hw)
  | lookup c ports =>
    refine ⟨(List.Sublist.cons₂ _ (width_sublist k hk)).nodup hp.1, hp.2.1, hp.2.2.1, ?_⟩
    apply List.disjoint_left.mpr
    intro w hw ht
    exact List.disjoint_left.mp hp.2.2.2
      ((List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (width_sublist k hk))).subset hw) ht


end
end ShorECDLP.Entrant.WEX

end

-- Entrant/TrimmedSign.lean
section

namespace ShorECDLP.Entrant.WEX.TrimmedSign
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def layout : NegLayout := negateYLayout streamLayout
def control : Wire := streamLayout.core.generic
def carryPrefix : Program :=
  [.CCX 580 14371 14115, .CCX 581 14115 14116,
   .CCX 582 14116 14117, .CCX 583 14117 14118]
def cleanWires : List Wire := [14371, 14115, 14116, 14117]
def add : Program := (layout.add control (ECDSAAdd.p + 1)).drop 4
def reflection : Program := layout.complement control ++ add

theorem add_split : layout.add control (ECDSAAdd.p + 1) = carryPrefix ++ add := by
  have h : (layout.add control (ECDSAAdd.p + 1)).take 4 = carryPrefix := by
    decide +kernel
  simpa only [h, add] using (List.take_append_drop 4 (layout.add control (ECDSAAdd.p + 1))).symm

theorem carryPrefix_run (st : State) (m : List Bool)
    (hc : ∀ w ∈ cleanWires, st.basis w = false) : run carryPrefix m st = st := by
  have h0 := hc 14371 (by simp [cleanWires])
  have h1 := hc 14115 (by simp [cleanWires])
  have h2 := hc 14116 (by simp [cleanWires])
  have h3 := hc 14117 (by simp [cleanWires])
  have skip (a b t : Wire) (tail : Program) (hb : st.basis b = false) :
      run (.CCX a b t :: tail) m st = run tail m st := by
    simp only [run, hb, Bool.and_false, Bool.xor_false, writeBit, Function.update_eq_self]
  unfold carryPrefix
  rw [skip _ _ _ _ h0, skip _ _ _ _ h1, skip _ _ _ _ h2, skip _ _ _ _ h3]
  rfl

theorem reflection_run (st : State) (m : List Bool)
    (hc : ∀ w ∈ cleanWires, st.basis w = false) :
    run reflection m st = run (layout.reflection control (ECDSAAdd.p + 1)) m st := by
  have away : ∀ w ∈ cleanWires, w ∉ ECDSAAdd.wires (layout.complement control) := by
    decide +kernel
  have clean (records : List Bool) :
      ∀ w ∈ cleanWires, (run (layout.complement control) records st).basis w = false := by
    intro w hw
    rw [run_preserves_outside _ _ _ _ (away w hw), hc w hw]
  simp only [reflection, CompactRecoveryNegateLayout.reflection, add_split, run_append]
  rw [carryPrefix_run _ _ (clean _)]
  simp only [carryPrefix, measurementCount, List.drop_zero]

theorem reflection_subset : reflection ⊆ layout.reflection control (ECDSAAdd.p + 1) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact List.mem_append_left _ hi
  · exact List.mem_append_right _ (List.mem_of_mem_drop hi)

theorem reflection_counts : toffoliCount reflection = 251 ∧ measurementCount reflection = 255 := by
  have width := negateYLayout_widths streamLayout streamLayout_widths
  have length : layout.word.length = 256 := width.1
  have old := layout.reflection_counts control (ECDSAAdd.p + 1) width.2 (by omega)
  have ht := congrArg toffoliCount add_split
  have hm := congrArg measurementCount add_split
  have hct : toffoliCount carryPrefix = 4 := rfl
  have hcm : measurementCount carryPrefix = 0 := rfl
  simp only [toffoliCount_append, measurementCount_append, hct, hcm] at ht hm
  simp only [length] at old
  simp only [CompactRecoveryNegateLayout.reflection, toffoliCount_append,
    measurementCount_append] at old
  simp only [reflection, toffoliCount_append, measurementCount_append]
  omega

theorem reflection_physical : GatePhysical reflection := by
  have old := layout.reflection_physical control (ECDSAAdd.p + 1)
    (negateYLayout_nodup_generic streamLayout streamLayout_widths streamLayout_nodup)
  exact fun i hi => old i (reflection_subset hi)

theorem reflection_wires : ECDSAAdd.wires reflection ⊆
    ECDSAAdd.wires (layout.reflection control (ECDSAAdd.p + 1)) := by
  have hw := congrArg ECDSAAdd.wires add_split
  simp only [ECDSAAdd.wires_append] at hw
  simp only [reflection, CompactRecoveryNegateLayout.reflection, ECDSAAdd.wires_append]
  rw [hw]
  exact Finset.union_subset_union (fun _ h => h) Finset.subset_union_right

theorem reflection_slots : ECDSAAdd.Challenge.gateSlots reflection ≤
    ECDSAAdd.Challenge.gateSlots (layout.reflection control (ECDSAAdd.p + 1)) := by
  have hs := congrArg ECDSAAdd.Challenge.gateSlots add_split
  simp only [ECDSAAdd.Challenge.gateSlots_append] at hs
  simp only [reflection, CompactRecoveryNegateLayout.reflection,
    ECDSAAdd.Challenge.gateSlots_append]
  omega

end
end ShorECDLP.Entrant.WEX.TrimmedSign

end

-- Entrant/MainB.lean
section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Rooted suffix

The output-half scratch word `scrD` is loaded and cleared under the window root instead of
unconditionally. On every reachable state the root is set, so the row computes the same map; the
rooted form lets the final clear become a measured clear. -/
namespace ShorECDLP.Entrant.WEX
open ShorECDLP.Challenge ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Secp256k1 ECDSAAdd.ShorPort
open ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Arithmetic.CompressedPointDialog
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

def sfxMidF (rows : Nat → Fin 32768) : WCode 32768 :=
  scrECorners rows ++ wLiteral (pointDialogGenericFlag streamLayout) ++ scrDMiddle

def sfxTailF : WCode 32768 :=
  wLiteral (zeroFlag streamLayout.point.finite streamLayout.control streamLayout.genericSelect) ++
  wLiteral ([.CX streamLayout.control streamLayout.core.equalX]) ++
  wLiteral ([.CX streamLayout.control streamLayout.core.double]) ++
  wLiteral (Arith.padding (streamLayout.core.poolWire 0) 50694)

def portSuffixCodeF (rows : Nat → Fin 32768) : WCode 32768 :=
  [.lookup (some windowRoot) (scrDPorts rows)] ++ sfxMidF rows ++
    [.lookup (some windowRoot) (scrDPorts rows)] ++ sfxTailF

def portFinite6 (rows : Nat → Fin 32768) : WCode 32768 :=
  portPrefixCode4 rows ++ wGeneric streamLayout rows ++ portSuffixCodeF rows

def portRowCode6 (rows : Nat → Fin 32768) : WCode 32768 :=
  wLiteral ([.X 838]) ++ portFinite6 rows ++ wLiteral ([.X 838])

/-- Common head of rows 5 and 6. -/
def row6Head (rows : Nat → Fin 32768) : WCode 32768 :=
  wLiteral ([.X 838]) ++ portPrefixCode4 rows ++ wGeneric streamLayout rows

theorem portRow6_shape (rows : Nat → Fin 32768) :
    portRowCode5 rows = row6Head rows ++ ([.lookup none (scrDPorts rows)] ++ (sfxMidF rows ++
      ([.lookup none (scrDPorts rows)] ++ (sfxTailF ++ wLiteral ([.X 838]))))) ∧
    portRowCode6 rows = row6Head rows ++ ([.lookup (some windowRoot) (scrDPorts rows)] ++ (sfxMidF rows ++
      ([.lookup (some windowRoot) (scrDPorts rows)] ++ (sfxTailF ++ wLiteral ([.X 838]))))) := by
  constructor
  · simp only [portRowCode5, portFinite5, portSuffixCodeE, row6Head, sfxMidF, sfxTailF, List.append_assoc]
  · simp only [portRowCode6, portFinite6, portSuffixCodeF, row6Head, sfxMidF, sfxTailF, List.append_assoc]

theorem portRow6_member (rows : Nat → Fin 32768) (i : WInstr 32768) (hi : i ∈ portRowCode6 rows) :
    i ∈ portRowCode5 rows ∨ i = .lookup (some windowRoot) (scrDPorts rows) := by
  have hs := portRow6_shape rows
  rw [hs.2] at hi
  rw [hs.1]
  simp only [List.mem_append, List.mem_singleton] at hi ⊢
  tauto

theorem portRow6_none_mem (rows : Nat → Fin 32768) :
    WInstr.lookup none (scrDPorts rows) ∈ portRowCode5 rows := by
  rw [(portRow6_shape rows).1]
  simp

theorem portRow6_measures (rows : Nat → Fin 32768) :
    literalToffolis (portRowCode6 rows) = literalToffolis (portRowCode5 rows) ∧
    literalRecords (portRowCode6 rows) = literalRecords (portRowCode5 rows) ∧
    traversals (portRowCode6 rows) = traversals (portRowCode5 rows) ∧
    literalSlotSum (portRowCode6 rows) = literalSlotSum (portRowCode5 rows) ∧
    portTotal (portRowCode6 rows) = portTotal (portRowCode5 rows) ∧
    literalToffolis (normalizeW (portRowCode6 rows)) = literalToffolis (normalizeW (portRowCode5 rows)) := by
  have hs := portRow6_shape rows
  rw [hs.1, hs.2]
  simp only [literalToffolis_append, literalRecords_append, traversals_append, literalSlotSum_append',
    portTotal_append', normalizeW, List.map_append, List.map_cons, List.map_nil]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem portRow6_placed :
    ∀ i ∈ portRowCode6 probeRows, PlacedPair windowBits windowPaths windowRoot i := by
  intro i hi
  rcases portRow6_member probeRows i hi with h | rfl
  · exact portRow5_placed i h
  · have h0 := portRow5_placed _ (portRow6_none_mem probeRows)
    exact h0

theorem portRow6_physical : ∀ p, WInstr.literal p ∈ portRowCode6 probeRows → GatePhysical p := by
  intro p hp
  rcases portRow6_member probeRows _ hp with h | h
  · exact portRow5_physical p h
  · cases h

theorem portRow6_literal_source (p : ECDSAAdd.Program) (hp : WInstr.literal p ∈ portRowCode6 probeRows) :
    ECDSAAdd.wires p ⊆ sourceSupport.toFinset := by
  rcases portRow6_member probeRows _ hp with h | h
  · exact portRow5_literal_source p h
  · cases h

theorem portRow6_traversals' : traversals (portRowCode6 probeRows) = 15 :=
  (portRow6_measures probeRows).2.2.1.trans portRow5_traversals'

theorem portRow6_traversals : traversals (normalizeW (portRowCode6 probeRows)) = 15 := by
  rw [traversals_normalize]
  exact portRow6_traversals'

theorem portRow6_literalRecords : literalRecords (portRowCode6 probeRows) = 1556899 :=
  (portRow6_measures probeRows).2.1.trans portRow5_literalRecords

theorem portRow6_records : codeRecords windowBits windowPaths windowRoot
    (normalizeW (portRowCode6 probeRows)) = 2048404 := by
  have layouts := pair_layouts_of_placed windowBits windowPaths windowRoot _
    (by simp [windowBits,windowPaths]) (pair_placed_normalize _ _ _ _ portRow6_placed)
  rw [codeRecords_eq _ _ _ _ layouts,literalRecords_normalize,traversals_normalize]
  exact portE_records15 _ _ _ portRow6_literalRecords portRow6_traversals' (by simp [windowBits])

theorem windowRoot_oldWork : oldWork windowRoot := by decide

theorem portRow6_sourceLookupOK : (normalizeW (portRowCode6 probeRows)).all sourceLookupOK = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  cases i with
  | literal p => rfl
  | lookup c ports =>
    rcases portRow6_member probeRows _ hi with h | h
    · exact List.all_eq_true.mp portRow5_sourceLookupOK _ (List.mem_map.mpr ⟨_, h, rfl⟩)
    · cases h
      have h0 := List.all_eq_true.mp portRow5_sourceLookupOK _
        (List.mem_map.mpr ⟨_, portRow6_none_mem probeRows, rfl⟩)
      revert h0
      simp [normalizeWInstr, sourceLookupOK, windowRoot_oldWork]

theorem portRow6_literal_slots_bound : literalSlotSum (portRowCode6 probeRows) ≤ 50021565 := by
  have h := (portRow6_measures probeRows).2.2.2.1
  have h5 := portRow5_literal_slots_bound
  omega

theorem portRow6_portTotal : portTotal (portRowCode6 probeRows) ≤ 20000 := by
  have h := (portRow6_measures probeRows).2.2.2.2.1
  have h5 := portRow5_portTotal
  omega

theorem portRow6_count_upper (k : Nat) :
    2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram windowSignProgram) +
      literalToffolis (normalizeW (portRowCode6 probeRows)) + 15 * (2^k-1) ≤
      2165436 + 15 * (2^k-1) := by
  have h := (portRow6_measures probeRows).2.2.2.2.2
  have h5 := portRow5_count_upper k
  omega

theorem portRow6_width_placed (k : Nat) (hk : k ≤ 15) :
    ∀ i ∈ portRowCode6 probeRows, PlacedPair (widthBits k) windowPaths windowRoot i := by
  intro i hi
  rcases portRow6_member probeRows i hi with h | rfl
  · exact portRow5_width_placed k hk i h
  · have h0 := portRow5_width_placed k hk _ (portRow6_none_mem probeRows)
    exact h0

theorem portRow6_width_records (k : Nat) (hk : k ≤ 15) :
    codeRecords (widthBits k) windowPaths windowRoot (normalizeW (portRowCode6 probeRows)) =
      1556899 + 15 * (2 ^ k - 1) := by
  have layouts := pair_layouts_of_placed (widthBits k) windowPaths windowRoot _
    (by simpa [widthBits,windowPaths] using hk) (pair_placed_normalize _ _ _ _ (portRow6_width_placed k hk))
  rw [codeRecords_eq _ _ _ _ layouts,literalRecords_normalize,traversals_normalize]
  exact portE_records_arith _ _ _ portRow6_literalRecords portRow6_traversals' _ (by simp [widthBits])

/-- Placed code never changes its root wire. -/
theorem root_preserves {n} (read : ConstantBit n → Bool) (bits paths : List Wire) (root : Wire)
    (code : WCode n) (a : Nat) (hp : ∀ i ∈ code, PlacedPair bits paths root i)
    (st : ECDSAAdd.State) (hr : st.basis root = true) (m : List Bool) :
    (ECDSAAdd.run ((specialize code a).instantiate read) m st).basis root = true := by
  induction code generalizing st m with
  | nil => simpa [specialize, Tmpl.instantiate, ECDSAAdd.run] using hr
  | cons i code ih =>
    have ht := fun j hj => hp j (List.mem_cons_of_mem i hj)
    have hi := hp i (by simp)
    simp only [specialize,List.flatMap_cons,Tmpl.instantiate_append,ECDSAAdd.run_append]
    cases i with
    | literal p =>
      simp only [WInstr.specialize,Tmpl.instantiate_lit]
      apply ih ht
      rw [ECDSAAdd.run_preserves_outside p _ st root (hi root List.mem_cons_self)]
      exact hr
    | lookup control ps =>
      have hip := hi
      dsimp only [PlacedPair] at hip
      have hmemq : lookupRoot root control ∈ root :: lookupRoot root control :: bits ++ paths := by simp
      have hmemr : root ∈ root :: lookupRoot root control :: bits ++ paths := by simp
      have hqa : lookupRoot root control ∉ portTargets (ps.take 258) := by
        intro hm; rw [portTargets,List.map_take] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemq (List.take_subset _ _ hm)
      have hqb : lookupRoot root control ∉ portTargets (ps.drop 258) := by
        intro hm; rw [portTargets,List.map_drop] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemq (List.drop_subset _ _ hm)
      have hra : root ∉ portTargets (ps.take 258) := by
        intro hm; rw [portTargets,List.map_take] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemr (List.take_subset _ _ hm)
      have hrb : root ∉ portTargets (ps.drop 258) := by
        intro hm; rw [portTargets,List.map_drop] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemr (List.drop_subset _ _ hm)
      have hspec (m' : List Bool) := pairPort_specialize_run_control read control (ps.take 258) (ps.drop 258)
        a root m' st hip.2.1 hip.2.2.1 hqa hqb hra hr
      simp only [List.take_append_drop] at hspec
      rw [WInstr.specialize,hspec]
      apply ih ht
      change Paper2607_13816.tableXorState (portMask read (ps.drop 258) a) (st.basis (lookupRoot root control))
        (Paper2607_13816.tableXorState (portMask read (ps.take 258) a) (st.basis (lookupRoot root control)) st.basis) root = true
      have hm2 : root ∉ portMask read (ps.drop 258) a := fun h => hrb (Paper2607_13816.tableBitsMask_subset _ _ h)
      have hm1 : root ∉ portMask read (ps.take 258) a := fun h => hra (Paper2607_13816.tableBitsMask_subset _ _ h)
      rw [Paper2607_13816.tableXorState_outside _ _ _ _ hm2, Paper2607_13816.tableXorState_outside _ _ _ _ hm1]
      exact hr

theorem rooted_lookup_run (read : ConstantBit 32768 → Bool) (ports : List (LookupPort 32768)) (a : Nat)
    (hT : windowRoot ∉ portTargets ports) (m : List Bool) (st : ECDSAAdd.State)
    (hr : st.basis windowRoot = true) :
    ECDSAAdd.run ((specialize ([.lookup (some windowRoot) ports] : WCode 32768) a).instantiate read) m st =
      ECDSAAdd.run ((specialize ([.lookup none ports] : WCode 32768) a).instantiate read) m st := by
  rw [scr_lookup_some_inst, scr_lookup_inst]
  exact cBits_eq_xBits_run windowRoot _ _ m st hT hr

theorem rooted_lookup_records (read : ConstantBit 32768 → Bool) (ports : List (LookupPort 32768)) (a : Nat) :
    ECDSAAdd.measurementCount ((specialize ([.lookup (some windowRoot) ports] : WCode 32768) a).instantiate read) =
      ECDSAAdd.measurementCount ((specialize ([.lookup none ports] : WCode 32768) a).instantiate read) := by
  rw [scr_lookup_some_inst, scr_lookup_inst, cBits_records, xBits_records]

theorem scrDPorts_root : windowRoot ∉ portTargets (scrDPorts probeRows) := by
  have h := portRow5_placed _ (portRow6_none_mem probeRows)
  dsimp only [PlacedPair] at h
  exact List.disjoint_left.mp h.2.2.2 List.mem_cons_self

theorem rooted_split (read : ConstantBit 32768 → Bool) (a : Nat) (A C : WCode 32768) (m : List Bool)
    (st : ECDSAAdd.State) (hr : st.basis windowRoot = true)
    (hA : ∀ i ∈ A, PlacedPair windowBits windowPaths windowRoot i) :
    ECDSAAdd.run ((specialize (A ++ ([.lookup (some windowRoot) (scrDPorts probeRows)] ++ C)) a).instantiate read) m st =
      ECDSAAdd.run ((specialize (A ++ ([.lookup none (scrDPorts probeRows)] ++ C)) a).instantiate read) m st := by
  simp only [specialize_append, Tmpl.instantiate_append, ← List.append_assoc]
  apply portSuffix_middle _ _ _ _ (rooted_lookup_records read _ a) st
  intro k n
  exact rooted_lookup_run read _ a scrDPorts_root n _
    (root_preserves read windowBits windowPaths windowRoot _ a hA st hr k)

theorem portRow6_run_eq (read : ConstantBit 32768 → Bool) (a : Nat) (m : List Bool) (st : ECDSAAdd.State)
    (hr : st.basis windowRoot = true) :
    ECDSAAdd.run ((specialize (portRowCode6 probeRows) a).instantiate read) m st =
      ECDSAAdd.run ((specialize (portRowCode5 probeRows) a).instantiate read) m st := by
  have hs := portRow6_shape probeRows
  have hpl : ∀ i ∈ portRowCode5 probeRows, PlacedPair windowBits windowPaths windowRoot i := portRow5_placed
  rw [hs.1] at hpl
  rw [hs.2, hs.1]
  have e : ∀ X : WCode 32768, row6Head probeRows ++ ([.lookup none (scrDPorts probeRows)] ++ (sfxMidF probeRows ++
      (X ++ (sfxTailF ++ wLiteral ([.X 838]))))) =
      (row6Head probeRows ++ ([.lookup none (scrDPorts probeRows)] ++ sfxMidF probeRows)) ++
        (X ++ (sfxTailF ++ wLiteral ([.X 838]))) := by
    intro X; simp only [List.append_assoc]
  rw [rooted_split read a _ _ m st hr (fun i hi => hpl i (List.mem_append_left _ hi)),
    e [.lookup (some windowRoot) (scrDPorts probeRows)], e [.lookup none (scrDPorts probeRows)]]
  apply rooted_split read a _ _ m st hr
  intro i hi
  apply hpl
  simp only [List.mem_append] at hi ⊢
  tauto

end
end ShorECDLP.Entrant.WEX


/-! ### The rooted scrD word is clean around its load/clear -/
namespace ShorECDLP.Entrant.WEX
open ShorECDLP.Challenge ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Secp256k1 ECDSAAdd.ShorPort
open ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Arithmetic.CompressedPointDialog
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem cBits_sandwich_root (r : Wire) (S : List Wire) (k : List Bool) (M : Program) (m : List Bool) (t : State)
    (hc : r ∉ S) (ht : t.basis r = true)
    (hM : ∀ n (t' : State), t'.basis r = true → (run M n t').basis r = true) :
    run (cBits r S k ++ (M ++ cBits r S k)) m t = run (xBits S k ++ (M ++ xBits S k)) m t := by
  rw [run_append (cBits r S k), run_append (xBits S k), cBits_records, xBits_records,
    cBits_eq_xBits_run r S k _ t hc ht]
  have h1 : (run (xBits S k) (m.take 0) t).basis r = true := by
    rw [xBits_run]; simp [xMask_outside S k r hc, ht]
  generalize run (xBits S k) (m.take 0) t = t1 at h1
  rw [run_append M, run_append M]
  have h2 := hM ((m.drop 0).take (measurementCount M)) t1 h1
  rw [cBits_eq_xBits_run r S k _ _ hc h2]

theorem sfxMid_placed : ∀ i ∈ sfxMidF probeRows, PlacedPair windowBits windowPaths windowRoot i := by
  intro i hi
  apply portRow5_placed
  rw [(portRow6_shape probeRows).1]
  simp [hi]

theorem scrAll_root : windowRoot ∉ scrAllWires := by
  rw [← scrDPorts_targets probeRows]
  exact scrDPorts_root

theorem scrDCode_inst (read : ConstantBit 32768 → Bool) (a : Nat) :
    (specialize ([.lookup (some windowRoot) (scrDPorts probeRows)] ++ sfxMidF probeRows ++
        [.lookup (some windowRoot) (scrDPorts probeRows)]) a).instantiate read =
      cBits windowRoot scrAllWires (portBits read (scrDPorts probeRows) a) ++
        ((specialize (sfxMidF probeRows) a).instantiate read ++
          cBits windowRoot scrAllWires (portBits read (scrDPorts probeRows) a)) := by
  simp only [specialize_append, Tmpl.instantiate_append, scr_lookup_some_inst, scrDPorts_targets,
    List.append_assoc]

theorem scrD_clean (read : ConstantBit 32768 → Bool) (a : Nat) (m : List Bool) (t : State)
    (hr : t.basis windowRoot = true) (hs : ∀ w ∈ scrAllWires, t.basis w = false) :
    ∀ w ∈ scrAllWires, (run ((specialize ([.lookup (some windowRoot) (scrDPorts probeRows)] ++
      sfxMidF probeRows ++ [.lookup (some windowRoot) (scrDPorts probeRows)]) a).instantiate read) m t).basis w
        = false := by
  have h := scrE_sim read probeRows a
  have hsw := scr_sandwich _ _ _ _ h m t hs
  rw [scrDCode_inst, cBits_sandwich_root windowRoot scrAllWires _ _ m t scrAll_root hr
    (fun n t' h' => root_preserves read windowBits windowPaths windowRoot _ a sfxMid_placed t' h' n),
    scrDPorts_bits]
  simp only [sfxMidF, scrDMiddle, specialize_append, Tmpl.instantiate_append, specialize_literal,
    Tmpl.instantiate_lit, scr_chain_inst, scrECorners_inst, List.append_assoc]
  simp only [List.append_assoc] at hsw
  with_reducible rw [hsw]
  have hc := (h.step m t hs).2
  simp only [List.append_assoc] at hc
  exact hc

attribute [local irreducible] streamLayout ECDSAAdd.regValue ECDSAAdd.run in
/-- After the common head of the rooted row, the output scratch word is clean. -/
theorem row6Head_scr (read : ConstantBit 32768 → Bool) (rows : Nat → Fin 32768) (address : Nat)
    (R : Point) {cx cy : ECDSAAdd.Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (hr : RowReads read (rows address) (.some hc))
    (h₁ : cy ≠ -cy) (h₂ : exceptionBit (.some hc) = true)
    (hD : (.some hc : Point)+.some hc ≠ 0)
    (hDo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0)
    (s : BasisState) (hs : PointDialogBoundary streamLayout R true (fun _=>false) (flipInfinity s))
    (hroot : s windowRoot = true) (k : List Bool) :
    ∀ w ∈ scrAllWires, (run ((specialize (row6Head rows) address).instantiate read) k ⟨false,s⟩).basis w = false := by
  classical
  have hw := streamLayout_widths
  have hn := streamLayout_nodup
  have hop := WEXUnlookup.row_opposite read rows address hc hr h₁
  have hpe := WEXUnlookup.prefixCode_equiv read streamLayout hw hn rows address hop
  have hpi := WEXUnlookup.referencePrefix_inst read streamLayout hw rows address hc hr h₁ h₂ hD hDo
  have hG : (specialize (wGeneric streamLayout rows) address).instantiate read = Arith.genericS streamLayout cx cy := by
    rw [specialize_generic]
    exact Arith.genericT_inst streamLayout hc hr
  have hclean0 : ∀ w ∈ scrWires, (⟨false, flipInfinity s⟩ : State).basis w = false :=
    fun w hw' => (regValue_zero _ _).mp hs.clean w (scrWires_pool w hw')
  let P0' := (specialize (portPrefixCode rows) address).instantiate read
  let P4 := (specialize (portPrefixCode4 rows) address).instantiate read
  let P0 := (specialize (WEXUnlookup.prefixCode streamLayout rows) address).instantiate read
  let G0 := (specialize (wGeneric streamLayout rows) address).instantiate read
  let C : Point := .some hc
  have hC0 : C ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hc
  let O := dialogInfinity true R
  let D := dialogDouble true R C
  let I := dialogInversePoint true R C
  let H := dialogException true R C
  let Gf := dialogOrdinary true R C
  let E := true && decide (dialogExceptionEnabled C)
  let K := true && decide (cy≠-cy)
  have reads := dialogFlagState_read streamLayout hn O D I Gf E H K
  let A : Program := ([.X 838] : Program) ++ P0' ++ G0
  have hbound : ∀ k, PointDialogBoundary streamLayout (if Gf then R + C else R) true
      (dialogFlagState streamLayout O D I Gf E H K) (run A k ⟨false,s⟩).basis := by
    intro k
    have h7 := Arith.boundary_genericS streamLayout hw hn R true (dialogFlagState streamLayout O D I Gf E H K) hc
      (fun hg => ((dialogOrdinary_true true R C hC0).mp (reads.2.2.2.1.symm.trans hg)).2)
    rw [reads.2.2.2.1] at h7
    have hP (k' : List Bool) : PointDialogBoundary streamLayout R true (dialogFlagState streamLayout O D I Gf E H K)
        (run P0 k' ⟨false, flipInfinity s⟩).basis := by
      have hb := (WEXUnlookup.prefixS_checked streamLayout hw hn R hc true ⟨false, flipInfinity s⟩ k' hs).2
      have he := hpe.2 k' ⟨false, flipInfinity s⟩
      rw [hpi] at he
      change PointDialogBoundary streamLayout R true (dialogFlagState streamLayout O D I Gf E H K)
        (run ((specialize (WEXUnlookup.prefixCode streamLayout rows) address).instantiate read) k' ⟨false, flipInfinity s⟩).basis
      rw [← he]
      exact hb
    obtain ⟨k1, k2, hA⟩ := portRun_split ([.X 838] : Program) P0' G0 ⟨false,s⟩ ⟨false, flipInfinity s⟩
      (fun n => flip_run _ n) k
    change PointDialogBoundary _ _ _ _ (run (([.X 838] : Program) ++ P0' ++ G0) k ⟨false,s⟩).basis
    rw [hA]
    have hpp : run P0' k2 ⟨false, flipInfinity s⟩ = run P0 k2 ⟨false, flipInfinity s⟩ :=
      portPrefix_run read rows address hop k2 _ hclean0
    rw [hpp]
    have hG' : G0 = Arith.genericS streamLayout cx cy := hG
    have hu := (h7 (run P0 k2 ⟨false, flipInfinity s⟩) k1 (hP _)).2
    rw [← hG'] at hu
    exact hu
  have hscr : ∀ k, ∀ w ∈ scrAllWires, (run A k ⟨false,s⟩).basis w = false := fun k w hw' =>
    (regValue_zero _ _).mp (hbound k).clean w (scrAll_pool w hw')
  have e6 : (specialize (row6Head rows) address).instantiate read = ([.X 838] : Program) ++ P4 ++ G0 := by
    simp only [row6Head, specialize_append, specialize_literal, Tmpl.instantiate_append,
      Tmpl.instantiate_lit, P4, G0]
  have hrun : run ((specialize (row6Head rows) address).instantiate read) k ⟨false,s⟩ = run A k ⟨false,s⟩ := by
    rw [e6]
    apply portSuffix_middle _ _ _ _ (portPrefix4_records read rows address) ⟨false,s⟩
    intro k' n
    rw [flip_run]
    apply portPrefix4_eq3 read rows address n
    change flipInfinity s windowRoot = true
    simpa [flipInfinity, ECDSAAdd.writeBit, Function.update, windowRoot] using hroot
  with_reducible rw [hrun]
  exact hscr k

end
end ShorECDLP.Entrant.WEX


section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace ShorECDLP.Entrant.WEX
open Quantum Challenge ShorECDLP.Secp256k1 Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd ECDSAAdd.RecordedQuantum ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Entrant
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
attribute [local irreducible] compile ECDSAAdd.run literalToffolis literalRecords normalizeW codeRecords
  ECDSAAdd.toffoliCount ECDSAAdd.measurementCount ECDSAAdd.Baselines.normalizeProgram

def tightReferenceRow (rows : Nat → Fin 32768) : WCode 32768 :=
  wLiteral ([.X 838]) ++ wFiniteTight streamLayout rows ++ wLiteral ([.X 838])

theorem tightReferenceRow_placed (rows : Nat → Fin 32768) :
    ∀ i ∈ tightReferenceRow rows, Placed windowBits windowPaths windowRoot i := by
  intro i hi
  simp only [tightReferenceRow, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · simp only [wLiteral, List.mem_singleton] at hi
    subst i
    change ∀ w ∈ windowRoot :: windowBits ++ windowPaths, w ∉ ECDSAAdd.wires ([.X 838] : Program)
    intro w hw hp
    have hg := window_reserved_gap w hw
    simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hp
    rw [hp] at hg
    norm_num at hg
  · exact windowOne_placed rows i hi
  · simp only [wLiteral, List.mem_singleton] at hi
    subst i
    change ∀ w ∈ windowRoot :: windowBits ++ windowPaths, w ∉ ECDSAAdd.wires ([.X 838] : Program)
    intro w hw hp
    have hg := window_reserved_gap w hw
    simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hp
    rw [hp] at hg
    norm_num at hg















theorem tightReferenceRow_width_placed (k : Nat) (hk : k ≤ 15) (rows : Nat → Fin 32768) :
    ∀ i ∈ tightReferenceRow rows, Placed (widthBits k) windowPaths windowRoot i := by
  intro i hi
  have hp := tightReferenceRow_placed rows i hi
  cases i with
  | literal p =>
    intro w hw
    exact hp w ((List.Sublist.cons₂ windowRoot (width_sublist k hk)).subset hw)
  | lookup c ports =>
    refine ⟨(List.Sublist.cons₂ _ (width_sublist k hk)).nodup hp.1, hp.2.1, ?_⟩
    apply List.disjoint_left.mpr
    intro w hw ht
    exact List.disjoint_left.mp hp.2.2
      ((List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (width_sublist k hk))).subset hw) ht


end
noncomputable def clearReferenceRow (rows : Nat → Fin 32768) : WCode 32768 := portRowCode6 rows

theorem clearReferenceRow_eq (rows : Nat → Fin 32768) :
    clearReferenceRow rows = wLiteral ([.X 838]) ++ portFinite6 rows ++ wLiteral ([.X 838]) := rfl



theorem clearReferenceRow_placed :
    ∀ i ∈ clearReferenceRow probeRows, PlacedPair windowBits windowPaths windowRoot i := portRow6_placed

theorem clearReferenceRow_physical :
    ∀ p, WInstr.literal p ∈ clearReferenceRow probeRows → GatePhysical p := portRow6_physical

theorem clearReferenceRow_literal_source (p : ECDSAAdd.Program)
    (hp : WInstr.literal p ∈ clearReferenceRow probeRows) :
    ECDSAAdd.wires p ⊆ sourceSupport.toFinset := portRow6_literal_source p hp

theorem clearReferenceRow_literalToffolis (rows : Nat → Fin 32768) :
    literalToffolis (clearReferenceRow rows) = literalToffolis (rowAddCode rows) + 1535 := by
  have h6 := (portRow6_measures rows).1
  have h5 := (portRow5_measures rows).1
  have h4 := (portRow4_measures rows).1
  have h3 := (portRow3_measures rows).1
  have h2 := (portRow2_measures rows).1
  have h1 := (portRow_measures rows).1
  change literalToffolis (portRowCode6 rows) = _
  omega

theorem clearReferenceRow_run (coeffs : Fin 32768 → PointCoeff) (Q : Point) (hQ : order • Q = 0)
    (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) (s : BasisState) (hs : liveReady s) (m : List Bool) :
    ECDSAAdd.run ((specialize (normalizeW (clearReferenceRow probeRows))
      (tableAddressValue windowBits s)).instantiate (readConstant coeffs Q)) m ⟨false,s⟩ =
        ⟨false,rowPointState coeffs Q s⟩ := by
  have hr : s windowRoot = true := by unfold liveReady at hs; exact hs.2.2
  have e : clearReferenceRow probeRows = portRowCode6 probeRows := rfl
  rw [e]
  with_reducible rw [specialize_normalize_run, portRow6_run_eq _ _ _ _ hr, ← specialize_normalize_run]
  exact portRow5_transport _ coeffs Q hQ hn s hs _
    (fun m => (portRow4_run_same _ coeffs Q hQ hn s hs m).trans (rowAddCode_run coeffs Q hQ hn s hs m)) m

theorem clearReferenceRow_run_any (a : Nat) (coeffs : Fin 32768 → PointCoeff) (Q : Point) (hQ : order • Q = 0)
    (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) (s : BasisState) (hs : liveReady s) (m : List Bool) :
    ECDSAAdd.run ((specialize (normalizeW (clearReferenceRow probeRows))
      a).instantiate (readConstant coeffs Q)) m ⟨false,s⟩ =
        ⟨false,pointWrite (inputPoint s + Single.Physical.tablePoint coeffs Q a) s⟩ := by
  have hr : s windowRoot = true := by unfold liveReady at hs; exact hs.2.2
  have e : clearReferenceRow probeRows = portRowCode6 probeRows := rfl
  rw [e]
  with_reducible rw [specialize_normalize_run, portRow6_run_eq _ _ _ _ hr, ← specialize_normalize_run]
  exact portRow5_transport a coeffs Q hQ hn s hs _
    (fun m => (portRow4_run_same a coeffs Q hQ hn s hs m).trans (rowAddCode_run_any a coeffs Q hQ hn s hs m)) m

theorem clearReferenceRow_traversals : traversals (normalizeW (clearReferenceRow probeRows)) = 15 :=
  portRow6_traversals

theorem clearReferenceRow_records : codeRecords windowBits windowPaths windowRoot
    (normalizeW (clearReferenceRow probeRows)) = 2048404 := portRow6_records

theorem clearReferenceRow_sourceLookupOK :
    (normalizeW (clearReferenceRow probeRows)).all sourceLookupOK = true := portRow6_sourceLookupOK

theorem clearReferenceRow_literal_slots_bound : literalSlotSum (clearReferenceRow probeRows) ≤ 50021565 :=
  portRow6_literal_slots_bound

theorem clearReferenceRow_portTotal : portTotal (clearReferenceRow probeRows) ≤ 20000 := portRow6_portTotal

theorem clearReferenceRow_count_upper (k : Nat) :
    2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram windowSignProgram) +
      literalToffolis (normalizeW (clearReferenceRow probeRows)) + 15 * (2^k-1) ≤
      2165436 + 15 * (2^k-1) := by
  have e : clearReferenceRow probeRows = portRowCode6 probeRows := rfl
  rw [e]
  exact portRow6_count_upper k

theorem clearReferenceRow_width_placed (k : Nat) (hk : k ≤ 15) :
    ∀ i ∈ clearReferenceRow probeRows, PlacedPair (widthBits k) windowPaths windowRoot i :=
  portRow6_width_placed k hk

theorem clearReferenceRow_width_records (k : Nat) (hk : k ≤ 15) :
    codeRecords (widthBits k) windowPaths windowRoot (normalizeW (clearReferenceRow probeRows)) =
      1556899 + 15 * (2 ^ k - 1) := portRow6_width_records k hk

set_option allowUnsafeReducibility true in
attribute [irreducible] clearReferenceRow portRowCode6 portFinite6 portSuffixCodeF portRowCode5 portFinite5 portRowCodeE portFiniteE portSuffixCodeE scrECorners portRowCode4 portRowCode3 portFinite3 portSuffixCodeD scrDCorners portRowCode2 portFinite2 portPrefixCode scrInCompare portRowCode portFinite portSuffixCode scrOutCompare scrCorners

end ShorECDLP.Entrant.WEX

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000

/-- Static legality of a record-aware lookup operation. -/
def RecordPhysical {n base} (ports : List (RecordPort n base)) (scratch : Wire) : RecordLookupOp → Prop
  | .gates gs => CircuitWellFormed gs
  | .leaf _ control => control ≠ scratch ∧ ∀ p ∈ ports, scratch ≠ p.target
  | .erase a b _ => a ≠ b

theorem recordLeaf_wellFormed {n base} (ports : List (RecordPort n base)) (scratch row control start : Nat)
    (hb : base ≤ start) (hc : control ≠ scratch) (ht : ∀ p ∈ ports, scratch ≠ p.target) :
    (recordLeaf ports scratch row control start hb).WellFormed := by
  induction ports with
  | nil => trivial
  | cons p ps ih =>
    apply straight_append_wellFormed
    · simpa [mixedCX,Straight.WellFormed,TemplateGate.WellFormed,Gate.WellFormed] using
        (And.intro hc (And.intro (ht p (by simp)) (And.intro hc (And.intro (ht p (by simp)) True.intro))))
    · exact ih (fun q hq => ht q (by simp [hq]))

theorem recordLookupProgram_wellFormed {n base} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (hp : ∀ op ∈ ops, RecordPhysical ports scratch op)
    (start : Nat) (hb : base ≤ start) : (recordLookupProgram ports scratch ops start hb).WellFormed := by
  induction ops generalizing start with
  | nil => trivial
  | cons op ops ih =>
    have ho := hp op (by simp)
    have ht := ih (fun o hm => hp o (by simp [hm]))
    cases op with
    | gates gs => exact straight_append_wellFormed _ _ (literalProgram_wellFormed gs ho) (ht start hb)
    | leaf row control =>
      exact straight_append_wellFormed _ _
        (recordLeaf_wellFormed ports scratch row control start hb ho.1 ho.2) (ht start hb)
    | erase a b t =>
      rw [recordLookupProgram,castFinish_wellFormed]
      exact straight_append_wellFormed _ _ (andEraseProgram_wellFormed n start a b t ho)
        (ht (start+1) (by omega))

theorem recordUnary_physical {n base} (ports : List (RecordPort n base)) (scratch : Wire)
    (tree : UnaryActionTree) (q : Wire) (paths : List Wire) (hl : tree.Layout q paths)
    (hleaf : ∀ l c, c ∈ q::paths → RecordPhysical ports scratch (.leaf l c)) :
    ∀ op ∈ recordUnaryOps tree q paths, RecordPhysical ports scratch op := by
  induction hl with
  | leaf l q paths hn => simpa only [recordUnaryOps,List.forall_mem_singleton] using hleaf l q (by simp)
  | node bit q path zero one rest hn hz ho ihz iho =>
    have hhead := (List.nodup_cons.mp hn).1
    have hcross := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.2
    have hbit : bit ∈ (UnaryActionTree.node bit zero one).indexWires.dedup := by simp [UnaryActionTree.indexWires]
    have hqb : q ≠ bit := by intro he; apply hhead; rw [he]; simp [hbit]
    have hqp : q ≠ path := by intro he; apply hhead; rw [he]; simp
    have hbp : bit ≠ path := by intro he; exact hcross bit hbit path (by simp) he
    have hleaf' : ∀ l c, c ∈ path::rest → RecordPhysical ports scratch (.leaf l c) :=
      fun l c hc => hleaf l c (by simp [hc])
    have hx := ihz hleaf'
    have hy := iho hleaf'
    have hc : RecordPhysical ports scratch (.gates (computeZeroAnd q bit path)) := by
      simp [RecordPhysical,computeZeroAnd,CircuitWellFormed,Gate.WellFormed,hqb,hqp,hbp]
    have hcx : RecordPhysical ports scratch (.gates [.CX q path]) := by
      simp [RecordPhysical,CircuitWellFormed,Gate.WellFormed,hqp]
    have hxb : RecordPhysical ports scratch (.gates [.X bit]) := by
      simp [RecordPhysical,CircuitWellFormed,Gate.WellFormed]
    simp only [recordUnaryOps,List.forall_mem_append,List.forall_mem_cons,List.mem_nil_iff,false_implies]
    exact ⟨⟨⟨⟨⟨hc,fun _ => trivial⟩,hx⟩,⟨hcx,fun _ => trivial⟩⟩,hy⟩,hcx,hxb,hqb,hxb,fun _ => trivial⟩

theorem eraseNetwork_wellFormed (n : Nat) (cs : List SplitCell) (hp : ∀ c ∈ cs, c.Physical) (start : Nat) :
    (eraseNetwork n cs start).WellFormed := by
  induction cs generalizing start with
  | nil => trivial
  | cons c cs ih =>
    rw [eraseNetwork,castFinish_wellFormed]
    exact straight_append_wellFormed _ _ (ih (fun d hd => hp d (by simp [hd])) start)
      (eraseSplit_wellFormed n _ c.bit c.parent c.child (hp c (by simp)).1 (hp c (by simp)).2.2)

theorem fixupProgram_wellFormed {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 7 → Wire) (hot : Fin 128 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths) (hshot : scratch ∉ hotBank hot) :
    (fixupProgram data refs low hot tree root scratch paths).WellFormed := by
  have hp := hotNetwork_physical low hot hi hdlow
  have hH (ws : List Wire) : CircuitWellFormed (ws.map Gate.H) := by
    intro g hg; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg; trivial
  unfold fixupProgram
  apply straight_append_wellFormed
  · apply literalProgram_wellFormed
    rw [hotPrepare,circuitWellFormed_append]
    exact ⟨by simp [CircuitWellFormed,Gate.WellFormed],ParityBank7.parityNet_wellFormed 7 (lowN low) (hotNat hot) (hotLayout_of low hot hi hdlow) 7 le_rfl⟩
  · apply straight_append_wellFormed
    · exact literalProgram_wellFormed _ (hH _)
    · apply straight_append_wellFormed
      · apply recordLookupProgram_wellFormed
        apply recordUnary_physical _ _ _ _ _ hl
        intro row c hc
        refine ⟨?_,?_⟩
        · intro he; apply hs; subst c; simp only [List.mem_cons,List.mem_append] at hc ⊢; tauto
        · intro p hpm he
          exact hshot (he.symm ▸ phasePorts_targets hot _ p hpm)
      · apply straight_append_wellFormed
        · exact literalProgram_wellFormed _ ((circuitWellFormed_adjoint _).mpr (hH _))
        · rw [castFinish_wellFormed]
          exact straight_append_wellFormed _ _ (eraseNetwork_wellFormed n _ hp _)
            (literalProgram_wellFormed _ (by simp [CircuitWellFormed,Gate.WellFormed]))

theorem measureThen_wellFormed {n R}
    (next : (cursor : Nat) → List (Fin cursor) → Straight n cursor (cursor+R))
    (hn : ∀ cursor refs, (next cursor refs).WellFormed) (ws : List Wire) (start : Nat) (refs : List (Fin start)) :
    (measureThen next ws start refs).WellFormed := by
  induction ws generalizing start with
  | nil => exact hn _ _
  | cons w ws ih => simpa only [measureThen,castFinish_wellFormed,Straight.WellFormed] using ih _ _

theorem measuredClear_wellFormed {n} (data : List (ClearPort n))
    (low : Fin 7 → Wire) (hot : Fin 128 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths) (hshot : scratch ∉ hotBank hot) (start : Nat) :
    (measuredClear data low hot tree root scratch paths start).WellFormed := by
  rw [measuredClear,castFinish_wellFormed]
  apply measureThen_wellFormed
  intro cursor refs
  rw [castFinish_wellFormed]
  exact fixupProgram_wellFormed data refs low hot tree root scratch paths hl hi hdlow hs hshot

open AndGadget in
 theorem eraseNetwork_residue (n : Nat) (cs : List SplitCell) (start : Nat) :
    residue (eraseNetwork n cs start) = 0 := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp [eraseNetwork,residue_cast,residue_append,ih,eraseSplit,residue,primitivePhaseCost]

open AndGadget in
 theorem recordLeaf_residue {n base} (ports : List (RecordPort n base)) (scratch row control start : Nat) (hb : base ≤ start) :
    residue (recordLeaf ports scratch row control start hb) = 0 := by
  induction ports with
  | nil => rfl
  | cons p ps ih => simp [recordLeaf,residue_append,mixedCX,residue,tCost,ih]

open AndGadget in
 theorem recordLookup_residue {n base} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (start : Nat) (hb : base ≤ start)
    (hp : ∀ gs, .gates gs ∈ ops → (gs.map primitivePhaseCost).sum = 0) :
    residue (recordLookupProgram ports scratch ops start hb) = 0 := by
  induction ops generalizing start with
  | nil => rfl
  | cons op ops ih =>
    have ht := ih (hp := fun gs hgs => hp gs (by simp [hgs]))
    cases op with
    | gates gs => simp [recordLookupProgram,residue_append,residue_literal,hp gs (by simp),ht]
    | leaf row c => simp [recordLookupProgram,residue_append,recordLeaf_residue,ht]
    | erase a b t => simp [recordLookupProgram,residue_cast,residue_append,ht]

open AndGadget in
 theorem recordUnary_phaseFree (tree : UnaryActionTree) (root : Wire) (paths : List Wire) :
    ∀ gs, .gates gs ∈ recordUnaryOps tree root paths → (gs.map primitivePhaseCost).sum = 0 := by
  induction tree generalizing root paths with
  | leaf row => simp [recordUnaryOps]
  | node bit zero one ihz iho =>
    cases paths with
    | nil => simp [recordUnaryOps]
    | cons path rest =>
      intro gs hg
      simp only [recordUnaryOps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with (((hg | hg) | hg) | hg) | hg
      · cases hg; simp [computeZeroAnd,primitivePhaseCost]
      · exact ihz path rest gs hg
      · cases hg; simp [primitivePhaseCost]
      · exact iho path rest gs hg
      · rcases hg with hg | hg | hg | hg
        · cases hg; simp [primitivePhaseCost]
        · cases hg; simp [primitivePhaseCost]
        · cases hg
        · cases hg; simp [primitivePhaseCost]

open AndGadget in
 theorem fixupProgram_residue {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 7 → Wire) (hot : Fin 128 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) :
    residue (fixupProgram data refs low hot tree root scratch paths) = 0 := by
  unfold fixupProgram
  rw [residue_append,residue_literal_HPFree _ (hotPrepare_hp low hot)]
  simp only [residue_append,residue_literal,residue_cast,eraseNetwork_residue,
    recordLookup_residue _ _ _ _ _ (recordUnary_phaseFree tree root paths),Nat.zero_add]
  simp [List.map_map,Function.comp_def,primitivePhaseCost,Circuit.adjoint,List.map_reverse,Gate.adjoint]

open AndGadget in
 theorem measureThen_residue {n R}
    (next : (cursor : Nat) → List (Fin cursor) → Straight n cursor (cursor+R))
    (hn : ∀ cursor refs, residue (next cursor refs) = 0) (ws : List Wire) (start : Nat) (refs : List (Fin start)) :
    residue (measureThen next ws start refs) = 0 := by
  induction ws generalizing start with
  | nil => exact hn _ _
  | cons w ws ih => simpa only [measureThen,residue_cast,residue] using ih _ _

open AndGadget in
 theorem measuredClear_residue {n} (data : List (ClearPort n))
    (low : Fin 7 → Wire) (hot : Fin 128 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (start : Nat) :
    residue (measuredClear data low hot tree root scratch paths start) = 0 := by
  rw [measuredClear,residue_cast]
  apply measureThen_residue
  intro cursor refs
  rw [residue_cast]
  exact fixupProgram_residue data refs low hot tree root scratch paths

end
end ShorECDLP.Entrant.MeasuredClear

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section

theorem measuredClear_static {n : Nat} (data : List (ClearPort n))
    (low : Fin 7 → Wire) (hot : Fin 128 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hsc : scratch ∈ data.map ClearPort.target)
    (start : Nat) :
    NaiveChallenge.straightWires (measuredClear data low hot tree root scratch paths start) ⊆
      clearSupport data low hot tree root paths := by
  rw [measuredClear, static_cast]
  apply measureThen_within _ _ (by
    intro cursor refs
    rw [static_cast]
    apply fixupProgram_within
    · simp [clearSupport]
    · simp [clearSupport, hsc]
    · intro i
      have hm : low i ∈ List.ofFn low := List.mem_ofFn.mpr ⟨i, rfl⟩
      simp only [clearSupport, List.mem_append, List.mem_cons, hm, true_or, or_true]
    · intro i
      have hm : hot i ∈ hotBank hot := List.mem_ofFn.mpr ⟨i, rfl⟩
      simp only [clearSupport, List.mem_append, List.mem_cons, hm, true_or, or_true]
    · intro w hw
      simp [clearSupport, hw]
    · intro w hw
      simp [clearSupport, hw])
  intro w hw
  simp [clearSupport, hw]

end
end ShorECDLP.Entrant.MeasuredClear




namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def low (i : Fin 7) : Wire := 855+i.val
def high : List Wire := List.range' 862 8
def highPaths : List Wire := List.range' 10000 8
def hot (i : Fin 128) : Wire := 1930+i.val

/-- The first data wire remains the phase scratch; the next eight host the hot bank. -/
def recycledHot (i : Fin 128) : Wire := 14116+i.val

theorem recycledHot_source (i : Fin 128) : recycledHot i ∈ sourceSupport := by
  rw [sourceSupport_mem]
  right
  unfold oldWork recycledHot
  have hi := i.isLt
  dsimp only [Wire] at *
  omega

def clearData {n} (ps : List (LookupPort n)) : List (MeasuredClear.ClearPort n) :=
  ps.map fun p => ⟨p.ref,p.value,p.target⟩
@[simp] theorem clearData_targets {n} (ps : List (LookupPort n)) :
    (clearData ps).map MeasuredClear.ClearPort.target = portTargets ps := by
  simp [clearData,portTargets,List.map_map,Function.comp_def]

@[simp] theorem portMask_cons {n} (read : ConstantBit n → Bool) (p : LookupPort n) (ps : List (LookupPort n)) (a : Nat) :
    portMask read (p::ps) a = if read (p.ref a) = p.value then p.target :: portMask read ps a else portMask read ps a := by
  by_cases h : read (p.ref a) = p.value <;> simp [portMask,portTargets,tableBitsMask,h]

theorem port_selected {n} (read : ConstantBit n → Bool) (ps : List (LookupPort n)) (a : Nat)
    (hn : (portTargets ps).Nodup) (p : LookupPort n) (hp : p ∈ ps) :
    decide (p.target ∈ portMask read ps a) = decide (read (p.ref a) = p.value) := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    have hnd : q.target ∉ portTargets qs ∧ (portTargets qs).Nodup := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hp with he | hp
    · subst p
      have hout : q.target ∉ portMask read qs a := fun h => hnd.1 (tableBitsMask_subset _ _ h)
      by_cases h : read (q.ref a) = q.value <;> simp [h,hout]
    · have hne : p.target ≠ q.target := by
        intro he; apply hnd.1; exact he ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
      have hi := ih hnd.2 hp
      by_cases h : read (q.ref a) = q.value <;> simpa [h,hne] using hi

theorem clear_eq_unload {n} (read : ConstantBit n → Bool) (ps : List (LookupPort n))
    (a : Nat) (q : Wire) (s : BasisState)
    (hc : Clean (portTargets ps) (tableXorState (portMask read ps a) (s q) s)) :
    clearRegister (portTargets ps) s = tableXorState (portMask read ps a) (s q) s := by
  funext w
  by_cases hw : w ∈ portTargets ps
  · exact (clearRegister_clean _ s w hw).trans (hc w hw).symm
  · rw [MeasuredClear.clearRegister_frame _ _ _ hw,tableXorState_outside]
    intro hm
    exact hw (tableBitsMask_subset _ _ hm)

theorem loaded_of_clean_unload {n} (read : ConstantBit n → Bool) (ps : List (LookupPort n))
    (a : Nat) (q : Wire) (s : BasisState) (hn : (portTargets ps).Nodup)
    (hc : Clean (portTargets ps) (tableXorState (portMask read ps a) (s q) s)) :
    ∀ p ∈ ps, s p.target = (s q && decide (read (p.ref a) = p.value)) := by
  intro p hp
  have hz := hc p.target (List.mem_map.mpr ⟨p,hp,rfl⟩)
  simp only [tableXorState,port_selected read ps a hn p hp] at hz
  cases h1 : s p.target <;> cases h2 : s q && decide (read (p.ref a) = p.value) <;> simp_all

/-- Literal state assertions are framed over the clean phase-fixup bank. -/
def HotAvoid {n} : WInstr n → Prop
  | .literal p => ∀ i, hot i ∉ ECDSAAdd.wires p
  | .lookup _ ps => ∀ i, hot i ∉ portTargets ps

theorem reference_preserves {n} (read : ConstantBit n → Bool) (code : WCode n) (a : Nat)
    (hp : ∀ i ∈ code, PlacedPair windowBits windowPaths windowRoot i)
    (hh : ∀ i ∈ code, HotAvoid i)
    (st : ECDSAAdd.State) (hs : SimulationValid windowBits windowPaths windowRoot a st)
    (hc : MeasuredClear.HotClean hot st.basis) (m : List Bool) :
    SimulationValid windowBits windowPaths windowRoot a
        (ECDSAAdd.run ((specialize code a).instantiate read) m st) ∧
      MeasuredClear.HotClean hot (ECDSAAdd.run ((specialize code a).instantiate read) m st).basis := by
  induction code generalizing st m with
  | nil => exact ⟨hs,hc⟩
  | cons i code ih =>
    have ht := fun j hj => hp j (List.mem_cons_of_mem i hj)
    have hht := fun j hj => hh j (List.mem_cons_of_mem i hj)
    have hi := hp i (by simp)
    have hhi := hh i (by simp)
    simp only [specialize,List.flatMap_cons,ECDSAAdd.ShorPort.Tmpl.instantiate_append,ECDSAAdd.run_append]
    cases i with
    | literal p =>
      simp only [WInstr.specialize,ECDSAAdd.ShorPort.Tmpl.instantiate_lit]
      apply ih ht hht
      · exact literal_preserves_simulation (n := n) p _ _ _ _ hi st hs _
      · intro i
        rw [ECDSAAdd.run_preserves_outside p _ st (hot i) (hhi i)]
        exact hc i
    | lookup control ps =>
      have hip := hi
      dsimp only [PlacedPair] at hip
      have hmemq : lookupRoot windowRoot control ∈ windowRoot :: lookupRoot windowRoot control :: windowBits ++ windowPaths := by simp
      have hmemr : windowRoot ∈ windowRoot :: lookupRoot windowRoot control :: windowBits ++ windowPaths := by simp
      have hqa : lookupRoot windowRoot control ∉ portTargets (ps.take 258) := by
        intro hm; rw [portTargets,List.map_take] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemq (List.take_subset _ _ hm)
      have hqb : lookupRoot windowRoot control ∉ portTargets (ps.drop 258) := by
        intro hm; rw [portTargets,List.map_drop] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemq (List.drop_subset _ _ hm)
      have hra : windowRoot ∉ portTargets (ps.take 258) := by
        intro hm; rw [portTargets,List.map_take] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemr (List.take_subset _ _ hm)
      have hspec (m' : List Bool) := pairPort_specialize_run_control read control (ps.take 258) (ps.drop 258)
        a windowRoot m' st hip.2.1 hip.2.2.1 hqa hqb hra hs.2.2
      simp only [List.take_append_drop] at hspec
      rw [WInstr.specialize,hspec]
      apply ih ht hht
      · exact pair_lookup_preserves_simulation read control ps _ _ _ _ hi st hs
      · intro i
        have hout₁ : hot i ∉ portMask read (ps.take 258) a := fun hm => hhi i (by
          have h' := tableBitsMask_subset _ _ hm
          rw [portTargets,List.map_take] at h'
          exact List.take_subset _ _ h')
        have hout₂ : hot i ∉ portMask read (ps.drop 258) a := fun hm => hhi i (by
          have h' := tableBitsMask_subset _ _ hm
          rw [portTargets,List.map_drop] at h'
          exact List.drop_subset _ _ h')
        change tableXorState (portMask read (ps.drop 258) a) (st.basis (lookupRoot windowRoot control))
          (tableXorState (portMask read (ps.take 258) a) (st.basis (lookupRoot windowRoot control)) st.basis) (hot i) = false
        rw [tableXorState_outside _ _ _ _ hout₂,tableXorState_outside _ _ _ _ hout₁]
        exact hc i


end
end ShorECDLP.Entrant.WEXUnlookup


/-! ### Masked-site kinds

A masked site either clears the shared constant source word (pool positions 0..255, guarded by the generic
flag) or one of the comparison scratch words (guarded by the window root).  Both clears recycle the 128 wires
after the head of their own target word as the one-hot bank, so every geometric side condition of the
recycled measured clear reduces to the bounds below. -/
namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def scratch {n} (site : MaskedSite n) : Wire := (portTargets site.ports).headD 0

/-- The recycled phase bank of a site: the 128 cleared wires after its scratch wire. -/
def clearHot {n} (site : MaskedSite n) : Fin 128 → Wire := fun i => scratch site + 1 + i.val

def SiteKind {n} (site : MaskedSite n) : Prop :=
  (portTargets site.ports = List.range' 14115 256 ∧ site.guard = 14113) ∨
    (portTargets site.ports = WEX.scrWires ∧ site.guard = windowRoot) ∨
    (portTargets site.ports = List.range' 14115 256 ++ List.range' 15399 256 ∧ site.guard = 14113) ∨
    (portTargets site.ports = WEX.scrAllWires ∧ site.guard = windowRoot) ∨
    (portTargets site.ports = List.range' 14115 256 ∧ site.guard = windowRoot) ∨
    (portTargets site.ports = List.range' 14374 256 ++ 14883 :: List.range' 15399 255 ∧ site.guard = windowRoot)

theorem scrAllWires_eq : WEX.scrAllWires = WEX.scrWires ++ List.range' 15399 255 := by
  simp only [WEX.scrAllWires, WEX.scrDExtraWires, WEX.map_poolWire _ _ (by norm_num : 1284 + 255 ≤ 5699)]

-- Structural duplicate-freeness proofs: `decide +kernel` on these 771/513-wire lists cost 160 s / 31 s
-- of kernel replay; the words are increasing runs of ranges, so `omega` on the range bounds suffices.
theorem scrAllWires_nodup : WEX.scrAllWires.Nodup := by
  rw [scrAllWires_eq, scrWires_eq]
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
    List.mem_range'_1, List.not_mem_nil, List.nodup_nil, List.cons_append, false_or, List.append_assoc]
  repeat' (first | exact List.nodup_range' | (intro _) | constructor)
  all_goals (try dsimp only [Wire] at *)
  all_goals first | contradiction | omega

theorem pointTargets_nodup : WEX.scrDTargets.Nodup := by
  have hf : streamLayout.point.finite = 838 := by rw [streamLayout_point]
  have hx : streamLayout.point.x = List.range' 263 256 := by rw [streamLayout_point]
  have hy : streamLayout.point.y = List.range' 580 256 := by rw [streamLayout_point]
  rw [WEX.scrDTargets, hf, hx, hy]
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_range'_1, List.cons_append]
  repeat' (first | exact List.nodup_range' | (intro _) | constructor)
  all_goals (try dsimp only [Wire] at *)
  all_goals first | contradiction | omega

/-- The two pool words are disjoint ranges (structural; `decide` here costs a minute of kernel time). -/
theorem kindPool2_nodup : (List.range' 14115 256 ++ List.range' 15399 256).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_range', List.nodup_range', ?_⟩
  intro a ha b hb
  simp only [List.mem_range'_1] at ha hb
  omega

theorem kind_facts {n} (site : MaskedSite n) (hk : SiteKind site) :
    (portTargets site.ports).Nodup ∧ (∀ w ∈ portTargets site.ports, 14115 ≤ w ∧ oldWork w) ∧
    (∀ i : Fin 128, clearHot site i = scratch site + 1 + i.val) ∧
    (∀ i, clearHot site i ∈ portTargets site.ports) ∧
    scratch site ∈ portTargets site.ports ∧
    (site.guard = 14113 ∨ site.guard = 10015) ∧ site.ports.length ≤ 771 := by
  have hlen : site.ports.length = (portTargets site.ports).length := by simp [portTargets]
  rcases hk with ⟨ht,hg⟩ | ⟨ht,hg⟩ | ⟨ht,hg⟩ | ⟨ht,hg⟩ | ⟨ht,hg⟩ | ⟨ht,hg⟩
  · have hs : scratch site = 14115 := by rw [scratch,ht]; decide +kernel
    have hc : clearHot site = recycledHot := by
      funext i; simp only [clearHot,hs,recycledHot]
    rw [hc,hs]
    refine ⟨by rw [ht]; exact List.nodup_range',?_,?_,?_,?_,Or.inl hg,?_⟩
    · intro w hw
      rw [ht,List.mem_range'_1] at hw
      unfold oldWork
      dsimp only [Wire] at *
      omega
    · intro i
      simp only [recycledHot]
    · intro i
      rw [ht,List.mem_range'_1]
      have hi := i.isLt
      simp only [recycledHot]
      dsimp only [Wire] at *
      omega
    · rw [ht,List.mem_range'_1]
      omega
    · rw [hlen,ht,List.length_range']
      omega
  · have hs : scratch site = 14373 := by rw [scratch,ht]; exact scrWires_head
    have hc : clearHot site = scrSiteHot := by
      funext i; simp only [clearHot,hs,scrSiteHot]
    rw [hc,hs]
    refine ⟨by rw [ht]; exact WEX.scrWires_nodup,?_,?_,?_,?_,Or.inr hg,?_⟩
    · intro w hw
      rw [ht,scrWires_eq] at hw
      simp only [List.mem_append,List.mem_cons,List.mem_range'_1,List.not_mem_nil,
        or_false] at hw
      unfold oldWork
      dsimp only [Wire] at *
      omega
    · intro i
      simp only [scrSiteHot]
    · intro i
      rw [ht]
      exact scrSiteHot_mem i
    · rw [ht,scrWires_eq]
      simp
    · rw [hlen,ht,scrWires_eq]
      simp
  · have hs : scratch site = 14115 := by rw [scratch,ht]; decide +kernel
    have hc : clearHot site = recycledHot := by
      funext i; simp only [clearHot,hs,recycledHot]
    rw [hc,hs]
    refine ⟨by rw [ht]; exact kindPool2_nodup,?_,?_,?_,?_,Or.inl hg,?_⟩
    · intro w hw
      rw [ht] at hw
      simp only [List.mem_append,List.mem_range'_1] at hw
      unfold oldWork
      dsimp only [Wire] at *
      omega
    · intro i
      simp only [recycledHot]
    · intro i
      rw [ht]
      simp only [List.mem_append,List.mem_range'_1]
      have hi := i.isLt
      simp only [recycledHot]
      dsimp only [Wire] at *
      omega
    · rw [ht]
      simp only [List.mem_append,List.mem_range'_1]
      omega
    · rw [hlen,ht,List.length_append,List.length_range',List.length_range']
      omega
  · have hs : scratch site = 14373 := by rw [scratch,ht,scrAllWires_eq,scrWires_eq]; rfl
    have hc : clearHot site = scrSiteHot := by
      funext i; simp only [clearHot,hs,scrSiteHot]
    rw [hc,hs]
    refine ⟨by rw [ht]; exact scrAllWires_nodup,?_,?_,?_,?_,Or.inr hg,?_⟩
    · intro w hw
      rw [ht,scrAllWires_eq,scrWires_eq] at hw
      simp only [List.mem_append,List.mem_cons,List.mem_range'_1,List.not_mem_nil,
        or_false] at hw
      unfold oldWork
      dsimp only [Wire] at *
      omega
    · intro i
      simp only [scrSiteHot]
    · intro i
      rw [ht,scrAllWires_eq]
      exact List.mem_append_left _ (scrSiteHot_mem i)
    · rw [ht,scrAllWires_eq,scrWires_eq]
      simp
    · rw [hlen,ht,scrAllWires_eq,scrWires_eq]
      simp
  · have hs : scratch site = 14115 := by rw [scratch,ht]; decide +kernel
    have hc : clearHot site = recycledHot := by
      funext i; simp only [clearHot,hs,recycledHot]
    rw [hc,hs]
    refine ⟨by rw [ht]; exact List.nodup_range',?_,?_,?_,?_,Or.inr hg,?_⟩
    · intro w hw
      rw [ht,List.mem_range'_1] at hw
      unfold oldWork
      dsimp only [Wire] at *
      omega
    · intro i
      simp only [recycledHot]
    · intro i
      rw [ht,List.mem_range'_1]
      have hi := i.isLt
      simp only [recycledHot]
      dsimp only [Wire] at *
      omega
    · rw [ht,List.mem_range'_1]
      omega
    · rw [hlen,ht,List.length_range']
      omega
  · have hs : scratch site = 14374 := by rw [scratch,ht]; rfl
    refine ⟨?_,?_,fun i => rfl,?_,?_,Or.inr hg,?_⟩
    · rw [ht]
      refine List.nodup_append.mpr ⟨List.nodup_range', List.nodup_cons.mpr ⟨?_, List.nodup_range'⟩, ?_⟩
      · intro h
        rw [List.mem_range'_1] at h
        omega
      · intro a ha b hb
        simp only [List.mem_cons,List.mem_range'_1] at ha hb
        dsimp only [Wire] at *
        omega
    · intro w hw
      rw [ht] at hw
      simp only [List.mem_append,List.mem_cons,List.mem_range'_1] at hw
      unfold oldWork
      dsimp only [Wire] at *
      omega
    · intro i
      show scratch site + 1 + i.val ∈ portTargets site.ports
      rw [hs,ht]
      have hi := i.isLt
      simp only [List.mem_append,List.mem_cons,List.mem_range'_1]
      omega
    · rw [hs,ht]
      simp
    · rw [hlen,ht]
      simp

theorem low_lt (i : Fin 7) : low i < 862 := by
  have hi := i.isLt
  simp only [low]
  dsimp only [Wire] at *
  omega

/-- The guard, the low address wires, the high tree and its paths all lie below the pool. -/
theorem tree_below {n} (site : MaskedSite n) (hk : SiteKind site) (H P : List Wire)
    (hH : ∀ w ∈ H, 862 ≤ w ∧ w < 871) (hP : ∀ w ∈ P, 10000 ≤ w ∧ w < 10015) :
    ∀ w ∈ site.guard :: List.ofFn low ++ H ++ P, w < 14115 := by
  have hg := (kind_facts site hk).2.2.2.2.2.1
  intro w hw
  simp only [List.mem_append,List.mem_cons] at hw
  rcases hw with ((h | h) | h) | h
  · rw [h]; rcases hg with e | e <;> rw [e] <;> decide
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    have := low_lt i
    dsimp only [Wire] at *
    omega
  · have := hH w h
    dsimp only [Wire] at *
    omega
  · have := hP w h
    dsimp only [Wire] at *
    omega

theorem tree_geom {n} (site : MaskedSite n) (hk : SiteKind site) (H P : List Wire)
    (hH : ∀ w ∈ H, 862 ≤ w ∧ w < 871) (hP : ∀ w ∈ P, 10000 ≤ w ∧ w < 10015) (hnd : (H ++ P).Nodup) :
    (site.guard :: H ++ P).Nodup := by
  have hg := (kind_facts site hk).2.2.2.2.2.1
  rw [List.cons_append,List.nodup_cons]
  refine ⟨fun h => ?_,hnd⟩
  rcases List.mem_append.mp h with h | h
  · have := hH _ h
    rcases hg with e | e <;> rw [e] at this <;> dsimp only [Wire] at this <;> omega
  · have := hP _ h
    rcases hg with e | e <;> rw [e] at this <;> dsimp only [Wire] at this <;> omega

theorem clear_coherent_gen {n} (read : ConstantBit n → Bool) (site : MaskedSite n) (hk : SiteKind site)
    (bitsW H P : List Wire)
    (hsplit : ∀ s : BasisState, 128 * (tableAddressTree H 0 1).routeLabel s + MeasuredClear.hotAddress low s =
      tableAddressValue bitsW s)
    (hH : ∀ w ∈ H, 862 ≤ w ∧ w < 871) (hP : ∀ w ∈ P, 10000 ≤ w ∧ w < 10015)
    (hPW : ∀ w ∈ P, w ∈ windowPaths) (hindex : (tableAddressTree H 0 1).indexWires.dedup = H)
    (hnd : (H ++ P).Nodup) (hhl : H.length ≤ P.length)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((MeasuredClear.measuredClear (clearData site.ports) low (clearHot site)
        (tableAddressTree H 0 1) site.guard (scratch site) P start).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ (clearRegister (portTargets site.ports)))
      (fun s => MeasuredClear.HotClean hot s ∧ Clean windowPaths s ∧
        ∀ p ∈ site.ports, s p.target = (s site.guard && decide (read (p.ref (tableAddressValue bitsW s)) = p.value))) := by
  obtain ⟨hn,hbd,hhot,hmem,hsm,-,-⟩ := kind_facts site hk
  have below := tree_below site hk H P hH hP
  have hl := tableAddressTree_layout H P site.guard 0 1 hhl (tree_geom site hk H P hH hP hnd)
  have hc := MeasuredClear.measuredClear_recycled_coherent (clearData site.ports) read low (clearHot site)
    (tableAddressTree H 0 1) site.guard (scratch site) P hl
    (by intro i j he; apply Fin.ext; rw [hhot i,hhot j] at he; dsimp only [Wire] at he; omega)
    (by
      intro i j he
      have h1 := (hbd _ (hmem j)).1
      have h2 := low_lt i
      rw [← he] at h1
      dsimp only [Wire] at *
      omega)
    (by
      apply List.disjoint_left.mpr
      intro w hw hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      rw [hindex] at hm
      have h1 := below _ (by simp only [List.mem_append,List.mem_cons] at hm ⊢; tauto)
      have h2 := (hbd _ (hmem i)).1
      dsimp only [Wire] at *
      omega)
    (by
      rw [hindex]
      intro hm
      have h1 := below _ (by simp only [List.mem_append,List.mem_cons] at hm ⊢; tauto)
      have h2 := (hbd _ hsm).1
      dsimp only [Wire] at *
      omega)
    (by
      intro hm
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
      rw [hhot i] at hi
      dsimp only [Wire] at hi
      omega)
    (by simpa using hn)
    (by
      rw [clearData_targets,hindex]
      intro w hw hm
      have h1 := below w hw
      have h2 := (hbd _ hm).1
      dsimp only [Wire] at *
      omega)
    (by rw [clearData_targets]; exact hmem)
    start history
  simp only [clearData_targets] at hc
  obtain ⟨cs,aligned,mass⟩ := hc
  refine ⟨cs,aligned.imp ?_,mass⟩
  intro b c hb s hs
  apply hb s
  refine ⟨?_,?_⟩
  · intro w hw
    exact hs.2.1 w (hPW w hw)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa [MeasuredClear.LoadedClear,clearData,hsplit] using hs.2.2 q hq

theorem clear_wellFormed_gen {n} (site : MaskedSite n) (hk : SiteKind site) (H P : List Wire)
    (hH : ∀ w ∈ H, 862 ≤ w ∧ w < 871) (hP : ∀ w ∈ P, 10000 ≤ w ∧ w < 10015)
    (hindex : (tableAddressTree H 0 1).indexWires.dedup = H)
    (hnd : (H ++ P).Nodup) (hhl : H.length ≤ P.length) (start : Nat) :
    (MeasuredClear.measuredClear (clearData site.ports) low (clearHot site)
        (tableAddressTree H 0 1) site.guard (scratch site) P start).WellFormed := by
  obtain ⟨-,hbd,hhot,hmem,hsm,-,-⟩ := kind_facts site hk
  have below := tree_below site hk H P hH hP
  apply MeasuredClear.measuredClear_wellFormed
  · exact tableAddressTree_layout H P site.guard 0 1 hhl (tree_geom site hk H P hH hP hnd)
  · intro i j he; apply Fin.ext; rw [hhot i,hhot j] at he; dsimp only [Wire] at he; omega
  · intro i j he
    have h1 := (hbd _ (hmem j)).1
    have h2 := low_lt i
    rw [← he] at h1
    dsimp only [Wire] at *
    omega
  · rw [hindex]
    intro hm
    have h1 := below _ (by simp only [List.mem_append,List.mem_cons] at hm ⊢; tauto)
    have h2 := (hbd _ hsm).1
    dsimp only [Wire] at *
    omega
  · intro hm
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
    rw [hhot i] at hi
    dsimp only [Wire] at hi
    omega

theorem clear_slots_gen {n} (site : MaskedSite n) (H P : List Wire)
    (hl : (tableAddressTree H 0 1).Layout site.guard P) (start : Nat) :
    (MeasuredClear.measuredClear (clearData site.ports) low (clearHot site)
        (tableAddressTree H 0 1) site.guard (scratch site) P start).gateSlots =
      512 * site.ports.length * 2 ^ H.length + 10 * (tableAddressTree H 0 1).internalNodes + 1140 := by
  rw [MeasuredClear.measuredClear_slots _ _ _ _ _ _ _ hl,MeasuredClear.addressTree_leaves]
  simp [clearData]

end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def clearProgram {n} (site : MaskedSite n) (start : Nat) :=
  MeasuredClear.measuredClear (clearData site.ports) low (clearHot site) (tableAddressTree high 0 1)
    site.guard (scratch site) highPaths start

def clearSource {n} (read : ConstantBit n → Bool) (site : MaskedSite n) : AdaptiveCircuit :=
  (clearProgram site 0).instantiate read Fin.elim0

theorem clearProgram_run {n} (read : ConstantBit n → Bool) (site : MaskedSite n)
    (start : Nat) (history : Fin start → Bool) :
    ((clearProgram site start).instantiate read history).run = (clearSource read site).run := by
  simp only [clearProgram,clearSource,MeasuredClear.measuredClear_run]

def blockRecords {n} : Block n → Nat
  | .plain code => codeRecords windowBits windowPaths windowRoot (normalizeW code)
  | .masked site => codeRecords windowBits windowPaths windowRoot (normalizeW site.prefix) +
      site.ports.length + (MeasuredClear.recordMeasurements
        (MeasuredClear.recordUnaryOps (tableAddressTree high 0 1) site.guard highPaths)+127)

def blockProgram {n} (b : Block n) (start : Nat) : Straight n start (start+blockRecords b) :=
  match b with
  | .plain code => compile windowBits windowPaths windowRoot (normalizeW code) start
  | .masked site => castFinish (by simp [blockRecords,clearData]; omega)
      ((compile windowBits windowPaths windowRoot (normalizeW site.prefix) start).append
        (clearProgram site (start+codeRecords windowBits windowPaths windowRoot (normalizeW site.prefix))))

def records {n} : Code n → Nat
  | [] => 0
  | b::code => blockRecords b + records code

def program {n} : (code : Code n) → (start : Nat) → Straight n start (start+records code)
  | [], _ => .done
  | b::code, start => castFinish (by simp [records]; omega)
      ((blockProgram b start).append (program code (start+blockRecords b)))

def blockSource {n} (read : ConstantBit n → Bool) : Block n → AdaptiveCircuit
  | .plain code => source read windowBits windowPaths windowRoot (normalizeW code)
  | .masked site => (source read windowBits windowPaths windowRoot (normalizeW site.prefix)).seq
      (clearSource read site)

def sourceCode {n} (read : ConstantBit n → Bool) : Code n → AdaptiveCircuit
  | [] => .done
  | b::code => (blockSource read b).seq (sourceCode read code)

theorem blockProgram_run {n} (read : ConstantBit n → Bool) (b : Block n)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgram b start).instantiate read history).run = (blockSource read b).run := by
  cases b with
  | plain code => exact compile_run read _ _ _ _ _ _
  | masked site =>
    rw [blockProgram,castFinish_instantiate,append_run_fixed _ _ _ _ _ (fun h => clearProgram_run read site _ h),
      AdaptiveCircuit.run_seq,compile_run]
    simp only [blockSource,AdaptiveCircuit.run_seq]

theorem program_run {n} (read : ConstantBit n → Bool) (code : Code n)
    (start : Nat) (history : Fin start → Bool) :
    ((program code start).instantiate read history).run = (sourceCode read code).run := by
  induction code generalizing start with
  | nil => rfl
  | cons b code ih =>
    rw [program,castFinish_instantiate,append_run_fixed _ _ _ _ _ (ih _),AdaptiveCircuit.run_seq,blockProgram_run]
    simp only [sourceCode,AdaptiveCircuit.run_seq]

structure SiteGeometry {n} (site : MaskedSite n) : Prop where
  placed : ∀ i ∈ site.code, Placed windowBits windowPaths windowRoot i
  bank : ∀ i ∈ site.code, HotAvoid i
  kind : SiteKind site

/-- The address split uses the original little-endian WEX address. -/
theorem splitAddress (s : BasisState) :
    128*(tableAddressTree high 0 1).routeLabel s + MeasuredClear.hotAddress low s =
      tableAddressValue windowBits s := by
  have h := MeasuredClear.splitAddress_value low high s
  have he : [MeasuredClear.lowN low 0,MeasuredClear.lowN low 1,MeasuredClear.lowN low 2,MeasuredClear.lowN low 3,MeasuredClear.lowN low 4,MeasuredClear.lowN low 5,MeasuredClear.lowN low 6]++high = windowBits := by decide +kernel
  rw [he] at h
  exact h

theorem clearProgram_coherent {n} (read : ConstantBit n → Bool) (site : MaskedSite n) (hg : SiteGeometry site)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((clearProgram site start).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ (clearRegister (portTargets site.ports)))
      (fun s => MeasuredClear.HotClean hot s ∧ Clean windowPaths s ∧
        ∀ p ∈ site.ports, s p.target = (s site.guard && decide (read (p.ref (tableAddressValue windowBits s)) = p.value))) := by
  unfold clearProgram
  exact clear_coherent_gen read site hg.kind windowBits high highPaths splitAddress
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,windowPaths,List.mem_range'_1] at hw ⊢; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel) start history

end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem normalized_simulation {n} (read : ConstantBit n → Bool) (code : WCode n)
    (hp : ∀ i ∈ code, PlacedPair windowBits windowPaths windowRoot i) :
    ∃ cs : List ℂ, List.Forall₂ (SimulationBranch read code windowBits windowPaths windowRoot)
      (source read windowBits windowPaths windowRoot (normalizeW code)).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  obtain ⟨cs,aligned,mass⟩ := pair_source_simulation read windowBits windowPaths windowRoot
    (by simp [windowBits,windowPaths]) (normalizeW code) (pair_placed_normalize _ _ _ _ hp)
  refine ⟨cs,aligned.imp ?_,mass⟩
  intro b c hb
  obtain ⟨m,hm,hb⟩ := hb
  refine ⟨m,by simpa [literalRecords_normalize] using hm,?_⟩
  intro address st hs
  simpa only [specialize_normalize_run] using hb address st hs

theorem masked_run {n} (read : ConstantBit n → Bool) (site : MaskedSite n)
    (hg : SiteGeometry site) (a : Nat) (st : ECDSAAdd.State) (m : List Bool)
    (hs : SimulationValid windowBits windowPaths windowRoot a st)
    (hh : MeasuredClear.HotClean hot st.basis) :
    ECDSAAdd.run ((specialize site.code a).instantiate read) m st =
      let next := ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st
      ⟨next.phase,tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis⟩ := by
  have hp : ∀ i ∈ site.prefix, PlacedPair windowBits windowPaths windowRoot i := by
    intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
  have hhot : ∀ i ∈ site.prefix, HotAvoid i := by
    intro i hi; exact hg.bank i (List.mem_append_left _ hi)
  have hnext := reference_preserves read site.prefix a hp hhot st hs hh m
  have hlast := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
  have hroot : site.guard ∉ portTargets site.ports := List.disjoint_left.mp hlast.2.2 (by simp [lookupRoot])
  simp only [MaskedSite.code,specialize_append,ECDSAAdd.ShorPort.Tmpl.instantiate_append,
    ECDSAAdd.run_append,ECDSAAdd.run_take]
  simpa [specialize,WInstr.specialize] using portTemplate_run read (some site.guard) site.ports a windowRoot
    (m.drop (ECDSAAdd.measurementCount ((specialize site.prefix a).instantiate read)))
    (ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st)
    hlast.2.1 hroot hnext.1.2.2

def BlockSimulation {n} (read : ConstantBit n → Bool) (block : Block n)
    (branch : InstrumentBranch) (c : ℂ) : Prop :=
  ∃ m : List Bool, m.length = literalRecords block.code ∧
    ∀ address st, SimulationValid windowBits windowPaths windowRoot address st →
      MeasuredClear.HotClean hot st.basis → BlockSafe read address block st →
      branch.kraus (Bridge.signedKet st) =
        c • Bridge.signedKet (ECDSAAdd.run (blockReference read address block) m st)

def BlockGeometry {n} : Block n → Prop
  | .plain code => (∀ i ∈ code, PlacedPair windowBits windowPaths windowRoot i) ∧
      (∀ i ∈ code, HotAvoid i)
  | .masked site => SiteGeometry site

theorem block_simulation {n} (read : ConstantBit n → Bool) (block : Block n)
    (hg : BlockGeometry block) :
    ∃ cs : List ℂ, List.Forall₂ (BlockSimulation read block) (blockSource read block).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  cases block with
  | plain code =>
    obtain ⟨cs,aligned,mass⟩ := normalized_simulation read code hg.1
    refine ⟨cs,aligned.imp ?_,mass⟩
    intro b c hb
    obtain ⟨m,hm,hb⟩ := hb
    exact ⟨m,hm,fun address st hs _ _ => hb address st hs⟩
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair windowBits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hhot : ∀ i ∈ site.prefix, HotAvoid i := by
      intro i hi; exact hg.bank i (List.mem_append_left _ hi)
    obtain ⟨preCs,preAligned,preMass⟩ := normalized_simulation read site.prefix hp
    obtain ⟨cs,aligned,mass⟩ := clearProgram_coherent read site hg 0 Fin.elim0
    refine ⟨coherentSeqCoefficients preCs cs,?_,?_⟩
    · rw [blockSource,AdaptiveCircuit.run_seq]
      apply simulationAligned_seq preAligned aligned
      intro b₁ c₁ b₂ c₂ h₁ h₂
      obtain ⟨m,hm,h₁⟩ := h₁
      refine ⟨m,?_,?_⟩
      · simpa [Block.code,MaskedSite.code,literalRecords] using hm
      · intro a st hs hh hsafe
        let next := ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st
        have hn := reference_preserves read site.prefix a hp hhot st hs hh m
        have hrun := masked_run read site hg a st m hs hh
        have hclean : Clean (portTargets site.ports)
            (tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis) := by
          have h := hsafe m
          rw [hrun] at h
          exact h
        have hlast := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
        have hvalid : MeasuredClear.HotClean hot next.basis ∧ Clean windowPaths next.basis ∧
            ∀ p ∈ site.ports, next.basis p.target = (next.basis site.guard &&
              decide (read (p.ref (tableAddressValue windowBits next.basis)) = p.value)) := by
          refine ⟨hn.2,hn.1.1,?_⟩
          rw [hn.1.2.1]
          exact loaded_of_clean_unload read site.ports a site.guard next.basis hlast.2.1 hclean
        have hclear : b₂.kraus (ket next.basis) =
            c₂ • ket (tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis) := by
          rw [← clear_eq_unload read site.ports a site.guard next.basis hclean]
          simpa [ket] using h₂ next.basis hvalid
        have hsigned : b₂.kraus (Bridge.signedKet next) = c₂ •
            Bridge.signedKet (ECDSAAdd.run ((specialize site.code a).instantiate read) m st) := by
          rw [hrun]
          change b₂.kraus (Bridge.signedKet next) = c₂ • Bridge.signedKet
            ⟨next.phase,tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis⟩
          cases hphase : next.phase <;> simp [Bridge.signedKet,hphase,hclear,map_neg]
        change b₂.kraus (b₁.kraus (Bridge.signedKet st)) = _
        rw [h₁ a st hs,map_smul,hsigned]
        simp [smul_smul,blockReference,Block.code]
    · rw [simulationCoefficients_mass,preMass,mass]
      norm_num

end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem block_placed {n} (b : Block n) (hg : BlockGeometry b) :
    (∀ i ∈ b.code, PlacedPair windowBits windowPaths windowRoot i) ∧
      (∀ i ∈ b.code, HotAvoid i) := by
  cases b with
  | plain code => exact hg
  | masked site => exact ⟨fun i hi => placed_implies_pair _ _ _ _ (hg.placed i hi),hg.bank⟩

def Simulation {n} (read : ConstantBit n → Bool) (code : Code n)
    (b : InstrumentBranch) (c : ℂ) : Prop :=
  ∃ m : List Bool, m.length = literalRecords (erase code) ∧
    ∀ a st, SimulationValid windowBits windowPaths windowRoot a st →
      MeasuredClear.HotClean hot st.basis → Safe read a code st →
      b.kraus (Bridge.signedKet st) = c • Bridge.signedKet (ECDSAAdd.run (reference read a code) m st)

theorem source_simulation {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b) :
    ∃ cs : List ℂ, List.Forall₂ (Simulation read code) (sourceCode read code).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  induction code with
  | nil =>
    refine ⟨[1],.cons ?_ .nil,by simp⟩
    exact ⟨[],rfl,fun a st _ _ _ => by simp [reference,erase,specialize,ECDSAAdd.ShorPort.Tmpl.instantiate,ECDSAAdd.run]⟩
  | cons b code ih =>
    obtain ⟨cs₁,h₁,mass₁⟩ := block_simulation read b (hg b (by simp))
    obtain ⟨cs₂,h₂,mass₂⟩ := ih (fun c hc => hg c (by simp [hc]))
    have geo := block_placed b (hg b (by simp))
    refine ⟨coherentSeqCoefficients cs₁ cs₂,?_,?_⟩
    · rw [sourceCode,AdaptiveCircuit.run_seq]
      apply simulationAligned_seq h₁ h₂
      intro b₁ c₁ b₂ c₂ hb₁ hb₂
      obtain ⟨m₁,len₁,run₁⟩ := hb₁
      obtain ⟨m₂,len₂,run₂⟩ := hb₂
      refine ⟨m₁++m₂,?_,?_⟩
      · simp [erase,List.length_append,len₁,len₂]
      · intro a st hs hh hsafe
        have hm : m₁.length = ECDSAAdd.measurementCount (blockReference read a b) :=
          len₁.trans (specialize_counts read b.code a).2.symm
        have hn := reference_preserves read b.code a geo.1 geo.2 st hs hh m₁
        change SimulationValid windowBits windowPaths windowRoot a
            (ECDSAAdd.run (blockReference read a b) m₁ st) ∧ MeasuredClear.HotClean hot
            (ECDSAAdd.run (blockReference read a b) m₁ st).basis at hn
        change b₂.kraus (b₁.kraus (Bridge.signedKet st)) = _
        rw [run₁ a st hs hh hsafe.1,map_smul,run₂ a (ECDSAAdd.run (blockReference read a b) m₁ st) hn.1 hn.2 (hsafe.2 m₁ hm),
          reference_cons,run_append_records _ _ m₁ m₂ st hm]
        simp [smul_smul]
    · rw [simulationCoefficients_mass,mass₁,mass₂]
      norm_num

/-- All addresses share one normalized branch coefficient list. -/
theorem program_coherent {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b)
    (Valid : BasisState → Prop) (result : BasisState → BasisState)
    (hsafe : ∀ s, Valid s → Safe read (tableAddressValue windowBits s) code ⟨false,s⟩)
    (hrun : ∀ s, Valid s → ∀ m,
      ECDSAAdd.run (reference read (tableAddressValue windowBits s) code) m ⟨false,s⟩ = ⟨false,result s⟩)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((program code start).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ result)
      (fun s => Clean windowPaths s ∧ s windowRoot = true ∧ MeasuredClear.HotClean hot s ∧ Valid s) := by
  obtain ⟨cs,aligned,mass⟩ := source_simulation read code hg
  refine ⟨cs,?_,mass⟩
  rw [program_run]
  apply aligned.imp
  intro b c hb s hs
  obtain ⟨m,_,h⟩ := hb
  have he := h (tableAddressValue windowBits s) ⟨false,s⟩ ⟨hs.1,rfl,hs.2.1⟩ hs.2.2.1 (hsafe s hs.2.2.2)
  rw [Bridge.signedKet_false,hrun s hs.2.2.2 m,Bridge.signedKet_false] at he
  simpa [ket] using he

end
end ShorECDLP.Entrant.WEXUnlookup



namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] ECDSAAdd.run

def tightRow : Code 32768 := [.plain (wLiteral [.X 838])] ++ finite streamLayout probeRows ++
  [.plain (wLiteral [.X 838])]
@[simp] theorem erase_tightRow : erase tightRow = tightReferenceRow probeRows := by
  unfold tightRow
  rw [erase_append,erase_append,erase_finite,erase_plain]
  rfl

/-- The parent's block row (scratch unloads as reference traversals); kept for its safety proof. -/
def portFused3 : Code 32768 := [.plain (portPrefixCode probeRows)] ++ generic streamLayout probeRows ++
  [.plain (portSuffixCodeD probeRows)]

def row3 : Code 32768 := [.plain (wLiteral [.X 838])] ++ portFused3 ++
  [.plain (wLiteral [.X 838])]

theorem row3_masked_tight (site : MaskedSite 32768) (hb : Block.masked site ∈ row3) :
    Block.masked site ∈ tightRow := by
  simpa [row3,tightRow,portFused3,finite] using hb


theorem hot_outside_source (i : Fin 128) : hot i ∉ WEX.sourceSupport := by
  rw [sourceSupport_mem]
  simp only [fixedPort,oldWork,hot]
  omega

theorem row_hotavoid : ∀ i ∈ clearReferenceRow probeRows, HotAvoid i := by
  intro i hi
  cases i with
  | literal p =>
    have hs : ECDSAAdd.wires p ⊆ sourceSupport.toFinset := by
      exact clearReferenceRow_literal_source p hi
    intro j hj
    exact hot_outside_source j (List.mem_toFinset.mp (hs hj))
  | lookup c ps =>
    have hn : WInstr.lookup c ps ∈ normalizeW (clearReferenceRow probeRows) := List.mem_map.mpr ⟨.lookup c ps,hi,rfl⟩
    have h := List.all_eq_true.mp clearReferenceRow_sourceLookupOK _ hn
    have h : (∀ q ∈ c, fixedPort q ∨ oldWork q) ∧
        (∀ w ∈ portTargets ps, fixedPort w ∨ oldWork w) := by
      simpa [sourceLookupOK,List.all_eq_true] using h
    intro j hj
    exact hot_outside_source j ((sourceSupport_mem _).mpr (h.2 _ hj))

theorem block_mem_erase {n} (code : Code n) (b : Block n) (hb : b ∈ code) (i : WInstr n) (hi : i ∈ b.code) :
    i ∈ erase code := List.mem_flatMap.mpr ⟨b,hb,hi⟩

def Shared {n} : Block n → Prop
  | .plain _ => True
  | .masked site => portTargets site.ports = List.range' 14115 256 ∧ site.guard = 14113

theorem const_shared {n} (r : List Wire) (refs : Nat → Nat → ConstantBit n) :
    Shared (.masked (constSite streamLayout r refs)) := by
  change portTargets (indexedPorts (streamLayout.recoveryConstant r).src refs true) = _ ∧ _
  rw [indexed_targets]
  change streamLayout.dialogPool.take 256 = List.range' 14115 256 ∧ streamLayout.core.generic = 14113
  constructor <;> decide +kernel

@[simp] theorem shared_plain {n} (code : WCode n) : Shared (.plain code) := True.intro

theorem row3_shared : ∀ b ∈ row3, Shared b := by
  simp [row3,portFused3,generic,core,recovery,constAdd,const_shared]

theorem tightRow_safe_of_boundary (read : ConstantBit 32768 → Bool) (address : Nat)
    (R : Point) {cx cy : ECDSAAdd.Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (hr : RowReads read (probeRows address) (.some hc))
    (h₁ : cy ≠ -cy) (h₂ : exceptionBit (.some hc) = true)
    (hD : (.some hc : Point)+.some hc ≠ 0)
    (hDo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0)
    (s : BasisState) (hs : PointDialogBoundary streamLayout R true (fun _=>false) (flipInfinity s)) :
    Safe read address tightRow ⟨false,s⟩ := by
  change True ∧ _
  refine ⟨True.intro,?_⟩
  intro m _
  have he : ECDSAAdd.run (blockReference read address (.plain (wLiteral [.X 838]))) m ⟨false,s⟩ =
      ⟨false,flipInfinity s⟩ := by
    simp only [blockReference,Block.code,specialize_literal,ECDSAAdd.ShorPort.Tmpl.instantiate_lit]
    exact flip_run _ _
  rw [he]
  apply safe_append _ _ _ _ _
  · exact finite_safe read streamLayout streamLayout_widths streamLayout_nodup probeRows address R hc hr
      h₁ h₂ hD hDo true ⟨false,flipInfinity s⟩ hs
  · intro m hm
    exact safe_plain _ _ _ _

theorem safe_tail_swap {n} (read : ConstantBit n → Bool) (address : Nat) (p q x : WCode n) (pre : Code n)
    (st : ECDSAAdd.State) (h : Safe read address (pre ++ [Block.plain p,Block.plain x]) st) :
    Safe read address (pre ++ [Block.plain q,Block.plain x]) st := by
  induction pre generalizing st with
  | nil => exact ⟨True.intro,fun _ _ => ⟨True.intro,fun _ _ => True.intro⟩⟩
  | cons b pre ih =>
    simp only [List.cons_append,Safe] at h ⊢
    exact ⟨h.1,fun m hm => ih _ (h.2 m hm)⟩

theorem safe_head_swap_run {n} (read : ConstantBit n → Bool) (address : Nat) (x p q : WCode n) (rest : Code n)
    (st : ECDSAAdd.State)
    (hrec : ECDSAAdd.measurementCount ((specialize q address).instantiate read) =
      ECDSAAdd.measurementCount ((specialize p address).instantiate read))
    (hrun : ∀ k m, ECDSAAdd.run ((specialize q address).instantiate read) m
        (ECDSAAdd.run ((specialize x address).instantiate read) k st) =
      ECDSAAdd.run ((specialize p address).instantiate read) m
        (ECDSAAdd.run ((specialize x address).instantiate read) k st))
    (h : Safe read address (Block.plain x :: Block.plain p :: rest) st) :
    Safe read address (Block.plain x :: Block.plain q :: rest) st := by
  simp only [Safe] at h ⊢
  refine ⟨h.1, fun k hk => ⟨True.intro, fun m hm => ?_⟩⟩
  have hm' : m.length = ECDSAAdd.measurementCount ((specialize p address).instantiate read) := hm.trans hrec
  have h3 := (h.2 k hk).2 m hm'
  have e := hrun k m
  simp only [blockReference, Block.code] at h3 ⊢
  rw [e]
  exact h3

theorem row3_safe_of_boundary (read : ConstantBit 32768 → Bool) (address : Nat)
    (R : Point) {cx cy : ECDSAAdd.Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (hr : RowReads read (probeRows address) (.some hc))
    (h₁ : cy ≠ -cy) (h₂ : exceptionBit (.some hc) = true)
    (hD : (.some hc : Point)+.some hc ≠ 0)
    (hDo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0)
    (s : BasisState) (hs : PointDialogBoundary streamLayout R true (fun _=>false) (flipInfinity s)) :
    Safe read address row3 ⟨false,s⟩ := by
  have h := tightRow_safe_of_boundary read address R hc hr h₁ h₂ hD hDo s hs
  have e₁ : tightRow = Block.plain (wLiteral [.X 838]) ::
      Block.plain (prefixCode streamLayout probeRows) ::
        (generic streamLayout probeRows ++ [Block.plain (suffixCode streamLayout probeRows)] ++
          [Block.plain (wLiteral [.X 838])]) := by
    simp [tightRow,finite,List.append_assoc]
  rw [e₁] at h
  have hop := row_opposite read probeRows address hc hr h₁
  have h' := safe_head_swap_run read address _ _ (WEX.portPrefixCode probeRows) _ ⟨false,s⟩
    (WEX.portPrefix_records read probeRows address)
    (fun k m => by
      have he : ECDSAAdd.run ((specialize (wLiteral (n := 32768) [.X 838]) address).instantiate read) k ⟨false,s⟩ =
          ⟨false,flipInfinity s⟩ := by
        simp only [specialize_literal,ECDSAAdd.ShorPort.Tmpl.instantiate_lit]
        exact flip_run _ _
      rw [he]
      exact WEX.portPrefix_run read probeRows address hop m _
        (fun w hw => (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hs.clean w (WEX.scrWires_pool w hw))) h
  have e₂ : Block.plain (wLiteral [.X 838]) :: Block.plain (WEX.portPrefixCode probeRows) ::
        (generic streamLayout probeRows ++ [Block.plain (suffixCode streamLayout probeRows)] ++
          [Block.plain (wLiteral [.X 838])]) =
      ([Block.plain (wLiteral [.X 838])] ++ Block.plain (WEX.portPrefixCode probeRows) ::
        generic streamLayout probeRows) ++
        [Block.plain (suffixCode streamLayout probeRows),Block.plain (wLiteral [.X 838])] := by
    simp [List.append_assoc]
  have e₃ : row3 = ([Block.plain (wLiteral [.X 838])] ++ Block.plain (WEX.portPrefixCode probeRows) ::
        generic streamLayout probeRows) ++
        [Block.plain (portSuffixCodeD probeRows),Block.plain (wLiteral [.X 838])] := by
    simp [row3,portFused3,List.append_assoc]
  rw [e₂] at h'
  rw [e₃]
  exact safe_tail_swap read address _ _ _ _ _ h'

/-- The three literal comparisons before the scratch site. -/
def scrHead : WCode 32768 := wLiteral ([.CX streamLayout.control streamLayout.core.double]) ++
  wLiteral ([.CX streamLayout.control streamLayout.core.equalX]) ++
  wLiteral (zeroFlag streamLayout.point.finite streamLayout.control streamLayout.infinitySelect)

/-- The output comparison word, loaded and cleared under the window root around the corners. -/
def scrDSite : MaskedSite 32768 := ⟨windowRoot, WEX.scrDPorts probeRows, WEX.sfxMidF probeRows⟩

theorem scrDSite_code : scrDSite.code = [.lookup (some windowRoot) (WEX.scrDPorts probeRows)] ++
    WEX.sfxMidF probeRows ++ [.lookup (some windowRoot) (WEX.scrDPorts probeRows)] := rfl

/-- Both comparison scratch words form masked sites: their unloads become measured clears. -/
def portFused : Code 32768 := [.plain scrHead,.masked (WEX.scrInSite probeRows),
    .plain (wLiteral (pointDialogGenericFlag streamLayout))] ++ generic streamLayout probeRows ++
  [.masked scrDSite, .plain WEX.sfxTailF]

theorem erase_portFused : erase portFused = WEX.portFinite6 probeRows := by
  unfold portFused
  rw [erase_append,erase_append,erase_generic]
  simp only [erase,List.flatMap_cons,List.flatMap_nil,Block.code,List.append_nil,WEX.portFinite6,
    WEX.portPrefixCode4,scrHead,WEX.portSuffixCodeF,scrDSite_code,List.append_assoc]

def row : Code 32768 := [.plain (wLiteral [.X 838])] ++ portFused ++
  [.plain (wLiteral [.X 838])]

@[simp] theorem erase_row : erase row = clearReferenceRow probeRows := by
  unfold row
  rw [erase_append,erase_append,erase_portFused,erase_plain,clearReferenceRow_eq]

theorem row_masked (site : MaskedSite 32768) (hb : Block.masked site ∈ row) :
    Block.masked site ∈ row3 ∨ site = WEX.scrInSite probeRows ∨ site = scrDSite := by
  simp only [row,portFused,row3,portFused3,List.mem_append,List.mem_cons,List.not_mem_nil,
    Block.masked.injEq,reduceCtorEq,or_false,false_or] at hb ⊢
  tauto

theorem scrDMiddle_litOnly : WEX.LitOnly WEX.scrDMiddle := by
  have hz := WEX.litOnly_zeroWith (n := 32768)
    (wPairTailBare (yLow streamLayout) streamLayout.infinitySelect streamLayout.core.equalNegY)
    (fun w => WEX.litOnly_wLiteral _) streamLayout.control (pairPorts streamLayout)
  unfold WEX.scrDMiddle
  exact WEX.litOnly_append (WEX.litOnly_append (WEX.litOnly_append (WEX.litOnly_append (WEX.litOnly_append
    (WEX.litOnly_wLiteral _) hz) (WEX.litOnly_wLiteral _)) (WEX.litOnly_wLiteral _)) (WEX.litOnly_wLiteral _))
    (WEX.litOnly_wLiteral _)

theorem scrDSite_lookup (c : Option Wire) (ps : List (LookupPort 32768))
    (hi : WInstr.lookup c ps ∈ scrDSite.code) :
    ps = WEX.scrDPorts probeRows ∨ ps = WEX.scrCPorts probeRows := by
  rw [scrDSite_code] at hi
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with (h | h) | h
  · cases h; exact Or.inl rfl
  · simp only [WEX.sfxMidF, List.mem_append] at h
    rcases h with (h | h) | h
    · rw [WEX.cornersE_split] at h
      simp [wLiteral, WEX.sfxCC] at h
      exact Or.inr h.2
    · simp [wLiteral] at h
    · obtain ⟨p, hp⟩ := scrDMiddle_litOnly _ h
      cases hp
  · cases h; exact Or.inl rfl

theorem scrD_placed (bits : List Wire)
    (hp : ∀ i ∈ scrDSite.code, PlacedPair bits windowPaths windowRoot i) :
    ∀ i ∈ scrDSite.code, Placed bits windowPaths windowRoot i := by
  intro i hi
  have hpp := hp i hi
  cases i with
  | literal q => exact hpp
  | lookup c ps =>
    refine ⟨hpp.1,?_,hpp.2.2.2⟩
    rcases scrDSite_lookup c ps hi with rfl | rfl
    · rw [WEX.scrDPorts_targets]
      exact scrAllWires_nodup
    · rw [WEX.scrCPorts, WEX.scr_point_targets]
      exact pointTargets_nodup

theorem scr_placed (bits : List Wire)
    (hp : ∀ i ∈ (WEX.scrInSite probeRows).code, PlacedPair bits windowPaths windowRoot i) :
    ∀ i ∈ (WEX.scrInSite probeRows).code, Placed bits windowPaths windowRoot i := by
  intro i hi
  have hpp := hp i hi
  cases i with
  | literal q => exact hpp
  | lookup c ps =>
    have hps : ps = WEX.scrInPorts probeRows := by
      rw [WEX.scrInSite_code] at hi
      simp [wLiteral] at hi
      tauto
    refine ⟨hpp.1,?_,hpp.2.2.2⟩
    rw [hps,WEX.scrInPorts_targets]
    exact WEX.scrWires_nodup

theorem safe_split_masked {n} (read : ConstantBit n → Bool) (address : Nat) (x A F P : WCode n)
    (S : MaskedSite n) (rest : Code n) (st : ECDSAAdd.State)
    (hrec : ECDSAAdd.measurementCount ((specialize P address).instantiate read) =
      ECDSAAdd.measurementCount ((specialize A address).instantiate read) +
      ECDSAAdd.measurementCount ((specialize S.code address).instantiate read) +
      ECDSAAdd.measurementCount ((specialize F address).instantiate read))
    (hrun : ∀ k a m f, a.length = ECDSAAdd.measurementCount ((specialize A address).instantiate read) →
      m.length = ECDSAAdd.measurementCount ((specialize S.code address).instantiate read) →
      ECDSAAdd.run ((specialize P address).instantiate read) (a ++ m ++ f)
          (ECDSAAdd.run ((specialize x address).instantiate read) k st) =
        ECDSAAdd.run ((specialize F address).instantiate read) f
          (ECDSAAdd.run ((specialize S.code address).instantiate read) m
            (ECDSAAdd.run ((specialize A address).instantiate read) a
              (ECDSAAdd.run ((specialize x address).instantiate read) k st))))
    (hsafe : ∀ k a, BlockSafe read address (Block.masked S)
      (ECDSAAdd.run ((specialize A address).instantiate read) a
        (ECDSAAdd.run ((specialize x address).instantiate read) k st)))
    (h : Safe read address (Block.plain x :: Block.plain P :: rest) st) :
    Safe read address (Block.plain x :: Block.plain A :: Block.masked S :: Block.plain F :: rest) st := by
  simp only [Safe] at h ⊢
  refine ⟨h.1,fun k hk => ⟨True.intro,fun a ha => ⟨hsafe k a,fun m hm => ⟨True.intro,fun f hf => ?_⟩⟩⟩⟩
  simp only [blockReference,Block.code] at h hk ha hm hf ⊢
  have h3 := (h.2 k hk).2 (a ++ m ++ f) (by simp only [List.length_append,ha,hm,hf,hrec])
  rw [hrun k a m f ha hm] at h3
  exact h3

theorem safe_tail_masked {n} (read : ConstantBit n → Bool) (address : Nat) (pre : Code n)
    (S : MaskedSite n) (T x p : WCode n) (st : ECDSAAdd.State)
    (h : Safe read address (pre ++ [Block.plain p,Block.plain x]) st)
    (hS : ∀ m, m.length = ECDSAAdd.measurementCount (reference read address pre) →
      BlockSafe read address (Block.masked S) (ECDSAAdd.run (reference read address pre) m st)) :
    Safe read address (pre ++ [Block.masked S,Block.plain T,Block.plain x]) st := by
  induction pre generalizing st with
  | nil =>
    refine ⟨?_,fun _ _ => ⟨True.intro,fun _ _ => ⟨True.intro,fun _ _ => True.intro⟩⟩⟩
    have h0 := hS [] (by simp [reference,erase,specialize,ECDSAAdd.ShorPort.Tmpl.instantiate,ECDSAAdd.measurementCount])
    simpa [reference,erase,specialize,ECDSAAdd.ShorPort.Tmpl.instantiate,ECDSAAdd.run] using h0
  | cons b pre ih =>
    simp only [List.cons_append,Safe] at h ⊢
    refine ⟨h.1,fun m hm => ih _ (h.2 m hm) ?_⟩
    intro m' hm'
    have h1 := hS (m ++ m') (by
      rw [reference_cons,ECDSAAdd.measurementCount_append,List.length_append,hm,hm'])
    rwa [reference_cons,run_append_records _ _ m m' st hm] at h1

theorem row_safe_of_boundary (read : ConstantBit 32768 → Bool) (address : Nat)
    (R : Point) {cx cy : ECDSAAdd.Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (hr : RowReads read (probeRows address) (.some hc))
    (h₁ : cy ≠ -cy) (h₂ : exceptionBit (.some hc) = true)
    (hD : (.some hc : Point)+.some hc ≠ 0)
    (hDo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0)
    (s : BasisState) (hs : PointDialogBoundary streamLayout R true (fun _=>false) (flipInfinity s))
    (hroot : s windowRoot = true) :
    Safe read address row ⟨false,s⟩ := by
  have h := row3_safe_of_boundary read address R hc hr h₁ h₂ hD hDo s hs
  have e3 : row3 = Block.plain (wLiteral [.X 838]) :: Block.plain (WEX.portPrefixCode probeRows) ::
      (generic streamLayout probeRows ++ [Block.plain (portSuffixCodeD probeRows),Block.plain (wLiteral [.X 838])]) := by
    simp [row3,portFused3,List.append_assoc]
  rw [e3] at h
  have h := safe_tail_swap read address (portSuffixCodeD probeRows) (portSuffixCodeE probeRows) (wLiteral [.X 838])
    (Block.plain (wLiteral [.X 838]) :: Block.plain (WEX.portPrefixCode probeRows) :: generic streamLayout probeRows)
    ⟨false,s⟩ h
  have hx (k : List Bool) : ECDSAAdd.run ((specialize (wLiteral (n := 32768) [.X 838]) address).instantiate read) k
      ⟨false,s⟩ = ⟨false,flipInfinity s⟩ := by
    simp only [specialize_literal,ECDSAAdd.ShorPort.Tmpl.instantiate_lit]
    exact flip_run _ _
  have hA : (specialize scrHead address).instantiate read = WEX.scrInHead := WEX.portPrefix_head read address
  have hroot' : (flipInfinity s) windowRoot = true := by
    have hne : (838 : Wire) ≠ windowRoot := by decide
    simpa [flipInfinity,ECDSAAdd.writeBit,hne] using hroot
  have hclean : ∀ w ∈ WEX.scrWires, flipInfinity s w = false :=
    fun w hw => (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hs.clean w (WEX.scrWires_pool w hw)
  have e5 : (specialize (WEX.portPrefixCode4 probeRows) address).instantiate read =
      (specialize scrHead address).instantiate read ++
        (specialize (WEX.scrInSite probeRows).code address).instantiate read ++
        (specialize (wLiteral (n := 32768) (pointDialogGenericFlag streamLayout)) address).instantiate read := by
    simp only [WEX.portPrefixCode4,scrHead,specialize_append,ECDSAAdd.ShorPort.Tmpl.instantiate_append,
      List.append_assoc]
  have hold : Safe read address (Block.plain (wLiteral [.X 838]) :: Block.plain scrHead ::
      Block.masked (WEX.scrInSite probeRows) :: Block.plain (wLiteral (pointDialogGenericFlag streamLayout)) ::
      (generic streamLayout probeRows ++ [Block.plain (portSuffixCodeE probeRows),Block.plain (wLiteral [.X 838])]))
      ⟨false,s⟩ := by
   apply safe_split_masked read address _ _ _ _ _ _ _ _ _ _ h
   · rw [← WEX.portPrefix4_records,e5]
     simp only [ECDSAAdd.measurementCount_append]
   · intro k a m f ha hm
     rw [hx,← WEX.portPrefix4_eq3 read probeRows address _ _ hroot',e5,
       run_append_records _ _ (a ++ m) f _ (by simp only [List.length_append,ECDSAAdd.measurementCount_append,ha,hm]),
       run_append_records _ _ a m _ ha]
   · intro k a m w hw
     rw [hx] at *
     change w ∈ portTargets (WEX.scrInPorts probeRows) at hw
     rw [WEX.scrInPorts_targets] at hw
     apply WEX.scrInSite_clean read probeRows address m _ _ _ w hw
     · rw [hA,ECDSAAdd.run_preserves_outside _ _ _ _ WEX.scrInHead_root]
       exact hroot'
     · intro v hv
       rw [hA,ECDSAAdd.run_preserves_outside _ _ _ _ (WEX.scrInHead_avoid v hv)]
       exact hclean v hv
  have e7 : row = ([Block.plain (wLiteral [.X 838]),Block.plain scrHead,Block.masked (WEX.scrInSite probeRows),
      Block.plain (wLiteral (pointDialogGenericFlag streamLayout))] ++ generic streamLayout probeRows) ++
      [Block.masked scrDSite,Block.plain WEX.sfxTailF,Block.plain (wLiteral [.X 838])] := by
    simp [row,portFused,List.append_assoc]
  have eh : erase ([Block.plain (wLiteral [.X 838]),Block.plain scrHead,Block.masked (WEX.scrInSite probeRows),
      Block.plain (wLiteral (pointDialogGenericFlag streamLayout))] ++ generic streamLayout probeRows) =
      WEX.row6Head probeRows := by
    rw [erase_append,erase_generic]
    simp only [erase,List.flatMap_cons,List.flatMap_nil,Block.code,List.append_nil,WEX.row6Head,
      WEX.portPrefixCode4,scrHead,List.append_assoc]
  have hplH : ∀ i ∈ WEX.row6Head probeRows, PlacedPair windowBits windowPaths windowRoot i := by
    intro i hi
    apply WEX.portRow6_placed
    rw [(WEX.portRow6_shape probeRows).2]
    exact List.mem_append_left _ hi
  rw [e7]
  apply safe_tail_masked read address _ scrDSite WEX.sfxTailF _ (portSuffixCodeE probeRows) ⟨false,s⟩
    (by simpa only [List.cons_append,List.nil_append,List.append_assoc] using hold)
  intro m _ k w hw
  have href : reference read address ([Block.plain (wLiteral [.X 838]),Block.plain scrHead,
      Block.masked (WEX.scrInSite probeRows),Block.plain (wLiteral (pointDialogGenericFlag streamLayout))] ++
      generic streamLayout probeRows) = (specialize (WEX.row6Head probeRows) address).instantiate read := by
    rw [reference,eh]
  rw [href]
  change w ∈ portTargets (WEX.scrDPorts probeRows) at hw
  rw [WEX.scrDPorts_targets] at hw
  exact WEX.scrD_clean read address k _
    (WEX.root_preserves read windowBits windowPaths windowRoot _ address hplH ⟨false,s⟩ hroot m)
    (WEX.row6Head_scr read probeRows address R hc hr h₁ h₂ hD hDo s hs hroot m) w hw

theorem row_geometry : ∀ b ∈ row, BlockGeometry b := by
  intro b hb
  have hp : ∀ i ∈ b.code, PlacedPair windowBits windowPaths windowRoot i := by
    intro i hi
    exact clearReferenceRow_placed i (erase_row ▸ block_mem_erase row b hb i hi)
  have hh : ∀ i ∈ b.code, HotAvoid i := by
    intro i hi
    exact row_hotavoid i (erase_row ▸ block_mem_erase row b hb i hi)
  cases b with
  | plain code => exact ⟨hp,hh⟩
  | masked site =>
    rcases row_masked site hb with h3 | hs | hs
    · have ht := row3_masked_tight site h3
      have hq : ∀ i ∈ (Block.masked site).code, Placed windowBits windowPaths windowRoot i := by
        intro i hi
        exact tightReferenceRow_placed probeRows i (erase_tightRow ▸ block_mem_erase tightRow _ ht i hi)
      exact ⟨hq,hh,Or.inl (row3_shared _ h3)⟩
    · subst hs
      exact ⟨scr_placed windowBits hp,hh,Or.inr (Or.inl ⟨WEX.scrInPorts_targets probeRows,rfl⟩)⟩
    · subst hs
      exact ⟨scrD_placed windowBits hp,hh,Or.inr (Or.inr (Or.inr (Or.inl ⟨WEX.scrDPorts_targets probeRows,rfl⟩)))⟩


theorem row_safe (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (hQ : ShorECDLP.order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (s : BasisState) (hs : liveReady s) :
    Safe (readConstant coeffs Q) (tableAddressValue windowBits s) row ⟨false,s⟩ := by
  let a := tableAddressValue windowBits s
  let C := Single.Physical.tablePoint coeffs Q a
  have hC : C ≠ 0 := hn _
  have hord : ShorECDLP.order • C = 0 := Single.Physical.tablePoint_order coeffs Q hQ a
  obtain ⟨P,hP⟩ := hs.1.2
  have work : ECDSAAdd.regValue streamLayout.work s = 0 :=
    (regValue_zero _ _).mpr (fun w hw => hs.2.1 w (List.mem_append_left _ hw))
  have h838 : (838 : Wire) ∉ streamLayout.work := by
    intro hm; have h := streamWork_lower _ hm; norm_num at h
  have pool : ECDSAAdd.regValue streamLayout.work (flipInfinity s) = 0 :=
    (reg_update_outside _ _ _ _ h838).trans work
  have clean (w : Wire) (hw : w ∈ streamLayout.inPlaceFlags ++ streamLayout.dialogPool) :
      flipInfinity s w = false := (regValue_zero _ _).mp pool w (one_boundary_work_subset streamLayout hw)
  have initial : PointDialogBoundary streamLayout (Bridge.toB P) true (fun _=>false) (flipInfinity s) := by
    refine ⟨flipInfinity_holds s (Bridge.toB P) (StreamPoint.of_coordinates s P hs.1.1.1.1 hP),?_,?_,?_⟩
    · simpa [streamLayout_control,flipInfinity,ECDSAAdd.writeBit] using hs.1.1.1.2
    · intro w hw; exact clean w (by simp [hw])
    · exact (regValue_zero _ _).mpr (fun w hw => clean w (by simp [hw]))
  cases he : Bridge.toB C with
  | zero =>
    have hzero : C = 0 := congrArg ECDSAAdd.ShorPort.toA he
    exact (hC hzero).elim
  | @some cx cy hc =>
    have ce : C = toA (.some hc) := congrArg toA he
    have hr : RowReads (readConstant coeffs Q) (probeRows a) (.some hc) :=
      readConstant_rowReads coeffs Q _ _ ce
    have ho : ShorECDLP.order • (.some hc : Point) = 0 := by rw [← he]; exact hord
    have hp2 := torsion_unit_remainder_ne_zero (.some hc) ShorECDLP.order 2
      (WeierstrassCurve.Affine.Point.some_ne_zero hc) ho (by norm_num [ShorECDLP.order])
    have hp3 := torsion_unit_remainder_ne_zero (.some hc) ShorECDLP.order 3
      (WeierstrassCurve.Affine.Point.some_ne_zero hc) ho (by norm_num [ShorECDLP.order])
    have hd : (.some hc : Point)+.some hc ≠ 0 := by simpa only [two_nsmul] using hp2
    have ht : (.some hc : Point)+.some hc+.some hc ≠ 0 := by
      simpa only [show (3 : Nat) = 2+1 from rfl,succ_nsmul,two_nsmul] using hp3
    have en := enables_true hc hd ht
    have hdo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0 := by rw [nsmul_add,ho,zero_add]
    exact row_safe_of_boundary (readConstant coeffs Q) a (Bridge.toB P) hc hr en.1 en.2 hd hdo s initial hs.2.2

end
end ShorECDLP.Entrant.WEXUnlookup


namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.literalToffolis WEX.literalRecords WEX.codeRecords
  WEX.portOps lookupMeasurements unaryLookupOps tableAddressTree Straight.instantiate AdaptiveCircuit.tCount
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps program blockProgram clearProgram


def blockCCX {n} : Block n → Nat
  | .plain code => literalToffolis (normalizeW code) + traversals code * 32767
  | .masked site => literalToffolis (normalizeW site.prefix) + traversals site.prefix * 32767 + 375

def blockMasks {n} : Block n → Nat
  | .plain _ => 0
  | .masked _ => 1

def ccx {n} : Code n → Nat
  | [] => 0
  | b::code => blockCCX b + ccx code

def masks {n} : Code n → Nat
  | [] => 0
  | b::code => blockMasks b + masks code

theorem site_high_layout {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    (tableAddressTree high 0 1).Layout site.guard highPaths := by
  apply tableAddressTree_layout _ _ _ _ _ (by decide +kernel)
  rcases (kind_facts site hg.kind).2.2.2.2.2.1 with h | h <;> rw [h] <;> decide +kernel

theorem high_nodes : (tableAddressTree high 0 1).internalNodes = 255 := by
  have h := tableAddressTree_nodes high 0 1
  have hl : high.length = 8 := by decide +kernel
  rw [hl] at h
  norm_num at h
  omega

theorem clearProgram_tCount {n} (read : ConstantBit n → Bool) (site : MaskedSite n) (hg : SiteGeometry site)
    (start : Nat) (history : Fin start → Bool) :
    ((clearProgram site start).instantiate read history).tCount = 2625 := by
  rw [clearProgram,MeasuredClear.measuredClear_tCount _ _ _ _ _ _ _ (site_high_layout site hg),high_nodes]

theorem clearProgram_slots {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    (clearProgram site start).gateSlots = 131072 * site.ports.length + 3690 := by
  rw [clearProgram,clear_slots_gen site high highPaths (site_high_layout site hg),high_nodes,
    show (2:Nat) ^ high.length = 256 by decide +kernel]
  omega

theorem high_records {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps (tableAddressTree high 0 1) site.guard highPaths) = 255 := by
  rw [(MeasuredClear.recordUnary_counts _ _ _ (site_high_layout site hg) 0).1,high_nodes]

theorem block_tCount {n} (read : ConstantBit n → Bool) (b : Block n) (hg : BlockGeometry b)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgram b start).instantiate read history).tCount = 7 * blockCCX b := by
  cases b with
  | plain code =>
    have hl := pair_layouts_of_placed windowBits windowPaths windowRoot (normalizeW code)
      (by simp [windowBits,windowPaths]) (pair_placed_normalize _ _ _ _ hg.1)
    rw [blockProgram,WEX.compile_tCount read windowBits windowPaths windowRoot (normalizeW code) hl start history,traversals_normalize]
    simp [blockCCX,windowBits,Nat.mul_add,Nat.mul_assoc]
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair windowBits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hl := pair_layouts_of_placed windowBits windowPaths windowRoot (normalizeW site.prefix)
      (by simp [windowBits,windowPaths]) (pair_placed_normalize _ _ _ _ hp)
    rw [blockProgram,castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => clearProgram_tCount read site hg _ h),
      WEX.compile_tCount read windowBits windowPaths windowRoot (normalizeW site.prefix) hl start history,traversals_normalize]
    simp [blockCCX,MaskedSite.prefix,traversals,windowBits]
    ring

theorem program_tCount {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b) (start : Nat) (history : Fin start → Bool) :
    ((program code start).instantiate read history).tCount = 7 * ccx code := by
  induction code generalizing start with
  | nil => simp [program,records,ccx,Straight.instantiate,AdaptiveCircuit.tCount]
  | cons b code ih =>
    rw [program,castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => ih (fun d hd => hg d (by simp [hd])) _ h),
      block_tCount read b (hg b (by simp))]
    simp [ccx,Nat.mul_add]

@[simp] theorem normalize_append {n} (a b : WCode n) : normalizeW (a++b) = normalizeW a ++ normalizeW b := by
  simp [normalizeW,List.map_append]

@[simp] theorem erase_cons {n} (b : Block n) (code : Code n) : erase (b::code) = b.code ++ erase code := rfl

theorem block_ccx_relation {n} (b : Block n) :
    blockCCX b + blockMasks b * 32392 = literalToffolis (normalizeW b.code) + traversals b.code * 32767 := by
  cases b with
  | plain code => simp [blockCCX,blockMasks,Block.code]
  | masked site =>
    have hl : literalToffolis (normalizeW site.code) = literalToffolis (normalizeW site.prefix) := by
      rw [MaskedSite.code,normalize_append,literalToffolis_append]
      simp [normalizeW,normalizeWInstr,literalToffolis]
    have ht : traversals site.code = traversals site.prefix + 1 := by
      rw [MaskedSite.code,traversals_append]
      rfl
    simp only [blockCCX,blockMasks,Block.code]
    rw [hl,ht,Nat.add_mul]
    omega

theorem ccx_relation {n} (code : Code n) :
    ccx code + masks code * 32392 = literalToffolis (normalizeW (erase code)) + traversals (erase code) * 32767 := by
  induction code with
  | nil => simp [ccx,masks,erase,normalizeW,literalToffolis,traversals]
  | cons b code ih =>
    have hb := block_ccx_relation b
    simp only [ccx,masks,erase_cons,normalize_append,literalToffolis_append,traversals_append,Nat.add_mul]
    omega

theorem row_masks : masks row = 7 := rfl


end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Total port count of the masked sites (each clear writes one record per port). -/
def blockLen {n} : Block n → Nat
  | .plain _ => 0
  | .masked site => site.ports.length

def lens {n} : Code n → Nat
  | [] => 0
  | b::code => blockLen b + lens code

theorem lens_append {n} (a b : Code n) : lens (a ++ b) = lens a + lens b := by
  induction a with
  | nil => simp [lens]
  | cons x a ih => simp [lens,ih,Nat.add_assoc]

theorem lens_shared {n} (code : Code n) (h : ∀ b ∈ code, Shared b) : lens code = 256 * masks code := by
  induction code with
  | nil => rfl
  | cons b code ih =>
    have hb := h b List.mem_cons_self
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    cases b with
    | plain c =>
      simp only [lens,masks,blockLen,blockMasks,ht]
      omega
    | masked site =>
      have hl : site.ports.length = 256 := by
        have := congrArg List.length hb.1
        simpa [portTargets] using this
      simp only [lens,masks,blockLen,blockMasks,ht,hl]
      omega

theorem row_lens : lens row = 2567 := by
  have hg : lens (generic streamLayout probeRows) = 1280 := by
    rw [lens_shared _ (fun b hb => row3_shared b (by simp [row3,portFused3,hb]))]
    rfl
  have hs : (WEX.scrInPorts probeRows).length = 516 := by
    have := congrArg List.length (WEX.scrInPorts_targets probeRows)
    simp only [portTargets,List.length_map] at this
    rw [this,scrWires_eq]
    simp
  have hd : (WEX.scrDPorts probeRows).length = 771 := by
    have := congrArg List.length (WEX.scrDPorts_targets probeRows)
    simp only [portTargets,List.length_map] at this
    rw [this,scrAllWires_eq,scrWires_eq]
    simp
  simp only [row,portFused,lens_append,hg]
  simp [lens,blockLen,WEX.scrInSite,scrDSite,hs,hd]

end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.literalToffolis WEX.literalRecords WEX.codeRecords
  WEX.portOps lookupMeasurements unaryLookupOps tableAddressTree Straight.instantiate AdaptiveCircuit.tCount
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps program blockProgram clearProgram


@[simp] theorem records_old_append {n} (a b : WCode n) :
    codeRecords windowBits windowPaths windowRoot (a++b) =
      codeRecords windowBits windowPaths windowRoot a + codeRecords windowBits windowPaths windowRoot b := by
  induction a with
  | nil => simp [codeRecords]
  | cons i code ih => cases i <;> simp [codeRecords,ih,Nat.add_assoc]

theorem single_lookup_records {n} (bits paths : List Wire) (root : Wire) (c : Option Wire)
    (ports : List (LookupPort n)) (hlen : bits.length ≤ paths.length)
    (hn : (lookupRoot root c :: bits ++ paths).Nodup) :
    codeRecords bits paths root ([.lookup c ports] : WCode n) = 2^bits.length-1 := by
  simp only [codeRecords,Nat.add_zero]
  exact portOps_measurements ports bits paths (lookupRoot root c) hlen hn

theorem site_old_clear_records {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    codeRecords windowBits windowPaths windowRoot ([.lookup (some site.guard) site.ports] : WCode n) = 32767 := by
  have hp := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
  have h := single_lookup_records windowBits windowPaths windowRoot (some site.guard) site.ports
    (by simp [windowBits,windowPaths]) hp.1
  exact h.trans (by decide +kernel)

theorem block_records_relation {n} (b : Block n) (hg : BlockGeometry b) :
    blockRecords b + blockMasks b * 32385 = codeRecords windowBits windowPaths windowRoot (normalizeW b.code) + blockLen b := by
  cases b with
  | plain code => simp [blockRecords,blockMasks,Block.code,blockLen]
  | masked site =>
    rw [blockRecords,high_records site hg]
    rw [Block.code,MaskedSite.code,normalize_append,records_old_append]
    have hc : normalizeW ([.lookup (some site.guard) site.ports] : WCode n) = [.lookup (some site.guard) site.ports] := by simp [normalizeW,normalizeWInstr]
    rw [hc,site_old_clear_records site hg]
    have hm : blockMasks (Block.masked site) = 1 := rfl
    have hl : blockLen (Block.masked site) = site.ports.length := rfl
    omega

theorem records_relation {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b) :
    records code + masks code * 32385 = codeRecords windowBits windowPaths windowRoot (normalizeW (erase code)) + lens code := by
  induction code with
  | nil => simp [records,masks,erase,normalizeW,codeRecords,lens]
  | cons b code ih =>
    have hb := block_records_relation b (hg b (by simp))
    have ht := ih (fun d hd => hg d (by simp [hd]))
    simp only [records,masks,lens,erase_cons,normalize_append,records_old_append,Nat.add_mul]
    omega

theorem records_credit5 {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hm : masks code = 7) (hl : lens code = 2567)
    (ho : codeRecords windowBits windowPaths windowRoot (normalizeW (erase code)) = 2048404) :
    records code = 1824276 := by
  have h := records_relation code hg
  rw [hm,ho,hl] at h
  omega

theorem row_records : records row = 1824276 := by
  apply records_credit5 row row_geometry row_masks row_lens
  exact (congrArg (fun c : WCode 32768 => codeRecords windowBits windowPaths windowRoot (normalizeW c)) erase_row).trans clearReferenceRow_records


end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.literalToffolis WEX.literalRecords WEX.codeRecords
  WEX.portOps lookupMeasurements unaryLookupOps tableAddressTree Straight.instantiate AdaptiveCircuit.tCount
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps program blockProgram clearProgram


theorem row_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((program row start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (rowPointState coeffs Q))
      (fun s => liveReady s ∧ MeasuredClear.HotClean hot s) := by
  have h := program_coherent (readConstant coeffs Q) row row_geometry liveReady (rowPointState coeffs Q)
    (row_safe coeffs Q hQ hn) (by
      intro s hs m
      have old := clearReferenceRow_run coeffs Q hQ hn s hs m
      rw [specialize_normalize_run] at old
      simpa only [reference,erase_row] using old) start history
  obtain ⟨cs,aligned,mass⟩ := h
  refine ⟨cs,aligned.imp ?_,mass⟩
  intro b c hb s hs
  exact hb s ⟨fun w hw => hs.1.2.1 w (List.mem_append_right _ hw),hs.1.2.2,hs.2,hs.1⟩

end
end ShorECDLP.Entrant.WEXUnlookup



namespace ShorECDLP.Entrant.WEXUnlookup
open ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

 theorem clearProgram_wellFormed {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    (clearProgram site start).WellFormed := by
  unfold clearProgram
  exact clear_wellFormed_gen site hg.kind high highPaths
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel) start

theorem block_wellFormed {n} (b : Block n) (hg : BlockGeometry b)
    (hp : ∀ p, WInstr.literal p ∈ b.code → GatePhysical p) (start : Nat) :
    (blockProgram b start).WellFormed := by
  cases b with
  | plain code =>
    unfold blockProgram
    exact pair_compile_wellFormed _ _ _ _ (by simp [windowBits,windowPaths])
      (pair_placed_normalize _ _ _ _ hg.1) (normalized_literals_valid code hp) start
  | masked site =>
    have hpref : ∀ i ∈ site.prefix, PlacedPair windowBits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hphys : ∀ p, WInstr.literal p ∈ site.prefix → GatePhysical p := by
      intro p hm; exact hp p (List.mem_append_left _ hm)
    rw [blockProgram,castFinish_wellFormed]
    exact straight_append_wellFormed _ _
      (pair_compile_wellFormed _ _ _ _ (by simp [windowBits,windowPaths])
        (pair_placed_normalize _ _ _ _ hpref) (normalized_literals_valid site.prefix hphys) start)
      (clearProgram_wellFormed site hg _)

theorem program_wellFormed {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hp : ∀ p, WInstr.literal p ∈ erase code → GatePhysical p) (start : Nat) :
    (program code start).WellFormed := by
  induction code generalizing start with
  | nil => simp [program,records,Straight.WellFormed]
  | cons b code ih =>
    rw [program,castFinish_wellFormed]
    apply straight_append_wellFormed
    · exact block_wellFormed b (hg b (by simp)) (fun p hm => hp p (by simp [erase_cons,hm])) start
    · exact ih (fun d hd => hg d (by simp [hd])) (fun p hm => hp p (by simp [erase_cons,hm])) _

theorem row_wellFormed (start : Nat) : (program row start).WellFormed := by
  apply program_wellFormed row row_geometry
  intro p hp
  rw [erase_row] at hp
  exact clearReferenceRow_physical p hp

open AndGadget WEXCredit in
 theorem block_residue {n} (b : Block n) (start : Nat) : residue (blockProgram b start) = 0 := by
  cases b with
  | plain code => rw [blockProgram]; exact compile_residue _ _ _ _ _
  | masked site => simp [blockProgram,residue_cast,residue_append,compile_residue,
      clearProgram,MeasuredClear.measuredClear_residue]

open AndGadget in
 theorem program_residue {n} (code : Code n) (start : Nat) : residue (program code start) = 0 := by
  induction code generalizing start with
  | nil => simp [program,records]
  | cons b code ih => simp [program,residue_cast,residue_append,block_residue,ih]

end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram WEX.codeSlots WEX.normalizeW WEX.codeRecords
  ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.portOps lookupMeasurements tableAddressTree

@[simp] theorem old_slots_append {n} (a b : WCode n) :
    codeSlots windowBits (a++b) = codeSlots windowBits a + codeSlots windowBits b := by
  induction a with
  | nil => simp [codeSlots]
  | cons i code ih => cases i <;> simp [codeSlots,ih,Nat.add_assoc]

theorem site_old_clear_slots {n} (site : MaskedSite n) :
    codeSlots windowBits ([.lookup (some site.guard) site.ports] : WCode n) = 32768 * site.ports.length + 327670 := by
  simp [codeSlots,windowBits]

theorem block_slots_relation {n} (b : Block n) (hg : BlockGeometry b) (start : Nat) :
    (blockProgram b start).gateSlots + blockMasks b * 323980 =
      codeSlots windowBits (normalizeW b.code) + blockLen b * 98304 := by
  cases b with
  | plain code =>
    have hl := pair_layouts_of_placed windowBits windowPaths windowRoot (normalizeW code)
      (by simp [windowBits,windowPaths]) (pair_placed_normalize _ _ _ _ hg.1)
    rw [blockProgram,compile_slots windowBits windowPaths windowRoot (normalizeW code) hl start]
    simp [blockMasks,blockLen,Block.code]
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair windowBits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hl := pair_layouts_of_placed windowBits windowPaths windowRoot (normalizeW site.prefix)
      (by simp [windowBits,windowPaths]) (pair_placed_normalize _ _ _ _ hp)
    rw [blockProgram,castFinish_gateSlots,Straight.gateSlots_append,clearProgram_slots site hg,
      compile_slots windowBits windowPaths windowRoot (normalizeW site.prefix) hl start,Block.code,MaskedSite.code,normalize_append,old_slots_append]
    have hc : normalizeW ([.lookup (some site.guard) site.ports] : WCode n) = [.lookup (some site.guard) site.ports] := by simp [normalizeW,normalizeWInstr]
    rw [hc,site_old_clear_slots site]
    simp only [blockMasks,blockLen]
    omega

theorem program_slots_relation {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b) (start : Nat) :
    (program code start).gateSlots + masks code * 323980 =
      codeSlots windowBits (normalizeW (erase code)) + lens code * 98304 := by
  induction code generalizing start with
  | nil => simp [program,records,masks,lens,Straight.gateSlots,erase,normalizeW,codeSlots]
  | cons b code ih =>
    have hb := block_slots_relation b (hg b (by simp)) start
    have ht := ih (fun d hd => hg d (by simp [hd])) (start+blockRecords b)
    rw [program,castFinish_gateSlots,Straight.gateSlots_append]
    simp only [masks,lens,erase_cons,normalize_append,old_slots_append,Nat.add_mul]
    omega

theorem slots_credit5 {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hm : masks code = 7) (hl : lens code = 2567) (start : Nat) :
    (program code start).gateSlots = codeSlots windowBits (normalizeW (erase code)) + 250078508 := by
  have h := program_slots_relation code hg start
  rw [hm,hl] at h
  omega

theorem row_slots (start : Nat) : (program row start).gateSlots =
    codeSlots windowBits (normalizeW (clearReferenceRow probeRows)) + 250078508 := by
  exact (slots_credit5 row row_geometry row_masks row_lens start).trans
    (congrArg (fun c : WCode 32768 => codeSlots windowBits (normalizeW c) + 250078508) erase_row)

end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.wires ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

theorem support_cast {n s e f} (h : e=f) (p : Straight n s e) :
    ChallengeMigration.straightWires (castFinish h p) = ChallengeMigration.straightWires p := by
  subst f
  rfl

def logicalSupport : List Wire := sourceSupport ++ MeasuredClear.hotBank recycledHot

def OldWithin {n} (code : WCode n) : Prop :=
  (∀ p, WInstr.literal p ∈ code → ECDSAAdd.wires p ⊆ sourceSupport.toFinset) ∧
  (∀ c ps, WInstr.lookup c ps ∈ code → (∀ q ∈ c, q ∈ sourceSupport) ∧ portTargets ps ⊆ sourceSupport)

theorem row_oldWithin : OldWithin (clearReferenceRow probeRows) := by
  refine ⟨?_,?_⟩
  · intro p hi
    exact clearReferenceRow_literal_source p hi
  · intro c ps hi
    have hm : WInstr.lookup c ps ∈ normalizeW (clearReferenceRow probeRows) := by
      rw [normalizeW]
      exact List.mem_map.mpr ⟨WInstr.lookup c ps,hi,rfl⟩
    have h := List.all_eq_true.mp clearReferenceRow_sourceLookupOK (WInstr.lookup c ps) hm
    have h : (∀ q ∈ c, fixedPort q ∨ oldWork q) ∧
        (∀ w ∈ portTargets ps, fixedPort w ∨ oldWork w) := by
      simpa [sourceLookupOK,List.all_eq_true] using h
    exact ⟨fun q hq => (sourceSupport_mem q).mpr (h.1 q hq),fun w hw => (sourceSupport_mem w).mpr (h.2 w hw)⟩

theorem oldWithin_sub {n} (a b : WCode n) (h : a ⊆ b) (hb : OldWithin b) : OldWithin a :=
  ⟨fun p hp => hb.1 p (h hp),fun c ps hp => hb.2 c ps (h hp)⟩

theorem oldWithin_normalize {n} (code : WCode n) (h : OldWithin code) : OldWithin (normalizeW code) := by
  refine ⟨?_,?_⟩
  · intro p hp
    rw [normalizeW] at hp
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hp
    cases j with
    | literal q =>
      cases he
      rw [ECDSAAdd.Baselines.normalize_wires]
      exact h.1 q hj
    | lookup c ps => cases he
  · intro c ps hp
    rw [normalizeW] at hp
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hp
    cases j with
    | literal q => cases he
    | lookup d qs => cases he; exact h.2 c ps hj

theorem old_compile_support {n} (code : WCode n) (h : OldWithin code) (start : Nat) :
    ChallengeMigration.straightWires (compile windowBits windowPaths windowRoot (normalizeW code) start) ⊆ sourceSupport := by
  have hn := oldWithin_normalize code h
  exact compile_support _ _ _ _ sourceSupport (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn.1 hn.2 start

theorem clear_support_gen {n} (site : MaskedSite n) (hk : SiteKind site) (H P : List Wire)
    (hH : ∀ w ∈ H, 862 ≤ w ∧ w < 871) (hP : ∀ w ∈ P, 10000 ≤ w ∧ w < 10015)
    (hindex : (tableAddressTree H 0 1).indexWires.dedup = H) (start : Nat) :
    ChallengeMigration.straightWires (MeasuredClear.measuredClear (clearData site.ports) low (clearHot site)
        (tableAddressTree H 0 1) site.guard (scratch site) P start) ⊆ logicalSupport := by
  obtain ⟨-,hbd,-,hmem,hsm,hg,-⟩ := kind_facts site hk
  have hscratch : scratch site ∈ (clearData site.ports).map MeasuredClear.ClearPort.target := by
    rw [clearData_targets]
    exact hsm
  rw [support_agrees]
  apply List.Subset.trans (MeasuredClear.measuredClear_static _ _ _ _ _ _ _ hscratch start)
  intro w hw
  simp only [MeasuredClear.clearSupport,clearData_targets,hindex,List.mem_append,List.mem_cons,or_assoc] at hw
  apply List.mem_append_left
  rw [sourceSupport_mem]
  rcases hw with hs | hl | hh | hr | hb | hp
  · exact Or.inr (hbd w hs).2
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    left
    have hi := i.isLt
    unfold fixedPort
    simp only [low]
    dsimp only [Wire] at *
    omega
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact Or.inr (hbd _ (hmem i)).2
  · right
    rw [hr]
    unfold oldWork
    rcases hg with e | e <;> rw [e] <;> omega
  · left
    have := hH w hb
    unfold fixedPort
    dsimp only [Wire] at *
    omega
  · right
    have := hP w hp
    unfold oldWork
    dsimp only [Wire] at *
    omega

theorem clearProgram_support {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    ChallengeMigration.straightWires (clearProgram site start) ⊆ logicalSupport := by
  unfold clearProgram
  exact clear_support_gen site hg.kind high highPaths
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) start

theorem block_support {n} (b : Block n) (hg : BlockGeometry b) (hw : OldWithin b.code) (start : Nat) :
    ChallengeMigration.straightWires (blockProgram b start) ⊆ logicalSupport := by
  cases b with
  | plain code => rw [blockProgram]; exact (old_compile_support code hw start).trans (List.subset_append_left _ _)
  | masked site =>
    have hp : OldWithin site.prefix := oldWithin_sub site.prefix site.code (List.subset_append_left _ _) hw
    rw [blockProgram,support_cast,straightWires_append]
    exact List.append_subset.mpr ⟨(old_compile_support site.prefix hp start).trans (List.subset_append_left _ _),
      clearProgram_support site hg _⟩

theorem program_support {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hw : OldWithin (erase code)) (start : Nat) :
    ChallengeMigration.straightWires (program code start) ⊆ logicalSupport := by
  induction code generalizing start with
  | nil => simp [program,records,ChallengeMigration.straightWires]
  | cons b code ih =>
    have hb : OldWithin b.code := oldWithin_sub b.code (erase (b::code)) (by rw [erase_cons]; exact List.subset_append_left _ _) hw
    have ht : OldWithin (erase code) := oldWithin_sub (erase code) (erase (b::code)) (by rw [erase_cons]; exact List.subset_append_right _ _) hw
    rw [program,support_cast,straightWires_append]
    exact List.append_subset.mpr ⟨block_support b (hg b (by simp)) hb start,
      ih (fun d hd => hg d (by simp [hd])) ht _⟩

theorem row_support (start : Nat) : ChallengeMigration.straightWires (program row start) ⊆ logicalSupport := by
  apply program_support row row_geometry
  rw [erase_row]
  exact row_oldWithin

end
end ShorECDLP.Entrant.WEXUnlookup



namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

def LiveReady (s : BasisState) : Prop := liveReady s ∧ MeasuredClear.HotClean hot s

def Ready (s : BasisState) : Prop := windowReady s ∧ MeasuredClear.HotClean hot s

theorem pointWrite_hot (P : Secp256k1.Point) (s : BasisState) (hs : MeasuredClear.HotClean hot s) :
    MeasuredClear.HotClean hot (pointWrite P s) := by
  intro i
  have hi := i.isLt
  have hpoint : hot i ∉ pointLogicalWires := by
    intro hm
    have hb := point_wire_small _ hm
    simp only [hot] at hb
    dsimp only [Wire] at *
    omega
  rw [pointWrite_frame P s _ hpoint]
  exact hs i

theorem live_write (P : Secp256k1.Point) (s : BasisState) (hs : LiveReady s) : LiveReady (pointWrite P s) :=
  ⟨liveReady_write P s hs.1,pointWrite_hot P s hs.2⟩

def rowSource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  sourceCode (readConstant coeffs Q) row

theorem rowSource_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) :
    CoherentlyImplementsOn (rowSource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (rowPointState coeffs Q)) LiveReady := by
  obtain ⟨cs,aligned,mass⟩ := row_coherent coeffs Q hQ hn 0 Fin.elim0
  refine ⟨cs,?_,mass⟩
  simpa only [program_run,rowSource] using aligned

theorem sign_coherent : CoherentlyImplementsOn signSource (Finsupp.lmapDomain ℂ ℂ signPointState) LiveReady := by
  obtain ⟨cs,aligned,mass⟩ := windowSign_coherent
  exact ⟨cs,aligned.imp (fun _ _ hb s hs => hb s hs.1),mass⟩

def middleSource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  (signSource.seq (rowSource coeffs Q)).seq signSource

theorem middle_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) :
    CoherentlyImplementsOn (middleSource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (middleState coeffs Q)) LiveReady := by
  have first := composeCoherent sign_coherent (rowSource_coherent coeffs Q hQ hn)
    (fun s hs => live_write _ s hs)
  exact composeCoherent (f := fun s => rowPointState coeffs Q (signPointState s)) (g := signPointState) first sign_coherent (fun s hs => live_write _ _ (live_write _ s hs))

theorem prefix_hot (s : BasisState) (hs : MeasuredClear.HotClean hot s) :
    MeasuredClear.HotClean hot (prefixState s) := by
  intro i
  have hi := i.isLt
  have ha : hot i ∉ windowBits := by
    simp only [hot,windowBits,List.mem_range'_1]
    dsimp only [Wire] at *
    omega
  have hr : hot i ≠ windowRoot := by
    simp only [hot,windowRoot]
    dsimp only [Wire] at *
    omega
  rw [prefixState,windowPrepareState_frame _ _ ha]
  simpa [rootFlip,ECDSAAdd.writeBit,hr] using hs i

theorem prefix_coherent : CoherentlyImplementsOn prefixSource (Finsupp.lmapDomain ℂ ℂ prefixState) Ready := by
  obtain ⟨cs,aligned,mass⟩ := WEX.prefix_coherent
  exact ⟨cs,aligned.imp (fun _ _ hb s hs => hb s hs.1),mass⟩

def bodySource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  (prefixSource.seq (middleSource coeffs Q)).seq suffixSource

theorem bodySource_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) :
    CoherentlyImplementsOn (bodySource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready := by
  have h := composeCoherent prefix_coherent (middle_coherent coeffs Q hQ hn)
    (fun s hs => ⟨windowPrepare_live _ (rootFlip_live s hs.1),prefix_hot s hs.2⟩)
  exact composeCoherent (f := fun s => middleState coeffs Q (prefixState s)) (g := suffixState)
    h WEX.suffix_coherent (fun _ _ => True.intro)

end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.literalToffolis WEX.literalRecords WEX.codeRecords
  WEX.portOps lookupMeasurements unaryLookupOps tableAddressTree Straight.instantiate AdaptiveCircuit.tCount
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps program blockProgram clearProgram


attribute [local irreducible] ccx blockCCX masks blockMasks row WEX.traversals

theorem ccx_credit5 {n} (code : Code n) (k : Nat) (hm : masks code = 7)
    (hk : literalToffolis (normalizeW (erase code)) + traversals (erase code)*32767 = k) :
    ccx code + 226744 = k := by
  have h := ccx_relation code
  rw [hm] at h
  omega

theorem row_ccx_relation : ccx row + 226744 = literalToffolis (normalizeW (clearReferenceRow probeRows)) + 15*32767 := by
  have ht := WEX.clearReferenceRow_traversals
  rw [traversals_normalize] at ht
  apply ccx_credit5 row _ row_masks
  rw [erase_row]
  exact congrArg (fun t => literalToffolis (normalizeW (clearReferenceRow probeRows)) + t*32767) ht

end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.run ECDSAAdd.Baselines.normalizeProgram



end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] Straight.instantiate AdaptiveCircuit.tCount AdaptiveCircuit.run
  WEX.nProgram WEX.prefixProgram WEX.suffixProgram WEX.literalFixed WEX.compilerFixed
  AndGadget.added AndGadget.residue sourceCode rowSource middleSource bodySource WEX.signSource WEX.prefixSource WEX.suffixSource
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram WEX.codeRecords WEX.codeSlots WEX.literalToffolis
  ECDSAAdd.toffoliCount ECDSAAdd.measurementCount lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps ccx masks

def addFixed (start : Nat) : Straight 32768 start (start+1824276) :=
  castFinish (congrArg (fun m => start+m) row_records) (program row start)

theorem addFixed_run (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((addFixed start).instantiate read history).run = (sourceCode read row).run := by
  rw [addFixed,castFinish_instantiate,program_run]

theorem addFixed_tCount (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((addFixed start).instantiate read history).tCount = 7*ccx row := by
  rw [addFixed,castFinish_instantiate,program_tCount read row row_geometry]

theorem addFixed_slots (start : Nat) : (addFixed start).gateSlots =
    codeSlots windowBits (normalizeW (clearReferenceRow probeRows)) + 250078508 := by
  rw [addFixed,castFinish_gateSlots,row_slots]

theorem addFixed_wellFormed (start : Nat) : (addFixed start).WellFormed := by
  rw [addFixed,castFinish_wellFormed]
  exact row_wellFormed start

theorem addFixed_support (start : Nat) : ChallengeMigration.straightWires (addFixed start) ⊆ logicalSupport := by
  rw [addFixed,support_cast]
  exact row_support start

open AndGadget in
 theorem addFixed_residue (start : Nat) : residue (addFixed start) = 0 := by
  rw [addFixed,residue_cast]
  exact program_residue row start

def bodyProgram (start : Nat) : Straight 32768 start (start+1826320) :=
  castFinish (by omega)
    (((((prefixProgram start).append (nProgram start)).append (addFixed (start+1022))).append
      (nProgram (start+1022+1824276))).append (suffixProgram (start+1022+1824276+1022)))

theorem regroup_runs (p l a r s : AdaptiveCircuit) :
    ((((p.run.seq l.run).seq a.run).seq r.run).seq s.run) =
      ((p.seq ((l.seq a).seq r)).seq s).run := by
  rw [← AdaptiveCircuit.run_seq,← AdaptiveCircuit.run_seq,← AdaptiveCircuit.run_seq,← AdaptiveCircuit.run_seq]
  simp only [adaptive_seq_assoc]

theorem five_run {n s t u v w e} (read : ConstantBit n → Bool)
    (p : Straight n s t) (l : Straight n t u) (a : Straight n u v)
    (r : Straight n v w) (q : Straight n w e) (P L A R S : AdaptiveCircuit)
    (hp : ∀ h, (p.instantiate read h).run = P.run)
    (hl : ∀ h, (l.instantiate read h).run = L.run)
    (ha : ∀ h, (a.instantiate read h).run = A.run)
    (hr : ∀ h, (r.instantiate read h).run = R.run)
    (hq : ∀ h, (q.instantiate read h).run = S.run)
    (history : Fin s → Bool) :
    (((((p.append l).append a).append r).append q).instantiate read history).run =
      ((P.seq ((L.seq A).seq R)).seq S).run := by
  rw [append_run_fixed _ _ _ _ _ hq,AdaptiveCircuit.run_seq]
  rw [append_run_fixed _ _ _ _ _ hr,AdaptiveCircuit.run_seq]
  rw [append_run_fixed _ _ _ _ _ ha,AdaptiveCircuit.run_seq]
  rw [append_run_fixed _ _ _ _ _ hl,AdaptiveCircuit.run_seq,hp]
  exact regroup_runs P L A R S

theorem bodyProgram_run_read (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((bodyProgram start).instantiate read history).run =
      ((prefixSource.seq ((signSource.seq (sourceCode read row)).seq signSource)).seq suffixSource).run := by
  rw [bodyProgram,castFinish_instantiate]
  exact five_run read _ _ _ _ _ prefixSource signSource (sourceCode read row) signSource suffixSource
    (prefixProgram_run _ read) (nProgram_run _ read) (addFixed_run read _)
    (nProgram_run _ read) (suffixProgram_run _ read) history

theorem bodyProgram_run (start : Nat) (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (history : Fin start → Bool) :
    ((bodyProgram start).instantiate (readConstant coeffs Q) history).run = (bodySource coeffs Q).run := by
  have he : bodySource coeffs Q =
      ((prefixSource.seq ((signSource.seq (sourceCode (readConstant coeffs Q) row)).seq signSource)).seq suffixSource) := by
    delta bodySource middleSource rowSource
    rfl
  have hr := bodyProgram_run_read (readConstant coeffs Q) start history
  have hs := congrArg AdaptiveCircuit.run he.symm
  exact hr.trans hs

open AndGadget WEXCredit in
 theorem addFixed_credit (start : Nat) : ProgramCredit (addFixed start) (ccx row) := by
  have hz := addFixed_residue start
  refine ⟨hz,?_⟩
  have he := exact_t (addFixed start) hz (fun _ => false) (fun _ => false)
  have ht := addFixed_tCount (fun _ => false) start (fun _ => false)
  omega

open AndGadget WEXCredit in
 theorem five_credit {n s t u v w e} {p : Straight n s t} {l : Straight n t u} {ad : Straight n u v}
    {r : Straight n v w} {q : Straight n w e} (a b : Nat)
    (hp : ProgramCredit p 0) (hl : ProgramCredit l a) (ha : ProgramCredit ad b)
    (hr : ProgramCredit r a) (hq : ProgramCredit q 0) :
    ProgramCredit ((((p.append l).append ad).append r).append q) (2*a+b) := by
  have h1 := credit_append hp hl
  have h2 := credit_append h1 ha
  have h3 := credit_append h2 hr
  have h := credit_append h3 hq
  have hs : 0+a+b+a+0 = 2*a+b := by omega
  exact ⟨h.1,h.2.trans hs⟩

open AndGadget WEXCredit in
 theorem bodyProgram_credit (start : Nat) : ProgramCredit (bodyProgram start) (2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.windowSignProgram) + WEXUnlookup.ccx WEXUnlookup.row) := by
  let a := ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram windowSignProgram)
  have hl : ProgramCredit (nProgram start) a := ⟨n_residue start,n_added start⟩
  have hr : ProgramCredit (nProgram (start+1022+1824276)) a := ⟨n_residue _,n_added _⟩
  rw [bodyProgram]
  apply credit_cast
  exact five_credit a (ccx row) (prefix_credit start) hl (addFixed_credit (start+1022)) hr
    (suffix_credit (start+1022+1824276+1022))

open AndGadget WEXCredit in
 theorem bodyProgram_tCount (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((bodyProgram start).instantiate read history).tCount = 7*(2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.windowSignProgram) + WEXUnlookup.ccx WEXUnlookup.row) := by
  have hc := bodyProgram_credit start
  have h := exact_t (bodyProgram start) hc.1 read history
  rw [hc.2] at h
  exact h

theorem bodyProgram_slots (start : Nat) : (bodyProgram start).gateSlots =
    2*Bridge.tmplSlots (literalT (n := 32768) (ECDSAAdd.Baselines.normalizeProgram windowSignProgram)) +
      codeSlots windowBits (normalizeW (clearReferenceRow probeRows)) + 62 + 250078508 := by
  rw [bodyProgram,castFinish_gateSlots]
  simp only [Straight.gateSlots_append,nProgram_slots,addFixed_slots,prefixProgram,suffixProgram,literalProgram_slots]
  have len : (signedAddressCircuit 836 870 windowBits).length = 30 := by decide +kernel
  simp only [len,List.length_cons,List.length_nil]
  omega

attribute [local irreducible] WEX.literalSlotSum WEX.portTotal WEX.traversals

theorem bodyProgram_slots_bound (start : Nat) : (bodyProgram start).gateSlots ≤ 2000000000 := by
  rw [bodyProgram_slots]
  have hc := WEX.codeSlots_bound windowBits (normalizeW (clearReferenceRow probeRows))
  rw [literalSlotSum_normalize,portTotal_normalize,traversals_normalize] at hc
  have hl := WEX.clearReferenceRow_literal_slots_bound
  have hp := WEX.clearReferenceRow_portTotal
  have ht := WEX.clearReferenceRow_traversals
  rw [traversals_normalize] at ht
  rw [ht] at hc
  have hs := WEX.sign_slots_bound
  have hb := WEX.literal_slot_bound (n := 32768) (ECDSAAdd.Baselines.normalizeProgram WEX.windowSignProgram)
  rw [ECDSAAdd.Baselines.normalize_slots] at hb
  norm_num [windowBits] at hc
  simp only [windowBits]
  omega

theorem bodyProgram_wellFormed (start : Nat) : (bodyProgram start).WellFormed := by
  rw [bodyProgram,castFinish_wellFormed]
  apply straight_append_wellFormed
  · apply straight_append_wellFormed
    · apply straight_append_wellFormed
      · exact straight_append_wellFormed _ _ (prefixProgram_wellFormed start) (nProgram_wellFormed start)
      · exact addFixed_wellFormed _
    · exact nProgram_wellFormed _
  · exact suffixProgram_wellFormed _

theorem bodyProgram_support (start : Nat) : ChallengeMigration.straightWires (bodyProgram start) ⊆ logicalSupport := by
  have hp : ChallengeMigration.straightWires (prefixProgram start) ⊆ sourceSupport := by
    rw [prefixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  have hs (k : Nat) : ChallengeMigration.straightWires (suffixProgram k) ⊆ sourceSupport := by
    rw [suffixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  rw [bodyProgram,support_cast]
  simp only [straightWires_append,List.append_subset]
  exact ⟨⟨⟨⟨hp.trans (List.subset_append_left _ _),(nProgram_source _).trans (List.subset_append_left _ _)⟩,
    addFixed_support _⟩,(nProgram_source _).trans (List.subset_append_left _ _)⟩,(hs _).trans (List.subset_append_left _ _)⟩


end
end ShorECDLP.Entrant.WEXUnlookup

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] Straight.instantiate AdaptiveCircuit.tCount AdaptiveCircuit.run
  WEX.nProgram WEX.prefixProgram WEX.suffixProgram WEX.literalFixed WEX.compilerFixed
  AndGadget.added AndGadget.residue
attribute [local irreducible] program blockProgram clearProgram bodyProgram addFixed WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram WEX.codeRecords WEX.codeSlots WEX.literalToffolis WEX.normalizeW
  ECDSAAdd.toffoliCount ECDSAAdd.measurementCount lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps ccx masks


theorem window_count_upper : (2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.windowSignProgram) + WEXUnlookup.ccx WEXUnlookup.row) ≤ 2592677 := by
  have h := WEX.clearReferenceRow_count_upper 15
  have r := row_ccx_relation
  norm_num at h
  omega

theorem compactPerm_hot (i : Fin 128) : compactPerm (hot i) = hot i := by
  have hi := i.isLt
  have ho : ¬oldWork (hot i) := by unfold oldWork hot; dsimp only [Wire] at *; omega
  have hf : ¬freeWork (hot i) := by unfold freeWork hot; dsimp only [Wire] at *; omega
  simp only [compactPerm,Equiv.coe_fn_mk,compactWire,if_neg ho,if_neg hf]

theorem pull_hot (s : BasisState) (i : Fin 128) : compactPull s (hot i) = s (hot i) := by
  simp only [compactPull,relabelBasis,Equiv.symm_symm,compactPerm_hot]

def compactReady (s : BasisState) : Prop := WEX.compactReady s ∧ MeasuredClear.HotClean hot s

theorem compactReady_active (s : BasisState) (hs : compactReady s) : s 836 = true := WEX.compactReady_active s hs.1

theorem compactReady_write (P : Secp256k1.Point) (s : BasisState) (hs : compactReady s) : compactReady (pointWrite P s) :=
  ⟨WEX.compactReady_write P s hs.1,pointWrite_hot P s hs.2⟩

theorem hot_outside_address (i : Fin 128) : hot i ∉ streamAddress := by
  have hi := i.isLt
  simp only [streamAddress,List.mem_range'_1,hot]
  dsimp only [Wire] at *
  omega

theorem compactReady_address (s : BasisState) (hs : compactReady s) (v : Wire)
    (hv : v ∈ streamAddress) (b : Bool) : compactReady (s[v ↦ b]) := by
  refine ⟨WEX.compactReady_address s hs.1 v hv b,?_⟩
  intro i
  have hn : hot i ≠ v := fun he => hot_outside_address i (he.symm ▸ hv)
  exact (upd_other s v b hn).trans (hs.2 i)

theorem compactReady_first (s : BasisState) (hs : FirstWindowInput s) (P : Secp256k1.Point) :
    compactReady (pointWrite P s) := by
  refine ⟨WEX.compactReady_first s hs P,pointWrite_hot P s ?_⟩
  intro i
  apply hs.2
  · have hi := i.isLt
    simp only [hot]
    dsimp only [Wire] at *
    omega
  · exact hot_outside_address i

def compactSupport : List Wire := List.range 1634

def compactProgram (start : Nat) : Straight 32768 start (start+1826320) :=
  relabelStraight compactPerm (bodyProgram start)

theorem compactProgram_support (start : Nat) :
    ChallengeMigration.straightWires (compactProgram start) ⊆ compactSupport := by
  rw [compactProgram,straightWires_relabel]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have hh := bodyProgram_support start hv
  rcases List.mem_append.mp hh with ho | hh
  · exact List.mem_range.mpr (WEX.compactPerm_bound v ho)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact List.mem_range.mpr (WEX.compactPerm_bound _ (recycledHot_source i))

theorem compactProgram_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((compactProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
      (fun s => compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
  have hc : CoherentlyImplementsOn ((bodyProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready := by
    obtain ⟨cs,aligned,mass⟩ := bodySource_coherent coeffs Q hQ hn
    refine ⟨cs,?_,mass⟩
    rw [bodyProgram_run]
    exact aligned
  have h := hc.relabel compactPerm
  have hr : CoherentlyImplementsOn
      (((bodyProgram start).instantiate (readConstant coeffs Q) history).relabel compactPerm)
      ((relabelState compactPerm).comp ((Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)).comp
        (relabelState compactPerm.symm)))
      (fun s => compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
    obtain ⟨cs,aligned,mass⟩ := h
    refine ⟨cs,aligned.imp ?_,mass⟩
    intro b c hb s hs
    apply hb s
    refine ⟨hs.1.1,?_⟩
    intro i
    exact (pull_hot s i).trans (hs.1.2 i)
  have he := hr.congrIdeal (secondIdeal := Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
    (by intro s _; simp [compactState,compactPull,LinearMap.comp_apply,relabelState,ket])
  rw [compactProgram,relabelStraight_instantiate]
  exact he

def compactBody : Single.WindowBody where
  records := 1826320
  tBound := 18148739
  slotBound := 2000000000
  support := compactSupport
  reset := resetWires
  ready := compactReady
  active := compactReady_active
  ready_write := compactReady_write
  ready_address := compactReady_address
  ready_first := compactReady_first
  program := compactProgram
  update := compactState
  correct := fun coeffs Q _ _ s hs P hP => compactState_correct coeffs Q s hs.1 P hP
  coherent := compactProgram_coherent
  wellFormed := fun start => (relabelStraight_wellFormed compactPerm (bodyProgram start)).mpr
    (bodyProgram_wellFormed start)
  slots := fun start => (relabelStraight_slots compactPerm (bodyProgram start)).trans_le (bodyProgram_slots_bound start)
  tCount := by
    intro coeffs Q start history
    rw [compactProgram,relabelStraight_instantiate,AdaptiveCircuit.relabel_tCount,bodyProgram_tCount]
    have h := window_count_upper
    omega
  wires := compactProgram_support
  reset_support := by
    intro w hw
    exact compact_base_support (List.mem_cons_of_mem 837 hw)
  skeleton_support := by
    intro w hw
    exact compact_base_support hw


open AndGadget in
 theorem residue_relabel {n s e} (p : Straight n s e) (f : Wire ≃ Wire) : residue (relabelStraight f p) = residue p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g with
    | literal g => cases g <;> simp_all [relabelStraight,relabelTemplateGate,Gate.relabel,residue,primitivePhaseCost]
    | whenBit r v g => cases g <;> simp_all [relabelStraight,relabelTemplateGate,Gate.relabel,residue,tCost]
  | recordGate i v g p ih => cases g <;> simp_all [relabelStraight,Gate.relabel,residue,tCost]
  | measure => simp_all [relabelStraight,residue]


end
end ShorECDLP.Entrant.WEXUnlookup



namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def bits : List Wire := WEX.widthBits 13
def high : List Wire := List.range' 862 6
def highPaths : List Wire := List.range' 10000 6

def clearProgram {n} (site : MaskedSite n) (start : Nat) :=
  MeasuredClear.measuredClear (clearData site.ports) low (clearHot site) (tableAddressTree high 0 1)
    site.guard (scratch site) highPaths start

theorem splitAddress (s : BasisState) :
    128*(tableAddressTree high 0 1).routeLabel s + MeasuredClear.hotAddress low s =
      tableAddressValue bits s := by
  have h := MeasuredClear.splitAddress_value low high s
  have he : [MeasuredClear.lowN low 0,MeasuredClear.lowN low 1,MeasuredClear.lowN low 2,MeasuredClear.lowN low 3,MeasuredClear.lowN low 4,MeasuredClear.lowN low 5,MeasuredClear.lowN low 6]++high = bits := by decide +kernel
  rw [he] at h
  exact h

theorem clearProgram_coherent {n} (read : ConstantBit n → Bool) (site : MaskedSite n) (hg : SiteGeometry site)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((clearProgram site start).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ (clearRegister (portTargets site.ports)))
      (fun s => MeasuredClear.HotClean hot s ∧ Clean windowPaths s ∧
        ∀ p ∈ site.ports, s p.target = (s site.guard && decide (read (p.ref (tableAddressValue bits s)) = p.value))) := by
  unfold clearProgram
  exact clear_coherent_gen read site hg.kind bits high highPaths splitAddress
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,windowPaths,List.mem_range'_1] at hw ⊢; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel) start history

theorem site_high_layout {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    (tableAddressTree high 0 1).Layout site.guard highPaths := by
  apply tableAddressTree_layout _ _ _ _ _ (by decide +kernel)
  rcases (kind_facts site hg.kind).2.2.2.2.2.1 with h | h <;> rw [h] <;> decide +kernel

theorem high_nodes : (tableAddressTree high 0 1).internalNodes = 63 := by
  have h := tableAddressTree_nodes high 0 1
  have hl : high.length = 6 := by decide +kernel
  rw [hl] at h
  norm_num at h
  omega

theorem clearProgram_tCount {n} (read : ConstantBit n → Bool) (site : MaskedSite n) (hg : SiteGeometry site)
    (start : Nat) (history : Fin start → Bool) :
    ((clearProgram site start).instantiate read history).tCount = 1281 := by
  rw [clearProgram,MeasuredClear.measuredClear_tCount _ _ _ _ _ _ _ (site_high_layout site hg),high_nodes]

theorem high_records {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps (tableAddressTree high 0 1) site.guard highPaths) = 63 := by
  rw [(MeasuredClear.recordUnary_counts _ _ _ (site_high_layout site hg) 0).1,high_nodes]

theorem clearProgram_slots {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    (clearProgram site start).gateSlots ≤ 33595442 := by
  rw [clearProgram,clear_slots_gen site high highPaths (site_high_layout site hg),high_nodes,
    show (2:Nat) ^ high.length = 64 by decide +kernel]
  have := (kind_facts site hg.kind).2.2.2.2.2.2
  omega


end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def bits : List Wire := WEX.widthBits 14
def high : List Wire := List.range' 862 7
def highPaths : List Wire := List.range' 10000 7

def clearProgram {n} (site : MaskedSite n) (start : Nat) :=
  MeasuredClear.measuredClear (clearData site.ports) low (clearHot site) (tableAddressTree high 0 1)
    site.guard (scratch site) highPaths start

theorem splitAddress (s : BasisState) :
    128*(tableAddressTree high 0 1).routeLabel s + MeasuredClear.hotAddress low s =
      tableAddressValue bits s := by
  have h := MeasuredClear.splitAddress_value low high s
  have he : [MeasuredClear.lowN low 0,MeasuredClear.lowN low 1,MeasuredClear.lowN low 2,MeasuredClear.lowN low 3,MeasuredClear.lowN low 4,MeasuredClear.lowN low 5,MeasuredClear.lowN low 6]++high = bits := by decide +kernel
  rw [he] at h
  exact h

theorem clearProgram_coherent {n} (read : ConstantBit n → Bool) (site : MaskedSite n) (hg : SiteGeometry site)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((clearProgram site start).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ (clearRegister (portTargets site.ports)))
      (fun s => MeasuredClear.HotClean hot s ∧ Clean windowPaths s ∧
        ∀ p ∈ site.ports, s p.target = (s site.guard && decide (read (p.ref (tableAddressValue bits s)) = p.value))) := by
  unfold clearProgram
  exact clear_coherent_gen read site hg.kind bits high highPaths splitAddress
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,windowPaths,List.mem_range'_1] at hw ⊢; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel) start history

theorem site_high_layout {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    (tableAddressTree high 0 1).Layout site.guard highPaths := by
  apply tableAddressTree_layout _ _ _ _ _ (by decide +kernel)
  rcases (kind_facts site hg.kind).2.2.2.2.2.1 with h | h <;> rw [h] <;> decide +kernel

theorem high_nodes : (tableAddressTree high 0 1).internalNodes = 127 := by
  have h := tableAddressTree_nodes high 0 1
  have hl : high.length = 7 := by decide +kernel
  rw [hl] at h
  norm_num at h
  omega

theorem clearProgram_tCount {n} (read : ConstantBit n → Bool) (site : MaskedSite n) (hg : SiteGeometry site)
    (start : Nat) (history : Fin start → Bool) :
    ((clearProgram site start).instantiate read history).tCount = 1729 := by
  rw [clearProgram,MeasuredClear.measuredClear_tCount _ _ _ _ _ _ _ (site_high_layout site hg),high_nodes]

theorem high_records {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps (tableAddressTree high 0 1) site.guard highPaths) = 127 := by
  rw [(MeasuredClear.recordUnary_counts _ _ _ (site_high_layout site hg) 0).1,high_nodes]

theorem clearProgram_slots {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    (clearProgram site start).gateSlots ≤ 50530666 := by
  rw [clearProgram,clear_slots_gen site high highPaths (site_high_layout site hg),high_nodes,
    show (2:Nat) ^ high.length = 128 by decide +kernel]
  have := (kind_facts site hg.kind).2.2.2.2.2.2
  omega


end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] MeasuredClear.measuredClear
 theorem clearProgram_wellFormed {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    (clearProgram site start).WellFormed := by
  unfold clearProgram
  exact clear_wellFormed_gen site hg.kind high highPaths
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel) start

end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] MeasuredClear.measuredClear
 theorem clearProgram_wellFormed {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    (clearProgram site start).WellFormed := by
  unfold clearProgram
  exact clear_wellFormed_gen site hg.kind high highPaths
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) (by decide +kernel) (by decide +kernel) start

end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] MeasuredClear.measuredClear
theorem clearProgram_support {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    ChallengeMigration.straightWires (clearProgram site start) ⊆ logicalSupport := by
  unfold clearProgram
  exact clear_support_gen site hg.kind high highPaths
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) start

end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] MeasuredClear.measuredClear
theorem clearProgram_support {n} (site : MaskedSite n) (hg : SiteGeometry site) (start : Nat) :
    ChallengeMigration.straightWires (clearProgram site start) ⊆ logicalSupport := by
  unfold clearProgram
  exact clear_support_gen site hg.kind high highPaths
    (by intro w hw; simp only [high,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (by intro w hw; simp only [highPaths,List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
    (tableAddressTree_index high 0 1 (by decide +kernel)) start

end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup

end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup

end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] MeasuredClear.measuredClear

theorem reference_preserves {n} (read : ConstantBit n → Bool) (code : WCode n) (a : Nat)
    (hp : ∀ i ∈ code, PlacedPair bits windowPaths windowRoot i)
    (hh : ∀ i ∈ code, HotAvoid i)
    (st : ECDSAAdd.State) (hs : SimulationValid bits windowPaths windowRoot a st)
    (hc : MeasuredClear.HotClean hot st.basis) (m : List Bool) :
    SimulationValid bits windowPaths windowRoot a
        (ECDSAAdd.run ((specialize code a).instantiate read) m st) ∧
      MeasuredClear.HotClean hot (ECDSAAdd.run ((specialize code a).instantiate read) m st).basis := by
  induction code generalizing st m with
  | nil => exact ⟨hs,hc⟩
  | cons i code ih =>
    have ht := fun j hj => hp j (List.mem_cons_of_mem i hj)
    have hht := fun j hj => hh j (List.mem_cons_of_mem i hj)
    have hi := hp i (by simp)
    have hhi := hh i (by simp)
    simp only [specialize,List.flatMap_cons,ECDSAAdd.ShorPort.Tmpl.instantiate_append,ECDSAAdd.run_append]
    cases i with
    | literal p =>
      simp only [WInstr.specialize,ECDSAAdd.ShorPort.Tmpl.instantiate_lit]
      apply ih ht hht
      · exact literal_preserves_simulation (n := n) p _ _ _ _ hi st hs _
      · intro i
        rw [ECDSAAdd.run_preserves_outside p _ st (hot i) (hhi i)]
        exact hc i
    | lookup control ps =>
      have hip := hi
      dsimp only [PlacedPair] at hip
      have hmemq : lookupRoot windowRoot control ∈ windowRoot :: lookupRoot windowRoot control :: bits ++ windowPaths := by simp
      have hmemr : windowRoot ∈ windowRoot :: lookupRoot windowRoot control :: bits ++ windowPaths := by simp
      have hqa : lookupRoot windowRoot control ∉ portTargets (ps.take 258) := by
        intro hm; rw [portTargets,List.map_take] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemq (List.take_subset _ _ hm)
      have hqb : lookupRoot windowRoot control ∉ portTargets (ps.drop 258) := by
        intro hm; rw [portTargets,List.map_drop] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemq (List.drop_subset _ _ hm)
      have hra : windowRoot ∉ portTargets (ps.take 258) := by
        intro hm; rw [portTargets,List.map_take] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemr (List.take_subset _ _ hm)
      have hspec (m' : List Bool) := pairPort_specialize_run_control read control (ps.take 258) (ps.drop 258)
        a windowRoot m' st hip.2.1 hip.2.2.1 hqa hqb hra hs.2.2
      simp only [List.take_append_drop] at hspec
      rw [WInstr.specialize,hspec]
      apply ih ht hht
      · exact pair_lookup_preserves_simulation read control ps _ _ _ _ hi st hs
      · intro i
        have hout₁ : hot i ∉ portMask read (ps.take 258) a := fun hm => hhi i (by
          have h' := tableBitsMask_subset _ _ hm
          rw [portTargets,List.map_take] at h'
          exact List.take_subset _ _ h')
        have hout₂ : hot i ∉ portMask read (ps.drop 258) a := fun hm => hhi i (by
          have h' := tableBitsMask_subset _ _ hm
          rw [portTargets,List.map_drop] at h'
          exact List.drop_subset _ _ h')
        change tableXorState (portMask read (ps.drop 258) a) (st.basis (lookupRoot windowRoot control))
          (tableXorState (portMask read (ps.take 258) a) (st.basis (lookupRoot windowRoot control)) st.basis) (hot i) = false
        rw [tableXorState_outside _ _ _ _ hout₂,tableXorState_outside _ _ _ _ hout₁]
        exact hc i


def clearSource {n} (read : ConstantBit n → Bool) (site : MaskedSite n) : AdaptiveCircuit :=
  (clearProgram site 0).instantiate read Fin.elim0

theorem clearProgram_run {n} (read : ConstantBit n → Bool) (site : MaskedSite n)
    (start : Nat) (history : Fin start → Bool) :
    ((clearProgram site start).instantiate read history).run = (clearSource read site).run := by
  simp only [clearProgram,clearSource,MeasuredClear.measuredClear_run]

def blockRecords {n} : Block n → Nat
  | .plain code => codeRecords bits windowPaths windowRoot (normalizeW code)
  | .masked site => codeRecords bits windowPaths windowRoot (normalizeW site.prefix) +
      site.ports.length + (MeasuredClear.recordMeasurements
        (MeasuredClear.recordUnaryOps (tableAddressTree high 0 1) site.guard highPaths)+127)

def blockProgram {n} (b : Block n) (start : Nat) : Straight n start (start+blockRecords b) :=
  match b with
  | .plain code => compile bits windowPaths windowRoot (normalizeW code) start
  | .masked site => castFinish (by simp [blockRecords,clearData]; omega)
      ((compile bits windowPaths windowRoot (normalizeW site.prefix) start).append
        (clearProgram site (start+codeRecords bits windowPaths windowRoot (normalizeW site.prefix))))

def records {n} : Code n → Nat
  | [] => 0
  | b::code => blockRecords b + records code

def program {n} : (code : Code n) → (start : Nat) → Straight n start (start+records code)
  | [], _ => .done
  | b::code, start => castFinish (by simp [records]; omega)
      ((blockProgram b start).append (program code (start+blockRecords b)))

def blockSource {n} (read : ConstantBit n → Bool) : Block n → AdaptiveCircuit
  | .plain code => source read bits windowPaths windowRoot (normalizeW code)
  | .masked site => (source read bits windowPaths windowRoot (normalizeW site.prefix)).seq
      (clearSource read site)

def sourceCode {n} (read : ConstantBit n → Bool) : Code n → AdaptiveCircuit
  | [] => .done
  | b::code => (blockSource read b).seq (sourceCode read code)

theorem blockProgram_run {n} (read : ConstantBit n → Bool) (b : Block n)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgram b start).instantiate read history).run = (blockSource read b).run := by
  cases b with
  | plain code => exact compile_run read _ _ _ _ _ _
  | masked site =>
    rw [blockProgram,castFinish_instantiate,append_run_fixed _ _ _ _ _ (fun h => clearProgram_run read site _ h),
      AdaptiveCircuit.run_seq,compile_run]
    simp only [blockSource,AdaptiveCircuit.run_seq]

theorem program_run {n} (read : ConstantBit n → Bool) (code : Code n)
    (start : Nat) (history : Fin start → Bool) :
    ((program code start).instantiate read history).run = (sourceCode read code).run := by
  induction code generalizing start with
  | nil => rfl
  | cons b code ih =>
    rw [program,castFinish_instantiate,append_run_fixed _ _ _ _ _ (ih _),AdaptiveCircuit.run_seq,blockProgram_run]
    simp only [sourceCode,AdaptiveCircuit.run_seq]


structure SiteGeometry {n} (site : MaskedSite n) : Prop where
  original : WEXUnlookup.SiteGeometry site
  placed : ∀ i ∈ site.code, Placed bits windowPaths windowRoot i
  bank : ∀ i ∈ site.code, HotAvoid i


theorem normalized_simulation {n} (read : ConstantBit n → Bool) (code : WCode n)
    (hp : ∀ i ∈ code, PlacedPair bits windowPaths windowRoot i) :
    ∃ cs : List ℂ, List.Forall₂ (SimulationBranch read code bits windowPaths windowRoot)
      (source read bits windowPaths windowRoot (normalizeW code)).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  obtain ⟨cs,aligned,mass⟩ := pair_source_simulation read bits windowPaths windowRoot
    (by simp [bits,WEX.widthBits,windowPaths]) (normalizeW code) (pair_placed_normalize _ _ _ _ hp)
  refine ⟨cs,aligned.imp ?_,mass⟩
  intro b c hb
  obtain ⟨m,hm,hb⟩ := hb
  refine ⟨m,by simpa [literalRecords_normalize] using hm,?_⟩
  intro address st hs
  simpa only [specialize_normalize_run] using hb address st hs

theorem masked_run {n} (read : ConstantBit n → Bool) (site : MaskedSite n)
    (hg : SiteGeometry site) (a : Nat) (st : ECDSAAdd.State) (m : List Bool)
    (hs : SimulationValid bits windowPaths windowRoot a st)
    (hh : MeasuredClear.HotClean hot st.basis) :
    ECDSAAdd.run ((specialize site.code a).instantiate read) m st =
      let next := ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st
      ⟨next.phase,tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis⟩ := by
  have hp : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
    intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
  have hhot : ∀ i ∈ site.prefix, HotAvoid i := by
    intro i hi; exact hg.bank i (List.mem_append_left _ hi)
  have hnext := reference_preserves read site.prefix a hp hhot st hs hh m
  have hlast := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
  have hroot : site.guard ∉ portTargets site.ports := List.disjoint_left.mp hlast.2.2 (by simp [lookupRoot])
  simp only [MaskedSite.code,specialize_append,ECDSAAdd.ShorPort.Tmpl.instantiate_append,
    ECDSAAdd.run_append,ECDSAAdd.run_take]
  simpa [specialize,WInstr.specialize] using portTemplate_run read (some site.guard) site.ports a windowRoot
    (m.drop (ECDSAAdd.measurementCount ((specialize site.prefix a).instantiate read)))
    (ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st)
    hlast.2.1 hroot hnext.1.2.2

def BlockSimulation {n} (read : ConstantBit n → Bool) (block : Block n)
    (branch : InstrumentBranch) (c : ℂ) : Prop :=
  ∃ m : List Bool, m.length = literalRecords block.code ∧
    ∀ address st, SimulationValid bits windowPaths windowRoot address st →
      MeasuredClear.HotClean hot st.basis → BlockSafe read address block st →
      branch.kraus (Bridge.signedKet st) =
        c • Bridge.signedKet (ECDSAAdd.run (blockReference read address block) m st)

def BlockGeometry {n} : Block n → Prop
  | .plain code => (∀ i ∈ code, PlacedPair bits windowPaths windowRoot i) ∧
      (∀ i ∈ code, HotAvoid i)
  | .masked site => SiteGeometry site

theorem block_simulation {n} (read : ConstantBit n → Bool) (block : Block n)
    (hg : BlockGeometry block) :
    ∃ cs : List ℂ, List.Forall₂ (BlockSimulation read block) (blockSource read block).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  cases block with
  | plain code =>
    obtain ⟨cs,aligned,mass⟩ := normalized_simulation read code hg.1
    refine ⟨cs,aligned.imp ?_,mass⟩
    intro b c hb
    obtain ⟨m,hm,hb⟩ := hb
    exact ⟨m,hm,fun address st hs _ _ => hb address st hs⟩
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hhot : ∀ i ∈ site.prefix, HotAvoid i := by
      intro i hi; exact hg.bank i (List.mem_append_left _ hi)
    obtain ⟨preCs,preAligned,preMass⟩ := normalized_simulation read site.prefix hp
    obtain ⟨cs,aligned,mass⟩ := clearProgram_coherent read site hg.original 0 Fin.elim0
    refine ⟨coherentSeqCoefficients preCs cs,?_,?_⟩
    · rw [blockSource,AdaptiveCircuit.run_seq]
      apply simulationAligned_seq preAligned aligned
      intro b₁ c₁ b₂ c₂ h₁ h₂
      obtain ⟨m,hm,h₁⟩ := h₁
      refine ⟨m,?_,?_⟩
      · simpa [Block.code,MaskedSite.code,literalRecords] using hm
      · intro a st hs hh hsafe
        let next := ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st
        have hn := reference_preserves read site.prefix a hp hhot st hs hh m
        have hrun := masked_run read site hg a st m hs hh
        have hclean : Clean (portTargets site.ports)
            (tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis) := by
          have h := hsafe m
          rw [hrun] at h
          exact h
        have hlast := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
        have hvalid : MeasuredClear.HotClean hot next.basis ∧ Clean windowPaths next.basis ∧
            ∀ p ∈ site.ports, next.basis p.target = (next.basis site.guard &&
              decide (read (p.ref (tableAddressValue bits next.basis)) = p.value)) := by
          refine ⟨hn.2,hn.1.1,?_⟩
          rw [hn.1.2.1]
          exact loaded_of_clean_unload read site.ports a site.guard next.basis hlast.2.1 hclean
        have hclear : b₂.kraus (ket next.basis) =
            c₂ • ket (tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis) := by
          rw [← clear_eq_unload read site.ports a site.guard next.basis hclean]
          simpa [ket] using h₂ next.basis hvalid
        have hsigned : b₂.kraus (Bridge.signedKet next) = c₂ •
            Bridge.signedKet (ECDSAAdd.run ((specialize site.code a).instantiate read) m st) := by
          rw [hrun]
          change b₂.kraus (Bridge.signedKet next) = c₂ • Bridge.signedKet
            ⟨next.phase,tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis⟩
          cases hphase : next.phase <;> simp [Bridge.signedKet,hphase,hclear,map_neg]
        change b₂.kraus (b₁.kraus (Bridge.signedKet st)) = _
        rw [h₁ a st hs,map_smul,hsigned]
        simp [smul_smul,blockReference,Block.code]
    · rw [simulationCoefficients_mass,preMass,mass]
      norm_num


theorem block_placed {n} (b : Block n) (hg : BlockGeometry b) :
    (∀ i ∈ b.code, PlacedPair bits windowPaths windowRoot i) ∧
      (∀ i ∈ b.code, HotAvoid i) := by
  cases b with
  | plain code => exact hg
  | masked site => exact ⟨fun i hi => placed_implies_pair _ _ _ _ (hg.placed i hi),hg.bank⟩

def Simulation {n} (read : ConstantBit n → Bool) (code : Code n)
    (b : InstrumentBranch) (c : ℂ) : Prop :=
  ∃ m : List Bool, m.length = literalRecords (erase code) ∧
    ∀ a st, SimulationValid bits windowPaths windowRoot a st →
      MeasuredClear.HotClean hot st.basis → Safe read a code st →
      b.kraus (Bridge.signedKet st) = c • Bridge.signedKet (ECDSAAdd.run (reference read a code) m st)

theorem source_simulation {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b) :
    ∃ cs : List ℂ, List.Forall₂ (Simulation read code) (sourceCode read code).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  induction code with
  | nil =>
    refine ⟨[1],.cons ?_ .nil,by simp⟩
    exact ⟨[],rfl,fun a st _ _ _ => by simp [reference,erase,specialize,ECDSAAdd.ShorPort.Tmpl.instantiate,ECDSAAdd.run]⟩
  | cons b code ih =>
    obtain ⟨cs₁,h₁,mass₁⟩ := block_simulation read b (hg b (by simp))
    obtain ⟨cs₂,h₂,mass₂⟩ := ih (fun c hc => hg c (by simp [hc]))
    have geo := block_placed b (hg b (by simp))
    refine ⟨coherentSeqCoefficients cs₁ cs₂,?_,?_⟩
    · rw [sourceCode,AdaptiveCircuit.run_seq]
      apply simulationAligned_seq h₁ h₂
      intro b₁ c₁ b₂ c₂ hb₁ hb₂
      obtain ⟨m₁,len₁,run₁⟩ := hb₁
      obtain ⟨m₂,len₂,run₂⟩ := hb₂
      refine ⟨m₁++m₂,?_,?_⟩
      · simp [erase,List.length_append,len₁,len₂]
      · intro a st hs hh hsafe
        have hm : m₁.length = ECDSAAdd.measurementCount (blockReference read a b) :=
          len₁.trans (specialize_counts read b.code a).2.symm
        have hn := reference_preserves read b.code a geo.1 geo.2 st hs hh m₁
        change SimulationValid bits windowPaths windowRoot a
            (ECDSAAdd.run (blockReference read a b) m₁ st) ∧ MeasuredClear.HotClean hot
            (ECDSAAdd.run (blockReference read a b) m₁ st).basis at hn
        change b₂.kraus (b₁.kraus (Bridge.signedKet st)) = _
        rw [run₁ a st hs hh hsafe.1,map_smul,run₂ a (ECDSAAdd.run (blockReference read a b) m₁ st) hn.1 hn.2 (hsafe.2 m₁ hm),
          reference_cons,run_append_records _ _ m₁ m₂ st hm]
        simp [smul_smul]
    · rw [simulationCoefficients_mass,mass₁,mass₂]
      norm_num

/-- All addresses share one normalized branch coefficient list. -/
theorem program_coherent {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b)
    (Valid : BasisState → Prop) (result : BasisState → BasisState)
    (hsafe : ∀ s, Valid s → Safe read (tableAddressValue bits s) code ⟨false,s⟩)
    (hrun : ∀ s, Valid s → ∀ m,
      ECDSAAdd.run (reference read (tableAddressValue bits s) code) m ⟨false,s⟩ = ⟨false,result s⟩)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((program code start).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ result)
      (fun s => Clean windowPaths s ∧ s windowRoot = true ∧ MeasuredClear.HotClean hot s ∧ Valid s) := by
  obtain ⟨cs,aligned,mass⟩ := source_simulation read code hg
  refine ⟨cs,?_,mass⟩
  rw [program_run]
  apply aligned.imp
  intro b c hb s hs
  obtain ⟨m,_,h⟩ := hb
  have he := h (tableAddressValue bits s) ⟨false,s⟩ ⟨hs.1,rfl,hs.2.1⟩ hs.2.2.1 (hsafe s hs.2.2.2)
  rw [Bridge.signedKet_false,hrun s hs.2.2.2 m,Bridge.signedKet_false] at he
  simpa [ket] using he

end
end ShorECDLP.Entrant.WEXUnlookupWidth13


namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] MeasuredClear.measuredClear

theorem reference_preserves {n} (read : ConstantBit n → Bool) (code : WCode n) (a : Nat)
    (hp : ∀ i ∈ code, PlacedPair bits windowPaths windowRoot i)
    (hh : ∀ i ∈ code, HotAvoid i)
    (st : ECDSAAdd.State) (hs : SimulationValid bits windowPaths windowRoot a st)
    (hc : MeasuredClear.HotClean hot st.basis) (m : List Bool) :
    SimulationValid bits windowPaths windowRoot a
        (ECDSAAdd.run ((specialize code a).instantiate read) m st) ∧
      MeasuredClear.HotClean hot (ECDSAAdd.run ((specialize code a).instantiate read) m st).basis := by
  induction code generalizing st m with
  | nil => exact ⟨hs,hc⟩
  | cons i code ih =>
    have ht := fun j hj => hp j (List.mem_cons_of_mem i hj)
    have hht := fun j hj => hh j (List.mem_cons_of_mem i hj)
    have hi := hp i (by simp)
    have hhi := hh i (by simp)
    simp only [specialize,List.flatMap_cons,ECDSAAdd.ShorPort.Tmpl.instantiate_append,ECDSAAdd.run_append]
    cases i with
    | literal p =>
      simp only [WInstr.specialize,ECDSAAdd.ShorPort.Tmpl.instantiate_lit]
      apply ih ht hht
      · exact literal_preserves_simulation (n := n) p _ _ _ _ hi st hs _
      · intro i
        rw [ECDSAAdd.run_preserves_outside p _ st (hot i) (hhi i)]
        exact hc i
    | lookup control ps =>
      have hip := hi
      dsimp only [PlacedPair] at hip
      have hmemq : lookupRoot windowRoot control ∈ windowRoot :: lookupRoot windowRoot control :: bits ++ windowPaths := by simp
      have hmemr : windowRoot ∈ windowRoot :: lookupRoot windowRoot control :: bits ++ windowPaths := by simp
      have hqa : lookupRoot windowRoot control ∉ portTargets (ps.take 258) := by
        intro hm; rw [portTargets,List.map_take] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemq (List.take_subset _ _ hm)
      have hqb : lookupRoot windowRoot control ∉ portTargets (ps.drop 258) := by
        intro hm; rw [portTargets,List.map_drop] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemq (List.drop_subset _ _ hm)
      have hra : windowRoot ∉ portTargets (ps.take 258) := by
        intro hm; rw [portTargets,List.map_take] at hm
        exact List.disjoint_left.mp hip.2.2.2 hmemr (List.take_subset _ _ hm)
      have hspec (m' : List Bool) := pairPort_specialize_run_control read control (ps.take 258) (ps.drop 258)
        a windowRoot m' st hip.2.1 hip.2.2.1 hqa hqb hra hs.2.2
      simp only [List.take_append_drop] at hspec
      rw [WInstr.specialize,hspec]
      apply ih ht hht
      · exact pair_lookup_preserves_simulation read control ps _ _ _ _ hi st hs
      · intro i
        have hout₁ : hot i ∉ portMask read (ps.take 258) a := fun hm => hhi i (by
          have h' := tableBitsMask_subset _ _ hm
          rw [portTargets,List.map_take] at h'
          exact List.take_subset _ _ h')
        have hout₂ : hot i ∉ portMask read (ps.drop 258) a := fun hm => hhi i (by
          have h' := tableBitsMask_subset _ _ hm
          rw [portTargets,List.map_drop] at h'
          exact List.drop_subset _ _ h')
        change tableXorState (portMask read (ps.drop 258) a) (st.basis (lookupRoot windowRoot control))
          (tableXorState (portMask read (ps.take 258) a) (st.basis (lookupRoot windowRoot control)) st.basis) (hot i) = false
        rw [tableXorState_outside _ _ _ _ hout₂,tableXorState_outside _ _ _ _ hout₁]
        exact hc i


def clearSource {n} (read : ConstantBit n → Bool) (site : MaskedSite n) : AdaptiveCircuit :=
  (clearProgram site 0).instantiate read Fin.elim0

theorem clearProgram_run {n} (read : ConstantBit n → Bool) (site : MaskedSite n)
    (start : Nat) (history : Fin start → Bool) :
    ((clearProgram site start).instantiate read history).run = (clearSource read site).run := by
  simp only [clearProgram,clearSource,MeasuredClear.measuredClear_run]

def blockRecords {n} : Block n → Nat
  | .plain code => codeRecords bits windowPaths windowRoot (normalizeW code)
  | .masked site => codeRecords bits windowPaths windowRoot (normalizeW site.prefix) +
      site.ports.length + (MeasuredClear.recordMeasurements
        (MeasuredClear.recordUnaryOps (tableAddressTree high 0 1) site.guard highPaths)+127)

def blockProgram {n} (b : Block n) (start : Nat) : Straight n start (start+blockRecords b) :=
  match b with
  | .plain code => compile bits windowPaths windowRoot (normalizeW code) start
  | .masked site => castFinish (by simp [blockRecords,clearData]; omega)
      ((compile bits windowPaths windowRoot (normalizeW site.prefix) start).append
        (clearProgram site (start+codeRecords bits windowPaths windowRoot (normalizeW site.prefix))))

def records {n} : Code n → Nat
  | [] => 0
  | b::code => blockRecords b + records code

def program {n} : (code : Code n) → (start : Nat) → Straight n start (start+records code)
  | [], _ => .done
  | b::code, start => castFinish (by simp [records]; omega)
      ((blockProgram b start).append (program code (start+blockRecords b)))

def blockSource {n} (read : ConstantBit n → Bool) : Block n → AdaptiveCircuit
  | .plain code => source read bits windowPaths windowRoot (normalizeW code)
  | .masked site => (source read bits windowPaths windowRoot (normalizeW site.prefix)).seq
      (clearSource read site)

def sourceCode {n} (read : ConstantBit n → Bool) : Code n → AdaptiveCircuit
  | [] => .done
  | b::code => (blockSource read b).seq (sourceCode read code)

theorem blockProgram_run {n} (read : ConstantBit n → Bool) (b : Block n)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgram b start).instantiate read history).run = (blockSource read b).run := by
  cases b with
  | plain code => exact compile_run read _ _ _ _ _ _
  | masked site =>
    rw [blockProgram,castFinish_instantiate,append_run_fixed _ _ _ _ _ (fun h => clearProgram_run read site _ h),
      AdaptiveCircuit.run_seq,compile_run]
    simp only [blockSource,AdaptiveCircuit.run_seq]

theorem program_run {n} (read : ConstantBit n → Bool) (code : Code n)
    (start : Nat) (history : Fin start → Bool) :
    ((program code start).instantiate read history).run = (sourceCode read code).run := by
  induction code generalizing start with
  | nil => rfl
  | cons b code ih =>
    rw [program,castFinish_instantiate,append_run_fixed _ _ _ _ _ (ih _),AdaptiveCircuit.run_seq,blockProgram_run]
    simp only [sourceCode,AdaptiveCircuit.run_seq]


structure SiteGeometry {n} (site : MaskedSite n) : Prop where
  original : WEXUnlookup.SiteGeometry site
  placed : ∀ i ∈ site.code, Placed bits windowPaths windowRoot i
  bank : ∀ i ∈ site.code, HotAvoid i


theorem normalized_simulation {n} (read : ConstantBit n → Bool) (code : WCode n)
    (hp : ∀ i ∈ code, PlacedPair bits windowPaths windowRoot i) :
    ∃ cs : List ℂ, List.Forall₂ (SimulationBranch read code bits windowPaths windowRoot)
      (source read bits windowPaths windowRoot (normalizeW code)).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  obtain ⟨cs,aligned,mass⟩ := pair_source_simulation read bits windowPaths windowRoot
    (by simp [bits,WEX.widthBits,windowPaths]) (normalizeW code) (pair_placed_normalize _ _ _ _ hp)
  refine ⟨cs,aligned.imp ?_,mass⟩
  intro b c hb
  obtain ⟨m,hm,hb⟩ := hb
  refine ⟨m,by simpa [literalRecords_normalize] using hm,?_⟩
  intro address st hs
  simpa only [specialize_normalize_run] using hb address st hs

theorem masked_run {n} (read : ConstantBit n → Bool) (site : MaskedSite n)
    (hg : SiteGeometry site) (a : Nat) (st : ECDSAAdd.State) (m : List Bool)
    (hs : SimulationValid bits windowPaths windowRoot a st)
    (hh : MeasuredClear.HotClean hot st.basis) :
    ECDSAAdd.run ((specialize site.code a).instantiate read) m st =
      let next := ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st
      ⟨next.phase,tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis⟩ := by
  have hp : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
    intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
  have hhot : ∀ i ∈ site.prefix, HotAvoid i := by
    intro i hi; exact hg.bank i (List.mem_append_left _ hi)
  have hnext := reference_preserves read site.prefix a hp hhot st hs hh m
  have hlast := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
  have hroot : site.guard ∉ portTargets site.ports := List.disjoint_left.mp hlast.2.2 (by simp [lookupRoot])
  simp only [MaskedSite.code,specialize_append,ECDSAAdd.ShorPort.Tmpl.instantiate_append,
    ECDSAAdd.run_append,ECDSAAdd.run_take]
  simpa [specialize,WInstr.specialize] using portTemplate_run read (some site.guard) site.ports a windowRoot
    (m.drop (ECDSAAdd.measurementCount ((specialize site.prefix a).instantiate read)))
    (ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st)
    hlast.2.1 hroot hnext.1.2.2

def BlockSimulation {n} (read : ConstantBit n → Bool) (block : Block n)
    (branch : InstrumentBranch) (c : ℂ) : Prop :=
  ∃ m : List Bool, m.length = literalRecords block.code ∧
    ∀ address st, SimulationValid bits windowPaths windowRoot address st →
      MeasuredClear.HotClean hot st.basis → BlockSafe read address block st →
      branch.kraus (Bridge.signedKet st) =
        c • Bridge.signedKet (ECDSAAdd.run (blockReference read address block) m st)

def BlockGeometry {n} : Block n → Prop
  | .plain code => (∀ i ∈ code, PlacedPair bits windowPaths windowRoot i) ∧
      (∀ i ∈ code, HotAvoid i)
  | .masked site => SiteGeometry site

theorem block_simulation {n} (read : ConstantBit n → Bool) (block : Block n)
    (hg : BlockGeometry block) :
    ∃ cs : List ℂ, List.Forall₂ (BlockSimulation read block) (blockSource read block).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  cases block with
  | plain code =>
    obtain ⟨cs,aligned,mass⟩ := normalized_simulation read code hg.1
    refine ⟨cs,aligned.imp ?_,mass⟩
    intro b c hb
    obtain ⟨m,hm,hb⟩ := hb
    exact ⟨m,hm,fun address st hs _ _ => hb address st hs⟩
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hhot : ∀ i ∈ site.prefix, HotAvoid i := by
      intro i hi; exact hg.bank i (List.mem_append_left _ hi)
    obtain ⟨preCs,preAligned,preMass⟩ := normalized_simulation read site.prefix hp
    obtain ⟨cs,aligned,mass⟩ := clearProgram_coherent read site hg.original 0 Fin.elim0
    refine ⟨coherentSeqCoefficients preCs cs,?_,?_⟩
    · rw [blockSource,AdaptiveCircuit.run_seq]
      apply simulationAligned_seq preAligned aligned
      intro b₁ c₁ b₂ c₂ h₁ h₂
      obtain ⟨m,hm,h₁⟩ := h₁
      refine ⟨m,?_,?_⟩
      · simpa [Block.code,MaskedSite.code,literalRecords] using hm
      · intro a st hs hh hsafe
        let next := ECDSAAdd.run ((specialize site.prefix a).instantiate read) m st
        have hn := reference_preserves read site.prefix a hp hhot st hs hh m
        have hrun := masked_run read site hg a st m hs hh
        have hclean : Clean (portTargets site.ports)
            (tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis) := by
          have h := hsafe m
          rw [hrun] at h
          exact h
        have hlast := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
        have hvalid : MeasuredClear.HotClean hot next.basis ∧ Clean windowPaths next.basis ∧
            ∀ p ∈ site.ports, next.basis p.target = (next.basis site.guard &&
              decide (read (p.ref (tableAddressValue bits next.basis)) = p.value)) := by
          refine ⟨hn.2,hn.1.1,?_⟩
          rw [hn.1.2.1]
          exact loaded_of_clean_unload read site.ports a site.guard next.basis hlast.2.1 hclean
        have hclear : b₂.kraus (ket next.basis) =
            c₂ • ket (tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis) := by
          rw [← clear_eq_unload read site.ports a site.guard next.basis hclean]
          simpa [ket] using h₂ next.basis hvalid
        have hsigned : b₂.kraus (Bridge.signedKet next) = c₂ •
            Bridge.signedKet (ECDSAAdd.run ((specialize site.code a).instantiate read) m st) := by
          rw [hrun]
          change b₂.kraus (Bridge.signedKet next) = c₂ • Bridge.signedKet
            ⟨next.phase,tableXorState (portMask read site.ports a) (next.basis site.guard) next.basis⟩
          cases hphase : next.phase <;> simp [Bridge.signedKet,hphase,hclear,map_neg]
        change b₂.kraus (b₁.kraus (Bridge.signedKet st)) = _
        rw [h₁ a st hs,map_smul,hsigned]
        simp [smul_smul,blockReference,Block.code]
    · rw [simulationCoefficients_mass,preMass,mass]
      norm_num


theorem block_placed {n} (b : Block n) (hg : BlockGeometry b) :
    (∀ i ∈ b.code, PlacedPair bits windowPaths windowRoot i) ∧
      (∀ i ∈ b.code, HotAvoid i) := by
  cases b with
  | plain code => exact hg
  | masked site => exact ⟨fun i hi => placed_implies_pair _ _ _ _ (hg.placed i hi),hg.bank⟩

def Simulation {n} (read : ConstantBit n → Bool) (code : Code n)
    (b : InstrumentBranch) (c : ℂ) : Prop :=
  ∃ m : List Bool, m.length = literalRecords (erase code) ∧
    ∀ a st, SimulationValid bits windowPaths windowRoot a st →
      MeasuredClear.HotClean hot st.basis → Safe read a code st →
      b.kraus (Bridge.signedKet st) = c • Bridge.signedKet (ECDSAAdd.run (reference read a code) m st)

theorem source_simulation {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b) :
    ∃ cs : List ℂ, List.Forall₂ (Simulation read code) (sourceCode read code).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  induction code with
  | nil =>
    refine ⟨[1],.cons ?_ .nil,by simp⟩
    exact ⟨[],rfl,fun a st _ _ _ => by simp [reference,erase,specialize,ECDSAAdd.ShorPort.Tmpl.instantiate,ECDSAAdd.run]⟩
  | cons b code ih =>
    obtain ⟨cs₁,h₁,mass₁⟩ := block_simulation read b (hg b (by simp))
    obtain ⟨cs₂,h₂,mass₂⟩ := ih (fun c hc => hg c (by simp [hc]))
    have geo := block_placed b (hg b (by simp))
    refine ⟨coherentSeqCoefficients cs₁ cs₂,?_,?_⟩
    · rw [sourceCode,AdaptiveCircuit.run_seq]
      apply simulationAligned_seq h₁ h₂
      intro b₁ c₁ b₂ c₂ hb₁ hb₂
      obtain ⟨m₁,len₁,run₁⟩ := hb₁
      obtain ⟨m₂,len₂,run₂⟩ := hb₂
      refine ⟨m₁++m₂,?_,?_⟩
      · simp [erase,List.length_append,len₁,len₂]
      · intro a st hs hh hsafe
        have hm : m₁.length = ECDSAAdd.measurementCount (blockReference read a b) :=
          len₁.trans (specialize_counts read b.code a).2.symm
        have hn := reference_preserves read b.code a geo.1 geo.2 st hs hh m₁
        change SimulationValid bits windowPaths windowRoot a
            (ECDSAAdd.run (blockReference read a b) m₁ st) ∧ MeasuredClear.HotClean hot
            (ECDSAAdd.run (blockReference read a b) m₁ st).basis at hn
        change b₂.kraus (b₁.kraus (Bridge.signedKet st)) = _
        rw [run₁ a st hs hh hsafe.1,map_smul,run₂ a (ECDSAAdd.run (blockReference read a b) m₁ st) hn.1 hn.2 (hsafe.2 m₁ hm),
          reference_cons,run_append_records _ _ m₁ m₂ st hm]
        simp [smul_smul]
    · rw [simulationCoefficients_mass,mass₁,mass₂]
      norm_num

/-- All addresses share one normalized branch coefficient list. -/
theorem program_coherent {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b)
    (Valid : BasisState → Prop) (result : BasisState → BasisState)
    (hsafe : ∀ s, Valid s → Safe read (tableAddressValue bits s) code ⟨false,s⟩)
    (hrun : ∀ s, Valid s → ∀ m,
      ECDSAAdd.run (reference read (tableAddressValue bits s) code) m ⟨false,s⟩ = ⟨false,result s⟩)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((program code start).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ result)
      (fun s => Clean windowPaths s ∧ s windowRoot = true ∧ MeasuredClear.HotClean hot s ∧ Valid s) := by
  obtain ⟨cs,aligned,mass⟩ := source_simulation read code hg
  refine ⟨cs,?_,mass⟩
  rw [program_run]
  apply aligned.imp
  intro b c hb s hs
  obtain ⟨m,_,h⟩ := hb
  have he := h (tableAddressValue bits s) ⟨false,s⟩ ⟨hs.1,rfl,hs.2.1⟩ hs.2.2.1 (hsafe s hs.2.2.2)
  rw [Bridge.signedKet_false,hrun s hs.2.2.2 m,Bridge.signedKet_false] at he
  simpa [ket] using he

end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] ECDSAAdd.run program blockProgram clearProgram

theorem row_geometry : ∀ b ∈ row, BlockGeometry b := by
  intro b hb
  have hnarrow : ∀ i ∈ b.code, PlacedPair bits windowPaths windowRoot i := by
    intro i hi
    have hmem : i ∈ clearReferenceRow probeRows := erase_row ▸ block_mem_erase row b hb i hi
    simpa only [bits] using WEX.clearReferenceRow_width_placed 13 (by omega) i hmem
  have hold := WEXUnlookup.row_geometry b hb
  cases b with
  | plain code => exact ⟨hnarrow,hold.2⟩
  | masked site =>
    have hq : ∀ i ∈ (Block.masked site).code, Placed bits windowPaths windowRoot i := by
      rcases row_masked site hb with h3 | hs | hs
      · have ht := row3_masked_tight site h3
        intro i hi
        have hmem : i ∈ tightReferenceRow probeRows := erase_tightRow ▸ block_mem_erase tightRow _ ht i hi
        simpa only [bits] using WEX.tightReferenceRow_width_placed 13 (by omega) probeRows i hmem
      · subst hs
        exact scr_placed bits hnarrow
      · subst hs
        exact scrD_placed bits hnarrow
    exact ⟨hold,hq,hold.bank⟩

theorem row_safe (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (hQ : ShorECDLP.order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (s : BasisState) (hs : liveReady s) :
    Safe (readConstant coeffs Q) (tableAddressValue bits s) row ⟨false,s⟩ := by
  let a := tableAddressValue bits s
  let C := Single.Physical.tablePoint coeffs Q a
  have hC : C ≠ 0 := hn _
  have hord : ShorECDLP.order • C = 0 := Single.Physical.tablePoint_order coeffs Q hQ a
  obtain ⟨P,hP⟩ := hs.1.2
  have work : ECDSAAdd.regValue streamLayout.work s = 0 :=
    (regValue_zero _ _).mpr (fun w hw => hs.2.1 w (List.mem_append_left _ hw))
  have h838 : (838 : Wire) ∉ streamLayout.work := by
    intro hm; have h := streamWork_lower _ hm; norm_num at h
  have pool : ECDSAAdd.regValue streamLayout.work (flipInfinity s) = 0 :=
    (reg_update_outside _ _ _ _ h838).trans work
  have clean (w : Wire) (hw : w ∈ streamLayout.inPlaceFlags ++ streamLayout.dialogPool) :
      flipInfinity s w = false := (regValue_zero _ _).mp pool w (one_boundary_work_subset streamLayout hw)
  have initial : PointDialogBoundary streamLayout (Bridge.toB P) true (fun _=>false) (flipInfinity s) := by
    refine ⟨flipInfinity_holds s (Bridge.toB P) (StreamPoint.of_coordinates s P hs.1.1.1.1 hP),?_,?_,?_⟩
    · simpa [streamLayout_control,flipInfinity,ECDSAAdd.writeBit] using hs.1.1.1.2
    · intro w hw; exact clean w (by simp [hw])
    · exact (regValue_zero _ _).mpr (fun w hw => clean w (by simp [hw]))
  cases he : Bridge.toB C with
  | zero =>
    have hzero : C = 0 := congrArg ECDSAAdd.ShorPort.toA he
    exact (hC hzero).elim
  | @some cx cy hc =>
    have ce : C = toA (.some hc) := congrArg toA he
    have hr : RowReads (readConstant coeffs Q) (probeRows a) (.some hc) :=
      readConstant_rowReads coeffs Q _ _ ce
    have ho : ShorECDLP.order • (.some hc : Point) = 0 := by rw [← he]; exact hord
    have hp2 := torsion_unit_remainder_ne_zero (.some hc) ShorECDLP.order 2
      (WeierstrassCurve.Affine.Point.some_ne_zero hc) ho (by norm_num [ShorECDLP.order])
    have hp3 := torsion_unit_remainder_ne_zero (.some hc) ShorECDLP.order 3
      (WeierstrassCurve.Affine.Point.some_ne_zero hc) ho (by norm_num [ShorECDLP.order])
    have hd : (.some hc : Point)+.some hc ≠ 0 := by simpa only [two_nsmul] using hp2
    have ht : (.some hc : Point)+.some hc+.some hc ≠ 0 := by
      simpa only [show (3 : Nat) = 2+1 from rfl,succ_nsmul,two_nsmul] using hp3
    have en := enables_true hc hd ht
    have hdo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0 := by rw [nsmul_add,ho,zero_add]
    exact row_safe_of_boundary (readConstant coeffs Q) a (Bridge.toB P) hc hr en.1 en.2 hd hdo s initial hs.2.2


def rowState (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (s : BasisState) : BasisState :=
  pointWrite (inputPoint s + Single.Physical.tablePoint coeffs Q (tableAddressValue bits s)) s

theorem row_coherent (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((program row start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (rowState coeffs Q))
      (fun s => liveReady s ∧ MeasuredClear.HotClean hot s) := by
  have h := program_coherent (readConstant coeffs Q) row row_geometry liveReady (rowState coeffs Q)
    (row_safe coeffs Q hQ hn) (by
      intro s hs m
      have old := clearReferenceRow_run_any (tableAddressValue bits s) coeffs Q hQ hn s hs m
      rw [specialize_normalize_run] at old
      simpa only [reference,erase_row,rowState] using old) start history
  obtain ⟨cs,aligned,mass⟩ := h
  refine ⟨cs,aligned.imp ?_,mass⟩
  intro b c hb s hs
  exact hb s ⟨fun w hw => hs.1.2.1 w (List.mem_append_right _ hw),hs.1.2.2,hs.2,hs.1⟩
end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] ECDSAAdd.run program blockProgram clearProgram

theorem row_geometry : ∀ b ∈ row, BlockGeometry b := by
  intro b hb
  have hnarrow : ∀ i ∈ b.code, PlacedPair bits windowPaths windowRoot i := by
    intro i hi
    have hmem : i ∈ clearReferenceRow probeRows := erase_row ▸ block_mem_erase row b hb i hi
    simpa only [bits] using WEX.clearReferenceRow_width_placed 14 (by omega) i hmem
  have hold := WEXUnlookup.row_geometry b hb
  cases b with
  | plain code => exact ⟨hnarrow,hold.2⟩
  | masked site =>
    have hq : ∀ i ∈ (Block.masked site).code, Placed bits windowPaths windowRoot i := by
      rcases row_masked site hb with h3 | hs | hs
      · have ht := row3_masked_tight site h3
        intro i hi
        have hmem : i ∈ tightReferenceRow probeRows := erase_tightRow ▸ block_mem_erase tightRow _ ht i hi
        simpa only [bits] using WEX.tightReferenceRow_width_placed 14 (by omega) probeRows i hmem
      · subst hs
        exact scr_placed bits hnarrow
      · subst hs
        exact scrD_placed bits hnarrow
    exact ⟨hold,hq,hold.bank⟩

theorem row_safe (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (hQ : ShorECDLP.order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (s : BasisState) (hs : liveReady s) :
    Safe (readConstant coeffs Q) (tableAddressValue bits s) row ⟨false,s⟩ := by
  let a := tableAddressValue bits s
  let C := Single.Physical.tablePoint coeffs Q a
  have hC : C ≠ 0 := hn _
  have hord : ShorECDLP.order • C = 0 := Single.Physical.tablePoint_order coeffs Q hQ a
  obtain ⟨P,hP⟩ := hs.1.2
  have work : ECDSAAdd.regValue streamLayout.work s = 0 :=
    (regValue_zero _ _).mpr (fun w hw => hs.2.1 w (List.mem_append_left _ hw))
  have h838 : (838 : Wire) ∉ streamLayout.work := by
    intro hm; have h := streamWork_lower _ hm; norm_num at h
  have pool : ECDSAAdd.regValue streamLayout.work (flipInfinity s) = 0 :=
    (reg_update_outside _ _ _ _ h838).trans work
  have clean (w : Wire) (hw : w ∈ streamLayout.inPlaceFlags ++ streamLayout.dialogPool) :
      flipInfinity s w = false := (regValue_zero _ _).mp pool w (one_boundary_work_subset streamLayout hw)
  have initial : PointDialogBoundary streamLayout (Bridge.toB P) true (fun _=>false) (flipInfinity s) := by
    refine ⟨flipInfinity_holds s (Bridge.toB P) (StreamPoint.of_coordinates s P hs.1.1.1.1 hP),?_,?_,?_⟩
    · simpa [streamLayout_control,flipInfinity,ECDSAAdd.writeBit] using hs.1.1.1.2
    · intro w hw; exact clean w (by simp [hw])
    · exact (regValue_zero _ _).mpr (fun w hw => clean w (by simp [hw]))
  cases he : Bridge.toB C with
  | zero =>
    have hzero : C = 0 := congrArg ECDSAAdd.ShorPort.toA he
    exact (hC hzero).elim
  | @some cx cy hc =>
    have ce : C = toA (.some hc) := congrArg toA he
    have hr : RowReads (readConstant coeffs Q) (probeRows a) (.some hc) :=
      readConstant_rowReads coeffs Q _ _ ce
    have ho : ShorECDLP.order • (.some hc : Point) = 0 := by rw [← he]; exact hord
    have hp2 := torsion_unit_remainder_ne_zero (.some hc) ShorECDLP.order 2
      (WeierstrassCurve.Affine.Point.some_ne_zero hc) ho (by norm_num [ShorECDLP.order])
    have hp3 := torsion_unit_remainder_ne_zero (.some hc) ShorECDLP.order 3
      (WeierstrassCurve.Affine.Point.some_ne_zero hc) ho (by norm_num [ShorECDLP.order])
    have hd : (.some hc : Point)+.some hc ≠ 0 := by simpa only [two_nsmul] using hp2
    have ht : (.some hc : Point)+.some hc+.some hc ≠ 0 := by
      simpa only [show (3 : Nat) = 2+1 from rfl,succ_nsmul,two_nsmul] using hp3
    have en := enables_true hc hd ht
    have hdo : ShorECDLP.order • ((.some hc : Point)+.some hc) = 0 := by rw [nsmul_add,ho,zero_add]
    exact row_safe_of_boundary (readConstant coeffs Q) a (Bridge.toB P) hc hr en.1 en.2 hd hdo s initial hs.2.2


def rowState (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (s : BasisState) : BasisState :=
  pointWrite (inputPoint s + Single.Physical.tablePoint coeffs Q (tableAddressValue bits s)) s

theorem row_coherent (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((program row start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (rowState coeffs Q))
      (fun s => liveReady s ∧ MeasuredClear.HotClean hot s) := by
  have h := program_coherent (readConstant coeffs Q) row row_geometry liveReady (rowState coeffs Q)
    (row_safe coeffs Q hQ hn) (by
      intro s hs m
      have old := clearReferenceRow_run_any (tableAddressValue bits s) coeffs Q hQ hn s hs m
      rw [specialize_normalize_run] at old
      simpa only [reference,erase_row,rowState] using old) start history
  obtain ⟨cs,aligned,mass⟩ := h
  refine ⟨cs,aligned.imp ?_,mass⟩
  intro b c hb s hs
  exact hb s ⟨fun w hw => hs.1.2.1 w (List.mem_append_right _ hw),hs.1.2.2,hs.2,hs.1⟩
end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.literalToffolis WEX.literalRecords WEX.codeRecords
  WEX.portOps lookupMeasurements unaryLookupOps tableAddressTree Straight.instantiate AdaptiveCircuit.tCount
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps program blockProgram clearProgram

def blockCCX {n} : Block n → Nat
  | .plain code => literalToffolis (normalizeW code) + traversals code * 8191
  | .masked site => literalToffolis (normalizeW site.prefix) + traversals site.prefix * 8191 + 183

def blockMasks {n} : Block n → Nat
  | .plain _ => 0
  | .masked _ => 1

def ccx {n} : Code n → Nat
  | [] => 0
  | b::code => blockCCX b + ccx code

def masks {n} : Code n → Nat
  | [] => 0
  | b::code => blockMasks b + masks code


theorem block_tCount {n} (read : ConstantBit n → Bool) (b : Block n) (hg : BlockGeometry b)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgram b start).instantiate read history).tCount = 7 * blockCCX b := by
  cases b with
  | plain code =>
    have hl := pair_layouts_of_placed bits windowPaths windowRoot (normalizeW code)
      (by simp [bits,WEX.widthBits,windowPaths]) (pair_placed_normalize _ _ _ _ hg.1)
    rw [blockProgram,WEX.compile_tCount read bits windowPaths windowRoot (normalizeW code) hl start history,traversals_normalize]
    simp [blockCCX,bits,WEX.widthBits,Nat.mul_add,Nat.mul_assoc]
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hl := pair_layouts_of_placed bits windowPaths windowRoot (normalizeW site.prefix)
      (by simp [bits,WEX.widthBits,windowPaths]) (pair_placed_normalize _ _ _ _ hp)
    rw [blockProgram,castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => clearProgram_tCount read site hg.original _ h),
      WEX.compile_tCount read bits windowPaths windowRoot (normalizeW site.prefix) hl start history,traversals_normalize]
    simp [blockCCX,MaskedSite.prefix,traversals,bits,WEX.widthBits]
    ring

theorem program_tCount {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b) (start : Nat) (history : Fin start → Bool) :
    ((program code start).instantiate read history).tCount = 7 * ccx code := by
  induction code generalizing start with
  | nil => simp [program,records,ccx,Straight.instantiate,AdaptiveCircuit.tCount]
  | cons b code ih =>
    rw [program,castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => ih (fun d hd => hg d (by simp [hd])) _ h),
      block_tCount read b (hg b (by simp))]
    simp [ccx,Nat.mul_add]

end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.literalToffolis WEX.literalRecords WEX.codeRecords
  WEX.portOps lookupMeasurements unaryLookupOps tableAddressTree Straight.instantiate AdaptiveCircuit.tCount
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps program blockProgram clearProgram

def blockCCX {n} : Block n → Nat
  | .plain code => literalToffolis (normalizeW code) + traversals code * 16383
  | .masked site => literalToffolis (normalizeW site.prefix) + traversals site.prefix * 16383 + 247

def blockMasks {n} : Block n → Nat
  | .plain _ => 0
  | .masked _ => 1

def ccx {n} : Code n → Nat
  | [] => 0
  | b::code => blockCCX b + ccx code

def masks {n} : Code n → Nat
  | [] => 0
  | b::code => blockMasks b + masks code


theorem block_tCount {n} (read : ConstantBit n → Bool) (b : Block n) (hg : BlockGeometry b)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgram b start).instantiate read history).tCount = 7 * blockCCX b := by
  cases b with
  | plain code =>
    have hl := pair_layouts_of_placed bits windowPaths windowRoot (normalizeW code)
      (by simp [bits,WEX.widthBits,windowPaths]) (pair_placed_normalize _ _ _ _ hg.1)
    rw [blockProgram,WEX.compile_tCount read bits windowPaths windowRoot (normalizeW code) hl start history,traversals_normalize]
    simp [blockCCX,bits,WEX.widthBits,Nat.mul_add,Nat.mul_assoc]
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hl := pair_layouts_of_placed bits windowPaths windowRoot (normalizeW site.prefix)
      (by simp [bits,WEX.widthBits,windowPaths]) (pair_placed_normalize _ _ _ _ hp)
    rw [blockProgram,castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => clearProgram_tCount read site hg.original _ h),
      WEX.compile_tCount read bits windowPaths windowRoot (normalizeW site.prefix) hl start history,traversals_normalize]
    simp [blockCCX,MaskedSite.prefix,traversals,bits,WEX.widthBits]
    ring

theorem program_tCount {n} (read : ConstantBit n → Bool) (code : Code n)
    (hg : ∀ b ∈ code, BlockGeometry b) (start : Nat) (history : Fin start → Bool) :
    ((program code start).instantiate read history).tCount = 7 * ccx code := by
  induction code generalizing start with
  | nil => simp [program,records,ccx,Straight.instantiate,AdaptiveCircuit.tCount]
  | cons b code ih =>
    rw [program,castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => ih (fun d hd => hg d (by simp [hd])) _ h),
      block_tCount read b (hg b (by simp))]
    simp [ccx,Nat.mul_add]

end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.literalToffolis WEX.literalRecords WEX.codeRecords
  WEX.portOps lookupMeasurements unaryLookupOps tableAddressTree Straight.instantiate AdaptiveCircuit.tCount
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps program blockProgram clearProgram

theorem block_ccx_relation {n} (b : Block n) :
    blockCCX b + blockMasks b * 8008 = literalToffolis (normalizeW b.code) + traversals b.code * 8191 := by
  cases b with
  | plain code => simp [blockCCX,blockMasks,Block.code]
  | masked site =>
    have hl : literalToffolis (normalizeW site.code) = literalToffolis (normalizeW site.prefix) := by
      rw [MaskedSite.code,normalize_append,literalToffolis_append]
      simp [normalizeW,normalizeWInstr,literalToffolis]
    have ht : traversals site.code = traversals site.prefix + 1 := by
      rw [MaskedSite.code,traversals_append]
      rfl
    simp only [blockCCX,blockMasks,Block.code]
    rw [hl,ht,Nat.add_mul]
    omega

theorem ccx_relation {n} (code : Code n) :
    ccx code + masks code * 8008 = literalToffolis (normalizeW (erase code)) + traversals (erase code) * 8191 := by
  induction code with
  | nil => simp [ccx,masks,erase,normalizeW,literalToffolis,traversals]
  | cons b code ih =>
    have hb := block_ccx_relation b
    simp only [ccx,masks,erase_cons,normalize_append,literalToffolis_append,traversals_append,Nat.add_mul]
    omega

theorem row_masks : masks row = 7 := rfl


@[simp] theorem records_old_append {n} (a b : WCode n) :
    codeRecords bits windowPaths windowRoot (a++b) =
      codeRecords bits windowPaths windowRoot a + codeRecords bits windowPaths windowRoot b := by
  induction a with
  | nil => simp [codeRecords]
  | cons i code ih => cases i <;> simp [codeRecords,ih,Nat.add_assoc]

theorem single_lookup_records {n} (bits paths : List Wire) (root : Wire) (c : Option Wire)
    (ports : List (LookupPort n)) (hlen : bits.length ≤ paths.length)
    (hn : (lookupRoot root c :: bits ++ paths).Nodup) :
    codeRecords bits paths root ([.lookup c ports] : WCode n) = 2^bits.length-1 := by
  simp only [codeRecords,Nat.add_zero]
  exact portOps_measurements ports bits paths (lookupRoot root c) hlen hn

theorem site_old_clear_records {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    codeRecords bits windowPaths windowRoot ([.lookup (some site.guard) site.ports] : WCode n) = 8191 := by
  have hp := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
  have h := single_lookup_records bits windowPaths windowRoot (some site.guard) site.ports
    (by simp [bits,WEX.widthBits,windowPaths]) hp.1
  exact h.trans (by decide +kernel)

theorem block_records_relation {n} (b : Block n) (hg : BlockGeometry b) :
    blockRecords b + blockMasks b * 8001 = codeRecords bits windowPaths windowRoot (normalizeW b.code) + blockLen b := by
  cases b with
  | plain code => simp [blockRecords,blockMasks,Block.code,blockLen]
  | masked site =>
    rw [blockRecords,high_records site hg.original]
    rw [Block.code,MaskedSite.code,normalize_append,records_old_append]
    have hc : normalizeW ([.lookup (some site.guard) site.ports] : WCode n) = [.lookup (some site.guard) site.ports] := by simp [normalizeW,normalizeWInstr]
    rw [hc,site_old_clear_records site hg]
    have hm : blockMasks (Block.masked site) = 1 := rfl
    have hl : blockLen (Block.masked site) = site.ports.length := rfl
    omega

theorem records_relation {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b) :
    records code + masks code * 8001 = codeRecords bits windowPaths windowRoot (normalizeW (erase code)) + lens code := by
  induction code with
  | nil => simp [records,masks,erase,normalizeW,codeRecords,lens]
  | cons b code ih =>
    have hb := block_records_relation b (hg b (by simp))
    have ht := ih (fun d hd => hg d (by simp [hd]))
    simp only [records,masks,lens,erase_cons,normalize_append,records_old_append,Nat.add_mul]
    omega

theorem records_credit5 {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hm : masks code = 7) (hl : lens code = 2567)
    (ho : codeRecords bits windowPaths windowRoot (normalizeW (erase code)) = 1679764) :
    records code = 1626324 := by
  have h := records_relation code hg
  rw [hm,ho,hl] at h
  omega

theorem row_records : records row = 1626324 := by
  apply records_credit5 row row_geometry row_masks row_lens
  have h := WEX.clearReferenceRow_width_records 13 (by omega)
  have hn : 1556899 + 15 * (2 ^ 13 - 1) = 1679764 := by norm_num
  exact (congrArg (fun c : WCode 32768 => codeRecords bits windowPaths windowRoot (normalizeW c)) erase_row).trans (by simpa only [bits] using h.trans hn)

end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] WEX.compile Bridge.translate ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram WEX.normalizeW WEX.literalToffolis WEX.literalRecords WEX.codeRecords
  WEX.portOps lookupMeasurements unaryLookupOps tableAddressTree Straight.instantiate AdaptiveCircuit.tCount
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps program blockProgram clearProgram

theorem block_ccx_relation {n} (b : Block n) :
    blockCCX b + blockMasks b * 16136 = literalToffolis (normalizeW b.code) + traversals b.code * 16383 := by
  cases b with
  | plain code => simp [blockCCX,blockMasks,Block.code]
  | masked site =>
    have hl : literalToffolis (normalizeW site.code) = literalToffolis (normalizeW site.prefix) := by
      rw [MaskedSite.code,normalize_append,literalToffolis_append]
      simp [normalizeW,normalizeWInstr,literalToffolis]
    have ht : traversals site.code = traversals site.prefix + 1 := by
      rw [MaskedSite.code,traversals_append]
      rfl
    simp only [blockCCX,blockMasks,Block.code]
    rw [hl,ht,Nat.add_mul]
    omega

theorem ccx_relation {n} (code : Code n) :
    ccx code + masks code * 16136 = literalToffolis (normalizeW (erase code)) + traversals (erase code) * 16383 := by
  induction code with
  | nil => simp [ccx,masks,erase,normalizeW,literalToffolis,traversals]
  | cons b code ih =>
    have hb := block_ccx_relation b
    simp only [ccx,masks,erase_cons,normalize_append,literalToffolis_append,traversals_append,Nat.add_mul]
    omega

theorem row_masks : masks row = 7 := rfl


@[simp] theorem records_old_append {n} (a b : WCode n) :
    codeRecords bits windowPaths windowRoot (a++b) =
      codeRecords bits windowPaths windowRoot a + codeRecords bits windowPaths windowRoot b := by
  induction a with
  | nil => simp [codeRecords]
  | cons i code ih => cases i <;> simp [codeRecords,ih,Nat.add_assoc]

theorem single_lookup_records {n} (bits paths : List Wire) (root : Wire) (c : Option Wire)
    (ports : List (LookupPort n)) (hlen : bits.length ≤ paths.length)
    (hn : (lookupRoot root c :: bits ++ paths).Nodup) :
    codeRecords bits paths root ([.lookup c ports] : WCode n) = 2^bits.length-1 := by
  simp only [codeRecords,Nat.add_zero]
  exact portOps_measurements ports bits paths (lookupRoot root c) hlen hn

theorem site_old_clear_records {n} (site : MaskedSite n) (hg : SiteGeometry site) :
    codeRecords bits windowPaths windowRoot ([.lookup (some site.guard) site.ports] : WCode n) = 16383 := by
  have hp := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
  have h := single_lookup_records bits windowPaths windowRoot (some site.guard) site.ports
    (by simp [bits,WEX.widthBits,windowPaths]) hp.1
  exact h.trans (by decide +kernel)

theorem block_records_relation {n} (b : Block n) (hg : BlockGeometry b) :
    blockRecords b + blockMasks b * 16129 = codeRecords bits windowPaths windowRoot (normalizeW b.code) + blockLen b := by
  cases b with
  | plain code => simp [blockRecords,blockMasks,Block.code,blockLen]
  | masked site =>
    rw [blockRecords,high_records site hg.original]
    rw [Block.code,MaskedSite.code,normalize_append,records_old_append]
    have hc : normalizeW ([.lookup (some site.guard) site.ports] : WCode n) = [.lookup (some site.guard) site.ports] := by simp [normalizeW,normalizeWInstr]
    rw [hc,site_old_clear_records site hg]
    have hm : blockMasks (Block.masked site) = 1 := rfl
    have hl : blockLen (Block.masked site) = site.ports.length := rfl
    omega

theorem records_relation {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b) :
    records code + masks code * 16129 = codeRecords bits windowPaths windowRoot (normalizeW (erase code)) + lens code := by
  induction code with
  | nil => simp [records,masks,erase,normalizeW,codeRecords,lens]
  | cons b code ih =>
    have hb := block_records_relation b (hg b (by simp))
    have ht := ih (fun d hd => hg d (by simp [hd]))
    simp only [records,masks,lens,erase_cons,normalize_append,records_old_append,Nat.add_mul]
    omega

theorem records_credit5 {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hm : masks code = 7) (hl : lens code = 2567)
    (ho : codeRecords bits windowPaths windowRoot (normalizeW (erase code)) = 1802644) :
    records code = 1692308 := by
  have h := records_relation code hg
  rw [hm,ho,hl] at h
  omega

theorem row_records : records row = 1692308 := by
  apply records_credit5 row row_geometry row_masks row_lens
  have h := WEX.clearReferenceRow_width_records 14 (by omega)
  have hn : 1556899 + 15 * (2 ^ 14 - 1) = 1802644 := by norm_num
  exact (congrArg (fun c : WCode 32768 => codeRecords bits windowPaths windowRoot (normalizeW c)) erase_row).trans (by simpa only [bits] using h.trans hn)

end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.wires ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

theorem block_wellFormed {n} (b : Block n) (hg : BlockGeometry b)
    (hp : ∀ p, WInstr.literal p ∈ b.code → GatePhysical p) (start : Nat) :
    (blockProgram b start).WellFormed := by
  cases b with
  | plain code =>
    unfold blockProgram
    exact pair_compile_wellFormed _ _ _ _ (by simp [bits,WEX.widthBits,windowPaths])
      (pair_placed_normalize _ _ _ _ hg.1) (normalized_literals_valid code hp) start
  | masked site =>
    have hpref : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hphys : ∀ p, WInstr.literal p ∈ site.prefix → GatePhysical p := by
      intro p hm; exact hp p (List.mem_append_left _ hm)
    rw [blockProgram,castFinish_wellFormed]
    exact straight_append_wellFormed _ _
      (pair_compile_wellFormed _ _ _ _ (by simp [bits,WEX.widthBits,windowPaths])
        (pair_placed_normalize _ _ _ _ hpref) (normalized_literals_valid site.prefix hphys) start)
      (clearProgram_wellFormed site hg.original _)

theorem program_wellFormed {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hp : ∀ p, WInstr.literal p ∈ erase code → GatePhysical p) (start : Nat) :
    (program code start).WellFormed := by
  induction code generalizing start with
  | nil => simp [program,records,Straight.WellFormed]
  | cons b code ih =>
    rw [program,castFinish_wellFormed]
    apply straight_append_wellFormed
    · exact block_wellFormed b (hg b (by simp)) (fun p hm => hp p (by simp [erase_cons,hm])) start
    · exact ih (fun d hd => hg d (by simp [hd])) (fun p hm => hp p (by simp [erase_cons,hm])) _

theorem row_wellFormed (start : Nat) : (program row start).WellFormed := by
  apply program_wellFormed row row_geometry
  intro p hp
  rw [erase_row] at hp
  exact clearReferenceRow_physical p hp

open AndGadget WEXCredit in
 theorem block_residue {n} (b : Block n) (start : Nat) : residue (blockProgram b start) = 0 := by
  cases b with
  | plain code => rw [blockProgram]; exact compile_residue _ _ _ _ _
  | masked site => simp [blockProgram,residue_cast,residue_append,compile_residue,
      clearProgram,MeasuredClear.measuredClear_residue]

open AndGadget in
 theorem program_residue {n} (code : Code n) (start : Nat) : residue (program code start) = 0 := by
  induction code generalizing start with
  | nil => simp [program,records]
  | cons b code ih => simp [program,residue_cast,residue_append,block_residue,ih]

theorem old_compile_support {n} (code : WCode n) (h : OldWithin code) (start : Nat) :
    ChallengeMigration.straightWires (compile bits windowPaths windowRoot (normalizeW code) start) ⊆ sourceSupport := by
  have hn := oldWithin_normalize code h
  exact compile_support _ _ _ _ sourceSupport (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn.1 hn.2 start


theorem block_support {n} (b : Block n) (hg : BlockGeometry b) (hw : OldWithin b.code) (start : Nat) :
    ChallengeMigration.straightWires (blockProgram b start) ⊆ logicalSupport := by
  cases b with
  | plain code => rw [blockProgram]; exact (old_compile_support code hw start).trans (List.subset_append_left _ _)
  | masked site =>
    have hp : OldWithin site.prefix := oldWithin_sub site.prefix site.code (List.subset_append_left _ _) hw
    rw [blockProgram,support_cast,straightWires_append]
    exact List.append_subset.mpr ⟨(old_compile_support site.prefix hp start).trans (List.subset_append_left _ _),
      clearProgram_support site hg.original _⟩

theorem program_support {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hw : OldWithin (erase code)) (start : Nat) :
    ChallengeMigration.straightWires (program code start) ⊆ logicalSupport := by
  induction code generalizing start with
  | nil => simp [program,records,ChallengeMigration.straightWires]
  | cons b code ih =>
    have hb : OldWithin b.code := oldWithin_sub b.code (erase (b::code)) (by rw [erase_cons]; exact List.subset_append_left _ _) hw
    have ht : OldWithin (erase code) := oldWithin_sub (erase code) (erase (b::code)) (by rw [erase_cons]; exact List.subset_append_right _ _) hw
    rw [program,support_cast,straightWires_append]
    exact List.append_subset.mpr ⟨block_support b (hg b (by simp)) hb start,
      ih (fun d hd => hg d (by simp [hd])) ht _⟩

theorem row_support (start : Nat) : ChallengeMigration.straightWires (program row start) ⊆ logicalSupport := by
  apply program_support row row_geometry
  rw [erase_row]
  exact row_oldWithin

end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.wires ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

theorem block_wellFormed {n} (b : Block n) (hg : BlockGeometry b)
    (hp : ∀ p, WInstr.literal p ∈ b.code → GatePhysical p) (start : Nat) :
    (blockProgram b start).WellFormed := by
  cases b with
  | plain code =>
    unfold blockProgram
    exact pair_compile_wellFormed _ _ _ _ (by simp [bits,WEX.widthBits,windowPaths])
      (pair_placed_normalize _ _ _ _ hg.1) (normalized_literals_valid code hp) start
  | masked site =>
    have hpref : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hphys : ∀ p, WInstr.literal p ∈ site.prefix → GatePhysical p := by
      intro p hm; exact hp p (List.mem_append_left _ hm)
    rw [blockProgram,castFinish_wellFormed]
    exact straight_append_wellFormed _ _
      (pair_compile_wellFormed _ _ _ _ (by simp [bits,WEX.widthBits,windowPaths])
        (pair_placed_normalize _ _ _ _ hpref) (normalized_literals_valid site.prefix hphys) start)
      (clearProgram_wellFormed site hg.original _)

theorem program_wellFormed {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hp : ∀ p, WInstr.literal p ∈ erase code → GatePhysical p) (start : Nat) :
    (program code start).WellFormed := by
  induction code generalizing start with
  | nil => simp [program,records,Straight.WellFormed]
  | cons b code ih =>
    rw [program,castFinish_wellFormed]
    apply straight_append_wellFormed
    · exact block_wellFormed b (hg b (by simp)) (fun p hm => hp p (by simp [erase_cons,hm])) start
    · exact ih (fun d hd => hg d (by simp [hd])) (fun p hm => hp p (by simp [erase_cons,hm])) _

theorem row_wellFormed (start : Nat) : (program row start).WellFormed := by
  apply program_wellFormed row row_geometry
  intro p hp
  rw [erase_row] at hp
  exact clearReferenceRow_physical p hp

open AndGadget WEXCredit in
 theorem block_residue {n} (b : Block n) (start : Nat) : residue (blockProgram b start) = 0 := by
  cases b with
  | plain code => rw [blockProgram]; exact compile_residue _ _ _ _ _
  | masked site => simp [blockProgram,residue_cast,residue_append,compile_residue,
      clearProgram,MeasuredClear.measuredClear_residue]

open AndGadget in
 theorem program_residue {n} (code : Code n) (start : Nat) : residue (program code start) = 0 := by
  induction code generalizing start with
  | nil => simp [program,records]
  | cons b code ih => simp [program,residue_cast,residue_append,block_residue,ih]

theorem old_compile_support {n} (code : WCode n) (h : OldWithin code) (start : Nat) :
    ChallengeMigration.straightWires (compile bits windowPaths windowRoot (normalizeW code) start) ⊆ sourceSupport := by
  have hn := oldWithin_normalize code h
  exact compile_support _ _ _ _ sourceSupport (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hn.1 hn.2 start


theorem block_support {n} (b : Block n) (hg : BlockGeometry b) (hw : OldWithin b.code) (start : Nat) :
    ChallengeMigration.straightWires (blockProgram b start) ⊆ logicalSupport := by
  cases b with
  | plain code => rw [blockProgram]; exact (old_compile_support code hw start).trans (List.subset_append_left _ _)
  | masked site =>
    have hp : OldWithin site.prefix := oldWithin_sub site.prefix site.code (List.subset_append_left _ _) hw
    rw [blockProgram,support_cast,straightWires_append]
    exact List.append_subset.mpr ⟨(old_compile_support site.prefix hp start).trans (List.subset_append_left _ _),
      clearProgram_support site hg.original _⟩

theorem program_support {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b)
    (hw : OldWithin (erase code)) (start : Nat) :
    ChallengeMigration.straightWires (program code start) ⊆ logicalSupport := by
  induction code generalizing start with
  | nil => simp [program,records,ChallengeMigration.straightWires]
  | cons b code ih =>
    have hb : OldWithin b.code := oldWithin_sub b.code (erase (b::code)) (by rw [erase_cons]; exact List.subset_append_left _ _) hw
    have ht : OldWithin (erase code) := oldWithin_sub (erase code) (erase (b::code)) (by rw [erase_cons]; exact List.subset_append_right _ _) hw
    rw [program,support_cast,straightWires_append]
    exact List.append_subset.mpr ⟨block_support b (hg b (by simp)) hb start,
      ih (fun d hd => hg d (by simp [hd])) ht _⟩

theorem row_support (start : Nat) : ChallengeMigration.straightWires (program row start) ⊆ logicalSupport := by
  apply program_support row row_geometry
  rw [erase_row]
  exact row_oldWithin

end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

def rowSource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  sourceCode (readConstant coeffs Q) row

theorem rowSource_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 13 coeffs) :
    CoherentlyImplementsOn (rowSource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (rowPointState coeffs Q)) LiveReady := by
  have h := row_coherent coeffs Q hQ hn 0 Fin.elim0
  have he : rowState coeffs Q = rowPointState coeffs Q := by
    funext s
    unfold rowState rowPointState
    rw [show tableAddressValue bits s = tableAddressValue (WEX.widthBits 13) s from rfl,
      WEX.width_table 13 (by omega) coeffs Q halias s]
  rw [he] at h
  obtain ⟨cs,aligned,mass⟩ := h
  refine ⟨cs,?_,mass⟩
  simpa only [program_run,rowSource,LiveReady] using aligned




end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

def rowSource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  sourceCode (readConstant coeffs Q) row

theorem rowSource_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 14 coeffs) :
    CoherentlyImplementsOn (rowSource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (rowPointState coeffs Q)) LiveReady := by
  have h := row_coherent coeffs Q hQ hn 0 Fin.elim0
  have he : rowState coeffs Q = rowPointState coeffs Q := by
    funext s
    unfold rowState rowPointState
    rw [show tableAddressValue bits s = tableAddressValue (WEX.widthBits 14) s from rfl,
      WEX.width_table 14 (by omega) coeffs Q halias s]
  rw [he] at h
  obtain ⟨cs,aligned,mass⟩ := h
  refine ⟨cs,?_,mass⟩
  simpa only [program_run,rowSource,LiveReady] using aligned




end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps MeasuredClear.measuredClear ccx Nat.add Nat.mul

def addFixed (start : Nat) : Straight 32768 start (start+1626324) :=
  castFinish (congrArg (fun m => start+m) row_records) (program row start)

attribute [local irreducible] addFixed

theorem addFixed_run (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((addFixed start).instantiate read history).run = (sourceCode read row).run := by
  rw [addFixed,castFinish_instantiate,program_run]

theorem addFixed_tCount (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((addFixed start).instantiate read history).tCount = 7*ccx row := by
  rw [addFixed,castFinish_instantiate,program_tCount read row row_geometry]

theorem addFixed_wellFormed (start : Nat) : (addFixed start).WellFormed := by
  rw [addFixed,castFinish_wellFormed]
  exact row_wellFormed start

theorem addFixed_support (start : Nat) : ChallengeMigration.straightWires (addFixed start) ⊆ logicalSupport := by
  rw [addFixed,support_cast]
  exact row_support start

theorem addFixed_residue (start : Nat) : residue (addFixed start) = 0 := by
  rw [addFixed,residue_cast]
  exact program_residue row start

theorem addFixed_credit (start : Nat) : ProgramCredit (addFixed start) (ccx row) := by
  have hz := addFixed_residue start
  refine ⟨hz,?_⟩
  have he := exact_t (addFixed start) hz (fun _ => false) (fun _ => false)
  have ht := addFixed_tCount (fun _ => false) start (fun _ => false)
  omega

def bodyProgram (start : Nat) : Straight 32768 start (start+1628368) :=
  castFinish (by omega)
    (((((prefixProgram start).append (nProgram start)).append (addFixed (start+1022))).append
      (nProgram (start+1022+1626324))).append (suffixProgram (start+1022+1626324+1022)))

attribute [local irreducible] bodyProgram








theorem row_ccx_relation : ccx row + 7 * 8008 =
    literalToffolis (normalizeW (clearReferenceRow probeRows)) + 15 * 8191 := by
  have hr := ccx_relation row
  rw [row_masks,erase_row] at hr
  have ht := WEX.clearReferenceRow_traversals
  rw [traversals_normalize] at ht
  rw [ht] at hr
  exact hr



end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  lookupMeasurements WEX.portOps tableAddressTree MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps MeasuredClear.measuredClear ccx Nat.add Nat.mul

def addFixed (start : Nat) : Straight 32768 start (start+1692308) :=
  castFinish (congrArg (fun m => start+m) row_records) (program row start)

attribute [local irreducible] addFixed

theorem addFixed_run (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((addFixed start).instantiate read history).run = (sourceCode read row).run := by
  rw [addFixed,castFinish_instantiate,program_run]

theorem addFixed_tCount (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((addFixed start).instantiate read history).tCount = 7*ccx row := by
  rw [addFixed,castFinish_instantiate,program_tCount read row row_geometry]

theorem addFixed_wellFormed (start : Nat) : (addFixed start).WellFormed := by
  rw [addFixed,castFinish_wellFormed]
  exact row_wellFormed start

theorem addFixed_support (start : Nat) : ChallengeMigration.straightWires (addFixed start) ⊆ logicalSupport := by
  rw [addFixed,support_cast]
  exact row_support start

theorem addFixed_residue (start : Nat) : residue (addFixed start) = 0 := by
  rw [addFixed,residue_cast]
  exact program_residue row start

theorem addFixed_credit (start : Nat) : ProgramCredit (addFixed start) (ccx row) := by
  have hz := addFixed_residue start
  refine ⟨hz,?_⟩
  have he := exact_t (addFixed start) hz (fun _ => false) (fun _ => false)
  have ht := addFixed_tCount (fun _ => false) start (fun _ => false)
  omega

def bodyProgram (start : Nat) : Straight 32768 start (start+1694352) :=
  castFinish (by omega)
    (((((prefixProgram start).append (nProgram start)).append (addFixed (start+1022))).append
      (nProgram (start+1022+1692308))).append (suffixProgram (start+1022+1692308+1022)))

attribute [local irreducible] bodyProgram








theorem row_ccx_relation : ccx row + 7 * 16136 =
    literalToffolis (normalizeW (clearReferenceRow probeRows)) + 15 * 16383 := by
  have hr := ccx_relation row
  rw [row_masks,erase_row] at hr
  have ht := WEX.clearReferenceRow_traversals
  rw [traversals_normalize] at ht
  rw [ht] at hr
  exact hr



end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram addFixed bodyProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  WEX.codeSlots WEX.literalSlotSum WEX.portTotal lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

@[simp] theorem codeSlots_append {n} (a b : WCode n) :
    codeSlots bits (a++b) = codeSlots bits a + codeSlots bits b := by
  induction a with
  | nil => simp [codeSlots]
  | cons i code ih => cases i <;> simp [codeSlots,ih,Nat.add_assoc]

theorem block_slots_upper {n} (b : Block n) (hg : BlockGeometry b) (start : Nat) :
    (blockProgram b start).gateSlots ≤ codeSlots bits (normalizeW b.code) + blockMasks b * 33595442 := by
  cases b with
  | plain code =>
    have hl := pair_layouts_of_placed bits windowPaths windowRoot (normalizeW code)
      (by simp [bits,WEX.widthBits,windowPaths]) (pair_placed_normalize _ _ _ _ hg.1)
    rw [blockProgram,compile_slots bits windowPaths windowRoot (normalizeW code) hl]
    simp [Block.code,blockMasks]
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hl := pair_layouts_of_placed bits windowPaths windowRoot (normalizeW site.prefix)
      (by simp [bits,WEX.widthBits,windowPaths]) (pair_placed_normalize _ _ _ _ hp)
    have hc := clearProgram_slots site hg.original (start + codeRecords bits windowPaths windowRoot (normalizeW site.prefix))
    rw [blockProgram,castFinish_gateSlots,Straight.gateSlots_append,
      compile_slots bits windowPaths windowRoot (normalizeW site.prefix) hl]
    rw [Block.code,MaskedSite.code,normalize_append,codeSlots_append]
    simp only [blockMasks,Nat.one_mul]
    omega

theorem program_slots_upper {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b) (start : Nat) :
    (program code start).gateSlots ≤ codeSlots bits (normalizeW (erase code)) + masks code * 33595442 := by
  induction code generalizing start with
  | nil => simp [program,records,erase,normalizeW,codeSlots,masks,Straight.gateSlots]
  | cons b code ih =>
    have hb := block_slots_upper b (hg b (by simp)) start
    have ht := ih (fun d hd => hg d (by simp [hd])) (start + blockRecords b)
    rw [program,castFinish_gateSlots,Straight.gateSlots_append]
    simp only [erase_cons,normalize_append,codeSlots_append,masks,Nat.add_mul]
    omega

theorem row_slots_upper (start : Nat) : (program row start).gateSlots ≤ 1000000000 := by
  have h := program_slots_upper row row_geometry start
  rw [row_masks,erase_row] at h
  have hc := WEX.codeSlots_bound bits (normalizeW (clearReferenceRow probeRows))
  rw [literalSlotSum_normalize,portTotal_normalize,traversals_normalize] at hc
  have hl := WEX.clearReferenceRow_literal_slots_bound
  have hp := WEX.clearReferenceRow_portTotal
  have ht := WEX.clearReferenceRow_traversals
  rw [traversals_normalize] at ht
  rw [ht] at hc
  have hlen : bits.length = 13 := by simp [bits,WEX.widthBits]
  rw [hlen] at hc
  norm_num at hc
  omega

end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram addFixed bodyProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  WEX.codeSlots WEX.literalSlotSum WEX.portTotal lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps

@[simp] theorem codeSlots_append {n} (a b : WCode n) :
    codeSlots bits (a++b) = codeSlots bits a + codeSlots bits b := by
  induction a with
  | nil => simp [codeSlots]
  | cons i code ih => cases i <;> simp [codeSlots,ih,Nat.add_assoc]

theorem block_slots_upper {n} (b : Block n) (hg : BlockGeometry b) (start : Nat) :
    (blockProgram b start).gateSlots ≤ codeSlots bits (normalizeW b.code) + blockMasks b * 50530666 := by
  cases b with
  | plain code =>
    have hl := pair_layouts_of_placed bits windowPaths windowRoot (normalizeW code)
      (by simp [bits,WEX.widthBits,windowPaths]) (pair_placed_normalize _ _ _ _ hg.1)
    rw [blockProgram,compile_slots bits windowPaths windowRoot (normalizeW code) hl]
    simp [Block.code,blockMasks]
  | masked site =>
    have hp : ∀ i ∈ site.prefix, PlacedPair bits windowPaths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg.placed i (List.mem_append_left _ hi))
    have hl := pair_layouts_of_placed bits windowPaths windowRoot (normalizeW site.prefix)
      (by simp [bits,WEX.widthBits,windowPaths]) (pair_placed_normalize _ _ _ _ hp)
    have hc := clearProgram_slots site hg.original (start + codeRecords bits windowPaths windowRoot (normalizeW site.prefix))
    rw [blockProgram,castFinish_gateSlots,Straight.gateSlots_append,
      compile_slots bits windowPaths windowRoot (normalizeW site.prefix) hl]
    rw [Block.code,MaskedSite.code,normalize_append,codeSlots_append]
    simp only [blockMasks,Nat.one_mul]
    omega

theorem program_slots_upper {n} (code : Code n) (hg : ∀ b ∈ code, BlockGeometry b) (start : Nat) :
    (program code start).gateSlots ≤ codeSlots bits (normalizeW (erase code)) + masks code * 50530666 := by
  induction code generalizing start with
  | nil => simp [program,records,erase,normalizeW,codeSlots,masks,Straight.gateSlots]
  | cons b code ih =>
    have hb := block_slots_upper b (hg b (by simp)) start
    have ht := ih (fun d hd => hg d (by simp [hd])) (start + blockRecords b)
    rw [program,castFinish_gateSlots,Straight.gateSlots_append]
    simp only [erase_cons,normalize_append,codeSlots_append,masks,Nat.add_mul]
    omega

theorem row_slots_upper (start : Nat) : (program row start).gateSlots ≤ 1000000000 := by
  have h := program_slots_upper row row_geometry start
  rw [row_masks,erase_row] at h
  have hc := WEX.codeSlots_bound bits (normalizeW (clearReferenceRow probeRows))
  rw [literalSlotSum_normalize,portTotal_normalize,traversals_normalize] at hc
  have hl := WEX.clearReferenceRow_literal_slots_bound
  have hp := WEX.clearReferenceRow_portTotal
  have ht := WEX.clearReferenceRow_traversals
  rw [traversals_normalize] at ht
  rw [ht] at hc
  have hlen : bits.length = 14 := by simp [bits,WEX.widthBits]
  rw [hlen] at hc
  norm_num at hc
  omega

end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
open ShorECDLP.Entrant.Schedule33.Flexible
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram addFixed bodyProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  WEX.literalToffolis WEX.normalizeW WEXUnlookup.compactBody ccx Nat.add Nat.mul

def compactProgram (start : Nat) : Straight 32768 start (start+1628368) :=
  relabelStraight WEX.compactPerm (bodyProgram start)



end
end ShorECDLP.Entrant.WEXUnlookupWidth13

namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
open ShorECDLP.Entrant.Schedule33.Flexible
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
attribute [local irreducible] program blockProgram clearProgram addFixed bodyProgram WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  WEX.literalToffolis WEX.normalizeW WEXUnlookup.compactBody ccx Nat.add Nat.mul

def compactProgram (start : Nat) : Straight 32768 start (start+1694352) :=
  relabelStraight WEX.compactPerm (bodyProgram start)



end
end ShorECDLP.Entrant.WEXUnlookupWidth14





end


section
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
namespace ShorECDLP.Entrant.NeighborReadout
open Quantum ShorECDLP.Challenge WindowMassSharpProof
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000






end
end ShorECDLP.Entrant.NeighborReadout


namespace ShorECDLP.Entrant.NeighborReadout
open Quantum ShorECDLP.Challenge WindowMassSharpProof
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000







end
end ShorECDLP.Entrant.NeighborReadout


namespace ShorECDLP.Entrant.WindowMassSharpProof
open Finset NeighborReadout
noncomputable section
set_option maxHeartbeats 1500000

end
end ShorECDLP.Entrant.WindowMassSharpProof


namespace ShorECDLP.Entrant.NeighborReadout
open Quantum ShorECDLP.Challenge RoundedReadout WindowMassSharpProof
open ShorECDLP.Paper2607_13816 ShorECDLP.Quantum.OrderFinding
open ShorECDLP.Quantum.PhaseEstimation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000



end
end ShorECDLP.Entrant.NeighborReadout


namespace ShorECDLP.Entrant.NeighborReadout
open Quantum ShorECDLP.Challenge RoundedReadout ShorECDLP.Secp256k1
open ShorECDLP.Paper2607_13816 ShorECDLP.Quantum.OrderFinding
open ShorECDLP.Quantum.PhaseEstimation
open scoped BigOperators
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 300





def params264 : DecoderParams := ⟨264,208,by decide,by decide,by decide,by decide⟩




end
end ShorECDLP.Entrant.NeighborReadout



namespace ShorECDLP.Entrant.ScheduleFirst17
open Classical Quantum Challenge Secp256k1 Paper2607_13816 Paper2607_13816.ChallengeMigration
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def bits : List Wire := List.range' 855 16 ++ [537]
def paths : List Wire := List.range' 519 17

def ops : List (LookupOp 131072) :=
  unaryLookupOps (fun l q => pointLeaf ⟨l%131072,Nat.mod_lt _ (by decide)⟩ q)
    (tableAddressTree bits 0 1) 836 paths

theorem ops_measurements : lookupMeasurements ops = 131071 := by
  rw [ops,unaryLookupOps_measurements _ _ _ _
    (tableAddressTree_layout _ _ _ _ _ (by decide) (by decide))]
  have h := tableAddressTree_nodes bits 0 1
  change (tableAddressTree bits 0 1).internalNodes+1 = 131072 at h
  omega

def program (start : Nat) : Straight 131072 start (start+131071) :=
  castFinish (by rw [ops_measurements]) (lookupProgram 131072 ops start)

noncomputable def tablePoint (coeffs : Fin 131072 → PointCoeff) (Q : Point) (a : Nat) : Point :=
  constantPoint Q (coeffs ⟨a%131072,Nat.mod_lt _ (by decide)⟩)

noncomputable def source (table : Nat → Point) : AdaptiveCircuit :=
  directPointLookup table bits paths 836

theorem ops_circuit (coeffs : Fin 131072 → PointCoeff) (Q : Point) :
    lookupCircuit (readConstant coeffs Q) ops = source (tablePoint coeffs Q) := by
  rw [ops,unaryLookupOps_circuit]
  unfold source directPointLookup tableLookupProgram tableLookup
  apply unaryAction_leaf_congr
  intro l hl q
  rw [pointLeaf_instantiate]
  rfl

theorem program_run (coeffs : Fin 131072 → PointCoeff) (Q : Point) (start : Nat)
    (history : Fin start → Bool) :
    ((program start).instantiate (readConstant coeffs Q) history).run =
      (source (tablePoint coeffs Q)).run := by
  rw [program,castFinish_instantiate,lookupProgram_run,ops_circuit]

theorem source_coherent (table : Nat → Point) :
    CoherentlyImplementsOn (source table)
      (Finsupp.lmapDomain ℂ ℂ (fun s => pointWrite (table (tableAddressValue bits s)) s))
      (DirectPointLookupValid paths 836) := by
  apply directPointLookup_coherent table bits paths 836 (by decide) (by decide)
  apply List.disjoint_left.mpr
  intro w hw hp
  simp only [bits,paths,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false,List.mem_range'_1] at hw
  simp only [pointLogicalWires,pointCorrectionX,pointCorrectionYInf,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_range'_1] at hp
  dsimp only [Wire] at *
  omega

theorem program_coherent (coeffs : Fin 131072 → PointCoeff) (Q : Point) (start : Nat)
    (history : Fin start → Bool) :
    CoherentlyImplementsOn ((program start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (fun s => pointWrite (tablePoint coeffs Q (tableAddressValue bits s)) s))
      (DirectPointLookupValid paths 836) := by
  unfold CoherentlyImplementsOn
  rw [program_run]
  exact source_coherent _









end ShorECDLP.Entrant.ScheduleFirst17


set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace ShorECDLP.Entrant.ScheduleFirst17
open Classical Quantum Challenge Secp256k1 Paper2607_13816 Paper2607_13816.ChallengeMigration

def Input (s : BasisState) : Prop := s 836=true ∧ ∀ v,v≠836 → v∉bits → s v=false


theorem input_lookup (s : BasisState) (hs : Input s) : DirectPointLookupValid paths 836 s := by
  refine ⟨?_,?_,hs.1⟩
  · intro v hv
    have mem : 519≤v ∧ v<536 := by simpa [paths,List.mem_range'_1] using hv
    apply hs.2 v (by dsimp only [Wire] at *; omega)
    simp only [bits,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range'_1]
    dsimp only [Wire] at *
    omega
  · intro v hv
    have mem : 263≤v ∧ v<519 ∨ 580≤v ∧ v<836 ∨ v=838 := by
      simpa [pointLogicalWires,pointCorrectionX,pointCorrectionYInf,List.mem_range'_1,or_assoc] using hv
    apply hs.2 v (by dsimp only [Wire] at *; omega)
    simp only [bits,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range'_1]
    dsimp only [Wire] at *
    omega






end ShorECDLP.Entrant.ScheduleFirst17


namespace ShorECDLP.Entrant.ScheduleFirst17
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


end ShorECDLP.Entrant.ScheduleFirst17


namespace ShorECDLP.Entrant.Single
open Quantum Secp256k1 ShorECDLP.Challenge ShorECDLP.Paper2607_13816
open ShorECDLP.Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] fourierOutcomes






end
end ShorECDLP.Entrant.Single


namespace ShorECDLP.Entrant.ScheduleFirst17
open Quantum Secp256k1 ShorECDLP.Challenge ShorECDLP.Paper2607_13816
open ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


end
end ShorECDLP.Entrant.ScheduleFirst17


namespace ShorECDLP.Entrant.ScheduleFirst17
open Quantum Secp256k1 ShorECDLP.Challenge ShorECDLP.Paper2607_13816
open ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single AndGadget WEXCredit
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] program







end
end ShorECDLP.Entrant.ScheduleFirst17


namespace ShorECDLP.Entrant.ScheduleFirst17
open Quantum Secp256k1 ShorECDLP.Challenge ShorECDLP.Paper2607_13816
open ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def update (init : Point → Nat → Point) (Q : Point) (s : BasisState) : BasisState :=
  pointWrite (init Q (tableAddressValue bits s)) s

def windowGeneric {n : Nat} (rows : Fin 131072 → Fin n) : Single.Window n :=
  ⟨bits.reverse, 131071, fun start => reindexStraight rows (program start)⟩

theorem window_law_generic {n : Nat} (coeffs : Fin n → PointCoeff) (rows : Fin 131072 → Fin n)
    (init : Point → Nat → Point)
    (hcoeff : ∀ Q, order • Q = 0 → ∀ a : Fin 131072,
      constantPoint Q (coeffs (rows a)) = init Q a.val) :
    WindowLaw coeffs (windowGeneric rows) (update init) Input := by
  intro Q hQ hn start history
  have h := program_coherent (fun a => coeffs (rows a)) Q start history
  have hvalid : CoherentlyImplementsOn
      ((program start).instantiate (readConstant (fun a => coeffs (rows a)) Q) history)
      (Finsupp.lmapDomain ℂ ℂ (fun s => pointWrite
        (tablePoint (fun a => coeffs (rows a)) Q (tableAddressValue bits s)) s)) Input := by
    obtain ⟨cs, halign, hmass⟩ := h
    exact ⟨cs, halign.imp (fun _ _ hb s hs => hb s (input_lookup s hs)), hmass⟩
  have hupdate : (fun s => pointWrite
      (tablePoint (fun a => coeffs (rows a)) Q (tableAddressValue bits s)) s) = update init Q := by
    funext s
    unfold tablePoint update
    have hbound : tableAddressValue bits s < 131072 := by
      have hb := tableAddressValue_lt bits s
      have hlen : bits.length = 17 := by decide +kernel
      simpa only [hlen] using hb
    simp only [Nat.mod_eq_of_lt hbound]
    rw [hcoeff Q hQ]
  rw [hupdate] at hvalid
  unfold windowGeneric
  rw [reindexStraight_instantiate,
    readConstant_reindex rows (fun a => coeffs (rows a)) coeffs Q (fun _ => rfl)]
  exact hvalid
end
end ShorECDLP.Entrant.ScheduleFirst17


namespace ShorECDLP.Entrant.Single
open Quantum Secp256k1 ShorECDLP.Challenge ShorECDLP.Paper2607_13816
open ShorECDLP.Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] fourierOutcomes

end
end ShorECDLP.Entrant.Single


namespace ShorECDLP.Entrant.Schedule29Seventeen247
open ShorECDLP.Challenge ShorECDLP.Paper2607_13816.ChallengeMigration
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-! Twenty-nine corrected additions after a 17-bit first load: seven physical-15 and nine
physical-14 left digits, then thirteen physical-15 right digits. -/
inductive Digit where
  | left16 (index : Fin 7)
  | left15 (index : Fin 9)
  | right16 (index : Fin 13)

def Digit.width : Digit → Nat
  | .left16 _ | .right16 _ => 16
  | .left15 _ => 15

def Digit.exponent : Digit → Nat
  | .left16 j => 231 - 16 * j.val
  | .left15 j => 120 - 15 * j.val
  | .right16 j => 192 - 16 * j.val

def firstRow (a : Fin 131072) : Fin 933888 := ⟨a.val, by omega⟩

def row : (w : Digit) → Fin (2^(w.width-1)) → Fin 933888
  | .left16 j, a => ⟨131072 + j.val*32768 + a.val, by
    have h : a.val < 32768 := by simpa only [Digit.width] using a.isLt
    omega⟩
  | .left15 j, a => ⟨360448 + j.val*16384 + a.val, by
    have h : a.val < 16384 := by simpa only [Digit.width] using a.isLt
    omega⟩
  | .right16 j, a => ⟨507904 + j.val*32768 + a.val, by
    have h : a.val < 32768 := by simpa only [Digit.width] using a.isLt
    omega⟩

theorem width_cases (w : Digit) : w.width = 14 ∨ w.width = 15 ∨ w.width = 16 := by
  cases w <;> simp [Digit.width]

def leftDigits : List Digit := List.ofFn (fun j : Fin 7 => .left16 j) ++
  List.ofFn (fun j : Fin 9 => .left15 j)
def rightDigits : List Digit := List.ofFn (fun j : Fin 13 => .right16 j)


def leftOffset : Nat := (leftDigits.map (fun w => Single.offsetScalar w.width w.exponent)).sum
def rightOffset : Nat := (rightDigits.map (fun w => Single.offsetScalar w.width w.exponent)).sum

def initialCoefficients (v : Nat) : PointCoeff :=
  coefficients (v * 2^247 + leftOffset) rightOffset

def signedCoefficients (w : Digit) (a : Nat) : PointCoeff :=
  match w with
  | .left16 _ | .left15 _ => coefficients (Single.oddScalar w.exponent a) 0
  | .right16 _ => coefficients 0 (Single.oddScalar w.exponent a)

def coefficientAt (i : Fin 933888) : PointCoeff :=
  if i.val < 131072 then initialCoefficients i.val
  else if i.val < 360448 then
    coefficients (Single.oddScalar (231 - 16 * ((i.val - 131072) / 32768)) ((i.val - 131072) % 32768)) 0
  else if i.val < 507904 then
    coefficients (Single.oddScalar (120 - 15 * ((i.val - 360448) / 16384)) ((i.val - 360448) % 16384)) 0
  else coefficients 0 (Single.oddScalar (192 - 16 * ((i.val - 507904) / 32768)) ((i.val - 507904) % 32768))


theorem coefficientAt_row (w : Digit) (a : Fin (2^(w.width-1))) :
    coefficientAt (row w a) = signedCoefficients w a.val := by
  cases w with
  | left16 j =>
    have ha : a.val < 32768 := by
      simpa only [Digit.width] using a.isLt
    have he : (row (.left16 j) a).val < 360448 := by simp only [row]; omega
    have hbase : ¬ (row (.left16 j) a).val < 131072 := by simp only [row]; omega
    have hj : ((row (.left16 j) a).val - 131072) / 32768 = j.val := by simp only [row]; omega
    have hh : ((row (.left16 j) a).val - 131072) % 32768 = a.val := by simp only [row]; omega
    simp [coefficientAt, hbase, he, hj, hh, signedCoefficients, Digit.exponent]
  | left15 j =>
    have ha : a.val < 16384 := by
      simpa only [Digit.width] using a.isLt
    have hn0 : ¬ (row (.left15 j) a).val < 131072 := by simp only [row]; omega
    have he : (row (.left15 j) a).val < 507904 := by simp only [row]; omega
    have hbase : ¬ (row (.left15 j) a).val < 360448 := by simp only [row]; omega
    have hj : ((row (.left15 j) a).val - 360448) / 16384 = j.val := by simp only [row]; omega
    have hh : ((row (.left15 j) a).val - 360448) % 16384 = a.val := by simp only [row]; omega
    simp [coefficientAt, hbase, hn0, he, hj, hh, signedCoefficients, Digit.exponent]
  | right16 j =>
    have ha : a.val < 32768 := by
      simpa only [Digit.width] using a.isLt
    have hn0 : ¬ (row (.right16 j) a).val < 131072 := by simp only [row]; omega
    have hn1 : ¬ (row (.right16 j) a).val < 360448 := by simp only [row]; omega
    have hbase : ¬ (row (.right16 j) a).val < 507904 := by simp only [row]; omega
    have hj : ((row (.right16 j) a).val - 507904) / 32768 = j.val := by simp only [row]; omega
    have hh : ((row (.right16 j) a).val - 507904) % 32768 = a.val := by simp only [row]; omega
    simp [coefficientAt, hbase, hn0, hn1, hj, hh, signedCoefficients, Digit.exponent]

end ShorECDLP.Entrant.Schedule29Seventeen247




namespace ShorECDLP.Entrant.Schedule29Seventeen247
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000



def firstWindow : Single.Window 933888 := ScheduleFirst17.windowGeneric firstRow


end
end ShorECDLP.Entrant.Schedule29Seventeen247


namespace ShorECDLP.Entrant.Schedule29Seventeen247
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single.Distribution
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def Digit.base (Q : Point) : Digit → Point
  | .left16 _ | .left15 _ => G
  | .right16 _ => Q

noncomputable def positivePoint (Q : Point) (w : Digit) (a : Nat) : Point :=
  Single.oddScalar w.exponent a • w.base Q

theorem signedCoefficients_point (Q : Point) (hQ : order • Q = 0)
    (w : Digit) (a : Nat) :
    constantPoint Q (signedCoefficients w a) = positivePoint Q w a := by
  cases w <;> simp [signedCoefficients, coefficients_point _ _ Q hQ,
    positivePoint, Digit.base]

theorem positivePoint_ne_zero (Q : Point) (hQ : order • Q = 0) (hn : Q ≠ 0)
    (w : Digit) (address : Nat) (ha : address < 2^(w.width-1)) :
    positivePoint Q w address ≠ 0 := by
  let P := w.base Q
  have hp : P ≠ 0 := by
    cases w with
    | left16 _ | left15 _ => exact G_ne_zero
    | right16 _ => exact hn
  have hr : order • P = 0 := by
    cases w with
    | left16 _ | left15 _ => exact generator_nsmul_eq_zero
    | right16 _ => exact hQ
  letI : Fact (Nat.Prime order) := ⟨order_prime⟩
  have ho : addOrderOf P = order := addOrderOf_eq_prime hr hp
  have hw : 2^(w.width-1) ≤ 32768 := by cases w <;> norm_num [Digit.width]
  have hl : 65535 < order := by norm_num [order]
  have hs : 0 < 2*address+1 ∧ 2*address+1 < order := by omega
  have hh : 0 < Single.halfOrder ∧ Single.halfOrder < order := by
    dsimp [Single.halfOrder]; omega
  have hodd : ¬ order ∣ 2*address+1 :=
    fun h => (Nat.le_of_dvd hs.1 h).not_gt hs.2
  have hhalf : ¬ order ∣ Single.halfOrder := fun h => (Nat.le_of_dvd hh.1 h).not_gt hh.2
  have htwo : ¬ order ∣ 2 := fun h => (Nat.le_of_dvd (by decide : 0 < 2) h).not_gt (by omega)
  intro hz
  have he : ((2*address+1)*2^w.exponent*Single.halfOrder) • P = 0 := by
    simpa only [positivePoint, Single.oddScalar] using hz
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  rw [ho] at hd
  rcases order_prime.dvd_mul.mp hd with hd | hd
  · rcases order_prime.dvd_mul.mp hd with hd | hd
    · exact hodd hd
    · exact htwo (order_prime.dvd_of_dvd_pow hd)
  · exact hhalf hd





open Quantum ShorECDLP.Paper2607_13816







def bank (width : Nat) : List Wire := List.range' 855 (width-1) ++ [870]
















def paddedRow (w : Digit) (a : Fin 32768) : Fin 933888 :=
  row w ⟨a.val % 2^(w.width-1), Nat.mod_lt _ (pow_pos (by decide) _)⟩

noncomputable def windowCoefficients (w : Digit) : Fin 32768 → PointCoeff :=
  fun a => coefficientAt (paddedRow w a)

theorem window_table_point (Q : Point) (hQ : order • Q = 0) (w : Digit) (a : Nat) :
    constantPoint Q (windowCoefficients w ⟨a % 32768, Nat.mod_lt _ (by decide)⟩) =
      positivePoint Q w (a % 2^(w.width-1)) := by
  unfold windowCoefficients paddedRow
  rw [coefficientAt_row, signedCoefficients_point Q hQ]
  have ha : a % 32768 % 2^(w.width-1) = a % 2^(w.width-1) := by
    cases w <;> norm_num [Digit.width]
  simp only [ha]






end
end ShorECDLP.Entrant.Schedule29Seventeen247


namespace ShorECDLP.Entrant.Schedule29Seventeen247
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [b : Single.WindowBody]

def WindowValid (w : Digit) (s : BasisState) : Prop :=
  Single.BodyValid b s ∧ (w.width ≠ 16 → s 869 = false) ∧ (w.width = 14 → s 868 = false)

def signedWindow (w : Digit) : Single.Window 933888 :=
  ⟨(bank w.width).reverse, b.records,
    fun start => reindexStraight (paddedRow w) (b.program start)⟩


noncomputable def windowUpdate (Q : Point) (w : Digit) : BasisState → BasisState :=
  b.update (windowCoefficients w) Q











end

end
end ShorECDLP.Entrant.Schedule29Seventeen247


namespace ShorECDLP.Entrant.Schedule29Seventeen247
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single.Distribution
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def SignedWeights (Q P : Point) : List Digit → Prop
  | [] => True
  | w :: ws => w.base Q = P ∧ w.exponent = (ws.map Digit.width).sum ∧ SignedWeights Q P ws












section
variable [b : Single.WindowBody] [ledger : Single.ProducerResources b]


end

end
end ShorECDLP.Entrant.Schedule29Seventeen247


namespace ShorECDLP.Entrant.Schedule29Seventeen247
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable [b : Single.WindowBody]
noncomputable section
attribute [local irreducible] fourierOutcomes











end
end

end
end ShorECDLP.Entrant.Schedule29Seventeen247


namespace ShorECDLP.Entrant.Schedule29Seventeen247
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
variable [b : Single.WindowBody] [ledger : Single.ProducerResources b]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] fourierOutcomes












end
end ShorECDLP.Entrant.Schedule29Seventeen247

namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
variable [b : Single.WindowBody] [ledger : Single.ProducerResources b]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] fourierOutcomes

def count (c14 c15 c16 : Nat) (w : Digit) : Nat :=
  if w.width = 14 then c14 else if w.width = 15 then c15 else c16

class Programs (body : Single.WindowBody) where
  records14 : Nat
  records15 : Nat
  records16 : Nat
  cost14 : Nat
  cost15 : Nat
  cost16 : Nat
  program : (w : Digit) → (start : Nat) → Straight 933888 start
    (start + count records14 records15 records16 w)
  coherent : ∀ Q, order • Q = 0 → Q ≠ 0 → ∀ w start history,
    CoherentlyImplementsOn ((program w start).instantiate (readConstant coefficientAt Q) history)
      (Finsupp.lmapDomain ℂ ℂ (windowUpdate Q w)) (WindowValid w)
  wellFormed : ∀ w start, (program w start).WellFormed
  slots : ∀ w start, (program w start).gateSlots ≤ body.slotBound
  wires : ∀ w start, straightWires (program w start) ⊆ body.support
  tCount : ∀ Q w start history,
    ((program w start).instantiate (readConstant coefficientAt Q) history).tCount ≤
      count cost14 cost15 cost16 w

variable [impl : Programs b]

def signedWindow (w : Digit) : Single.Window 933888 :=
  ⟨(bank w.width).reverse, count impl.records14 impl.records15 impl.records16 w, impl.program w⟩








end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000




end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible



namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody] [impl : Programs body]
noncomputable section
attribute [local irreducible] resetProgram

def leftWindows : List (Single.Window 933888) := firstWindow :: leftDigits.map signedWindow

def rightWindows : List (Single.Window 933888) := rightDigits.map signedWindow

def leftMetadata : List (Nat × Nat) :=
  (131071, 17) :: List.replicate 7 (impl.records16, 16) ++ List.replicate 9 (impl.records15, 15)

def rightMetadata : List (Nat × Nat) :=
  List.replicate 13 (impl.records16, 16)

theorem left_metadata : leftWindows.map (fun w => (w.count, w.wires.length)) = leftMetadata := by
  simp [leftWindows, leftDigits, signedWindow,
    Digit.width, count, bank, firstWindow, ScheduleFirst17.windowGeneric, ScheduleFirst17.bits, leftMetadata, List.ofFn_succ, List.replicate]

theorem right_metadata : rightWindows.map (fun w => (w.count, w.wires.length)) = rightMetadata := by
  simp [rightWindows, rightDigits, signedWindow,
    Digit.width, count, bank, rightMetadata, List.ofFn_succ, List.replicate]

theorem left_record_count : recordCount leftMetadata = 131071 + 7 * impl.records16 + 9 * impl.records15 + 264 := by
  simp [leftMetadata, recordCount, List.replicate]
  omega

theorem right_record_count : recordCount rightMetadata = 13 * impl.records16 + 208 := by
  simp [rightMetadata, recordCount, List.replicate]
  omega

variable [ledger : Single.ProducerResources body]

theorem left_count : axisCount leftWindows = 131071 + 7 * impl.records16 + 9 * impl.records15 + 264 := by
  rw [← recordCount_eq_axisCount, left_metadata, left_record_count]

theorem right_count : axisCount rightWindows = 13 * impl.records16 + 208 := by
  rw [← recordCount_eq_axisCount, right_metadata, right_record_count]

def resetBody (start : Nat) : Straight 933888 start (start + body.reset.length) :=
  resetProgram 933888 start body.reset


def trialCount : Nat := axisCount leftWindows + axisCount rightWindows + body.reset.length

theorem trialCount_eq : trialCount = 131071 + 20 * impl.records16 + 9 * impl.records15 + 472 + body.reset.length := by
  rw [trialCount, left_count, right_count]
  omega

def trial (start : Nat) : Straight 933888 start (start + trialCount) :=
  framed (axis leftWindows start List.nil)
    (axis rightWindows (start + axisCount leftWindows) List.nil)
    (resetBody (start + axisCount leftWindows + axisCount rightWindows))
    (by unfold trialCount; omega)

def program : Straight 933888 0 (131071 + 20 * impl.records16 + 9 * impl.records15 + 472 + body.reset.length) :=
  castFinish (by rw [trialCount_eq]; omega) (trial 0)

end
end


section
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
noncomputable section
theorem left_positions_length (start : Nat) : (positions leftMetadata start).length = 264 := by
  rw [positions_length]
  simp [leftMetadata, List.replicate]

theorem right_positions_length (start : Nat) : (positions rightMetadata start).length = 208 := by
  rw [positions_length]
  simp [rightMetadata, List.replicate]

def trialPositions : TrialPositions NeighborReadout.params264 where
  left := ⟨(positions leftMetadata 0).toArray, by
    simpa only [List.size_toArray, NeighborReadout.params264] using left_positions_length 0⟩
  right := ⟨(positions rightMetadata (131071 + 7 * impl.records16 + 9 * impl.records15 + 264)).toArray, by
    simpa only [List.size_toArray, NeighborReadout.params264] using right_positions_length (131071 + 7 * impl.records16 + 9 * impl.records15 + 264)⟩


theorem right_position_bound (i : Nat) (hi : i ∈ trialPositions.right.toList) :
    (131071 + 7 * impl.records16 + 9 * impl.records15 + 264) ≤ i ∧ i < 131071 + 20 * impl.records16 + 9 * impl.records15 + 472 := by
  have h := positions_bounds rightMetadata (131071 + 7 * impl.records16 + 9 * impl.records15 + 264) i
    (show i ∈ positions rightMetadata (131071 + 7 * impl.records16 + 9 * impl.records15 + 264) from by simpa [trialPositions] using hi)
  rw [right_record_count] at h
  omega

def finePositions : List (Fin (131071 + 20 * impl.records16 + 9 * impl.records15 + 472 + body.reset.length)) :=
  trialPositions.right.toList.attach.map fun i=>
    ⟨i.val,(right_position_bound i.val i.property).2.trans_le (by omega)⟩

theorem finePositions_length : finePositions.length = 208 := by
  simp [finePositions, NeighborReadout.params264]

def fineBits : Vector (Fin (131071 + 20 * impl.records16 + 9 * impl.records15 + 472 + body.reset.length)) 208 :=
  Vector.ofFn fun i=> finePositions[i.val]'(by rw [finePositions_length]; exact i.isLt)

def readout : Straight 933888 (131071 + 20 * impl.records16 + 9 * impl.records15 + 472 + body.reset.length)
    (131071 + 20 * impl.records16 + 9 * impl.records15 + 472 + body.reset.length + 34114) :=
  castFinish (by omega) (NeighborReadout.neighborSuffix 933888
    (131071 + 20 * impl.records16 + 9 * impl.records15 + 472 + body.reset.length) 208 fineBits)

def fullProgram : Straight 933888 0 (131071 + 20 * impl.records16 + 9 * impl.records15 + 472 + body.reset.length + 34114) :=
  program.append readout





end
end

end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] Single.axis resetProgram











end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution RoundedReadout
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000






end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

omit body in
theorem coefficients_aliased (w : Digit) : ModAliased (w.width-1) (windowCoefficients w) := by
  intro a
  unfold windowCoefficients paddedRow reducedAddress
  congr 2
  apply Fin.ext
  simp only [Nat.mod_mod]

def triPrograms (n14 : ModNarrow body 13) (n15 : ModNarrow body 14) (n16 : ModNarrow body 15) :
    Programs body where
  records14 := n14.records
  records15 := n15.records
  records16 := n16.records
  cost14 := n14.tBound
  cost15 := n15.tBound
  cost16 := n16.tBound
  program := fun w start =>
    if h14 : w.width = 14 then
      castFinish (by simp [count,h14]) (reindexStraight (paddedRow w) (n14.program start))
    else if h15 : w.width = 15 then
      castFinish (by simp [count,h15]) (reindexStraight (paddedRow w) (n15.program start))
    else castFinish (by simp [count,h14,h15]) (reindexStraight (paddedRow w) (n16.program start))
  coherent := by
    intro Q hQ hn w start history
    have htable : ∀ a, constantPoint Q (windowCoefficients w a) ≠ 0 := by
      intro a
      have he := window_table_point Q hQ w a.val
      simp only [Nat.mod_eq_of_lt a.isLt, Fin.eta] at he
      rw [he]
      exact positivePoint_ne_zero Q hQ hn w _ (Nat.mod_lt _ (pow_pos (by decide) _))
    by_cases h14 : w.width = 14
    · have ha : ModAliased 13 (windowCoefficients w) := by
        simpa only [h14, Nat.reduceSub] using coefficients_aliased w
      have h := n14.coherent (windowCoefficients w) Q hQ htable ha start history
      rw [dif_pos h14, castFinish_instantiate, reindexStraight_instantiate,
        readConstant_reindex (paddedRow w) (windowCoefficients w) coefficientAt Q (fun _ => rfl)]
      obtain ⟨cs, hc, hm⟩ := h
      exact ⟨cs, hc.imp (fun _ _ hb s hs => hb s hs.1), hm⟩
    by_cases h15 : w.width = 15
    · have ha : ModAliased 14 (windowCoefficients w) := by
        simpa only [h15, Nat.reduceSub] using coefficients_aliased w
      have h := n15.coherent (windowCoefficients w) Q hQ htable ha start history
      rw [dif_neg h14, dif_pos h15, castFinish_instantiate, reindexStraight_instantiate,
        readConstant_reindex (paddedRow w) (windowCoefficients w) coefficientAt Q (fun _ => rfl)]
      obtain ⟨cs, hc, hm⟩ := h
      exact ⟨cs, hc.imp (fun _ _ hb s hs => hb s hs.1), hm⟩
    have h16 : w.width = 16 := ((width_cases w).resolve_left h14).resolve_left h15
    have ha : ModAliased 15 (windowCoefficients w) := by
      simpa only [h16, Nat.reduceSub] using coefficients_aliased w
    have h := n16.coherent (windowCoefficients w) Q hQ htable ha start history
    rw [dif_neg h14, dif_neg h15, castFinish_instantiate, reindexStraight_instantiate,
      readConstant_reindex (paddedRow w) (windowCoefficients w) coefficientAt Q (fun _ => rfl)]
    obtain ⟨cs, hc, hm⟩ := h
    exact ⟨cs, hc.imp (fun _ _ hb s hs => hb s hs.1), hm⟩
  wellFormed := by
    intro w start
    by_cases h14 : w.width = 14
    · rw [dif_pos h14, castFinish_wellFormed]
      exact (reindexStraight_wellFormed _ _).mpr (n14.wellFormed start)
    by_cases h15 : w.width = 15
    · rw [dif_neg h14, dif_pos h15, castFinish_wellFormed]
      exact (reindexStraight_wellFormed _ _).mpr (n15.wellFormed start)
    rw [dif_neg h14, dif_neg h15, castFinish_wellFormed]
    exact (reindexStraight_wellFormed _ _).mpr (n16.wellFormed start)
  slots := by
    intro w start
    by_cases h14 : w.width = 14
    · rw [dif_pos h14, castFinish_gateSlots, reindexStraight_gateSlots]
      exact n14.slots start
    by_cases h15 : w.width = 15
    · rw [dif_neg h14, dif_pos h15, castFinish_gateSlots, reindexStraight_gateSlots]
      exact n15.slots start
    rw [dif_neg h14, dif_neg h15, castFinish_gateSlots, reindexStraight_gateSlots]
    exact n16.slots start
  wires := by
    intro w start
    by_cases h14 : w.width = 14
    · rw [dif_pos h14, straightWires_castFinish, straightWires_reindex]
      exact n14.wires start
    by_cases h15 : w.width = 15
    · rw [dif_neg h14, dif_pos h15, straightWires_castFinish, straightWires_reindex]
      exact n15.wires start
    rw [dif_neg h14, dif_neg h15, straightWires_castFinish, straightWires_reindex]
    exact n16.wires start
  tCount := by
    intro Q w start history
    by_cases h14 : w.width = 14
    · rw [dif_pos h14, castFinish_instantiate, reindexStraight_instantiate]
      simpa only [count, h14, if_true] using n14.tCount start _ history
    by_cases h15 : w.width = 15
    · rw [dif_neg h14, dif_pos h15, castFinish_instantiate, reindexStraight_instantiate]
      simpa only [count, h14, h15, if_true, if_false] using n15.tCount start _ history
    rw [dif_neg h14, dif_neg h15, castFinish_instantiate, reindexStraight_instantiate]
    simpa only [count, h14, h15, if_false] using n16.tCount start _ history

end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
attribute [local irreducible] ScheduleFirst17.program resetProgram leftWindows rightWindows resetBody





























end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
attribute [local irreducible] ScheduleFirst17.program resetProgram leftWindows rightWindows resetBody

class SupportCover (body : Single.WindowBody) (ledger : Single.ProducerResources body) : Prop where
  covers : body.support ⊆ ledger.support

variable [cover : SupportCover body ledger]

















def entry : StraightEntry := Single.fixedEntry coefficientAt fullProgram



end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] leftWindows rightWindows program fullProgram readout entry Single.axis ScheduleFirst17.program


structure ProgramCredit (c14 c15 c16 : Nat) : Prop where
  zero : ∀ w start, residue (impl.program w start) = 0
  count_eq : ∀ w start, added (impl.program w start) = count c14 c15 c16 w

variable {c14 c15 c16 : Nat} (hc : ProgramCredit c14 c15 c16)
include hc











variable [cover : SupportCover body ledger]





end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody] [impl : Programs body] [ledger : Single.ProducerResources body]
variable [cover : SupportCover body ledger]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] entry program fullProgram readout Single.fixedEntry AndGadget.added Catalyst.saved





end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody] [ledger : Single.ProducerResources body] [cover : SupportCover body ledger]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible







end

namespace ShorECDLP.Entrant
open ShorECDLP Secp256k1
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem numericNoncube : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 38597363079105398474523661669562635951089994888546854679819194669302944890554 = ((55594575648329892869085402983802832744385952214688224221778511981742606582254 : Nat) : Fp) := by
  have h0 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1 = ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) := by simp
  have h1 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2 = ((49 : Nat) : Fp) := by
    rw [show (2 : Nat) = 1 * 2 + 0 from rfl, pow_add, pow_mul, h0, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h2 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 5 = ((115792089237316195423570985008687907853269984665640564039457584007908834654856 : Nat) : Fp) := by
    rw [show (5 : Nat) = 2 * 2 + 1 from rfl, pow_add, pow_mul, h1, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h3 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 10 = ((282475249 : Nat) : Fp) := by
    rw [show (10 : Nat) = 5 * 2 + 0 from rfl, pow_add, pow_mul, h2, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h4 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 21 = ((115792089237316195423570985008687907853269984665640564039457025462044751387656 : Nat) : Fp) := by
    rw [show (21 : Nat) = 10 * 2 + 1 from rfl, pow_add, pow_mul, h3, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h5 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 42 = ((311973482284542371301330321821976049 : Nat) : Fp) := by
    rw [show (42 : Nat) = 21 * 2 + 0 from rfl, pow_add, pow_mul, h4, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h6 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 85 = ((115791407945140654217861498477676213610033413355780191279366061751326927118856 : Nat) : Fp) := by
    rw [show (85 : Nat) = 42 * 2 + 1 from rfl, pow_add, pow_mul, h5, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h7 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 170 = ((87148117373801171930577940919474928790314434041307146863971672161775006287828 : Nat) : Fp) := by
    rw [show (170 : Nat) = 85 * 2 + 0 from rfl, pow_add, pow_mul, h6, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h8 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 341 = ((11670274311942621407522636024318331851529863944052938155220666316256716437841 : Nat) : Fp) := by
    rw [show (341 : Nat) = 170 * 2 + 1 from rfl, pow_add, pow_mul, h7, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h9 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 682 = ((6290206582281333064583891106380535924855300648875041265288094855696568584647 : Nat) : Fp) := by
    rw [show (682 : Nat) = 341 * 2 + 0 from rfl, pow_add, pow_mul, h8, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h10 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1365 = ((18904131434715043613350691152443812524618480232860081148592315459759038168525 : Nat) : Fp) := by
    rw [show (1365 : Nat) = 682 * 2 + 1 from rfl, pow_add, pow_mul, h9, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h11 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2730 = ((63715549478547472247427046846895688580574588172528502549461527261681585309996 : Nat) : Fp) := by
    rw [show (2730 : Nat) = 1365 * 2 + 0 from rfl, pow_add, pow_mul, h10, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h12 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 5461 = ((51326719014686317818543512923802109457408900876830541112954433133014590961916 : Nat) : Fp) := by
    rw [show (5461 : Nat) = 2730 * 2 + 1 from rfl, pow_add, pow_mul, h11, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h13 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 10922 = ((45616462631252662483532343888479175542028943577518925198410187721079638939717 : Nat) : Fp) := by
    rw [show (10922 : Nat) = 5461 * 2 + 0 from rfl, pow_add, pow_mul, h12, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h14 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 21845 = ((57278431290033993104725012980543019047407540515678671969254800032223558439639 : Nat) : Fp) := by
    rw [show (21845 : Nat) = 10922 * 2 + 1 from rfl, pow_add, pow_mul, h13, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h15 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 43690 = ((106264381190160609101552613149668150170531843904815863574855309298169310143701 : Nat) : Fp) := by
    rw [show (43690 : Nat) = 21845 * 2 + 0 from rfl, pow_add, pow_mul, h14, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h16 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 87381 = ((82457823345146664411665713323702993902176052727014699217227570115804087684568 : Nat) : Fp) := by
    rw [show (87381 : Nat) = 43690 * 2 + 1 from rfl, pow_add, pow_mul, h15, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h17 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 174762 = ((8946746289730628007270778589115420543442579651984516130737039258203660335677 : Nat) : Fp) := by
    rw [show (174762 : Nat) = 87381 * 2 + 0 from rfl, pow_add, pow_mul, h16, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h18 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 349525 = ((82383840761917436080792454802283618306061492823668166552571324811066410616135 : Nat) : Fp) := by
    rw [show (349525 : Nat) = 174762 * 2 + 1 from rfl, pow_add, pow_mul, h17, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h19 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 699050 = ((59741106052438371505500988119956228571605064461268211022534154194821258180783 : Nat) : Fp) := by
    rw [show (699050 : Nat) = 349525 * 2 + 0 from rfl, pow_add, pow_mul, h18, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h20 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1398101 = ((71155237064500919965368971696555275735711752371410021777629976903843327615405 : Nat) : Fp) := by
    rw [show (1398101 : Nat) = 699050 * 2 + 1 from rfl, pow_add, pow_mul, h19, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h21 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2796202 = ((36339241279265304517380107137055602084857002579201191268958955552571441836092 : Nat) : Fp) := by
    rw [show (2796202 : Nat) = 1398101 * 2 + 0 from rfl, pow_add, pow_mul, h20, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h22 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 5592405 = ((110456198574347130220357126604647299899884939970391729382698242727479775962953 : Nat) : Fp) := by
    rw [show (5592405 : Nat) = 2796202 * 2 + 1 from rfl, pow_add, pow_mul, h21, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h23 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 11184810 = ((67045383516225953069918313113051530471537395933067066524800453062504333393649 : Nat) : Fp) := by
    rw [show (11184810 : Nat) = 5592405 * 2 + 0 from rfl, pow_add, pow_mul, h22, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h24 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 22369621 = ((98774563018936037876553171569425556744845942131111262576794858633718148338267 : Nat) : Fp) := by
    rw [show (22369621 : Nat) = 11184810 * 2 + 1 from rfl, pow_add, pow_mul, h23, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h25 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 44739242 = ((109265180444758137226230957020464527071382209745848938229758874900426682587809 : Nat) : Fp) := by
    rw [show (44739242 : Nat) = 22369621 * 2 + 0 from rfl, pow_add, pow_mul, h24, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h26 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 89478485 = ((25768271117101405199315638803562981113920576581227667042758524032840948306202 : Nat) : Fp) := by
    rw [show (89478485 : Nat) = 44739242 * 2 + 1 from rfl, pow_add, pow_mul, h25, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h27 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 178956970 = ((18630464392908229227090407106585547139665925939739831433567577940309686393554 : Nat) : Fp) := by
    rw [show (178956970 : Nat) = 89478485 * 2 + 0 from rfl, pow_add, pow_mul, h26, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h28 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 357913941 = ((12909726029998486783177864577907462543142000096255108109063198145086023048751 : Nat) : Fp) := by
    rw [show (357913941 : Nat) = 178956970 * 2 + 1 from rfl, pow_add, pow_mul, h27, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h29 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 715827882 = ((23353503594186287250092159609746168004389456068718269296258898465101650271134 : Nat) : Fp) := by
    rw [show (715827882 : Nat) = 357913941 * 2 + 0 from rfl, pow_add, pow_mul, h28, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h30 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1431655765 = ((57266785286434301861090629743276721656686125464959706015086976026172533677877 : Nat) : Fp) := by
    rw [show (1431655765 : Nat) = 715827882 * 2 + 1 from rfl, pow_add, pow_mul, h29, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h31 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2863311530 = ((3126471454098042949711442365070970076405764838111181588740610616718485012679 : Nat) : Fp) := by
    rw [show (2863311530 : Nat) = 1431655765 * 2 + 0 from rfl, pow_add, pow_mul, h30, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h32 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 5726623061 = ((13910051886530225312438803246341412892799997474343529944154254169654379372678 : Nat) : Fp) := by
    rw [show (5726623061 : Nat) = 2863311530 * 2 + 1 from rfl, pow_add, pow_mul, h31, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h33 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 11453246122 = ((87970157137084166613430101996368831136032452938770851709811861910473911536632 : Nat) : Fp) := by
    rw [show (11453246122 : Nat) = 5726623061 * 2 + 0 from rfl, pow_add, pow_mul, h32, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h34 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 22906492245 = ((86510195296188049310558620096785284241198711225002039011578441978596282269414 : Nat) : Fp) := by
    rw [show (22906492245 : Nat) = 11453246122 * 2 + 1 from rfl, pow_add, pow_mul, h33, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h35 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 45812984490 = ((38429792057460019363190176914530812591771258756951974985126372919240417495412 : Nat) : Fp) := by
    rw [show (45812984490 : Nat) = 22906492245 * 2 + 0 from rfl, pow_add, pow_mul, h34, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h36 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 91625968981 = ((78147488758019617939564587742571188475585449691717570410281541718809033718702 : Nat) : Fp) := by
    rw [show (91625968981 : Nat) = 45812984490 * 2 + 1 from rfl, pow_add, pow_mul, h35, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h37 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 183251937962 = ((56432906178872135595847772930535997378872438271104099918897170718739014948820 : Nat) : Fp) := by
    rw [show (183251937962 : Nat) = 91625968981 * 2 + 0 from rfl, pow_add, pow_mul, h36, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h38 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 366503875925 = ((3791706797647533210617931268968217119290385357176354134026937474090825958288 : Nat) : Fp) := by
    rw [show (366503875925 : Nat) = 183251937962 * 2 + 1 from rfl, pow_add, pow_mul, h37, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h39 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 733007751850 = ((20633019071260931739967835216741822645615008671823084849531947405862540028400 : Nat) : Fp) := by
    rw [show (733007751850 : Nat) = 366503875925 * 2 + 0 from rfl, pow_add, pow_mul, h38, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h40 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1466015503701 = ((89082354230060793220098041288236389299246080487775418557983304543750820169981 : Nat) : Fp) := by
    rw [show (1466015503701 : Nat) = 733007751850 * 2 + 1 from rfl, pow_add, pow_mul, h39, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h41 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2932031007402 = ((107727322279893299870510498874501721220064377783066138544746895754564906358465 : Nat) : Fp) := by
    rw [show (2932031007402 : Nat) = 1466015503701 * 2 + 0 from rfl, pow_add, pow_mul, h40, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h42 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 5864062014805 = ((53549824874776083135821177923946462608198817010835592371095852518822058778099 : Nat) : Fp) := by
    rw [show (5864062014805 : Nat) = 2932031007402 * 2 + 1 from rfl, pow_add, pow_mul, h41, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h43 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 11728124029610 = ((111873817380072923692494794364622016754743982547929724031527842365743614245478 : Nat) : Fp) := by
    rw [show (11728124029610 : Nat) = 5864062014805 * 2 + 0 from rfl, pow_add, pow_mul, h42, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h44 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 23456248059221 = ((82419480504488661208396463428512099389071495443511985887271096936589419256514 : Nat) : Fp) := by
    rw [show (23456248059221 : Nat) = 11728124029610 * 2 + 1 from rfl, pow_add, pow_mul, h43, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h45 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 46912496118442 = ((114155628388819053091842418049705075753529166283431698743579778943137530210562 : Nat) : Fp) := by
    rw [show (46912496118442 : Nat) = 23456248059221 * 2 + 0 from rfl, pow_add, pow_mul, h44, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h46 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 93824992236885 = ((17740148964839144206350523745278749354095560109558237863712083909391602140169 : Nat) : Fp) := by
    rw [show (93824992236885 : Nat) = 46912496118442 * 2 + 1 from rfl, pow_add, pow_mul, h45, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h47 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 187649984473770 = ((38794470726003736958038452252290654557410798609867798086230836169510970690630 : Nat) : Fp) := by
    rw [show (187649984473770 : Nat) = 93824992236885 * 2 + 0 from rfl, pow_add, pow_mul, h46, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h48 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 375299968947541 = ((22292240854109929301734573494010825222049920719154201212599025831264491420140 : Nat) : Fp) := by
    rw [show (375299968947541 : Nat) = 187649984473770 * 2 + 1 from rfl, pow_add, pow_mul, h47, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h49 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 750599937895082 = ((87260780461196222333384727897123749802793553847534915841399952709899541078974 : Nat) : Fp) := by
    rw [show (750599937895082 : Nat) = 375299968947541 * 2 + 0 from rfl, pow_add, pow_mul, h48, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h50 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1501199875790165 = ((50203116255325675223790043706437721619432277130886004520467134943508267565 : Nat) : Fp) := by
    rw [show (1501199875790165 : Nat) = 750599937895082 * 2 + 1 from rfl, pow_add, pow_mul, h49, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h51 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3002399751580330 = ((7880995578728594602473907165513419281459664616281629116649978160799231589742 : Nat) : Fp) := by
    rw [show (3002399751580330 : Nat) = 1501199875790165 * 2 + 0 from rfl, pow_add, pow_mul, h50, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h52 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 6004799503160661 = ((56408696362973905955541547608250305390125689212509837280445835608241391987415 : Nat) : Fp) := by
    rw [show (6004799503160661 : Nat) = 3002399751580330 * 2 + 1 from rfl, pow_add, pow_mul, h51, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h53 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 12009599006321322 = ((104230609484671125887923010162470258586316976466603874896183377026597126651171 : Nat) : Fp) := by
    rw [show (12009599006321322 : Nat) = 6004799503160661 * 2 + 0 from rfl, pow_add, pow_mul, h52, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h54 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 24019198012642645 = ((38935787116164502007736016129015986684891047093903297758918545818951388286914 : Nat) : Fp) := by
    rw [show (24019198012642645 : Nat) = 12009599006321322 * 2 + 1 from rfl, pow_add, pow_mul, h53, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h55 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 48038396025285290 = ((31607132951957223821076381449443975973195041457945554169368282216740514695843 : Nat) : Fp) := by
    rw [show (48038396025285290 : Nat) = 24019198012642645 * 2 + 0 from rfl, pow_add, pow_mul, h54, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h56 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 96076792050570581 = ((37282819869064410966610129008493964141982911470153575782876077757672436277485 : Nat) : Fp) := by
    rw [show (96076792050570581 : Nat) = 48038396025285290 * 2 + 1 from rfl, pow_add, pow_mul, h55, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h57 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 192153584101141162 = ((87857953242140456237243911609150062306008050857365325667535925806171540217361 : Nat) : Fp) := by
    rw [show (192153584101141162 : Nat) = 96076792050570581 * 2 + 0 from rfl, pow_add, pow_mul, h56, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h58 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 384307168202282325 = ((16286231835520562515838427807626461170326335065876532017998526711334733538241 : Nat) : Fp) := by
    rw [show (384307168202282325 : Nat) = 192153584101141162 * 2 + 1 from rfl, pow_add, pow_mul, h57, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h59 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 768614336404564650 = ((2761165657123386019536889101935211447971311113845005878633619212301644173087 : Nat) : Fp) := by
    rw [show (768614336404564650 : Nat) = 384307168202282325 * 2 + 0 from rfl, pow_add, pow_mul, h58, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h60 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1537228672809129301 = ((18150096097851531519346303671619302714319572760461066720383229792390179876307 : Nat) : Fp) := by
    rw [show (1537228672809129301 : Nat) = 768614336404564650 * 2 + 1 from rfl, pow_add, pow_mul, h59, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h61 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3074457345618258602 = ((2515794628051404484441580330863594643174472080228955448554786264943333502899 : Nat) : Fp) := by
    rw [show (3074457345618258602 : Nat) = 1537228672809129301 * 2 + 0 from rfl, pow_add, pow_mul, h60, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h62 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 6148914691236517205 = ((104765814908155708163691215240458482440012458792931111981114389833022341704618 : Nat) : Fp) := by
    rw [show (6148914691236517205 : Nat) = 3074457345618258602 * 2 + 1 from rfl, pow_add, pow_mul, h61, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h63 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 12297829382473034410 = ((99694589728260684704920004031300956481483404073924784426893665847624307706714 : Nat) : Fp) := by
    rw [show (12297829382473034410 : Nat) = 6148914691236517205 * 2 + 0 from rfl, pow_add, pow_mul, h62, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h64 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 24595658764946068821 = ((68647559313308156331782250140321145552658101926504645706217701725986520826843 : Nat) : Fp) := by
    rw [show (24595658764946068821 : Nat) = 12297829382473034410 * 2 + 1 from rfl, pow_add, pow_mul, h63, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h65 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 49191317529892137642 = ((111797722323278646824335603533305635191266854938786215473429322116267822026000 : Nat) : Fp) := by
    rw [show (49191317529892137642 : Nat) = 24595658764946068821 * 2 + 0 from rfl, pow_add, pow_mul, h64, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h66 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 98382635059784275285 = ((11078574019058512021960665018146663998361463547980321659400609527415438180340 : Nat) : Fp) := by
    rw [show (98382635059784275285 : Nat) = 49191317529892137642 * 2 + 1 from rfl, pow_add, pow_mul, h65, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h67 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 196765270119568550570 = ((66873744855872365428699150311793129121923865169106542091186949786980513105468 : Nat) : Fp) := by
    rw [show (196765270119568550570 : Nat) = 98382635059784275285 * 2 + 0 from rfl, pow_add, pow_mul, h66, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h68 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 393530540239137101141 = ((14534214126582595339070544830195428687366727451944569427223582682558985748370 : Nat) : Fp) := by
    rw [show (393530540239137101141 : Nat) = 196765270119568550570 * 2 + 1 from rfl, pow_add, pow_mul, h67, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h69 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 787061080478274202282 = ((7216468390216749462989334423941514590146588808431606703519054689179354888865 : Nat) : Fp) := by
    rw [show (787061080478274202282 : Nat) = 393530540239137101141 * 2 + 0 from rfl, pow_add, pow_mul, h68, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h70 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1574122160956548404565 = ((21495985081863351393796932733875075305058294957030338569356887842189622233768 : Nat) : Fp) := by
    rw [show (1574122160956548404565 : Nat) = 787061080478274202282 * 2 + 1 from rfl, pow_add, pow_mul, h69, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h71 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3148244321913096809130 = ((37197434818240401096632559295813222360871770928658765135697485689707177075353 : Nat) : Fp) := by
    rw [show (3148244321913096809130 : Nat) = 1574122160956548404565 * 2 + 0 from rfl, pow_add, pow_mul, h70, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h72 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 6296488643826193618261 = ((27261277614488193089632954337008081803758669069825273125383038031228451494003 : Nat) : Fp) := by
    rw [show (6296488643826193618261 : Nat) = 3148244321913096809130 * 2 + 1 from rfl, pow_add, pow_mul, h71, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h73 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 12592977287652387236522 = ((52311248902545033863250739187017611852338642793565623192202232359197382274586 : Nat) : Fp) := by
    rw [show (12592977287652387236522 : Nat) = 6296488643826193618261 * 2 + 0 from rfl, pow_add, pow_mul, h72, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h74 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 25185954575304774473045 = ((110432206694632116615284331647386186384650571550843623281951690641673696014398 : Nat) : Fp) := by
    rw [show (25185954575304774473045 : Nat) = 12592977287652387236522 * 2 + 1 from rfl, pow_add, pow_mul, h73, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h75 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 50371909150609548946090 = ((79067011711656134237514482838270134380594726362498394711353888236606861406803 : Nat) : Fp) := by
    rw [show (50371909150609548946090 : Nat) = 25185954575304774473045 * 2 + 0 from rfl, pow_add, pow_mul, h74, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h76 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 100743818301219097892181 = ((111262111720845096287588435892905113464206601515978849737078670978694164944313 : Nat) : Fp) := by
    rw [show (100743818301219097892181 : Nat) = 50371909150609548946090 * 2 + 1 from rfl, pow_add, pow_mul, h75, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h77 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 201487636602438195784362 = ((72283782183776327376101422325261305561811906974081203715606579499638822974054 : Nat) : Fp) := by
    rw [show (201487636602438195784362 : Nat) = 100743818301219097892181 * 2 + 0 from rfl, pow_add, pow_mul, h76, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h78 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 402975273204876391568725 = ((55003706824719305639804854639547259814548732368303657745804803730371113316535 : Nat) : Fp) := by
    rw [show (402975273204876391568725 : Nat) = 201487636602438195784362 * 2 + 1 from rfl, pow_add, pow_mul, h77, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h79 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 805950546409752783137450 = ((31555166125647732967298197218793456950868266925661949432699457470374662631840 : Nat) : Fp) := by
    rw [show (805950546409752783137450 : Nat) = 402975273204876391568725 * 2 + 0 from rfl, pow_add, pow_mul, h78, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h80 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1611901092819505566274901 = ((53189250157740658043225343454120092453530534877375219829903567625389548336054 : Nat) : Fp) := by
    rw [show (1611901092819505566274901 : Nat) = 805950546409752783137450 * 2 + 1 from rfl, pow_add, pow_mul, h79, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h81 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3223802185639011132549802 = ((36349159474008570932271003179876595239318733902933559061923443582834183533742 : Nat) : Fp) := by
    rw [show (3223802185639011132549802 : Nat) = 1611901092819505566274901 * 2 + 0 from rfl, pow_add, pow_mul, h80, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h82 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 6447604371278022265099605 = ((99825267548745631165155844933395906523404795892328655295138147922672026784752 : Nat) : Fp) := by
    rw [show (6447604371278022265099605 : Nat) = 3223802185639011132549802 * 2 + 1 from rfl, pow_add, pow_mul, h81, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h83 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 12895208742556044530199210 = ((105556572277707243496999695154759207193206802556623582361690931584356439086880 : Nat) : Fp) := by
    rw [show (12895208742556044530199210 : Nat) = 6447604371278022265099605 * 2 + 0 from rfl, pow_add, pow_mul, h82, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h84 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 25790417485112089060398421 = ((24874548690146524909814307316193529862098755240203635096284735127910177604839 : Nat) : Fp) := by
    rw [show (25790417485112089060398421 : Nat) = 12895208742556044530199210 * 2 + 1 from rfl, pow_add, pow_mul, h83, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h85 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 51580834970224178120796842 = ((30906294687459664771907444567801968235505584981712969564350692192533786636403 : Nat) : Fp) := by
    rw [show (51580834970224178120796842 : Nat) = 25790417485112089060398421 * 2 + 0 from rfl, pow_add, pow_mul, h84, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h86 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 103161669940448356241593685 = ((90045678553885953850237529031022710856122351661411094484206205210097489959743 : Nat) : Fp) := by
    rw [show (103161669940448356241593685 : Nat) = 51580834970224178120796842 * 2 + 1 from rfl, pow_add, pow_mul, h85, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h87 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 206323339880896712483187370 = ((43972388463218012299204134280299126233125454068948759772279166055342699526004 : Nat) : Fp) := by
    rw [show (206323339880896712483187370 : Nat) = 103161669940448356241593685 * 2 + 0 from rfl, pow_add, pow_mul, h86, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h88 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 412646679761793424966374741 = ((71367782303121147405198828815003921013076191110236279245049844102520061381978 : Nat) : Fp) := by
    rw [show (412646679761793424966374741 : Nat) = 206323339880896712483187370 * 2 + 1 from rfl, pow_add, pow_mul, h87, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h89 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 825293359523586849932749482 = ((550063334528049305474300730952148730298745814741443152544110601876865462929 : Nat) : Fp) := by
    rw [show (825293359523586849932749482 : Nat) = 412646679761793424966374741 * 2 + 0 from rfl, pow_add, pow_mul, h88, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h90 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1650586719047173699865498965 = ((14281131569099385515079691036575606835608394300100869016436288659099784740260 : Nat) : Fp) := by
    rw [show (1650586719047173699865498965 : Nat) = 825293359523586849932749482 * 2 + 1 from rfl, pow_add, pow_mul, h89, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h91 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3301173438094347399730997930 = ((14993685592828940183755108071085350984882568881645395913663784404978663550743 : Nat) : Fp) := by
    rw [show (3301173438094347399730997930 : Nat) = 1650586719047173699865498965 * 2 + 0 from rfl, pow_add, pow_mul, h90, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h92 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 6602346876188694799461995861 = ((290688021759326142091774966080283249213729284597325317567672096797586550769 : Nat) : Fp) := by
    rw [show (6602346876188694799461995861 : Nat) = 3301173438094347399730997930 * 2 + 1 from rfl, pow_add, pow_mul, h91, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h93 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 13204693752377389598923991722 = ((48883022263437020073640603710263996923448302710736285166638683650261088496241 : Nat) : Fp) := by
    rw [show (13204693752377389598923991722 : Nat) = 6602346876188694799461995861 * 2 + 0 from rfl, pow_add, pow_mul, h92, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h94 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 26409387504754779197847983445 = ((115005640896614450226855344383277526835517626387016905764686321999960976644126 : Nat) : Fp) := by
    rw [show (26409387504754779197847983445 : Nat) = 13204693752377389598923991722 * 2 + 1 from rfl, pow_add, pow_mul, h93, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h95 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 52818775009509558395695966890 = ((84640006329275225471412150425949081727759455521127057108645724701379152378646 : Nat) : Fp) := by
    rw [show (52818775009509558395695966890 : Nat) = 26409387504754779197847983445 * 2 + 0 from rfl, pow_add, pow_mul, h94, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h96 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 105637550019019116791391933781 = ((11197371745042030015646707917453437979489421627830957077618240785604674309855 : Nat) : Fp) := by
    rw [show (105637550019019116791391933781 : Nat) = 52818775009509558395695966890 * 2 + 1 from rfl, pow_add, pow_mul, h95, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h97 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 211275100038038233582783867562 = ((41920215069285921727067143122242626322678798368078710574736793106844683528158 : Nat) : Fp) := by
    rw [show (211275100038038233582783867562 : Nat) = 105637550019019116791391933781 * 2 + 0 from rfl, pow_add, pow_mul, h96, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h98 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 422550200076076467165567735125 = ((26614492252404642939385105139536281308564471070384388736453068572262986168535 : Nat) : Fp) := by
    rw [show (422550200076076467165567735125 : Nat) = 211275100038038233582783867562 * 2 + 1 from rfl, pow_add, pow_mul, h97, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h99 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 845100400152152934331135470250 = ((108082061671180633206629724164853790953242644435429040110840266123470518787454 : Nat) : Fp) := by
    rw [show (845100400152152934331135470250 : Nat) = 422550200076076467165567735125 * 2 + 0 from rfl, pow_add, pow_mul, h98, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h100 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1690200800304305868662270940501 = ((33542493970797314685364117540414414548544711343259378934755815920660572099802 : Nat) : Fp) := by
    rw [show (1690200800304305868662270940501 : Nat) = 845100400152152934331135470250 * 2 + 1 from rfl, pow_add, pow_mul, h99, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h101 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3380401600608611737324541881002 = ((20940459371718519869340610013645750045802309543680221150848690612683741065878 : Nat) : Fp) := by
    rw [show (3380401600608611737324541881002 : Nat) = 1690200800304305868662270940501 * 2 + 0 from rfl, pow_add, pow_mul, h100, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h102 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 6760803201217223474649083762005 = ((41048205128990890240766392225034434396602013877431445026938575038956056468472 : Nat) : Fp) := by
    rw [show (6760803201217223474649083762005 : Nat) = 3380401600608611737324541881002 * 2 + 1 from rfl, pow_add, pow_mul, h101, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h103 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 13521606402434446949298167524010 = ((104168503235771234091070672623441175398732407346897755569879156830709345698590 : Nat) : Fp) := by
    rw [show (13521606402434446949298167524010 : Nat) = 6760803201217223474649083762005 * 2 + 0 from rfl, pow_add, pow_mul, h102, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h104 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 27043212804868893898596335048021 = ((61963843860992186505931699231520121374231068404051591651365646435263108254266 : Nat) : Fp) := by
    rw [show (27043212804868893898596335048021 : Nat) = 13521606402434446949298167524010 * 2 + 1 from rfl, pow_add, pow_mul, h103, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h105 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 54086425609737787797192670096042 = ((32564908920831625350634667010459209849362748035902349907849005011229457433957 : Nat) : Fp) := by
    rw [show (54086425609737787797192670096042 : Nat) = 27043212804868893898596335048021 * 2 + 0 from rfl, pow_add, pow_mul, h104, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h106 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 108172851219475575594385340192085 = ((9522328195972047364923667785761616274070070897360377840685532945966660724654 : Nat) : Fp) := by
    rw [show (108172851219475575594385340192085 : Nat) = 54086425609737787797192670096042 * 2 + 1 from rfl, pow_add, pow_mul, h105, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h107 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 216345702438951151188770680384170 = ((82534086113414329682985725419380956781306943824724345309793160537432881231589 : Nat) : Fp) := by
    rw [show (216345702438951151188770680384170 : Nat) = 108172851219475575594385340192085 * 2 + 0 from rfl, pow_add, pow_mul, h106, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h108 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 432691404877902302377541360768341 = ((24621490557286332988899774029617551333450204832249209522047647451279394283185 : Nat) : Fp) := by
    rw [show (432691404877902302377541360768341 : Nat) = 216345702438951151188770680384170 * 2 + 1 from rfl, pow_add, pow_mul, h107, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h109 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 865382809755804604755082721536682 = ((27082922526434902397978725105952427321720099911785591037192037378025490176107 : Nat) : Fp) := by
    rw [show (865382809755804604755082721536682 : Nat) = 432691404877902302377541360768341 * 2 + 0 from rfl, pow_add, pow_mul, h108, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h110 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1730765619511609209510165443073365 = ((45560776003517383098353916070251515849629942560105719307315184591785661185461 : Nat) : Fp) := by
    rw [show (1730765619511609209510165443073365 : Nat) = 865382809755804604755082721536682 * 2 + 1 from rfl, pow_add, pow_mul, h109, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h111 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3461531239023218419020330886146730 = ((70599706375645959209257353271105055400441236785686811931245315098257208992830 : Nat) : Fp) := by
    rw [show (3461531239023218419020330886146730 : Nat) = 1730765619511609209510165443073365 * 2 + 0 from rfl, pow_add, pow_mul, h110, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h112 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 6923062478046436838040661772293461 = ((27418458744094674912521173775768233369626887803745666907333042488779614199491 : Nat) : Fp) := by
    rw [show (6923062478046436838040661772293461 : Nat) = 3461531239023218419020330886146730 * 2 + 1 from rfl, pow_add, pow_mul, h111, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h113 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 13846124956092873676081323544586922 = ((28809592468768867445241427692392117304752426605640637591254658739605754868386 : Nat) : Fp) := by
    rw [show (13846124956092873676081323544586922 : Nat) = 6923062478046436838040661772293461 * 2 + 0 from rfl, pow_add, pow_mul, h112, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h114 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 27692249912185747352162647089173845 = ((95889425314020676571545051685917987232087496739543569391041353113175091153791 : Nat) : Fp) := by
    rw [show (27692249912185747352162647089173845 : Nat) = 13846124956092873676081323544586922 * 2 + 1 from rfl, pow_add, pow_mul, h113, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h115 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 55384499824371494704325294178347690 = ((54748927645115882258045891438182958182688618709661654938735397158653152212220 : Nat) : Fp) := by
    rw [show (55384499824371494704325294178347690 : Nat) = 27692249912185747352162647089173845 * 2 + 0 from rfl, pow_add, pow_mul, h114, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h116 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 110768999648742989408650588356695381 = ((53040186025180604921584301355349518155986200427452578432288669216682803780446 : Nat) : Fp) := by
    rw [show (110768999648742989408650588356695381 : Nat) = 55384499824371494704325294178347690 * 2 + 1 from rfl, pow_add, pow_mul, h115, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h117 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 221537999297485978817301176713390762 = ((37305459626504707996167055577362779816020823913683305070292854261098646149751 : Nat) : Fp) := by
    rw [show (221537999297485978817301176713390762 : Nat) = 110768999648742989408650588356695381 * 2 + 0 from rfl, pow_add, pow_mul, h116, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h118 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 443075998594971957634602353426781525 = ((36485947307302379049996435877114892423684181397392300200382513498523460988370 : Nat) : Fp) := by
    rw [show (443075998594971957634602353426781525 : Nat) = 221537999297485978817301176713390762 * 2 + 1 from rfl, pow_add, pow_mul, h117, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h119 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 886151997189943915269204706853563050 = ((71013954711409468511419299414945954043602821310966129742837982661895117391803 : Nat) : Fp) := by
    rw [show (886151997189943915269204706853563050 : Nat) = 443075998594971957634602353426781525 * 2 + 0 from rfl, pow_add, pow_mul, h118, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h120 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1772303994379887830538409413707126101 = ((41351144109339023380905453714367247758872256755949529518965210956099431415057 : Nat) : Fp) := by
    rw [show (1772303994379887830538409413707126101 : Nat) = 886151997189943915269204706853563050 * 2 + 1 from rfl, pow_add, pow_mul, h119, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h121 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3544607988759775661076818827414252202 = ((2272027923591210979224239241343326390313126782280832902571918757880966015564 : Nat) : Fp) := by
    rw [show (3544607988759775661076818827414252202 : Nat) = 1772303994379887830538409413707126101 * 2 + 0 from rfl, pow_add, pow_mul, h120, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h122 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 7089215977519551322153637654828504405 = ((53744956196199221870949503337604670999652609094596506848063870755763228404474 : Nat) : Fp) := by
    rw [show (7089215977519551322153637654828504405 : Nat) = 3544607988759775661076818827414252202 * 2 + 1 from rfl, pow_add, pow_mul, h121, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h123 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 14178431955039102644307275309657008810 = ((35952703341953888321856868750276804216698496589704149780514454482762983255743 : Nat) : Fp) := by
    rw [show (14178431955039102644307275309657008810 : Nat) = 7089215977519551322153637654828504405 * 2 + 0 from rfl, pow_add, pow_mul, h122, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h124 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 28356863910078205288614550619314017621 = ((62587298922917329011715021451397859602737161547398191872162109269374224854794 : Nat) : Fp) := by
    rw [show (28356863910078205288614550619314017621 : Nat) = 14178431955039102644307275309657008810 * 2 + 1 from rfl, pow_add, pow_mul, h123, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h125 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 56713727820156410577229101238628035242 = ((107191021377031068639704768314789668771281152002338196860852604765517733332878 : Nat) : Fp) := by
    rw [show (56713727820156410577229101238628035242 : Nat) = 28356863910078205288614550619314017621 * 2 + 0 from rfl, pow_add, pow_mul, h124, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h126 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 113427455640312821154458202477256070485 = ((6869199659010212688756057649385147329507442878855152801775746338584334652139 : Nat) : Fp) := by
    rw [show (113427455640312821154458202477256070485 : Nat) = 56713727820156410577229101238628035242 * 2 + 1 from rfl, pow_add, pow_mul, h125, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h127 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 226854911280625642308916404954512140970 = ((54483357038393815160253239932889160087931558429354006815121714057513501894486 : Nat) : Fp) := by
    rw [show (226854911280625642308916404954512140970 : Nat) = 113427455640312821154458202477256070485 * 2 + 0 from rfl, pow_add, pow_mul, h126, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h128 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 453709822561251284617832809909024281941 = ((76135470293510877172165853965189548319641802926445514480851867867496932640338 : Nat) : Fp) := by
    rw [show (453709822561251284617832809909024281941 : Nat) = 226854911280625642308916404954512140970 * 2 + 1 from rfl, pow_add, pow_mul, h127, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h129 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 907419645122502569235665619818048563882 = ((76804524280316274113098701929627705678710553739382024913303811920332597960036 : Nat) : Fp) := by
    rw [show (907419645122502569235665619818048563882 : Nat) = 453709822561251284617832809909024281941 * 2 + 0 from rfl, pow_add, pow_mul, h128, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h130 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1814839290245005138471331239636097127765 = ((48888548795645040451031257011657771272477574788464354579023507125124810377456 : Nat) : Fp) := by
    rw [show (1814839290245005138471331239636097127765 : Nat) = 907419645122502569235665619818048563882 * 2 + 1 from rfl, pow_add, pow_mul, h129, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h131 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3629678580490010276942662479272194255530 = ((21087251873606971364007228793177358291454416192763879037053352805105664674838 : Nat) : Fp) := by
    rw [show (3629678580490010276942662479272194255530 : Nat) = 1814839290245005138471331239636097127765 * 2 + 0 from rfl, pow_add, pow_mul, h130, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h132 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 7259357160980020553885324958544388511061 = ((108799946428467352953229865712710472630564372748562283693298174856954643441031 : Nat) : Fp) := by
    rw [show (7259357160980020553885324958544388511061 : Nat) = 3629678580490010276942662479272194255530 * 2 + 1 from rfl, pow_add, pow_mul, h131, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h133 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 14518714321960041107770649917088777022122 = ((36393860264704856578973794199491090097449141794838427096791414865483009833431 : Nat) : Fp) := by
    rw [show (14518714321960041107770649917088777022122 : Nat) = 7259357160980020553885324958544388511061 * 2 + 0 from rfl, pow_add, pow_mul, h132, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h134 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 29037428643920082215541299834177554044245 = ((94838087216236713867395319138082336709752820789495290341135827833225169089212 : Nat) : Fp) := by
    rw [show (29037428643920082215541299834177554044245 : Nat) = 14518714321960041107770649917088777022122 * 2 + 1 from rfl, pow_add, pow_mul, h133, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h135 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 58074857287840164431082599668355108088490 = ((68736847097148343803659342534993881876485028603229304254988234166524422928177 : Nat) : Fp) := by
    rw [show (58074857287840164431082599668355108088490 : Nat) = 29037428643920082215541299834177554044245 * 2 + 0 from rfl, pow_add, pow_mul, h134, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h136 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 116149714575680328862165199336710216176981 = ((100773856967381927163459303459715767076958839031855812936746900428560407362101 : Nat) : Fp) := by
    rw [show (116149714575680328862165199336710216176981 : Nat) = 58074857287840164431082599668355108088490 * 2 + 1 from rfl, pow_add, pow_mul, h135, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h137 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 232299429151360657724330398673420432353962 = ((62799089563126392353426359649915826547394516371987351399318011977604567596754 : Nat) : Fp) := by
    rw [show (232299429151360657724330398673420432353962 : Nat) = 116149714575680328862165199336710216176981 * 2 + 0 from rfl, pow_add, pow_mul, h136, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h138 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 464598858302721315448660797346840864707925 = ((7057215481499360742801455009525622482791398742948541878878298260958613312746 : Nat) : Fp) := by
    rw [show (464598858302721315448660797346840864707925 : Nat) = 232299429151360657724330398673420432353962 * 2 + 1 from rfl, pow_add, pow_mul, h137, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h139 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 929197716605442630897321594693681729415850 = ((34618392853918106716507644447139930162063293309130816420099381908647796747863 : Nat) : Fp) := by
    rw [show (929197716605442630897321594693681729415850 : Nat) = 464598858302721315448660797346840864707925 * 2 + 0 from rfl, pow_add, pow_mul, h138, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h140 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1858395433210885261794643189387363458831701 = ((44924186429456017448807038963625547915636554810373259710990280953602289257912 : Nat) : Fp) := by
    rw [show (1858395433210885261794643189387363458831701 : Nat) = 929197716605442630897321594693681729415850 * 2 + 1 from rfl, pow_add, pow_mul, h139, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h141 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3716790866421770523589286378774726917663402 = ((70426463516621331026916903048894611182390395498774157590478963199492999525333 : Nat) : Fp) := by
    rw [show (3716790866421770523589286378774726917663402 : Nat) = 1858395433210885261794643189387363458831701 * 2 + 0 from rfl, pow_add, pow_mul, h140, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h142 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 7433581732843541047178572757549453835326805 = ((87632687556460508422906120876731553544825698377794533362218504364792996136592 : Nat) : Fp) := by
    rw [show (7433581732843541047178572757549453835326805 : Nat) = 3716790866421770523589286378774726917663402 * 2 + 1 from rfl, pow_add, pow_mul, h141, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h143 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 14867163465687082094357145515098907670653610 = ((16404779462004460048636370103417842325539313766650706669931643808380510933107 : Nat) : Fp) := by
    rw [show (14867163465687082094357145515098907670653610 : Nat) = 7433581732843541047178572757549453835326805 * 2 + 0 from rfl, pow_add, pow_mul, h142, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h144 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 29734326931374164188714291030197815341307221 = ((44449688001421166400665182045279162209317684191124799069696287408082569709109 : Nat) : Fp) := by
    rw [show (29734326931374164188714291030197815341307221 : Nat) = 14867163465687082094357145515098907670653610 * 2 + 1 from rfl, pow_add, pow_mul, h143, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h145 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 59468653862748328377428582060395630682614442 = ((30563714579994482523175988397361939302314261245030651243352978405731677720882 : Nat) : Fp) := by
    rw [show (59468653862748328377428582060395630682614442 : Nat) = 29734326931374164188714291030197815341307221 * 2 + 0 from rfl, pow_add, pow_mul, h144, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h146 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 118937307725496656754857164120791261365228885 = ((75360349469256181187301358598159711512667399865016000150115938490910374653833 : Nat) : Fp) := by
    rw [show (118937307725496656754857164120791261365228885 : Nat) = 59468653862748328377428582060395630682614442 * 2 + 1 from rfl, pow_add, pow_mul, h145, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h147 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 237874615450993313509714328241582522730457770 = ((113542226404550688622607577902572428149383434324370396278626143156017221481585 : Nat) : Fp) := by
    rw [show (237874615450993313509714328241582522730457770 : Nat) = 118937307725496656754857164120791261365228885 * 2 + 0 from rfl, pow_add, pow_mul, h146, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h148 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 475749230901986627019428656483165045460915541 = ((60899794547400275914951553979302161322968130509602768240112597659564617537714 : Nat) : Fp) := by
    rw [show (475749230901986627019428656483165045460915541 : Nat) = 237874615450993313509714328241582522730457770 * 2 + 1 from rfl, pow_add, pow_mul, h147, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h149 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 951498461803973254038857312966330090921831082 = ((66320495699608858931358487788748648061703517608123390770123355669319144791630 : Nat) : Fp) := by
    rw [show (951498461803973254038857312966330090921831082 : Nat) = 475749230901986627019428656483165045460915541 * 2 + 0 from rfl, pow_add, pow_mul, h148, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h150 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1902996923607946508077714625932660181843662165 = ((106231257018553234568654883066350600883554951188792100657813804760554775119489 : Nat) : Fp) := by
    rw [show (1902996923607946508077714625932660181843662165 : Nat) = 951498461803973254038857312966330090921831082 * 2 + 1 from rfl, pow_add, pow_mul, h149, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h151 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3805993847215893016155429251865320363687324330 = ((4713518186954206388714244490935135103992822974838680677135137950968302479074 : Nat) : Fp) := by
    rw [show (3805993847215893016155429251865320363687324330 : Nat) = 1902996923607946508077714625932660181843662165 * 2 + 0 from rfl, pow_add, pow_mul, h150, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h152 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 7611987694431786032310858503730640727374648661 = ((84612945976856190118943183147997415976083868220645026458718256564902600997576 : Nat) : Fp) := by
    rw [show (7611987694431786032310858503730640727374648661 : Nat) = 3805993847215893016155429251865320363687324330 * 2 + 1 from rfl, pow_add, pow_mul, h151, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h153 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 15223975388863572064621717007461281454749297322 = ((115109932429464443046148764948985069703061418747623022900891792616113993515916 : Nat) : Fp) := by
    rw [show (15223975388863572064621717007461281454749297322 : Nat) = 7611987694431786032310858503730640727374648661 * 2 + 0 from rfl, pow_add, pow_mul, h152, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h154 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 30447950777727144129243434014922562909498594645 = ((44928425866289567449892298596779646866085886992175347479460095209790047244314 : Nat) : Fp) := by
    rw [show (30447950777727144129243434014922562909498594645 : Nat) = 15223975388863572064621717007461281454749297322 * 2 + 1 from rfl, pow_add, pow_mul, h153, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h155 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 60895901555454288258486868029845125818997189290 = ((18076938912679138970022450901967808010661276639992019336902850101581481720482 : Nat) : Fp) := by
    rw [show (60895901555454288258486868029845125818997189290 : Nat) = 30447950777727144129243434014922562909498594645 * 2 + 0 from rfl, pow_add, pow_mul, h154, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h156 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 121791803110908576516973736059690251637994378581 = ((32564882423292773219050785580368991358436411822357218972274933226105234033930 : Nat) : Fp) := by
    rw [show (121791803110908576516973736059690251637994378581 : Nat) = 60895901555454288258486868029845125818997189290 * 2 + 1 from rfl, pow_add, pow_mul, h155, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h157 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 243583606221817153033947472119380503275988757162 = ((32552367010794342621130455638503334697097512701776238637477919219310317942797 : Nat) : Fp) := by
    rw [show (243583606221817153033947472119380503275988757162 : Nat) = 121791803110908576516973736059690251637994378581 * 2 + 0 from rfl, pow_add, pow_mul, h156, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h158 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 487167212443634306067894944238761006551977514325 = ((102929209122444587827777699026944410683899678022352825493067503714745504057159 : Nat) : Fp) := by
    rw [show (487167212443634306067894944238761006551977514325 : Nat) = 243583606221817153033947472119380503275988757162 * 2 + 1 from rfl, pow_add, pow_mul, h157, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h159 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 974334424887268612135789888477522013103955028650 = ((86526498128133317626630141702813837074367111932637409868187941854288427591568 : Nat) : Fp) := by
    rw [show (974334424887268612135789888477522013103955028650 : Nat) = 487167212443634306067894944238761006551977514325 * 2 + 0 from rfl, pow_add, pow_mul, h158, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h160 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1948668849774537224271579776955044026207910057301 = ((88361233885819673367588753378636896569249530588595265310110137596440966353511 : Nat) : Fp) := by
    rw [show (1948668849774537224271579776955044026207910057301 : Nat) = 974334424887268612135789888477522013103955028650 * 2 + 1 from rfl, pow_add, pow_mul, h159, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h161 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3897337699549074448543159553910088052415820114602 = ((97295057363833635958625727837300621710348386114506051145619388231245061104307 : Nat) : Fp) := by
    rw [show (3897337699549074448543159553910088052415820114602 : Nat) = 1948668849774537224271579776955044026207910057301 * 2 + 0 from rfl, pow_add, pow_mul, h160, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h162 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 7794675399098148897086319107820176104831640229205 = ((36663078590024217204418750652753931757818634217088178956414007872110377736052 : Nat) : Fp) := by
    rw [show (7794675399098148897086319107820176104831640229205 : Nat) = 3897337699549074448543159553910088052415820114602 * 2 + 1 from rfl, pow_add, pow_mul, h161, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h163 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 15589350798196297794172638215640352209663280458410 = ((31202990417790643235432813288641803388915616814742264563088358317007829710066 : Nat) : Fp) := by
    rw [show (15589350798196297794172638215640352209663280458410 : Nat) = 7794675399098148897086319107820176104831640229205 * 2 + 0 from rfl, pow_add, pow_mul, h162, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h164 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 31178701596392595588345276431280704419326560916821 = ((105444524707405465121336077948537574699913001511158514634884314399116410936387 : Nat) : Fp) := by
    rw [show (31178701596392595588345276431280704419326560916821 : Nat) = 15589350798196297794172638215640352209663280458410 * 2 + 1 from rfl, pow_add, pow_mul, h163, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h165 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 62357403192785191176690552862561408838653121833642 = ((11884417450457523770287002322943211174420363265326718726939123521017453812754 : Nat) : Fp) := by
    rw [show (62357403192785191176690552862561408838653121833642 : Nat) = 31178701596392595588345276431280704419326560916821 * 2 + 0 from rfl, pow_add, pow_mul, h164, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h166 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 124714806385570382353381105725122817677306243667285 = ((100148799449159930653291217019635587192652592626456786484600231356308420076820 : Nat) : Fp) := by
    rw [show (124714806385570382353381105725122817677306243667285 : Nat) = 62357403192785191176690552862561408838653121833642 * 2 + 1 from rfl, pow_add, pow_mul, h165, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h167 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 249429612771140764706762211450245635354612487334570 = ((100556213281901405356619926930785698037693303774351613818917765167590532018720 : Nat) : Fp) := by
    rw [show (249429612771140764706762211450245635354612487334570 : Nat) = 124714806385570382353381105725122817677306243667285 * 2 + 0 from rfl, pow_add, pow_mul, h166, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h168 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 498859225542281529413524422900491270709224974669141 = ((84670543276892736877644224180034259415730239159161747858160120373050077725398 : Nat) : Fp) := by
    rw [show (498859225542281529413524422900491270709224974669141 : Nat) = 249429612771140764706762211450245635354612487334570 * 2 + 1 from rfl, pow_add, pow_mul, h167, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h169 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 997718451084563058827048845800982541418449949338282 = ((12063297397266672965241161667724755939078649295629608397460352714230688858640 : Nat) : Fp) := by
    rw [show (997718451084563058827048845800982541418449949338282 : Nat) = 498859225542281529413524422900491270709224974669141 * 2 + 0 from rfl, pow_add, pow_mul, h168, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h170 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1995436902169126117654097691601965082836899898676565 = ((108604885799337313853841518672026076771001180710430763455545159680535687891409 : Nat) : Fp) := by
    rw [show (1995436902169126117654097691601965082836899898676565 : Nat) = 997718451084563058827048845800982541418449949338282 * 2 + 1 from rfl, pow_add, pow_mul, h169, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h171 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 3990873804338252235308195383203930165673799797353130 = ((42639796339947200859994826751723476010210938070819166578039597467986569278106 : Nat) : Fp) := by
    rw [show (3990873804338252235308195383203930165673799797353130 : Nat) = 1995436902169126117654097691601965082836899898676565 * 2 + 0 from rfl, pow_add, pow_mul, h170, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h172 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 7981747608676504470616390766407860331347599594706261 = ((49534283133873617341354642197833456846602332034498618911393547561416892583522 : Nat) : Fp) := by
    rw [show (7981747608676504470616390766407860331347599594706261 : Nat) = 3990873804338252235308195383203930165673799797353130 * 2 + 1 from rfl, pow_add, pow_mul, h171, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h173 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 15963495217353008941232781532815720662695199189412522 = ((110046373041040105685241540769040406061660660669158436787314938832525932764838 : Nat) : Fp) := by
    rw [show (15963495217353008941232781532815720662695199189412522 : Nat) = 7981747608676504470616390766407860331347599594706261 * 2 + 0 from rfl, pow_add, pow_mul, h172, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h174 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 31926990434706017882465563065631441325390398378825045 = ((98129362582552938839486619212323042547544460398965400087095304384229373757495 : Nat) : Fp) := by
    rw [show (31926990434706017882465563065631441325390398378825045 : Nat) = 15963495217353008941232781532815720662695199189412522 * 2 + 1 from rfl, pow_add, pow_mul, h173, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h175 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 63853980869412035764931126131262882650780796757650090 = ((66127419070458723933494103035893381332902000753136946168216864463193008412678 : Nat) : Fp) := by
    rw [show (63853980869412035764931126131262882650780796757650090 : Nat) = 31926990434706017882465563065631441325390398378825045 * 2 + 0 from rfl, pow_add, pow_mul, h174, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h176 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 127707961738824071529862252262525765301561593515300181 = ((65130340515658333760836103208536111564265659375731864415681736231222325362609 : Nat) : Fp) := by
    rw [show (127707961738824071529862252262525765301561593515300181 : Nat) = 63853980869412035764931126131262882650780796757650090 * 2 + 1 from rfl, pow_add, pow_mul, h175, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h177 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 255415923477648143059724504525051530603123187030600362 = ((87280494561911244935264608446634960929635147117022267521373405193578625129062 : Nat) : Fp) := by
    rw [show (255415923477648143059724504525051530603123187030600362 : Nat) = 127707961738824071529862252262525765301561593515300181 * 2 + 0 from rfl, pow_add, pow_mul, h176, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h178 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 510831846955296286119449009050103061206246374061200725 = ((55040005587495510643040373153236710054936303898362800615361167187449839471082 : Nat) : Fp) := by
    rw [show (510831846955296286119449009050103061206246374061200725 : Nat) = 255415923477648143059724504525051530603123187030600362 * 2 + 1 from rfl, pow_add, pow_mul, h177, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h179 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1021663693910592572238898018100206122412492748122401450 = ((84006688438946083716829264011931749034497470460454721854088340049671270108866 : Nat) : Fp) := by
    rw [show (1021663693910592572238898018100206122412492748122401450 : Nat) = 510831846955296286119449009050103061206246374061200725 * 2 + 0 from rfl, pow_add, pow_mul, h178, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h180 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2043327387821185144477796036200412244824985496244802901 = ((81331280572657032068972283043588092110319645295202103181809423810210406953622 : Nat) : Fp) := by
    rw [show (2043327387821185144477796036200412244824985496244802901 : Nat) = 1021663693910592572238898018100206122412492748122401450 * 2 + 1 from rfl, pow_add, pow_mul, h179, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h181 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 4086654775642370288955592072400824489649970992489605802 = ((60366262703844161198300037241384471858893526474605100850588313584662496862368 : Nat) : Fp) := by
    rw [show (4086654775642370288955592072400824489649970992489605802 : Nat) = 2043327387821185144477796036200412244824985496244802901 * 2 + 0 from rfl, pow_add, pow_mul, h180, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h182 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 8173309551284740577911184144801648979299941984979211605 = ((85555566816181871814206736529093600005372908877319231312945560608701842681217 : Nat) : Fp) := by
    rw [show (8173309551284740577911184144801648979299941984979211605 : Nat) = 4086654775642370288955592072400824489649970992489605802 * 2 + 1 from rfl, pow_add, pow_mul, h181, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h183 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 16346619102569481155822368289603297958599883969958423210 = ((97442264923044366100228621716191438771295332692678317247966910575260372432133 : Nat) : Fp) := by
    rw [show (16346619102569481155822368289603297958599883969958423210 : Nat) = 8173309551284740577911184144801648979299941984979211605 * 2 + 0 from rfl, pow_add, pow_mul, h182, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h184 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 32693238205138962311644736579206595917199767939916846421 = ((7545245492087383711941544220651356235233540515459593688798843069394965352717 : Nat) : Fp) := by
    rw [show (32693238205138962311644736579206595917199767939916846421 : Nat) = 16346619102569481155822368289603297958599883969958423210 * 2 + 1 from rfl, pow_add, pow_mul, h183, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h185 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 65386476410277924623289473158413191834399535879833692842 = ((50551371773477419817527402587000496480142510001407602590144314071685715625691 : Nat) : Fp) := by
    rw [show (65386476410277924623289473158413191834399535879833692842 : Nat) = 32693238205138962311644736579206595917199767939916846421 * 2 + 0 from rfl, pow_add, pow_mul, h184, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h186 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 130772952820555849246578946316826383668799071759667385685 = ((81227726352914418543316156698155303325868822050589738238485058660348011846574 : Nat) : Fp) := by
    rw [show (130772952820555849246578946316826383668799071759667385685 : Nat) = 65386476410277924623289473158413191834399535879833692842 * 2 + 1 from rfl, pow_add, pow_mul, h185, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h187 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 261545905641111698493157892633652767337598143519334771370 = ((24632732923219529134154976588509848579822841936798531804867943126285647754008 : Nat) : Fp) := by
    rw [show (261545905641111698493157892633652767337598143519334771370 : Nat) = 130772952820555849246578946316826383668799071759667385685 * 2 + 0 from rfl, pow_add, pow_mul, h186, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h188 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 523091811282223396986315785267305534675196287038669542741 = ((81936307483096720214623910993074046519837873897449712522251708310252049337959 : Nat) : Fp) := by
    rw [show (523091811282223396986315785267305534675196287038669542741 : Nat) = 261545905641111698493157892633652767337598143519334771370 * 2 + 1 from rfl, pow_add, pow_mul, h187, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h189 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1046183622564446793972631570534611069350392574077339085482 = ((96932837235087638730128035762894017843515115406816208020551824175746664223157 : Nat) : Fp) := by
    rw [show (1046183622564446793972631570534611069350392574077339085482 : Nat) = 523091811282223396986315785267305534675196287038669542741 * 2 + 0 from rfl, pow_add, pow_mul, h188, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h190 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2092367245128893587945263141069222138700785148154678170965 = ((16491529010479469898461586310368126639953175505908525949875657922098520631396 : Nat) : Fp) := by
    rw [show (2092367245128893587945263141069222138700785148154678170965 : Nat) = 1046183622564446793972631570534611069350392574077339085482 * 2 + 1 from rfl, pow_add, pow_mul, h189, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h191 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 4184734490257787175890526282138444277401570296309356341930 = ((81138277857917790009130749792060046992338312805118569845547311026363257725179 : Nat) : Fp) := by
    rw [show (4184734490257787175890526282138444277401570296309356341930 : Nat) = 2092367245128893587945263141069222138700785148154678170965 * 2 + 0 from rfl, pow_add, pow_mul, h190, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h192 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 8369468980515574351781052564276888554803140592618712683861 = ((44095710361525749177769421922611999237708155871807900305397634878608235975731 : Nat) : Fp) := by
    rw [show (8369468980515574351781052564276888554803140592618712683861 : Nat) = 4184734490257787175890526282138444277401570296309356341930 * 2 + 1 from rfl, pow_add, pow_mul, h191, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h193 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 16738937961031148703562105128553777109606281185237425367722 = ((66780749579750956991657381445018314603354909259725027036937898207328337789174 : Nat) : Fp) := by
    rw [show (16738937961031148703562105128553777109606281185237425367722 : Nat) = 8369468980515574351781052564276888554803140592618712683861 * 2 + 0 from rfl, pow_add, pow_mul, h192, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h194 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 33477875922062297407124210257107554219212562370474850735445 = ((50563902709330004076907815045033997930720086294604002539026034808765292383630 : Nat) : Fp) := by
    rw [show (33477875922062297407124210257107554219212562370474850735445 : Nat) = 16738937961031148703562105128553777109606281185237425367722 * 2 + 1 from rfl, pow_add, pow_mul, h193, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h195 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 66955751844124594814248420514215108438425124740949701470890 = ((14957638267340832524584291279090351014419402205683968363206225868240439900333 : Nat) : Fp) := by
    rw [show (66955751844124594814248420514215108438425124740949701470890 : Nat) = 33477875922062297407124210257107554219212562370474850735445 * 2 + 0 from rfl, pow_add, pow_mul, h194, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h196 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 133911503688249189628496841028430216876850249481899402941781 = ((77605081090370714447325538934482125977762222292783202406836507662492662052695 : Nat) : Fp) := by
    rw [show (133911503688249189628496841028430216876850249481899402941781 : Nat) = 66955751844124594814248420514215108438425124740949701470890 * 2 + 1 from rfl, pow_add, pow_mul, h195, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h197 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 267823007376498379256993682056860433753700498963798805883562 = ((71558377608622861846853183637022701189597744193635015922221660589987339541253 : Nat) : Fp) := by
    rw [show (267823007376498379256993682056860433753700498963798805883562 : Nat) = 133911503688249189628496841028430216876850249481899402941781 * 2 + 0 from rfl, pow_add, pow_mul, h196, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h198 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 535646014752996758513987364113720867507400997927597611767125 = ((26562340324080305406582353486340154202052485146169211785405477139222043470231 : Nat) : Fp) := by
    rw [show (535646014752996758513987364113720867507400997927597611767125 : Nat) = 267823007376498379256993682056860433753700498963798805883562 * 2 + 1 from rfl, pow_add, pow_mul, h197, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h199 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1071292029505993517027974728227441735014801995855195223534250 = ((32398553090938844410539515942181354799069850286953113461965676316635780300181 : Nat) : Fp) := by
    rw [show (1071292029505993517027974728227441735014801995855195223534250 : Nat) = 535646014752996758513987364113720867507400997927597611767125 * 2 + 0 from rfl, pow_add, pow_mul, h198, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h200 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2142584059011987034055949456454883470029603991710390447068501 = ((10354059515440905839921568960835405153679408473881474466608563083939355987315 : Nat) : Fp) := by
    rw [show (2142584059011987034055949456454883470029603991710390447068501 : Nat) = 1071292029505993517027974728227441735014801995855195223534250 * 2 + 1 from rfl, pow_add, pow_mul, h199, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h201 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 4285168118023974068111898912909766940059207983420780894137002 = ((27290498843891043091898394866958579276463611983721779323270385999825884953623 : Nat) : Fp) := by
    rw [show (4285168118023974068111898912909766940059207983420780894137002 : Nat) = 2142584059011987034055949456454883470029603991710390447068501 * 2 + 0 from rfl, pow_add, pow_mul, h200, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h202 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 8570336236047948136223797825819533880118415966841561788274005 = ((76738304037029016215830559201082745698579772019905334074256324742196563626309 : Nat) : Fp) := by
    rw [show (8570336236047948136223797825819533880118415966841561788274005 : Nat) = 4285168118023974068111898912909766940059207983420780894137002 * 2 + 1 from rfl, pow_add, pow_mul, h201, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h203 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 17140672472095896272447595651639067760236831933683123576548010 = ((62720256307150072992340190508170823678542083920663867449474328766212241782989 : Nat) : Fp) := by
    rw [show (17140672472095896272447595651639067760236831933683123576548010 : Nat) = 8570336236047948136223797825819533880118415966841561788274005 * 2 + 0 from rfl, pow_add, pow_mul, h202, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h204 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 34281344944191792544895191303278135520473663867366247153096021 = ((34067231008761597245431691133290430602022458767755857416883645197403256712690 : Nat) : Fp) := by
    rw [show (34281344944191792544895191303278135520473663867366247153096021 : Nat) = 17140672472095896272447595651639067760236831933683123576548010 * 2 + 1 from rfl, pow_add, pow_mul, h203, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h205 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 68562689888383585089790382606556271040947327734732494306192042 = ((55742143337033258325325824284345113329299925525974415391970522722962117690679 : Nat) : Fp) := by
    rw [show (68562689888383585089790382606556271040947327734732494306192042 : Nat) = 34281344944191792544895191303278135520473663867366247153096021 * 2 + 0 from rfl, pow_add, pow_mul, h204, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h206 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 137125379776767170179580765213112542081894655469464988612384085 = ((2491073597398498883933974497968121351266788702932384893726738736377813043527 : Nat) : Fp) := by
    rw [show (137125379776767170179580765213112542081894655469464988612384085 : Nat) = 68562689888383585089790382606556271040947327734732494306192042 * 2 + 1 from rfl, pow_add, pow_mul, h205, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h207 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 274250759553534340359161530426225084163789310938929977224768170 = ((106288369319057783908781584461272290922343276320876160071354438992126607988924 : Nat) : Fp) := by
    rw [show (274250759553534340359161530426225084163789310938929977224768170 : Nat) = 137125379776767170179580765213112542081894655469464988612384085 * 2 + 0 from rfl, pow_add, pow_mul, h206, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h208 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 548501519107068680718323060852450168327578621877859954449536341 = ((103850233365223076479532141708173946544957758827039214516269064452153113753154 : Nat) : Fp) := by
    rw [show (548501519107068680718323060852450168327578621877859954449536341 : Nat) = 274250759553534340359161530426225084163789310938929977224768170 * 2 + 1 from rfl, pow_add, pow_mul, h207, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h209 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1097003038214137361436646121704900336655157243755719908899072682 = ((97444625851781361183753331129117330505570250373951668064078330551041960702573 : Nat) : Fp) := by
    rw [show (1097003038214137361436646121704900336655157243755719908899072682 : Nat) = 548501519107068680718323060852450168327578621877859954449536341 * 2 + 0 from rfl, pow_add, pow_mul, h208, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h210 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2194006076428274722873292243409800673310314487511439817798145365 = ((17153020943936058073683628034762256264159671452039990182202940204161733970816 : Nat) : Fp) := by
    rw [show (2194006076428274722873292243409800673310314487511439817798145365 : Nat) = 1097003038214137361436646121704900336655157243755719908899072682 * 2 + 1 from rfl, pow_add, pow_mul, h209, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h211 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 4388012152856549445746584486819601346620628975022879635596290730 = ((113956565367746925387003256365315248327978958763793663824244136512433964947678 : Nat) : Fp) := by
    rw [show (4388012152856549445746584486819601346620628975022879635596290730 : Nat) = 2194006076428274722873292243409800673310314487511439817798145365 * 2 + 0 from rfl, pow_add, pow_mul, h210, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h212 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 8776024305713098891493168973639202693241257950045759271192581461 = ((36065346467493113423045924795170233349856352756275763379035040758065414244167 : Nat) : Fp) := by
    rw [show (8776024305713098891493168973639202693241257950045759271192581461 : Nat) = 4388012152856549445746584486819601346620628975022879635596290730 * 2 + 1 from rfl, pow_add, pow_mul, h211, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h213 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 17552048611426197782986337947278405386482515900091518542385162922 = ((72178040321360069057126347549882656397681138120123153523239299979955744446302 : Nat) : Fp) := by
    rw [show (17552048611426197782986337947278405386482515900091518542385162922 : Nat) = 8776024305713098891493168973639202693241257950045759271192581461 * 2 + 0 from rfl, pow_add, pow_mul, h212, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h214 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 35104097222852395565972675894556810772965031800183037084770325845 = ((41408224617457028616706622671878041268309234300227608941436594441781530824026 : Nat) : Fp) := by
    rw [show (35104097222852395565972675894556810772965031800183037084770325845 : Nat) = 17552048611426197782986337947278405386482515900091518542385162922 * 2 + 1 from rfl, pow_add, pow_mul, h213, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h215 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 70208194445704791131945351789113621545930063600366074169540651690 = ((107733786724976900454515759094762723494403940245205900852953293741293467002063 : Nat) : Fp) := by
    rw [show (70208194445704791131945351789113621545930063600366074169540651690 : Nat) = 35104097222852395565972675894556810772965031800183037084770325845 * 2 + 0 from rfl, pow_add, pow_mul, h214, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h216 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 140416388891409582263890703578227243091860127200732148339081303381 = ((45494917462585760168971731364791984456863013872906240519324515094071483704980 : Nat) : Fp) := by
    rw [show (140416388891409582263890703578227243091860127200732148339081303381 : Nat) = 70208194445704791131945351789113621545930063600366074169540651690 * 2 + 1 from rfl, pow_add, pow_mul, h215, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h217 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 280832777782819164527781407156454486183720254401464296678162606762 = ((25218770006344711906654714933791456087072877227418337872741717452783655028353 : Nat) : Fp) := by
    rw [show (280832777782819164527781407156454486183720254401464296678162606762 : Nat) = 140416388891409582263890703578227243091860127200732148339081303381 * 2 + 0 from rfl, pow_add, pow_mul, h216, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h218 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 561665555565638329055562814312908972367440508802928593356325213525 = ((4276705941037597481296148467121751650144311780671902386572476181482025824069 : Nat) : Fp) := by
    rw [show (561665555565638329055562814312908972367440508802928593356325213525 : Nat) = 280832777782819164527781407156454486183720254401464296678162606762 * 2 + 1 from rfl, pow_add, pow_mul, h217, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h219 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1123331111131276658111125628625817944734881017605857186712650427050 = ((65873599361807677953706524750899848350300395192192789547450267063499509425829 : Nat) : Fp) := by
    rw [show (1123331111131276658111125628625817944734881017605857186712650427050 : Nat) = 561665555565638329055562814312908972367440508802928593356325213525 * 2 + 0 from rfl, pow_add, pow_mul, h218, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h220 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2246662222262553316222251257251635889469762035211714373425300854101 = ((19738156028150097466206502523269903229927739095308312385281060833504397119307 : Nat) : Fp) := by
    rw [show (2246662222262553316222251257251635889469762035211714373425300854101 : Nat) = 1123331111131276658111125628625817944734881017605857186712650427050 * 2 + 1 from rfl, pow_add, pow_mul, h219, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h221 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 4493324444525106632444502514503271778939524070423428746850601708202 = ((51682805713523334951665757530306101513439611805278395303960343807024771010579 : Nat) : Fp) := by
    rw [show (4493324444525106632444502514503271778939524070423428746850601708202 : Nat) = 2246662222262553316222251257251635889469762035211714373425300854101 * 2 + 0 from rfl, pow_add, pow_mul, h220, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h222 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 8986648889050213264889005029006543557879048140846857493701203416404 = ((5301293233194660667164003282273788026743876831882006050292227044248396651979 : Nat) : Fp) := by
    rw [show (8986648889050213264889005029006543557879048140846857493701203416404 : Nat) = 4493324444525106632444502514503271778939524070423428746850601708202 * 2 + 0 from rfl, pow_add, pow_mul, h221, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h223 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 17973297778100426529778010058013087115758096281693714987402406832809 = ((56620154816527963112708977431643077712931259201076799323287932296424568585800 : Nat) : Fp) := by
    rw [show (17973297778100426529778010058013087115758096281693714987402406832809 : Nat) = 8986648889050213264889005029006543557879048140846857493701203416404 * 2 + 1 from rfl, pow_add, pow_mul, h222, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h224 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 35946595556200853059556020116026174231516192563387429974804813665619 = ((111081889463643415724240330942503385925118077069169858770075827346725462612542 : Nat) : Fp) := by
    rw [show (35946595556200853059556020116026174231516192563387429974804813665619 : Nat) = 17973297778100426529778010058013087115758096281693714987402406832809 * 2 + 1 from rfl, pow_add, pow_mul, h223, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h225 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 71893191112401706119112040232052348463032385126774859949609627331239 = ((93210606584930179328877266166804247976730264873479709798036365055839032247348 : Nat) : Fp) := by
    rw [show (71893191112401706119112040232052348463032385126774859949609627331239 : Nat) = 35946595556200853059556020116026174231516192563387429974804813665619 * 2 + 1 from rfl, pow_add, pow_mul, h224, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h226 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 143786382224803412238224080464104696926064770253549719899219254662479 = ((82204949332478849860622221723132028099118544183175880466585687737217096905441 : Nat) : Fp) := by
    rw [show (143786382224803412238224080464104696926064770253549719899219254662479 : Nat) = 71893191112401706119112040232052348463032385126774859949609627331239 * 2 + 1 from rfl, pow_add, pow_mul, h225, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h227 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 287572764449606824476448160928209393852129540507099439798438509324959 = ((25143339960338629168068068292193125033883758918712054259943725014154214625149 : Nat) : Fp) := by
    rw [show (287572764449606824476448160928209393852129540507099439798438509324959 : Nat) = 143786382224803412238224080464104696926064770253549719899219254662479 * 2 + 1 from rfl, pow_add, pow_mul, h226, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h228 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 575145528899213648952896321856418787704259081014198879596877018649919 = ((79521888744121243883404262221730029241357122683792595861203663151345784036044 : Nat) : Fp) := by
    rw [show (575145528899213648952896321856418787704259081014198879596877018649919 : Nat) = 287572764449606824476448160928209393852129540507099439798438509324959 * 2 + 1 from rfl, pow_add, pow_mul, h227, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h229 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1150291057798427297905792643712837575408518162028397759193754037299839 = ((111424544175995719012518708408817842958485409881550092234953820352960653974850 : Nat) : Fp) := by
    rw [show (1150291057798427297905792643712837575408518162028397759193754037299839 : Nat) = 575145528899213648952896321856418787704259081014198879596877018649919 * 2 + 1 from rfl, pow_add, pow_mul, h228, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h230 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2300582115596854595811585287425675150817036324056795518387508074599679 = ((72144455311319705231420089336300084740454427624088597413741977718507831769739 : Nat) : Fp) := by
    rw [show (2300582115596854595811585287425675150817036324056795518387508074599679 : Nat) = 1150291057798427297905792643712837575408518162028397759193754037299839 * 2 + 1 from rfl, pow_add, pow_mul, h229, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h231 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 4601164231193709191623170574851350301634072648113591036775016149199359 = ((10808956845271040667836185201731597551551983299110812397208428059068631629278 : Nat) : Fp) := by
    rw [show (4601164231193709191623170574851350301634072648113591036775016149199359 : Nat) = 2300582115596854595811585287425675150817036324056795518387508074599679 * 2 + 1 from rfl, pow_add, pow_mul, h230, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h232 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 9202328462387418383246341149702700603268145296227182073550032298398719 = ((26481203721056074394063498689472630328515090116819380919648344385012949523818 : Nat) : Fp) := by
    rw [show (9202328462387418383246341149702700603268145296227182073550032298398719 : Nat) = 4601164231193709191623170574851350301634072648113591036775016149199359 * 2 + 1 from rfl, pow_add, pow_mul, h231, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h233 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 18404656924774836766492682299405401206536290592454364147100064596797439 = ((81664150152220180393627507703102520126812031821565846450140317769343622584859 : Nat) : Fp) := by
    rw [show (18404656924774836766492682299405401206536290592454364147100064596797439 : Nat) = 9202328462387418383246341149702700603268145296227182073550032298398719 * 2 + 1 from rfl, pow_add, pow_mul, h232, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h234 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 36809313849549673532985364598810802413072581184908728294200129193594879 = ((111263724153329290141562469373188531558916305239311825383115353091992263313099 : Nat) : Fp) := by
    rw [show (36809313849549673532985364598810802413072581184908728294200129193594879 : Nat) = 18404656924774836766492682299405401206536290592454364147100064596797439 * 2 + 1 from rfl, pow_add, pow_mul, h233, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h235 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 73618627699099347065970729197621604826145162369817456588400258387189759 = ((35873123886532800611856120051578523000338817844083698895947072954027517860073 : Nat) : Fp) := by
    rw [show (73618627699099347065970729197621604826145162369817456588400258387189759 : Nat) = 36809313849549673532985364598810802413072581184908728294200129193594879 * 2 + 1 from rfl, pow_add, pow_mul, h234, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h236 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 147237255398198694131941458395243209652290324739634913176800516774379519 = ((17615749632424539050245731220920988209775161980797413840147889463540940480199 : Nat) : Fp) := by
    rw [show (147237255398198694131941458395243209652290324739634913176800516774379519 : Nat) = 73618627699099347065970729197621604826145162369817456588400258387189759 * 2 + 1 from rfl, pow_add, pow_mul, h235, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h237 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 294474510796397388263882916790486419304580649479269826353601033548759039 = ((2642804854438212590683254389317805677131980739664488289654773621595044696475 : Nat) : Fp) := by
    rw [show (294474510796397388263882916790486419304580649479269826353601033548759039 : Nat) = 147237255398198694131941458395243209652290324739634913176800516774379519 * 2 + 1 from rfl, pow_add, pow_mul, h236, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h238 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 588949021592794776527765833580972838609161298958539652707202067097518079 = ((108712249935760612717825935177801978183829407230252885080354643215088985814608 : Nat) : Fp) := by
    rw [show (588949021592794776527765833580972838609161298958539652707202067097518079 : Nat) = 294474510796397388263882916790486419304580649479269826353601033548759039 * 2 + 1 from rfl, pow_add, pow_mul, h237, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h239 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1177898043185589553055531667161945677218322597917079305414404134195036159 = ((61547749146004792929610850923191947556819905493331265236297821891210712137617 : Nat) : Fp) := by
    rw [show (1177898043185589553055531667161945677218322597917079305414404134195036159 : Nat) = 588949021592794776527765833580972838609161298958539652707202067097518079 * 2 + 1 from rfl, pow_add, pow_mul, h238, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h240 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2355796086371179106111063334323891354436645195834158610828808268390072319 = ((10981936276098837399040684762719329570410877576837705508122617827311680536810 : Nat) : Fp) := by
    rw [show (2355796086371179106111063334323891354436645195834158610828808268390072319 : Nat) = 1177898043185589553055531667161945677218322597917079305414404134195036159 * 2 + 1 from rfl, pow_add, pow_mul, h239, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h241 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 4711592172742358212222126668647782708873290391668317221657616536780144639 = ((81683499704637554097087984612249985357004481383968812783332901713366524561714 : Nat) : Fp) := by
    rw [show (4711592172742358212222126668647782708873290391668317221657616536780144639 : Nat) = 2355796086371179106111063334323891354436645195834158610828808268390072319 * 2 + 1 from rfl, pow_add, pow_mul, h240, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h242 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 9423184345484716424444253337295565417746580783336634443315233073560289279 = ((26194615348824015200460093506677566321548545767707685287865662493167805925056 : Nat) : Fp) := by
    rw [show (9423184345484716424444253337295565417746580783336634443315233073560289279 : Nat) = 4711592172742358212222126668647782708873290391668317221657616536780144639 * 2 + 1 from rfl, pow_add, pow_mul, h241, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h243 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 18846368690969432848888506674591130835493161566673268886630466147120578559 = ((10132886880626546059808416701832163699497684339937323924000525318334255834728 : Nat) : Fp) := by
    rw [show (18846368690969432848888506674591130835493161566673268886630466147120578559 : Nat) = 9423184345484716424444253337295565417746580783336634443315233073560289279 * 2 + 1 from rfl, pow_add, pow_mul, h242, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h244 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 37692737381938865697777013349182261670986323133346537773260932294241157119 = ((96145228036791272347287591001595652681705751830372679236349976095125901623452 : Nat) : Fp) := by
    rw [show (37692737381938865697777013349182261670986323133346537773260932294241157119 : Nat) = 18846368690969432848888506674591130835493161566673268886630466147120578559 * 2 + 1 from rfl, pow_add, pow_mul, h243, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h245 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 75385474763877731395554026698364523341972646266693075546521864588482314239 = ((41782768751604672819376458854884897694342149918888059375266245379808888448893 : Nat) : Fp) := by
    rw [show (75385474763877731395554026698364523341972646266693075546521864588482314239 : Nat) = 37692737381938865697777013349182261670986323133346537773260932294241157119 * 2 + 1 from rfl, pow_add, pow_mul, h244, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h246 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 150770949527755462791108053396729046683945292533386151093043729176964628478 = ((48182855768544207673659395879916164314193685121842011314843417349281473232689 : Nat) : Fp) := by
    rw [show (150770949527755462791108053396729046683945292533386151093043729176964628478 : Nat) = 75385474763877731395554026698364523341972646266693075546521864588482314239 * 2 + 0 from rfl, pow_add, pow_mul, h245, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h247 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 301541899055510925582216106793458093367890585066772302186087458353929256957 = ((113914995989222913384846916963315931267312877007247552587612980423938598643668 : Nat) : Fp) := by
    rw [show (301541899055510925582216106793458093367890585066772302186087458353929256957 : Nat) = 150770949527755462791108053396729046683945292533386151093043729176964628478 * 2 + 1 from rfl, pow_add, pow_mul, h246, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h248 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 603083798111021851164432213586916186735781170133544604372174916707858513914 = ((16917694604137855099959345955774822495829732572303578119586360570209079987762 : Nat) : Fp) := by
    rw [show (603083798111021851164432213586916186735781170133544604372174916707858513914 : Nat) = 301541899055510925582216106793458093367890585066772302186087458353929256957 * 2 + 0 from rfl, pow_add, pow_mul, h247, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h249 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 1206167596222043702328864427173832373471562340267089208744349833415717027829 = ((5275473803500525352526026164633111500304804289437806846072862508717690556340 : Nat) : Fp) := by
    rw [show (1206167596222043702328864427173832373471562340267089208744349833415717027829 : Nat) = 603083798111021851164432213586916186735781170133544604372174916707858513914 * 2 + 1 from rfl, pow_add, pow_mul, h248, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h250 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 2412335192444087404657728854347664746943124680534178417488699666831434055659 = ((47033123427715144957970898848337074550213844492785242091248698844584856999432 : Nat) : Fp) := by
    rw [show (2412335192444087404657728854347664746943124680534178417488699666831434055659 : Nat) = 1206167596222043702328864427173832373471562340267089208744349833415717027829 * 2 + 1 from rfl, pow_add, pow_mul, h249, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h251 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 4824670384888174809315457708695329493886249361068356834977399333662868111319 = ((87217155786056462017332245134470873361821475905372260434560935159578659505550 : Nat) : Fp) := by
    rw [show (4824670384888174809315457708695329493886249361068356834977399333662868111319 : Nat) = 2412335192444087404657728854347664746943124680534178417488699666831434055659 * 2 + 1 from rfl, pow_add, pow_mul, h250, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h252 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 9649340769776349618630915417390658987772498722136713669954798667325736222638 = ((92918902052465737461182286990515267478741849099176759764925929837520548598330 : Nat) : Fp) := by
    rw [show (9649340769776349618630915417390658987772498722136713669954798667325736222638 : Nat) = 4824670384888174809315457708695329493886249361068356834977399333662868111319 * 2 + 0 from rfl, pow_add, pow_mul, h251, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h253 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 19298681539552699237261830834781317975544997444273427339909597334651472445277 = ((60197513588986302554485582024885075108884032450952339817679072026166228089408 : Nat) : Fp) := by
    rw [show (19298681539552699237261830834781317975544997444273427339909597334651472445277 : Nat) = 9649340769776349618630915417390658987772498722136713669954798667325736222638 * 2 + 1 from rfl, pow_add, pow_mul, h252, pow_two, pow_one, ← Nat.cast_mul, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  have h254 : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) ^ 38597363079105398474523661669562635951089994888546854679819194669302944890554 = ((55594575648329892869085402983802832744385952214688224221778511981742606582254 : Nat) : Fp) := by
    rw [show (38597363079105398474523661669562635951089994888546854679819194669302944890554 : Nat) = 19298681539552699237261830834781317975544997444273427339909597334651472445277 * 2 + 0 from rfl, pow_add, pow_mul, h253, pow_two, pow_zero, mul_one, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    norm_num [Nat.ModEq, p]
  exact h254

theorem castMinusSeven : ((115792089237316195423570985008687907853269984665640564039457584007908834671656 : Nat) : Fp) = -7 := by
  have h : (p-7)+7=p := by norm_num [p]
  have hc := congrArg (fun n : Nat => (n : Fp)) h
  have hm : ((p-7 : Nat) : Fp) = -7 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self] using hc
  norm_num [p] at hm
  exact hm

theorem residueNeOne : ((55594575648329892869085402983802832744385952214688224221778511981742606582254 : Nat) : Fp) ≠ 1 := by
  intro h
  have hc : ((55594575648329892869085402983802832744385952214688224221778511981742606582254 : Nat) : Fp) = ((1 : Nat) : Fp) := by simpa only [Nat.cast_one] using h
  have hm := (ZMod.natCast_eq_natCast_iff 55594575648329892869085402983802832744385952214688224221778511981742606582254 1 p).1 hc
  norm_num [Nat.ModEq, p] at hm

theorem sevenNeZero : (7 : Fp) ≠ 0 := by
  intro h
  have hc : ((7 : Nat) : Fp) = ((0 : Nat) : Fp) := by simpa only [Nat.cast_ofNat, Nat.cast_zero] using h
  have hm := (ZMod.natCast_eq_natCast_iff 7 0 p).1 hc
  norm_num [Nat.ModEq, p] at hm

theorem noCube : ∀ x : Fp, x^3 ≠ -7 := by
  intro x h
  have hx : x ≠ 0 := by
    intro hz
    subst x
    have bad : (-7 : Fp) = 0 := by simpa using h.symm
    exact sevenNeZero (neg_eq_zero.mp bad)
  have hf : x^(p-1) = 1 := by
    simpa only [Fp, ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx
  have hnum : (3 : Nat) * 38597363079105398474523661669562635951089994888546854679819194669302944890554 = p-1 := by norm_num [p]
  have heq : (-7 : Fp)^38597363079105398474523661669562635951089994888546854679819194669302944890554 = 1 := by
    rw [← h, ← pow_mul, hnum]
    exact hf
  apply residueNeOne
  rw [← numericNoncube, castMinusSeven]
  exact heq
theorem finiteYNeZero {x y : Fp} (h : curve.toAffine.Nonsingular x y) : y ≠ 0 := by
  intro hy
  have heq := h.1
  rw [curve.toAffine.equation_iff] at heq
  have heq2 : y^2 = x^3 + 7 := by simpa [curve, curveA, curveB] using heq
  rw [hy] at heq2
  have hc : x^3 = -7 := by linear_combination -heq2
  exact noCube x hc


theorem ecdsaPointYNonzero (P : ECDSAAdd.Secp256k1.Point) (hp : P ≠ 0) :
    ECDSAAdd.Arithmetic.pointY P ≠ 0 := by
  cases P with
  | zero => exact (hp rfl).elim
  | @some x y hc =>
    have hy : y ≠ 0 := finiteYNeZero hc
    intro h
    have hz : y.val = 0 := by simpa [ECDSAAdd.Arithmetic.pointY, ECDSAAdd.Secp256k1.coordinates] using h
    exact hy ((ZMod.val_eq_zero y).mp hz)


end ShorECDLP.Entrant

namespace ShorECDLP.Entrant.WEX
open ECDSAAdd ECDSAAdd.Arithmetic
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

def finiteSignFlag (sign inf flag : Wire) : Program :=
  [.X sign, .X inf, .CCX sign inf flag, .X inf, .X sign]

theorem finiteSignFlag_run (sign inf flag : Wire) (hsi : sign ≠ inf)
    (hsf : sign ≠ flag) (hif : inf ≠ flag) (st : State) (m : List Bool) :
    run (finiteSignFlag sign inf flag) m st =
      ⟨st.phase, writeBit st.basis flag (st.basis flag ^^ ((!st.basis sign) && (!st.basis inf)))⟩ := by
  apply State.extensionality
  · rfl
  funext w
  by_cases hw1 : w = sign <;> by_cases hw2 : w = inf <;> by_cases hw3 : w = flag <;>
    simp_all [finiteSignFlag, run, writeBit, Function.update_apply, Ne.symm hsi, Ne.symm hsf, Ne.symm hif]


open ECDSAAdd.Entrant

def finiteSignErase (sign inf flag : Wire) : Program :=
  [.X sign] ++ chainErase sign inf flag ++ [.X sign]

theorem finiteSignErase_run (sign inf flag : Wire) (hsi : sign ≠ inf)
    (hsf : sign ≠ flag) (hif : inf ≠ flag) (st : State) (m : List Bool)
    (hf : st.basis flag = ((!st.basis sign) && (!st.basis inf))) :
    run (finiteSignErase sign inf flag) m st = ⟨st.phase, writeBit st.basis flag false⟩ := by
  let v : State := ⟨st.phase, writeBit st.basis sign (!st.basis sign)⟩
  have hv : v.basis flag = (v.basis sign && !v.basis inf) := by
    simp [v, writeBit, Ne.symm hsf, Ne.symm hsi, hf]
  have he := chainErase_run sign inf flag hsi hif hsf v (m.take 1) hv
  have hc : measurementCount (chainErase sign inf flag) = 1 := rfl
  rw [finiteSignErase, run_append, run_append]
  simp only [measurementCount_append, measurementCount, hc, Nat.zero_add, List.take_zero, List.drop_zero]
  change run [.X sign] (m.drop 1) (run (chainErase sign inf flag) (m.take 1) v) = _
  rw [he]
  simp only [run]
  apply State.extensionality
  · rfl
  funext w
  by_cases hs : w = sign <;> by_cases ht : w = flag <;>
    simp_all [v, writeBit, Function.update_apply, Ne.symm hsf]


def finiteSignMeasured (K : NegLayout) (sign inf flag p : Nat) : Program :=
  finiteSignFlag sign inf flag ++ K.reflection flag (p+1) ++ finiteSignErase sign inf flag

theorem finiteSignMeasured_run (K : NegLayout) (sign inf flag p : Nat)
    (hn : (K.wires flag).Nodup) (hw : K.work.length = K.word.length)
    (npos : 0 < K.word.length) (hp : p + 1 < 2 ^ K.word.length)
    (hsi : sign ≠ inf) (hsf : sign ≠ flag) (hif : inf ≠ flag)
    (hsign : sign ∉ K.word) (hinf : inf ∉ K.word)
    (st : State) (hflag : st.basis flag = false) (hY : ECDSAAdd.regValue K.word st.basis < p)
    (hwork : ECDSAAdd.regValue K.work st.basis = 0) (hcin : st.basis K.cin = false)
    (hzero : st.basis K.zero = false) (m : List Bool) :
    (run (finiteSignMeasured K sign inf flag p) m st).phase = st.phase ∧
      ECDSAAdd.regValue K.word (run (finiteSignMeasured K sign inf flag p) m st).basis =
        (if st.basis sign then ECDSAAdd.regValue K.word st.basis
         else if st.basis inf then ECDSAAdd.regValue K.word st.basis
         else p - ECDSAAdd.regValue K.word st.basis) ∧
      ∀ w ∉ K.word, (run (finiteSignMeasured K sign inf flag p) m st).basis w = st.basis w := by
  have head := (List.nodup_cons.mp hn).1
  have fw : flag ∉ K.word := fun h => head (by simp [CompactRecoveryNegateLayout.wires, h])
  have fp : flag ∉ K.work := fun h => head (by simp [CompactRecoveryNegateLayout.wires, h])
  have fc : K.cin ≠ flag := by intro h; apply head; simp [CompactRecoveryNegateLayout.wires, h]
  have fz : K.zero ≠ flag := by intro h; apply head; simp [CompactRecoveryNegateLayout.wires, h]
  let v : State := ⟨st.phase, writeBit st.basis flag (st.basis flag ^^ ((!st.basis sign) && (!st.basis inf)))⟩
  let u := run (K.reflection flag (p+1)) m v
  have vword : ECDSAAdd.regValue K.word v.basis = ECDSAAdd.regValue K.word st.basis :=
    reg_update_outside _ _ _ _ fw
  have vn := K.reflection_correct flag hn hw npos (p+1) (ECDSAAdd.regValue K.word st.basis)
    hp (by omega) v m vword ((reg_update_outside _ _ _ _ fp).trans hwork)
    (by simpa [v, writeBit, fc] using hcin) (by simpa [v, writeBit, fz] using hzero)
  have vf : v.basis flag = (!st.basis sign && !st.basis inf) := by simp [v, writeBit, hflag]
  have vs : v.basis sign = st.basis sign := by simp [v, writeBit, hsf]
  have vi : v.basis inf = st.basis inf := by simp [v, writeBit, hif]
  have uf : u.basis flag = (!st.basis sign && !st.basis inf) := (vn.2.2 _ fw).trans vf
  have us : u.basis sign = st.basis sign := (vn.2.2 _ hsign).trans vs
  have ui : u.basis inf = st.basis inf := (vn.2.2 _ hinf).trans vi
  have hwhole : run (finiteSignMeasured K sign inf flag p) m st =
      ⟨u.phase, writeBit u.basis flag false⟩ := by
    have hc : measurementCount (finiteSignFlag sign inf flag) = 0 := rfl
    rw [finiteSignMeasured, run_append, run_append]
    simp only [measurementCount_append, hc, Nat.zero_add, List.take_zero, List.drop_zero, run_take]
    rw [finiteSignFlag_run sign inf flag hsi hsf hif]
    change run (finiteSignErase sign inf flag) _ u = _
    apply finiteSignErase_run sign inf flag hsi hsf hif
    rw [uf, us, ui]
  rw [hwhole]
  refine ⟨vn.1, ?_, ?_⟩
  · rw [reg_update_outside _ _ _ _ fw, vn.2.1, vf]
    cases hs : st.basis sign <;> cases hi : st.basis inf <;> simp [hs, hi]
  · intro w hw
    by_cases hf : w = flag
    · subst w
      simp [writeBit, hflag]
    · have hu := vn.2.2 w hw
      simpa [v, writeBit, hf] using hu

open ECDSAAdd.Secp256k1

theorem pointFiniteSignValue (P : ECDSAAdd.Secp256k1.Point) (sign : Bool) :
    (if sign then pointY P else if !pointFinite P then pointY P else ECDSAAdd.p - pointY P) =
      (if sign then pointY P else (ECDSAAdd.p - pointY P) % ECDSAAdd.p) := by
  cases hp : P with
  | zero => simp [pointY, pointFinite, ECDSAAdd.Secp256k1.coordinates]
  | @some x y hc =>
    have hn : pointY (.some hc : ECDSAAdd.Secp256k1.Point) ≠ 0 :=
      ecdsaPointYNonzero (.some hc) (WeierstrassCurve.Affine.Point.some_ne_zero hc)
    have hy := (point_coordinates_lt (.some hc : ECDSAAdd.Secp256k1.Point)).2
    have hlt : ECDSAAdd.p - pointY (.some hc : ECDSAAdd.Secp256k1.Point) < ECDSAAdd.p := by omega
    simp [pointFinite, ECDSAAdd.Secp256k1.coordinates, Nat.mod_eq_of_lt hlt]

def fastWindowSignProgram : Program :=
  finiteSignFlag 870 838 streamLayout.core.generic ++ TrimmedSign.reflection ++
    finiteSignErase 870 838 streamLayout.core.generic

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.regValue

open ECDSAAdd.Arithmetic.ControlledPointLayout

theorem fastWindowSignProgram_point (st : State) (P : ECDSAAdd.Secp256k1.Point)
    (hs : StreamPoint st.basis P) (hc : ECDSAAdd.regValue streamLayout.work st.basis = 0)
    (m : List Bool) :
    (run fastWindowSignProgram m st).phase = st.phase ∧
      StreamPoint (run fastWindowSignProgram m st).basis (if st.basis 870 then P else -P) ∧
      ∀ w ∉ List.range' 580 256, (run fastWindowSignProgram m st).basis w = st.basis w := by
  let L := streamLayout
  let K := negateYLayout L
  have width := negateYLayout_widths L streamLayout_widths
  have word : K.word = List.range' 580 256 := by
    change L.point.y = _
    rw [streamLayout_point]
  have genWork : L.core.generic ∈ L.work := one_boundary_work_subset L
    (List.mem_append_left _ (by simp [inPlaceFlags]))
  have genFalse : st.basis L.core.generic = false := (regValue_zero _ _).mp hc _ genWork
  have clean (q : Wire) (hq : q ∈ K.work ++ [K.cin,K.zero]) : st.basis q = false := by
    change q ∈ (negateYLayout L).work ++ [(negateYLayout L).cin,(negateYLayout L).zero] at hq
    rw [negateYLayout_pool L streamLayout_widths] at hq
    exact (regValue_zero _ _).mp hc q (one_boundary_work_subset L
      (List.mem_append_right _ (List.mem_of_mem_take hq)))
  have signNe : (870 : Wire) ≠ L.core.generic := by
    have h := streamWork_lower _ genWork
    dsimp only [Wire] at *
    omega
  have hY : ECDSAAdd.regValue K.word st.basis < ECDSAAdd.p := by
    rw [word, hs.2.2]
    exact (point_coordinates_lt P).2
  have infNe : (838 : Wire) ≠ L.core.generic := by
    have h := streamWork_lower _ genWork
    dsimp only [Wire] at *
    omega
  have h := finiteSignMeasured_run K 870 838 L.core.generic ECDSAAdd.p
    (negateYLayout_nodup_generic L streamLayout_widths streamLayout_nodup) width.2
    (by rw [width.1]; decide) (by rw [width.1]; norm_num [ECDSAAdd.p])
    (by decide) signNe infNe (by rw [word]; decide +kernel) (by rw [word]; decide +kernel)
    st genFalse hY ((regValue_zero _ _).mpr (fun q hq => clean q (by simp [hq])))
    (clean _ (by simp)) (clean _ (by simp)) m
  have trim : run fastWindowSignProgram m st =
      run (finiteSignMeasured K 870 838 L.core.generic ECDSAAdd.p) m st := by
    have incl : TrimmedSign.cleanWires ⊆ K.work ++ [K.cin, K.zero] := by decide +kernel
    have away : ∀ w ∈ TrimmedSign.cleanWires,
        w ∉ ECDSAAdd.wires (finiteSignFlag 870 838 L.core.generic) := by decide +kernel
    have cleanFlag (records : List Bool) : ∀ w ∈ TrimmedSign.cleanWires,
        (run (finiteSignFlag 870 838 L.core.generic) records st).basis w = false := by
      intro w hw
      rw [run_preserves_outside _ _ _ _ (away w hw)]
      exact clean w (incl hw)
    have counts : measurementCount TrimmedSign.reflection =
        measurementCount (K.reflection L.core.generic (ECDSAAdd.p + 1)) := by
      rw [TrimmedSign.reflection_counts.2,
        (K.reflection_counts L.core.generic (ECDSAAdd.p + 1) width.2
          (by rw [width.1]; decide)).2, width.1]
    simp only [fastWindowSignProgram, finiteSignMeasured, run_append, run_take,
      measurementCount_append, counts]
    rw [TrimmedSign.reflection_run _ _ (cleanFlag _)]
    rfl
  rw [← trim] at h
  rw [word] at h
  have hyOut : ECDSAAdd.regValue (List.range' 580 256) (run fastWindowSignProgram m st).basis =
      (if st.basis 870 then ECDSAAdd.regValue (List.range' 580 256) st.basis else
        (ECDSAAdd.p-ECDSAAdd.regValue (List.range' 580 256) st.basis)%ECDSAAdd.p) := by
    simpa only [hs.1, hs.2.2, pointFiniteSignValue] using h.2.1
  have hf : (run fastWindowSignProgram m st).basis 838 = st.basis 838 := h.2.2 _ (by decide +kernel)
  have hx : ECDSAAdd.regValue (List.range' 263 256) (run fastWindowSignProgram m st).basis =
      ECDSAAdd.regValue (List.range' 263 256) st.basis := by
    apply ECDSAAdd.Arithmetic.regValue_congr
    intro w hw
    apply h.2.2 w
    simp only [List.mem_range'_1] at hw ⊢
    dsimp only [Wire] at *
    omega
  refine ⟨h.1, ?_, h.2.2⟩
  by_cases hsign : st.basis 870 = true
  · simp only [hsign, if_true]
    refine ⟨hf.trans hs.1, hx.trans hs.2.1, ?_⟩
    have hyEq : ECDSAAdd.regValue (List.range' 580 256) (run fastWindowSignProgram m st).basis =
        ECDSAAdd.regValue (List.range' 580 256) st.basis := by simpa [hsign] using hyOut
    exact hyEq.trans hs.2.2
  · have hfalse : st.basis 870 = false := Bool.eq_false_iff.mpr hsign
    simp only [hfalse, Bool.false_eq_true, if_false]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [ECDSAAdd.ShorPort.pointFinite_neg] using hf.trans hs.1
    · simpa only [ECDSAAdd.ShorPort.pointX_neg] using hx.trans hs.2.1
    · have hyEq : ECDSAAdd.regValue (List.range' 580 256) (run fastWindowSignProgram m st).basis =
          (ECDSAAdd.p-pointY P)%ECDSAAdd.p := by simpa [hfalse, hs.2.2] using hyOut
      exact hyEq.trans (pointY_neg_mod P).symm




theorem fastWindowSign_counts : ECDSAAdd.toffoliCount fastWindowSignProgram = 252 ∧
    ECDSAAdd.measurementCount fastWindowSignProgram = 256 := by
  have h1 : ECDSAAdd.toffoliCount (finiteSignFlag 870 838 streamLayout.core.generic) = 1 := rfl
  have h2 : ECDSAAdd.measurementCount (finiteSignFlag 870 838 streamLayout.core.generic) = 0 := rfl
  have h3 : ECDSAAdd.toffoliCount (finiteSignErase 870 838 streamLayout.core.generic) = 0 := rfl
  have h4 : ECDSAAdd.measurementCount (finiteSignErase 870 838 streamLayout.core.generic) = 1 := rfl
  simp only [fastWindowSignProgram, toffoliCount_append, measurementCount_append,
    h1, h2, h3, h4, TrimmedSign.reflection_counts.1, TrimmedSign.reflection_counts.2]
  exact ⟨trivial, trivial⟩

open Quantum Challenge ShorECDLP.Secp256k1
open Paper2607_13816 Paper2607_13816.ChallengeMigration
theorem fastWindowSign_coherent : CoherentlyImplementsOn
    (literalSource (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram))
    (Finsupp.lmapDomain ℂ ℂ signPointState) liveReady := by
  apply literal_coherent
  intro s hs m
  rw [ECDSAAdd.Baselines.normalize_run]
  obtain ⟨P,hP⟩ := hs.1.2
  have secp := hs.1.1.1.1
  have point := StreamPoint.of_coordinates s P secp hP
  have work : ECDSAAdd.regValue streamLayout.work s = 0 :=
    (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr
      (fun w hw => hs.2.1 w (List.mem_append_left _ hw))
  have h := fastWindowSignProgram_point ⟨false,s⟩ (Bridge.toB P) point work m
  apply ECDSAAdd.State.extensionality
  · exact h.1
  unfold signPointState
  rw [inputPoint_eq s P hP]
  apply StreamPoint.state_eq s _ _ secp
  · by_cases hb : s 870 = true
    · simpa [hb] using h.2.1
    · have hf : s 870 = false := Bool.eq_false_iff.mpr hb
      simpa [hf, Bridge.toB_neg] using h.2.1
  · intro w hw
    apply h.2.2 w
    intro hy
    exact hw (by simp [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, hy])


open ECDSAAdd.RecordedQuantum

theorem finiteSignFlag_physical (sign inf flag : Wire) (hsf : sign ≠ flag) (hif : inf ≠ flag) :
    GatePhysical (finiteSignFlag sign inf flag) := by
  simp [finiteSignFlag, GatePhysical, PhysicalInstr, ECDSAAdd.ProperGate, hsf, hif]


theorem finiteSignErase_physical (sign inf flag : Wire) : GatePhysical (finiteSignErase sign inf flag) := by
  simp [finiteSignErase, chainErase, GatePhysical, PhysicalInstr, ECDSAAdd.ProperGate]


theorem fastWindowSign_physical : GatePhysical fastWindowSignProgram := by
  simp only [fastWindowSignProgram, gatePhysical_append]
  exact ⟨⟨finiteSignFlag_physical _ _ _ (by decide +kernel) (by decide +kernel),
    TrimmedSign.reflection_physical⟩, finiteSignErase_physical _ _ _⟩


theorem finiteSignMeasured_slots (K : NegLayout) (sign inf flag p : Nat) (width : K.word.length = 256) :
    ECDSAAdd.Challenge.gateSlots (finiteSignMeasured K sign inf flag p) ≤ 100000 := by
  have flip := ECDSAAdd.Baselines.maskedConstant_gateSlots_le flag K.word (2^K.word.length-1)
  have add := ECDSAAdd.Baselines.mappedConst_gateSlots_le (some flag) K.word K.carries K.cin (p+1)
  simp only [finiteSignMeasured, finiteSignErase, chainErase, CompactRecoveryNegateLayout.reflection,
    CompactRecoveryNegateLayout.complement, CompactRecoveryNegateLayout.add,
    ECDSAAdd.Challenge.gateSlots_append, finiteSignFlag, ECDSAAdd.Baselines.gateSlots_cons,
    ECDSAAdd.Baselines.gateSlots_nil, ECDSAAdd.Challenge.instructionSlots, List.length_nil, List.length_cons]
  omega

theorem fastWindowSign_slots : ECDSAAdd.Challenge.gateSlots fastWindowSignProgram ≤ 100000 := by
  have old := finiteSignMeasured_slots (negateYLayout streamLayout) 870 838
    streamLayout.core.generic ECDSAAdd.p (negateYLayout_widths streamLayout streamLayout_widths).1
  have smaller : ECDSAAdd.Challenge.gateSlots TrimmedSign.reflection ≤
      ECDSAAdd.Challenge.gateSlots ((negateYLayout streamLayout).reflection
        streamLayout.core.generic (ECDSAAdd.p + 1)) := TrimmedSign.reflection_slots
  simp only [fastWindowSignProgram, finiteSignMeasured, ECDSAAdd.Challenge.gateSlots_append] at old ⊢
  omega

theorem fastWindowSign_normalized_counts :
    ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram) ≤ 252 ∧
      ECDSAAdd.measurementCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram) = 256 := by
  exact ⟨(ECDSAAdd.Baselines.normalize_toffoli fastWindowSignProgram).trans fastWindowSign_counts.1.le,
    (ECDSAAdd.Baselines.normalize_measurements fastWindowSignProgram).trans fastWindowSign_counts.2⟩


theorem finiteSignMeasured_support (K : NegLayout) (sign inf flag p : Nat) :
    ECDSAAdd.wires (finiteSignMeasured K sign inf flag p) ⊆ (sign :: inf :: K.wires flag).toFinset := by
  have hr := K.reflection_support flag (p+1)
  simp only [finiteSignMeasured, ECDSAAdd.wires_append, Finset.union_subset_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w hw
    simp [finiteSignFlag, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hw
    rcases hw with rfl | rfl | rfl <;> simp [CompactRecoveryNegateLayout.wires]
  · exact hr.trans (fun w hw => List.mem_toFinset.mpr
      (List.mem_cons_of_mem sign (List.mem_cons_of_mem inf (List.mem_toFinset.mp hw))))
  · intro w hw
    simp [finiteSignErase, chainErase, ECDSAAdd.wires, ECDSAAdd.Instr.wires, ECDSAAdd.correctionWires] at hw
    rcases hw with rfl | rfl | rfl <;> simp [CompactRecoveryNegateLayout.wires]

open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration

def nFastProgram (start : Nat) : Straight 32768 start (start+256) :=
  literalFixed (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram) 256
    ((literal_meas (n := 32768) _).trans fastWindowSign_normalized_counts.2) start

theorem nFastProgram_run (start : Nat) (read : ConstantBit 32768 → Bool) (history : Fin start → Bool) :
    ((nFastProgram start).instantiate read history).run =
      (literalSource (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)).run :=
  literalFixed_run (n := 32768) _ _ _ start read history

theorem nFastProgram_credit (start : Nat) :
    WEXCredit.ProgramCredit (nFastProgram start)
      (ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)) := by
  unfold nFastProgram literalFixed
  constructor
  · rw [WEXCredit.residue_naive_cast]
    exact WEXCredit.literal_residue _ _
  · rw [WEXCredit.added_naive_cast, WEXCredit.literal_added]


def widthFastBodyRecords (k : Nat) : Nat := widthAddRecords k + 512

def widthFastBodyProgram (k : Nat) (hk : k ≤ 15) (start : Nat) :
    Straight 32768 start (start + widthFastBodyRecords k) :=
  NaiveChallenge.castFinish (by unfold widthFastBodyRecords; omega)
    (((((prefixProgram start).append (nFastProgram start)).append
      (widthAddProgram k hk (start + 256))).append
      (nFastProgram (start + 256 + widthAddRecords k))).append
      (suffixProgram (start + 256 + widthAddRecords k + 256)))

def widthFastMiddleSource (k : Nat) (coeffs : Fin 32768 → PointCoeff)
    (Q : ShorECDLP.Secp256k1.Point) : AdaptiveCircuit :=
  ((literalSource (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)).seq
    (widthRowSource k coeffs Q)).seq (literalSource (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram))

def widthFastBodySource (k : Nat) (coeffs : Fin 32768 → PointCoeff)
    (Q : ShorECDLP.Secp256k1.Point) : AdaptiveCircuit :=
  (prefixSource.seq (widthFastMiddleSource k coeffs Q)).seq suffixSource

theorem widthFastMiddle_coherent (k : Nat) (hk : k ≤ 15) (coeffs : Fin 32768 → PointCoeff)
    (Q : ShorECDLP.Secp256k1.Point) (hQ : ShorECDLP.order • Q = 0)
    (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) :
    CoherentlyImplementsOn (widthFastMiddleSource k coeffs Q)
      (Finsupp.lmapDomain ℂ ℂ (widthMiddleState k coeffs Q)) liveReady := by
  have hs := fastWindowSign_coherent
  have first := composeCoherent hs (widthRowSource_coherent k hk coeffs Q hQ hn)
    (fun s h => liveReady_write _ s h)
  have all := composeCoherent first hs (fun s h => liveReady_write _ _ (liveReady_write _ s h))
  exact all

theorem widthFastBodySource_coherent (k : Nat) (hk : k ≤ 15) (coeffs : Fin 32768 → PointCoeff)
    (Q : ShorECDLP.Secp256k1.Point) (hQ : ShorECDLP.order • Q = 0)
    (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) :
    CoherentlyImplementsOn (widthFastBodySource k coeffs Q)
      (Finsupp.lmapDomain ℂ ℂ (widthBodyState k coeffs Q)) windowReady := by
  have h := composeCoherent prefix_coherent (widthFastMiddle_coherent k hk coeffs Q hQ hn)
    (fun s hs => windowPrepare_live _ (rootFlip_live s hs))
  exact composeCoherent (f := fun s => widthMiddleState k coeffs Q (prefixState s)) (g := suffixState)
    h suffix_coherent (fun _ _ => trivial)

theorem widthFastBodyProgram_run (k : Nat) (hk : k ≤ 15) (start : Nat)
    (coeffs : Fin 32768 → PointCoeff) (Q : ShorECDLP.Secp256k1.Point) (history : Fin start → Bool) :
    ((widthFastBodyProgram k hk start).instantiate (readConstant coeffs Q) history).run =
      (widthFastBodySource k coeffs Q).run := by
  rw [widthFastBodyProgram,NaiveChallenge.instantiate_castFinish]
  rw [append_run_fixed _ _ _ _ _ (fun h => suffixProgram_run _ _ h),AdaptiveCircuit.run_seq]
  rw [append_run_fixed _ _ _ _ _ (fun h => nFastProgram_run _ _ h),AdaptiveCircuit.run_seq]
  rw [append_run_fixed _ _ _ _ _ (fun h => widthAddProgram_run k hk _ coeffs Q h),AdaptiveCircuit.run_seq]
  rw [append_run_fixed _ _ _ _ _ (fun h => nFastProgram_run _ _ h),AdaptiveCircuit.run_seq,prefixProgram_run]
  simp only [← AdaptiveCircuit.run_seq,widthFastBodySource,widthFastMiddleSource,adaptive_seq_assoc]

theorem widthFastBodyProgram_coherent (k : Nat) (hk : k ≤ 15) (coeffs : Fin 32768 → PointCoeff)
    (Q : ShorECDLP.Secp256k1.Point) (hQ : ShorECDLP.order • Q = 0)
    (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) (halias : WidthAliased k coeffs)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((widthFastBodyProgram k hk start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) windowReady := by
  have h := widthFastBodySource_coherent k hk coeffs Q hQ hn
  have he := h.congrIdeal (secondIdeal := Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) (by
    intro s hs
    obtain ⟨P,hP⟩ := hs.1.2
    have he : widthBodyState k coeffs Q s = bodyState coeffs Q s := by
      rw [widthBodyState_correct k hk coeffs Q halias s hs P hP,bodyState_correct coeffs Q s hs P hP]
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,ket,he])
  obtain ⟨cs,aligned,mass⟩ := he
  refine ⟨cs,?_,mass⟩
  rw [widthFastBodyProgram_run]
  exact aligned

theorem widthFastBodyProgram_credit (k : Nat) (hk : k ≤ 15) (start : Nat) :
    WEXCredit.ProgramCredit (widthFastBodyProgram k hk start)
      (2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram) +
        literalToffolis (normalizeW (rowAddCode probeRows)) + 21 * (2 ^ k - 1)) := by
  let a := ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)
  let b := literalToffolis (normalizeW (rowAddCode probeRows))
  have hl : WEXCredit.ProgramCredit (nFastProgram start) a := nFastProgram_credit start
  have ha : WEXCredit.ProgramCredit (widthAddProgram k hk (start + 256)) (b + 21 * (2 ^ k - 1)) :=
    widthAddProgram_credit k hk _
  have hr : WEXCredit.ProgramCredit (nFastProgram (start + 256 + widthAddRecords k)) a := nFastProgram_credit _
  have ht := WEXCredit.credit_append (WEXCredit.credit_append (WEXCredit.credit_append
    (WEXCredit.credit_append (WEXCredit.prefix_credit start) hl) ha) hr)
    (WEXCredit.suffix_credit (start + 256 + widthAddRecords k + 256))
  have hn : (((0 + a) + (b + 21 * (2 ^ k - 1))) + a) + 0 = 2 * a + b + 21 * (2 ^ k - 1) := by omega
  have ht : WEXCredit.ProgramCredit _ (2 * a + b + 21 * (2 ^ k - 1)) := hn ▸ ht
  unfold widthFastBodyProgram
  exact WEXCredit.credit_naive_cast _ ht


theorem nFastProgram_wellFormed (start : Nat) : (nFastProgram start).WellFormed :=
  literalFixed_wellFormed (n := 32768) _ _ _
    (ECDSAAdd.Baselines.normalize_physical fastWindowSignProgram
      (by simpa only [GatePhysical] using fastWindowSign_physical)) start

theorem nFastProgram_slots (start : Nat) : (nFastProgram start).gateSlots =
    Bridge.tmplSlots (literalT (n := 32768) (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)) :=
  literalFixed_slots (n := 32768) _ _ _ start

theorem nFastProgram_source (start : Nat) : ChallengeMigration.straightWires (nFastProgram start) ⊆ sourceSupport := by
  apply literalFixed_support (n := 32768) (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram) 256
    ((literal_meas (n := 32768) _).trans fastWindowSign_normalized_counts.2) sourceSupport (start := start)
  rw [ECDSAAdd.Baselines.normalize_wires]
  have hs := finiteSignMeasured_support (negateYLayout streamLayout) 870 838 streamLayout.core.generic ECDSAAdd.p
  have cover : 870 :: 838 :: (negateYLayout streamLayout).wires streamLayout.core.generic ⊆ sourceSupport := by
    apply source_of_bounds; decide +kernel
  have sub : ECDSAAdd.wires fastWindowSignProgram ⊆ ECDSAAdd.wires
      (finiteSignMeasured (negateYLayout streamLayout) 870 838 streamLayout.core.generic ECDSAAdd.p) := by
    simp only [fastWindowSignProgram, finiteSignMeasured, ECDSAAdd.wires_append]
    exact Finset.union_subset_union (Finset.union_subset_union (fun _ h => h) TrimmedSign.reflection_wires)
      (fun _ h => h)
  exact sub.trans (hs.trans (fun w hw => List.mem_toFinset.mpr (cover (List.mem_toFinset.mp hw))))

attribute [local irreducible] widthAddProgram compile Bridge.translate ECDSAAdd.Baselines.normalizeProgram
  ECDSAAdd.toffoliCount literalToffolis normalizeW Nat.add Nat.mul

theorem widthFastBodyProgram_wellFormed (k : Nat) (hk : k ≤ 15) (start : Nat) :
    (widthFastBodyProgram k hk start).WellFormed := by
  rw [widthFastBodyProgram,NaiveChallenge.wellFormed_castFinish]
  apply ChallengeMigration.straight_append_wellFormed
  · apply ChallengeMigration.straight_append_wellFormed
    · apply ChallengeMigration.straight_append_wellFormed
      · exact ChallengeMigration.straight_append_wellFormed _ _ (prefixProgram_wellFormed start) (nFastProgram_wellFormed start)
      · exact widthAddProgram_wellFormed k hk (start + 256)
    · exact nFastProgram_wellFormed _
  · exact suffixProgram_wellFormed _

theorem widthFastBodyProgram_slots (k : Nat) (hk : k = 12 ∨ k = 13) (start : Nat) :
    (widthFastBodyProgram k (by omega) start).gateSlots ≤ 1100000000 := by
  rw [widthFastBodyProgram,NaiveChallenge.gateSlots_castFinish]
  simp only [Straight.gateSlots_append,nFastProgram_slots,widthAddProgram_slots,prefixProgram,suffixProgram,literalProgram_slots]
  have len : (signedAddressCircuit 836 870 windowBits).length = 30 := by decide +kernel
  simp only [len,List.length_cons,List.length_nil]
  have sign := literal_slot_bound (n := 32768) (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)
  rw [ECDSAAdd.Baselines.normalize_slots] at sign
  have bound := fastWindowSign_slots
  have row := widthRow_slots_bound k hk start
  rw [widthAddProgram_slots] at row
  omega

theorem widthFastBodyProgram_source (k : Nat) (hk : k ≤ 15) (start : Nat) :
    ChallengeMigration.straightWires (widthFastBodyProgram k hk start) ⊆ sourceSupport := by
  have hp : ChallengeMigration.straightWires (prefixProgram start) ⊆ sourceSupport := by
    rw [prefixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  have hs (j : Nat) : ChallengeMigration.straightWires (suffixProgram j) ⊆ sourceSupport := by
    rw [suffixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  rw [widthFastBodyProgram,support_castFinish]
  simp only [straightWires_append,List.append_subset]
  exact ⟨⟨⟨⟨hp,nFastProgram_source _⟩,widthAddProgram_source k hk _⟩,nFastProgram_source _⟩,hs _⟩


attribute [local irreducible] widthFastBodyProgram AndGadget.added

theorem widthFastBodyProgram_tBound (k : Nat) (hk : k ≤ 15) (start : Nat)
    (read : ConstantBit 32768 → Bool) (history : Fin start → Bool) :
    ((widthFastBodyProgram k hk start).instantiate read history).tCount ≤
      7 * (2162369 + 21 * (2 ^ k - 1)) := by
  have ha := literalToffolis_normalize (rowAddCode probeRows)
  have hc := (finite23_literal_counts streamLayout probeRows).1.trans
    (tight_finite_literal_counts streamLayout streamLayout_widths streamLayout_nodup probeRows).1
  have hrow : literalToffolis (rowAddCode probeRows) = 2156628 := by
    simp only [rowAddCode,literalToffolis_append,wLiteral,literalToffolis,ECDSAAdd.toffoliCount,
      Nat.zero_add,Nat.add_zero,hc]
  rw [hrow] at ha
  have hs := widthFastBodyProgram_credit k hk start
  have ht := WEXCredit.exact_t (widthFastBodyProgram k hk start) hs.1 read history
  rw [hs.2] at ht
  have hn := fastWindowSign_normalized_counts.1
  omega

def widthFastCompactProgram (k : Nat) (hk : k ≤ 15) (start : Nat) :
    Straight 32768 start (start + widthFastBodyRecords k) :=
  relabelStraight compactPerm (widthFastBodyProgram k hk start)

theorem widthFastCompactProgram_support (k : Nat) (hk : k ≤ 15) (start : Nat) :
    ChallengeMigration.straightWires (widthFastCompactProgram k hk start) ⊆ List.range 1634 := by
  rw [widthFastCompactProgram,straightWires_relabel]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact List.mem_range.mpr (compactPerm_bound v (widthFastBodyProgram_source k hk start hv))

theorem widthFastCompactProgram_slots (k : Nat) (hk : k = 12 ∨ k = 13) (start : Nat) :
    (widthFastCompactProgram k (by omega) start).gateSlots ≤ 1100000000 := by
  rw [widthFastCompactProgram,relabelStraight_slots]
  exact widthFastBodyProgram_slots k hk start

theorem widthFastCompactProgram_t (k : Nat) (hk : k ≤ 15) (start : Nat)
    (read : ConstantBit 32768 → Bool) (history : Fin start → Bool) :
    ((widthFastCompactProgram k hk start).instantiate read history).tCount ≤
      7 * (2162369 + 21 * (2 ^ k - 1)) := by
  rw [widthFastCompactProgram,relabelStraight_instantiate,AdaptiveCircuit.relabel_tCount]
  exact widthFastBodyProgram_tBound k hk start read history

theorem widthFastCompactProgram_coherent (k : Nat) (hk : k ≤ 15) (coeffs : Fin 32768 → PointCoeff)
    (Q : ShorECDLP.Secp256k1.Point) (hQ : ShorECDLP.order • Q = 0)
    (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0) (halias : WidthAliased k coeffs)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((widthFastCompactProgram k hk start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
      (fun s => compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
  have h := (widthFastBodyProgram_coherent k hk coeffs Q hQ hn halias start history).relabel compactPerm
  have hr : CoherentlyImplementsOn
      (((widthFastBodyProgram k hk start).instantiate (readConstant coeffs Q) history).relabel compactPerm)
      ((relabelState compactPerm).comp ((Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)).comp
        (relabelState compactPerm.symm)))
      (fun s => compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
    obtain ⟨cs,hc,hm⟩ := h
    refine ⟨cs,hc.imp (fun _ _ hb s hs => hb s hs.1),hm⟩
  have he := hr.congrIdeal (secondIdeal := Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
    (by intro s _; simp [compactState,compactPull,LinearMap.comp_apply,relabelState,ket])
  rw [widthFastCompactProgram,relabelStraight_instantiate]
  exact he

private theorem fastResidue_relabel {n s e : Nat} (p : Straight n s e) (f : Wire ≃ Wire) :
    residue (relabelStraight f p) = residue p := by
  induction p with
  | done => rfl
  | gate g p ih => cases g with
    | literal g => cases g <;> simp_all [relabelStraight,relabelTemplateGate,Gate.relabel,residue,primitivePhaseCost]
    | whenBit r v g => cases g <;> simp_all [relabelStraight,relabelTemplateGate,Gate.relabel,residue,tCost]
  | recordGate i v g p ih => cases g <;> simp_all [relabelStraight,Gate.relabel,residue,tCost]
  | measure => simp_all [relabelStraight,residue]

theorem widthFastCompactProgram_credit (k : Nat) (hk : k ≤ 15) (start : Nat) :
    WEXCredit.ProgramCredit (widthFastCompactProgram k hk start)
      (2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram) +
        literalToffolis (normalizeW (rowAddCode probeRows)) + 21 * (2 ^ k - 1)) := by
  constructor
  · rw [widthFastCompactProgram,fastResidue_relabel]
    exact (widthFastBodyProgram_credit k hk start).1
  · rw [widthFastCompactProgram,added_relabel]
    exact (widthFastBodyProgram_credit k hk start).2

open ShorECDLP.Entrant.Schedule33.Flexible

def widthFastNarrow (k : Nat) (hk : k = 12 ∨ k = 13) : ModNarrow compactBody k where
  records := widthFastBodyRecords k
  tBound := 7 * (2162369 + 21 * (2 ^ k - 1))
  credit := 2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram) +
    literalToffolis (normalizeW (rowAddCode probeRows)) + 21 * (2 ^ k - 1)
  program := widthFastCompactProgram k (by omega)
  coherent := by
    intro coeffs Q hQ hn halias start history
    have ha : WidthAliased k coeffs := by simpa only [WidthAliased, ModAliased, reducedAddress] using halias
    have h := widthFastCompactProgram_coherent k (by omega) coeffs Q hQ hn ha start history
    simpa only [Single.BodyValid, compactBody] using h
  wellFormed := by
    intro start
    rw [widthFastCompactProgram]
    exact (relabelStraight_wellFormed compactPerm (widthFastBodyProgram k (by omega) start)).mpr
      (widthFastBodyProgram_wellFormed k (by omega) start)
  slots := by
    intro start
    have h := widthFastCompactProgram_slots k hk start
    simpa only [compactBody] using h
  wires := by
    intro start
    have h := widthFastCompactProgram_support k (by omega) start
    simpa only [compactBody] using h
  tCount := widthFastCompactProgram_t k (by omega)
  zero := fun start => (widthFastCompactProgram_credit k (by omega) start).1
  count_eq := fun start => (widthFastCompactProgram_credit k (by omega) start).2

end
end ShorECDLP.Entrant.WEX

namespace ShorECDLP.Entrant.Schedule33.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution ShorECDLP.Entrant.Schedule33
variable [body : Single.WindowBody]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable [ledger : Single.ProducerResources body] [cover : SupportCover body ledger]



end
end ShorECDLP.Entrant.Schedule33.Flexible

namespace ShorECDLP.Entrant.Schedule33.FastFinal
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Schedule33.Flexible
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] WEX.widthFastNarrow WEX.widthCompactProgram WEX.widthBodyProgram
  WEX.compile WEX.normalizeW ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount WEX.literalToffolis
  Nat.add Nat.mul AndGadget.added

def narrow12 : ModNarrow WEX.compactBody 12 := WEX.widthFastNarrow 12 (Or.inl rfl)
def narrow13 : ModNarrow WEX.compactBody 13 := WEX.widthFastNarrow 13 (Or.inr rfl)

attribute [local irreducible] narrow12








local instance bodyInstance : Single.WindowBody := WEX.compactBody
local instance resourcesInstance : Single.ProducerResources bodyInstance :=
  Single.ProducerResources.ofBody WEX.compactBody
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; decide +kernel)
    (by change (1 : Wire) ∈ resetWires; decide +kernel)
local instance coverInstance : SupportCover bodyInstance resourcesInstance := ⟨by intro w hw; exact hw⟩
local instance programInstance : Programs bodyInstance := dualPrograms narrow12 narrow13


end
end ShorECDLP.Entrant.Schedule33.FastFinal


namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def fastSignSource : AdaptiveCircuit := literalSource (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram)

theorem fastSign_coherent : CoherentlyImplementsOn fastSignSource (Finsupp.lmapDomain ℂ ℂ signPointState) LiveReady := by
  obtain ⟨cs,aligned,mass⟩ := WEX.fastWindowSign_coherent
  exact ⟨cs,aligned.imp (fun _ _ hb s hs => hb s hs.1),mass⟩
end
end ShorECDLP.Entrant.WEXUnlookup


namespace ShorECDLP.Entrant.WEXUnlookupWidth13
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
open ShorECDLP.Entrant.Schedule33.Flexible
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
attribute [local irreducible] program blockProgram clearProgram addFixed WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  WEX.literalToffolis WEX.normalizeW WEXUnlookup.compactBody ccx Nat.add Nat.mul
def fastMiddleSource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  (fastSignSource.seq (rowSource coeffs Q)).seq fastSignSource

theorem fastMiddle_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 13 coeffs) :
    CoherentlyImplementsOn (fastMiddleSource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (middleState coeffs Q)) LiveReady := by
  have first := composeCoherent fastSign_coherent (rowSource_coherent coeffs Q hQ hn halias)
    (fun s hs => live_write _ s hs)
  exact composeCoherent (f := fun s => rowPointState coeffs Q (signPointState s)) (g := signPointState)
    first fastSign_coherent (fun s hs => live_write _ _ (live_write _ s hs))

def fastBodySource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  (prefixSource.seq (fastMiddleSource coeffs Q)).seq suffixSource

theorem fastBodySource_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 13 coeffs) :
    CoherentlyImplementsOn (fastBodySource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready := by
  have h := composeCoherent WEXUnlookup.prefix_coherent (fastMiddle_coherent coeffs Q hQ hn halias)
    (fun s hs => ⟨windowPrepare_live _ (rootFlip_live s hs.1),prefix_hot s hs.2⟩)
  exact composeCoherent (f := fun s => middleState coeffs Q (prefixState s)) (g := suffixState)
    h WEX.suffix_coherent (fun _ _ => True.intro)
def fastBodyProgram (start : Nat) : Straight 32768 start (start+1626836) :=
  castFinish (by omega)
    (((((prefixProgram start).append (nFastProgram start)).append (addFixed (start+256))).append
      (nFastProgram (start+256+1626324))).append (suffixProgram (start+256+1626324+256)))


theorem fastBodyProgram_run_read (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate read history).run =
      ((prefixSource.seq ((fastSignSource.seq (sourceCode read row)).seq fastSignSource)).seq suffixSource).run := by
  rw [fastBodyProgram,castFinish_instantiate]
  exact five_run read _ _ _ _ _ prefixSource fastSignSource (sourceCode read row) fastSignSource suffixSource
    (prefixProgram_run _ read) (nFastProgram_run _ read) (addFixed_run read _)
    (nFastProgram_run _ read) (suffixProgram_run _ read) history

theorem fastBodyProgram_run (start : Nat) (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate (readConstant coeffs Q) history).run = (fastBodySource coeffs Q).run := by
  have he : fastBodySource coeffs Q =
      ((prefixSource.seq ((fastSignSource.seq (sourceCode (readConstant coeffs Q) row)).seq fastSignSource)).seq suffixSource) := by
    delta fastBodySource fastMiddleSource rowSource
    rfl
  have hr := fastBodyProgram_run_read (readConstant coeffs Q) start history
  exact hr.trans (congrArg AdaptiveCircuit.run he.symm)

theorem fastBodyProgram_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 13 coeffs) (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((fastBodyProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready := by
  obtain ⟨cs,aligned,mass⟩ := fastBodySource_coherent coeffs Q hQ hn halias
  refine ⟨cs,?_,mass⟩
  rw [fastBodyProgram_run]
  exact aligned

theorem fastBodyProgram_credit (start : Nat) : ProgramCredit (fastBodyProgram start)
    (2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row) := by
  let a := ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)
  have hl : ProgramCredit (nFastProgram start) a := WEX.nFastProgram_credit start
  have hr : ProgramCredit (nFastProgram (start+256+1626324)) a := WEX.nFastProgram_credit _
  rw [fastBodyProgram]
  apply credit_cast
  exact five_credit a (ccx row) (prefix_credit start) hl (addFixed_credit (start+256)) hr
    (suffix_credit (start+256+1626324+256))

theorem fastBodyProgram_tCount (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate read history).tCount =
      7*(2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row) := by
  have hc := fastBodyProgram_credit start
  have h := exact_t (fastBodyProgram start) hc.1 read history
  rw [hc.2] at h
  exact h

theorem fastBodyProgram_wellFormed (start : Nat) : (fastBodyProgram start).WellFormed := by
  rw [fastBodyProgram,castFinish_wellFormed]
  apply straight_append_wellFormed
  · apply straight_append_wellFormed
    · apply straight_append_wellFormed
      · exact straight_append_wellFormed _ _ (prefixProgram_wellFormed start) (nFastProgram_wellFormed start)
      · exact addFixed_wellFormed _
    · exact nFastProgram_wellFormed _
  · exact suffixProgram_wellFormed _

theorem fastBodyProgram_support (start : Nat) : ChallengeMigration.straightWires (fastBodyProgram start) ⊆ logicalSupport := by
  have hp : ChallengeMigration.straightWires (prefixProgram start) ⊆ sourceSupport := by
    rw [prefixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  have hs (j : Nat) : ChallengeMigration.straightWires (suffixProgram j) ⊆ sourceSupport := by
    rw [suffixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  rw [fastBodyProgram,support_cast]
  simp only [straightWires_append,List.append_subset]
  exact ⟨⟨⟨⟨hp.trans (List.subset_append_left _ _),(nFastProgram_source _).trans (List.subset_append_left _ _)⟩,
    addFixed_support _⟩,(nFastProgram_source _).trans (List.subset_append_left _ _)⟩,(hs _).trans (List.subset_append_left _ _)⟩

theorem fastBodyProgram_slots_upper (start : Nat) : (fastBodyProgram start).gateSlots ≤ 1100000000 := by
  have hr := row_slots_upper (start+256)
  rw [fastBodyProgram,castFinish_gateSlots]
  simp only [Straight.gateSlots_append,nFastProgram_slots,addFixed,castFinish_gateSlots,
    prefixProgram,suffixProgram,literalProgram_slots]
  have len : (signedAddressCircuit 836 870 windowBits).length = 30 := by decide +kernel
  simp only [len,List.length_cons,List.length_nil]
  have sign := literal_slot_bound (n := 32768) (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)
  rw [ECDSAAdd.Baselines.normalize_slots] at sign
  have bound := fastWindowSign_slots
  omega
def fastCompactProgram (start : Nat) : Straight 32768 start (start+1626836) :=
  relabelStraight WEX.compactPerm (fastBodyProgram start)

theorem fastCompactProgram_support (start : Nat) :
    ChallengeMigration.straightWires (fastCompactProgram start) ⊆ compactSupport := by
  rw [fastCompactProgram,straightWires_relabel]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have hh := fastBodyProgram_support start hv
  rcases List.mem_append.mp hh with ho | hh
  · exact List.mem_range.mpr (WEX.compactPerm_bound v ho)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact List.mem_range.mpr (WEX.compactPerm_bound _ (recycledHot_source i))

theorem fastCompactProgram_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 13 coeffs) (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((fastCompactProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
      (fun s => WEXUnlookup.compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
  have hc : CoherentlyImplementsOn ((fastBodyProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready :=
    fastBodyProgram_coherent coeffs Q hQ hn halias start history
  have h := hc.relabel WEX.compactPerm
  have hr : CoherentlyImplementsOn
      (((fastBodyProgram start).instantiate (readConstant coeffs Q) history).relabel WEX.compactPerm)
      ((relabelState WEX.compactPerm).comp ((Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)).comp
        (relabelState WEX.compactPerm.symm)))
      (fun s => WEXUnlookup.compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
    obtain ⟨cs,aligned,mass⟩ := h
    refine ⟨cs,aligned.imp ?_,mass⟩
    intro b c hb s hs
    apply hb s
    refine ⟨hs.1.1,?_⟩
    intro i
    exact (pull_hot s i).trans (hs.1.2 i)
  have he := hr.congrIdeal (secondIdeal := Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
    (by intro s _; simp [compactState,compactPull,LinearMap.comp_apply,relabelState,ket])
  rw [fastCompactProgram,relabelStraight_instantiate]
  exact he

theorem fastCount_upper : 2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) +
    ccx row ≤ 2230754 := by
  have ha := WEX.literalToffolis_normalize (clearReferenceRow probeRows)
  have hc := (finite23_literal_counts streamLayout probeRows).1.trans
    (tight_finite_literal_counts streamLayout streamLayout_widths streamLayout_nodup probeRows).1
  have hrow : literalToffolis (clearReferenceRow probeRows) = 2158163 := by
    have h0 : literalToffolis (rowAddCode probeRows) = 2156628 := by
      simp only [rowAddCode,literalToffolis_append,wLiteral,literalToffolis,ECDSAAdd.toffoliCount,
        Nat.zero_add,Nat.add_zero,hc]
    rw [WEX.clearReferenceRow_literalToffolis, h0]
  rw [hrow] at ha
  have hs := WEX.fastWindowSign_normalized_counts.1
  have hr := WEXUnlookupWidth13.row_ccx_relation
  omega

def fastNarrow : ModNarrow WEXUnlookup.compactBody 13 where
  records := 1626836
  tBound := 15615278
  credit := 2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row
  program := fastCompactProgram
  coherent := by
    intro coeffs Q hQ hn halias start history
    have ha : WEX.WidthAliased 13 coeffs := by simpa only [WEX.WidthAliased, ModAliased, reducedAddress] using halias
    have h := fastCompactProgram_coherent coeffs Q hQ hn ha start history
    simpa only [Single.BodyValid, WEXUnlookup.compactBody] using h
  wellFormed := by
    intro start
    rw [fastCompactProgram]
    exact (relabelStraight_wellFormed WEX.compactPerm (fastBodyProgram start)).mpr (fastBodyProgram_wellFormed start)
  slots := by
    intro start
    rw [fastCompactProgram,relabelStraight_slots]
    exact (fastBodyProgram_slots_upper start).trans (by rw [WEXUnlookup.compactBody]; decide +kernel)
  wires := by
    intro start
    simpa only [WEXUnlookup.compactBody] using fastCompactProgram_support start
  tCount := by
    intro start read history
    rw [fastCompactProgram,relabelStraight_instantiate,AdaptiveCircuit.relabel_tCount,fastBodyProgram_tCount]
    have h := fastCount_upper
    omega
  zero := by
    intro start
    rw [fastCompactProgram,WEXUnlookup.residue_relabel]
    exact (fastBodyProgram_credit start).1
  count_eq := by
    intro start
    rw [fastCompactProgram,AndGadget.added_relabel]
    exact (fastBodyProgram_credit start).2
end
end ShorECDLP.Entrant.WEXUnlookupWidth13


namespace ShorECDLP.Entrant.WEXUnlookupWidth14
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
open ShorECDLP.Entrant.Schedule33.Flexible
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
attribute [local irreducible] program blockProgram clearProgram addFixed WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  WEX.literalToffolis WEX.normalizeW WEXUnlookup.compactBody ccx Nat.add Nat.mul
def fastMiddleSource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  (fastSignSource.seq (rowSource coeffs Q)).seq fastSignSource

theorem fastMiddle_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 14 coeffs) :
    CoherentlyImplementsOn (fastMiddleSource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (middleState coeffs Q)) LiveReady := by
  have first := composeCoherent fastSign_coherent (rowSource_coherent coeffs Q hQ hn halias)
    (fun s hs => live_write _ s hs)
  exact composeCoherent (f := fun s => rowPointState coeffs Q (signPointState s)) (g := signPointState)
    first fastSign_coherent (fun s hs => live_write _ _ (live_write _ s hs))

def fastBodySource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  (prefixSource.seq (fastMiddleSource coeffs Q)).seq suffixSource

theorem fastBodySource_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 14 coeffs) :
    CoherentlyImplementsOn (fastBodySource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready := by
  have h := composeCoherent WEXUnlookup.prefix_coherent (fastMiddle_coherent coeffs Q hQ hn halias)
    (fun s hs => ⟨windowPrepare_live _ (rootFlip_live s hs.1),prefix_hot s hs.2⟩)
  exact composeCoherent (f := fun s => middleState coeffs Q (prefixState s)) (g := suffixState)
    h WEX.suffix_coherent (fun _ _ => True.intro)
def fastBodyProgram (start : Nat) : Straight 32768 start (start+1692820) :=
  castFinish (by omega)
    (((((prefixProgram start).append (nFastProgram start)).append (addFixed (start+256))).append
      (nFastProgram (start+256+1692308))).append (suffixProgram (start+256+1692308+256)))


theorem fastBodyProgram_run_read (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate read history).run =
      ((prefixSource.seq ((fastSignSource.seq (sourceCode read row)).seq fastSignSource)).seq suffixSource).run := by
  rw [fastBodyProgram,castFinish_instantiate]
  exact five_run read _ _ _ _ _ prefixSource fastSignSource (sourceCode read row) fastSignSource suffixSource
    (prefixProgram_run _ read) (nFastProgram_run _ read) (addFixed_run read _)
    (nFastProgram_run _ read) (suffixProgram_run _ read) history

theorem fastBodyProgram_run (start : Nat) (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate (readConstant coeffs Q) history).run = (fastBodySource coeffs Q).run := by
  have he : fastBodySource coeffs Q =
      ((prefixSource.seq ((fastSignSource.seq (sourceCode (readConstant coeffs Q) row)).seq fastSignSource)).seq suffixSource) := by
    delta fastBodySource fastMiddleSource rowSource
    rfl
  have hr := fastBodyProgram_run_read (readConstant coeffs Q) start history
  exact hr.trans (congrArg AdaptiveCircuit.run he.symm)

theorem fastBodyProgram_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 14 coeffs) (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((fastBodyProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready := by
  obtain ⟨cs,aligned,mass⟩ := fastBodySource_coherent coeffs Q hQ hn halias
  refine ⟨cs,?_,mass⟩
  rw [fastBodyProgram_run]
  exact aligned

theorem fastBodyProgram_credit (start : Nat) : ProgramCredit (fastBodyProgram start)
    (2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row) := by
  let a := ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)
  have hl : ProgramCredit (nFastProgram start) a := WEX.nFastProgram_credit start
  have hr : ProgramCredit (nFastProgram (start+256+1692308)) a := WEX.nFastProgram_credit _
  rw [fastBodyProgram]
  apply credit_cast
  exact five_credit a (ccx row) (prefix_credit start) hl (addFixed_credit (start+256)) hr
    (suffix_credit (start+256+1692308+256))

theorem fastBodyProgram_tCount (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate read history).tCount =
      7*(2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row) := by
  have hc := fastBodyProgram_credit start
  have h := exact_t (fastBodyProgram start) hc.1 read history
  rw [hc.2] at h
  exact h

theorem fastBodyProgram_wellFormed (start : Nat) : (fastBodyProgram start).WellFormed := by
  rw [fastBodyProgram,castFinish_wellFormed]
  apply straight_append_wellFormed
  · apply straight_append_wellFormed
    · apply straight_append_wellFormed
      · exact straight_append_wellFormed _ _ (prefixProgram_wellFormed start) (nFastProgram_wellFormed start)
      · exact addFixed_wellFormed _
    · exact nFastProgram_wellFormed _
  · exact suffixProgram_wellFormed _

theorem fastBodyProgram_support (start : Nat) : ChallengeMigration.straightWires (fastBodyProgram start) ⊆ logicalSupport := by
  have hp : ChallengeMigration.straightWires (prefixProgram start) ⊆ sourceSupport := by
    rw [prefixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  have hs (j : Nat) : ChallengeMigration.straightWires (suffixProgram j) ⊆ sourceSupport := by
    rw [suffixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  rw [fastBodyProgram,support_cast]
  simp only [straightWires_append,List.append_subset]
  exact ⟨⟨⟨⟨hp.trans (List.subset_append_left _ _),(nFastProgram_source _).trans (List.subset_append_left _ _)⟩,
    addFixed_support _⟩,(nFastProgram_source _).trans (List.subset_append_left _ _)⟩,(hs _).trans (List.subset_append_left _ _)⟩

theorem fastBodyProgram_slots_upper (start : Nat) : (fastBodyProgram start).gateSlots ≤ 1100000000 := by
  have hr := row_slots_upper (start+256)
  rw [fastBodyProgram,castFinish_gateSlots]
  simp only [Straight.gateSlots_append,nFastProgram_slots,addFixed,castFinish_gateSlots,
    prefixProgram,suffixProgram,literalProgram_slots]
  have len : (signedAddressCircuit 836 870 windowBits).length = 30 := by decide +kernel
  simp only [len,List.length_cons,List.length_nil]
  have sign := literal_slot_bound (n := 32768) (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)
  rw [ECDSAAdd.Baselines.normalize_slots] at sign
  have bound := fastWindowSign_slots
  omega
def fastCompactProgram (start : Nat) : Straight 32768 start (start+1692820) :=
  relabelStraight WEX.compactPerm (fastBodyProgram start)

theorem fastCompactProgram_support (start : Nat) :
    ChallengeMigration.straightWires (fastCompactProgram start) ⊆ compactSupport := by
  rw [fastCompactProgram,straightWires_relabel]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have hh := fastBodyProgram_support start hv
  rcases List.mem_append.mp hh with ho | hh
  · exact List.mem_range.mpr (WEX.compactPerm_bound v ho)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact List.mem_range.mpr (WEX.compactPerm_bound _ (recycledHot_source i))

theorem fastCompactProgram_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (halias : WEX.WidthAliased 14 coeffs) (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((fastCompactProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
      (fun s => WEXUnlookup.compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
  have hc : CoherentlyImplementsOn ((fastBodyProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready :=
    fastBodyProgram_coherent coeffs Q hQ hn halias start history
  have h := hc.relabel WEX.compactPerm
  have hr : CoherentlyImplementsOn
      (((fastBodyProgram start).instantiate (readConstant coeffs Q) history).relabel WEX.compactPerm)
      ((relabelState WEX.compactPerm).comp ((Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)).comp
        (relabelState WEX.compactPerm.symm)))
      (fun s => WEXUnlookup.compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
    obtain ⟨cs,aligned,mass⟩ := h
    refine ⟨cs,aligned.imp ?_,mass⟩
    intro b c hb s hs
    apply hb s
    refine ⟨hs.1.1,?_⟩
    intro i
    exact (pull_hot s i).trans (hs.1.2 i)
  have he := hr.congrIdeal (secondIdeal := Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
    (by intro s _; simp [compactState,compactPull,LinearMap.comp_apply,relabelState,ket])
  rw [fastCompactProgram,relabelStraight_instantiate]
  exact he

theorem fastCount_upper : 2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) +
    ccx row ≤ 2296738 := by
  have ha := WEX.literalToffolis_normalize (clearReferenceRow probeRows)
  have hc := (finite23_literal_counts streamLayout probeRows).1.trans
    (tight_finite_literal_counts streamLayout streamLayout_widths streamLayout_nodup probeRows).1
  have hrow : literalToffolis (clearReferenceRow probeRows) = 2158163 := by
    have h0 : literalToffolis (rowAddCode probeRows) = 2156628 := by
      simp only [rowAddCode,literalToffolis_append,wLiteral,literalToffolis,ECDSAAdd.toffoliCount,
        Nat.zero_add,Nat.add_zero,hc]
    rw [WEX.clearReferenceRow_literalToffolis, h0]
  rw [hrow] at ha
  have hs := WEX.fastWindowSign_normalized_counts.1
  have hr := WEXUnlookupWidth14.row_ccx_relation
  omega

def fastNarrow : ModNarrow WEXUnlookup.compactBody 14 where
  records := 1692820
  tBound := 16077166
  credit := 2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row
  program := fastCompactProgram
  coherent := by
    intro coeffs Q hQ hn halias start history
    have ha : WEX.WidthAliased 14 coeffs := by simpa only [WEX.WidthAliased, ModAliased, reducedAddress] using halias
    have h := fastCompactProgram_coherent coeffs Q hQ hn ha start history
    simpa only [Single.BodyValid, WEXUnlookup.compactBody] using h
  wellFormed := by
    intro start
    rw [fastCompactProgram]
    exact (relabelStraight_wellFormed WEX.compactPerm (fastBodyProgram start)).mpr (fastBodyProgram_wellFormed start)
  slots := by
    intro start
    rw [fastCompactProgram,relabelStraight_slots]
    exact (fastBodyProgram_slots_upper start).trans (by rw [WEXUnlookup.compactBody]; decide +kernel)
  wires := by
    intro start
    simpa only [WEXUnlookup.compactBody] using fastCompactProgram_support start
  tCount := by
    intro start read history
    rw [fastCompactProgram,relabelStraight_instantiate,AdaptiveCircuit.relabel_tCount,fastBodyProgram_tCount]
    have h := fastCount_upper
    omega
  zero := by
    intro start
    rw [fastCompactProgram,WEXUnlookup.residue_relabel]
    exact (fastBodyProgram_credit start).1
  count_eq := by
    intro start
    rw [fastCompactProgram,AndGadget.added_relabel]
    exact (fastBodyProgram_credit start).2
end
end ShorECDLP.Entrant.WEXUnlookupWidth14


namespace ShorECDLP.Entrant.WEXUnlookup.Width15Fast
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
open ShorECDLP.Entrant.Schedule33.Flexible
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
attribute [local irreducible] program blockProgram clearProgram addFixed WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  WEX.literalToffolis WEX.normalizeW WEXUnlookup.compactBody ccx Nat.add Nat.mul
def fastMiddleSource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  (fastSignSource.seq (rowSource coeffs Q)).seq fastSignSource

theorem fastMiddle_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    :
    CoherentlyImplementsOn (fastMiddleSource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (middleState coeffs Q)) LiveReady := by
  have first := composeCoherent fastSign_coherent (rowSource_coherent coeffs Q hQ hn)
    (fun s hs => live_write _ s hs)
  exact composeCoherent (f := fun s => rowPointState coeffs Q (signPointState s)) (g := signPointState)
    first fastSign_coherent (fun s hs => live_write _ _ (live_write _ s hs))

def fastBodySource (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point) : AdaptiveCircuit :=
  (prefixSource.seq (fastMiddleSource coeffs Q)).seq suffixSource

theorem fastBodySource_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    :
    CoherentlyImplementsOn (fastBodySource coeffs Q) (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready := by
  have h := composeCoherent WEXUnlookup.prefix_coherent (fastMiddle_coherent coeffs Q hQ hn)
    (fun s hs => ⟨windowPrepare_live _ (rootFlip_live s hs.1),prefix_hot s hs.2⟩)
  exact composeCoherent (f := fun s => middleState coeffs Q (prefixState s)) (g := suffixState)
    h WEX.suffix_coherent (fun _ _ => True.intro)
def fastBodyProgram (start : Nat) : Straight 32768 start (start+1824788) :=
  castFinish (by omega)
    (((((prefixProgram start).append (nFastProgram start)).append (addFixed (start+256))).append
      (nFastProgram (start+256+1824276))).append (suffixProgram (start+256+1824276+256)))


theorem fastBodyProgram_run_read (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate read history).run =
      ((prefixSource.seq ((fastSignSource.seq (sourceCode read row)).seq fastSignSource)).seq suffixSource).run := by
  rw [fastBodyProgram,castFinish_instantiate]
  exact five_run read _ _ _ _ _ prefixSource fastSignSource (sourceCode read row) fastSignSource suffixSource
    (prefixProgram_run _ read) (nFastProgram_run _ read) (addFixed_run read _)
    (nFastProgram_run _ read) (suffixProgram_run _ read) history

theorem fastBodyProgram_run (start : Nat) (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate (readConstant coeffs Q) history).run = (fastBodySource coeffs Q).run := by
  have he : fastBodySource coeffs Q =
      ((prefixSource.seq ((fastSignSource.seq (sourceCode (readConstant coeffs Q) row)).seq fastSignSource)).seq suffixSource) := by
    delta fastBodySource fastMiddleSource rowSource
    rfl
  have hr := fastBodyProgram_run_read (readConstant coeffs Q) start history
  exact hr.trans (congrArg AdaptiveCircuit.run he.symm)

theorem fastBodyProgram_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((fastBodyProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready := by
  obtain ⟨cs,aligned,mass⟩ := fastBodySource_coherent coeffs Q hQ hn
  refine ⟨cs,?_,mass⟩
  rw [fastBodyProgram_run]
  exact aligned

theorem fastBodyProgram_credit (start : Nat) : ProgramCredit (fastBodyProgram start)
    (2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row) := by
  let a := ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)
  have hl : ProgramCredit (nFastProgram start) a := WEX.nFastProgram_credit start
  have hr : ProgramCredit (nFastProgram (start+256+1824276)) a := WEX.nFastProgram_credit _
  rw [fastBodyProgram]
  apply credit_cast
  exact five_credit a (ccx row) (prefix_credit start) hl (addFixed_credit (start+256)) hr
    (suffix_credit (start+256+1824276+256))

theorem fastBodyProgram_tCount (read : ConstantBit 32768 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((fastBodyProgram start).instantiate read history).tCount =
      7*(2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row) := by
  have hc := fastBodyProgram_credit start
  have h := exact_t (fastBodyProgram start) hc.1 read history
  rw [hc.2] at h
  exact h

theorem fastBodyProgram_wellFormed (start : Nat) : (fastBodyProgram start).WellFormed := by
  rw [fastBodyProgram,castFinish_wellFormed]
  apply straight_append_wellFormed
  · apply straight_append_wellFormed
    · apply straight_append_wellFormed
      · exact straight_append_wellFormed _ _ (prefixProgram_wellFormed start) (nFastProgram_wellFormed start)
      · exact addFixed_wellFormed _
    · exact nFastProgram_wellFormed _
  · exact suffixProgram_wellFormed _

theorem fastBodyProgram_support (start : Nat) : ChallengeMigration.straightWires (fastBodyProgram start) ⊆ logicalSupport := by
  have hp : ChallengeMigration.straightWires (prefixProgram start) ⊆ sourceSupport := by
    rw [prefixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  have hs (j : Nat) : ChallengeMigration.straightWires (suffixProgram j) ⊆ sourceSupport := by
    rw [suffixProgram,straightWires_append,literalProgram_support,literalProgram_support]
    decide +kernel
  rw [fastBodyProgram,support_cast]
  simp only [straightWires_append,List.append_subset]
  exact ⟨⟨⟨⟨hp.trans (List.subset_append_left _ _),(nFastProgram_source _).trans (List.subset_append_left _ _)⟩,
    addFixed_support _⟩,(nFastProgram_source _).trans (List.subset_append_left _ _)⟩,(hs _).trans (List.subset_append_left _ _)⟩

attribute [local irreducible] WEX.literalSlotSum WEX.portTotal WEX.traversals in
theorem fastBodyProgram_slots_upper (start : Nat) : (fastBodyProgram start).gateSlots ≤ 2000000000 := by
  rw [fastBodyProgram,castFinish_gateSlots]
  simp only [Straight.gateSlots_append,nFastProgram_slots,addFixed_slots,
    prefixProgram,suffixProgram,literalProgram_slots]
  have len : (signedAddressCircuit 836 870 windowBits).length = 30 := by decide +kernel
  simp only [len,List.length_cons,List.length_nil]
  have hc := WEX.codeSlots_bound windowBits (normalizeW (clearReferenceRow probeRows))
  rw [literalSlotSum_normalize,portTotal_normalize,traversals_normalize] at hc
  have hl := WEX.clearReferenceRow_literal_slots_bound
  have hp := WEX.clearReferenceRow_portTotal
  have ht := WEX.clearReferenceRow_traversals
  rw [traversals_normalize] at ht
  rw [ht] at hc
  have sign := literal_slot_bound (n := 32768) (ECDSAAdd.Baselines.normalizeProgram fastWindowSignProgram)
  rw [ECDSAAdd.Baselines.normalize_slots] at sign
  have bound := fastWindowSign_slots
  norm_num [windowBits] at hc
  simp only [windowBits]
  omega
def fastCompactProgram (start : Nat) : Straight 32768 start (start+1824788) :=
  relabelStraight WEX.compactPerm (fastBodyProgram start)

theorem fastCompactProgram_support (start : Nat) :
    ChallengeMigration.straightWires (fastCompactProgram start) ⊆ compactSupport := by
  rw [fastCompactProgram,straightWires_relabel]
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have hh := fastBodyProgram_support start hv
  rcases List.mem_append.mp hh with ho | hh
  · exact List.mem_range.mpr (WEX.compactPerm_bound v ho)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact List.mem_range.mpr (WEX.compactPerm_bound _ (recycledHot_source i))

theorem fastCompactProgram_coherent (coeffs : Fin 32768 → PointCoeff) (Q : Secp256k1.Point)
    (hQ : order • Q = 0) (hn : ∀ a, constantPoint Q (coeffs a) ≠ 0)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((fastCompactProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
      (fun s => WEXUnlookup.compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
  have hc : CoherentlyImplementsOn ((fastBodyProgram start).instantiate (readConstant coeffs Q) history)
      (Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)) Ready :=
    fastBodyProgram_coherent coeffs Q hQ hn start history
  have h := hc.relabel WEX.compactPerm
  have hr : CoherentlyImplementsOn
      (((fastBodyProgram start).instantiate (readConstant coeffs Q) history).relabel WEX.compactPerm)
      ((relabelState WEX.compactPerm).comp ((Finsupp.lmapDomain ℂ ℂ (bodyState coeffs Q)).comp
        (relabelState WEX.compactPerm.symm)))
      (fun s => WEXUnlookup.compactReady s ∧ ∃ P, pointStateCoordinates s = fig14PointEncoding P) := by
    obtain ⟨cs,aligned,mass⟩ := h
    refine ⟨cs,aligned.imp ?_,mass⟩
    intro b c hb s hs
    apply hb s
    refine ⟨hs.1.1,?_⟩
    intro i
    exact (pull_hot s i).trans (hs.1.2 i)
  have he := hr.congrIdeal (secondIdeal := Finsupp.lmapDomain ℂ ℂ (compactState coeffs Q))
    (by intro s _; simp [compactState,compactPull,LinearMap.comp_apply,relabelState,ket])
  rw [fastCompactProgram,relabelStraight_instantiate]
  exact he

theorem fastCount_upper : 2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) +
    ccx row ≤ 2428706 := by
  have ha := WEX.literalToffolis_normalize (clearReferenceRow probeRows)
  have hc := (finite23_literal_counts streamLayout probeRows).1.trans
    (tight_finite_literal_counts streamLayout streamLayout_widths streamLayout_nodup probeRows).1
  have hrow : literalToffolis (clearReferenceRow probeRows) = 2158163 := by
    have h0 : literalToffolis (rowAddCode probeRows) = 2156628 := by
      simp only [rowAddCode,literalToffolis_append,wLiteral,literalToffolis,ECDSAAdd.toffoliCount,
        Nat.zero_add,Nat.add_zero,hc]
    rw [WEX.clearReferenceRow_literalToffolis, h0]
  rw [hrow] at ha
  have hs := WEX.fastWindowSign_normalized_counts.1
  have hr := WEXUnlookup.row_ccx_relation
  omega

def fastNarrow : ModNarrow WEXUnlookup.compactBody 15 where
  records := 1824788
  tBound := 17000942
  credit := 2 * ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram WEX.fastWindowSignProgram) + ccx row
  program := fastCompactProgram
  coherent := by
    intro coeffs Q hQ hn _ start history
    have h := fastCompactProgram_coherent coeffs Q hQ hn start history
    simpa only [Single.BodyValid, WEXUnlookup.compactBody] using h
  wellFormed := by
    intro start
    rw [fastCompactProgram]
    exact (relabelStraight_wellFormed WEX.compactPerm (fastBodyProgram start)).mpr (fastBodyProgram_wellFormed start)
  slots := by
    intro start
    rw [fastCompactProgram,relabelStraight_slots]
    exact (fastBodyProgram_slots_upper start).trans (by rw [WEXUnlookup.compactBody])
  wires := by
    intro start
    simpa only [WEXUnlookup.compactBody] using fastCompactProgram_support start
  tCount := by
    intro start read history
    rw [fastCompactProgram,relabelStraight_instantiate,AdaptiveCircuit.relabel_tCount,fastBodyProgram_tCount]
    have h := fastCount_upper
    omega
  zero := by
    intro start
    rw [fastCompactProgram,WEXUnlookup.residue_relabel]
    exact (fastBodyProgram_credit start).1
  count_eq := by
    intro start
    rw [fastCompactProgram,AndGadget.added_relabel]
    exact (fastBodyProgram_credit start).2
end
end ShorECDLP.Entrant.WEXUnlookup.Width15Fast


namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
variable [body : Single.WindowBody] [ledger : Single.ProducerResources body] [cover : SupportCover body ledger]
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000


end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible

namespace ShorECDLP.Entrant.Schedule29Seventeen247.Flexible.FastClearFinal
open Quantum ShorECDLP.Secp256k1 ShorECDLP.Challenge AndGadget WEXCredit
open ShorECDLP.Paper2607_13816 ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.Single ShorECDLP.Entrant.Single.Distribution
open ShorECDLP.Entrant.Schedule33.Flexible
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] WEXUnlookupWidth13.compactProgram WEXUnlookupWidth14.compactProgram
  WEXUnlookupWidth13.bodyProgram WEXUnlookupWidth14.bodyProgram
  WEXUnlookupWidth13.ccx WEXUnlookupWidth14.ccx
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount
  WEX.literalToffolis WEX.normalizeW Nat.add Nat.mul AndGadget.added

def narrow13 : ModNarrow WEXUnlookup.compactBody 13 := WEXUnlookupWidth13.fastNarrow
def narrow14 : ModNarrow WEXUnlookup.compactBody 14 := WEXUnlookupWidth14.fastNarrow
def narrow15 : ModNarrow WEXUnlookup.compactBody 15 := WEXUnlookup.Width15Fast.fastNarrow


attribute [local irreducible] narrow14 narrow15
local instance bodyInstance : Single.WindowBody := WEXUnlookup.compactBody
local instance resourcesInstance : Single.ProducerResources bodyInstance :=
  Single.ProducerResources.ofBody WEXUnlookup.compactBody
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; decide +kernel)
    (by change (1 : Wire) ∈ resetWires; decide +kernel)
local instance coverInstance : SupportCover bodyInstance resourcesInstance := ⟨by intro w hw; exact hw⟩
local instance programInstance : Programs bodyInstance := triPrograms narrow13 narrow14 narrow15



def entry : StraightEntry := fourEntry 1938 1939 Flexible.entry

end
end ShorECDLP.Entrant.Schedule29Seventeen247.Flexible.FastClearFinal

end
