import ShorECDLP.Submission.«2607_13816».Challenge.C2Count

/-!
# C2c: the Toffoli-free transform of a straight-line program

Design: `research/notes/C2-design.md` §3.1–3.2 and §8, reviewed in `research/notes/review-C2.md`; domain D-025.

* `c2Transform w p c f` replaces every literal `CCX a b t` of `p : Straight n s e` by Jones's Toffoli
  `c2JonesStraight n _ a b t w` (`Challenge/C2Gadget.lean`) on the scratch wire `w`. Every other node stays:
  literal `X`, `H`, `CX` and `P` gates, constant-controlled (`whenBit`) gates, record-controlled gates and
  measurements. The transform starts at the new cursor `c`, and `f : Fin s → Fin c` sends each incoming old
  record to its new index. A record guard `i` reads `f i`. An inserted Jones measurement keeps every earlier
  record (`c2ShiftMap`), and an old measurement appends its own record (`c2MeasureMap`).
* `c2Program w p` is the transform from `p`'s own cursor `s`, with the incoming records kept in place.
* The record-index map. `c2RecordMap p c f : Fin e → Fin (c2Cursor p c)` is the map threaded to the end of `p`.
  `c2RecordIndex p : Nat → Nat` is its total form for `c2Program`. It is the identity below `s`
  (`c2RecordIndex_of_lt`) and strictly monotone (`c2RecordIndex_strictMono`). At and past the old final cursor
  `e` it is `i ↦ i + literalCCX p` (`c2RecordIndex_of_ge`), and on old records it equals the threaded map
  (`c2RecordMap_self`).
* Resources, for every read and incoming history. The final cursor is `e + literalCCX p` (`c2Cursor_self`).
  `gateSlots` grows by `14 * literalCCX p` and `measurementCount` by `literalCCX p`. The worst-path T count
  falls by exactly `2 * literalCCX p` (`c2Program_tCount`), because every literal `CCX` runs on every path.
* A well-formed `p` with `w ∉ straightWires p` gives a well-formed transform (`c2Program_wellFormed`), whose
  support adds only `w` (`c2Program_straightWires`). No literal `CCX` remains (`literalCCX_c2Program`).
* `c2Entry w E` transforms a `StraightEntry`. `o3bJEntry := c2Entry 839 o3bEntry` instantiates it at R34,
  with its resource bounds. Its success transfer (C2d) and certificate (C2e) remain open.

All statements are proved once by induction over `Straight` and then instantiated (research/BRIEF.md §10).
-/

namespace ShorECDLP.Paper2607_13816.ChallengeMigration
open ShorECDLP Quantum ShorECDLP.Challenge ShorECDLP.Secp256k1

/-! ## Literal Toffolis among template gates -/

/-- A template gate with a nonzero literal-Toffoli weight is a literal `CCX`. -/
theorem c2_eq_ccx_of_templateLiteralCCX {n : Nat} {g : TemplateGate n} (hg : templateLiteralCCX g ≠ 0) :
    ∃ a b t, g = .literal (.CCX a b t) := by
  cases g with
  | literal g =>
    cases g with
    | CCX a b t => exact ⟨a, b, t, rfl⟩
    | X q => exact absurd rfl hg
    | H q => exact absurd rfl hg
    | CX q r => exact absurd rfl hg
    | P d k q => exact absurd rfl hg
  | whenBit r v g => exact absurd rfl hg

/-! ## The new cursor -/

/-- The new final cursor of the transform of `p` from the new cursor `c`. Each measurement and each literal
`CCX` (one Jones measurement) adds one record. -/
def c2Cursor {n : Nat} : {s e : Nat} → Straight n s e → Nat → Nat
  | _, _, .done, c => c
  | _, _, .gate g next, c => c2Cursor next (c + templateLiteralCCX g)
  | _, _, .recordGate _ _ _ next, c => c2Cursor next c
  | _, _, .measure _ next, c => c2Cursor next (c + 1)

theorem c2Cursor_eq {n s e : Nat} (p : Straight n s e) (c : Nat) :
    c2Cursor p c = c + (e - s) + literalCCX p := by
  induction p generalizing c with
  | done => simp only [c2Cursor, literalCCX, Nat.sub_self, Nat.add_zero]
  | gate g next ih => rw [c2Cursor, ih, literalCCX]; omega
  | recordGate i v g next ih => rw [c2Cursor, ih, literalCCX]
  | measure q next ih =>
    have := next.cursor_mono
    rw [c2Cursor, ih, literalCCX]
    omega

/-- **The final cursor.** From its own cursor `s`, the transform of `p` ends at `e + literalCCX p`. -/
theorem c2Cursor_self {n s e : Nat} (p : Straight n s e) : c2Cursor p s = e + literalCCX p := by
  rw [c2Cursor_eq]
  have := p.cursor_mono
  omega

theorem c2Cursor_ccx {n s e : Nat} (a b t : Wire) (next : Straight n s e) (c : Nat) :
    c2Cursor next (c+1) = c2Cursor (.gate (.literal (.CCX a b t)) next) c := rfl

theorem c2Cursor_gate {n s e : Nat} {g : TemplateGate n} (hg : templateLiteralCCX g = 0)
    (next : Straight n s e) (c : Nat) : c2Cursor next c = c2Cursor (.gate g next) c := by
  rw [c2Cursor, hg, Nat.add_zero]

theorem c2Cursor_recordGate {n s e : Nat} (i : Fin s) (v : Bool) (g : Gate) (next : Straight n s e)
    (c : Nat) : c2Cursor next c = c2Cursor (.recordGate i v g next) c := rfl

theorem c2Cursor_measure {n s e : Nat} (q : Wire) (next : Straight n (s+1) e) (c : Nat) :
    c2Cursor next (c+1) = c2Cursor (.measure q next) c := rfl

/-! ## Threading the record map -/

/-- After an inserted Jones measurement: every old record keeps its new index, now below a cursor one higher. -/
def c2ShiftMap {s c : Nat} (f : Fin s → Fin c) : Fin s → Fin (c+1) := fun i => (f i).castSucc

/-- After an old measurement: its record `s` goes to the new cursor `c`, and earlier records keep their
new indices. -/
def c2MeasureMap {s c : Nat} (f : Fin s → Fin c) : Fin (s+1) → Fin (c+1) :=
  Fin.lastCases (motive := fun _ => Fin (c+1)) (Fin.last c) (fun i => (f i).castSucc)

theorem c2MeasureMap_last {s c : Nat} (f : Fin s → Fin c) : c2MeasureMap f (Fin.last s) = Fin.last c := by
  rw [c2MeasureMap, Fin.lastCases_last]

theorem c2MeasureMap_castSucc {s c : Nat} (f : Fin s → Fin c) (i : Fin s) :
    c2MeasureMap f i.castSucc = (f i).castSucc := by
  rw [c2MeasureMap, Fin.lastCases_castSucc]

/-- Compatible histories stay compatible across an inserted Jones measurement, whatever its outcome `m`. -/
theorem c2ShiftMap_compat {s c : Nat} {f : Fin s → Fin c} {h : Fin s → Bool} {h' : Fin c → Bool}
    (hh : ∀ i, h' (f i) = h i) (m : Bool) (i : Fin s) :
    (Fin.lastCases m h' : Fin (c+1) → Bool) (c2ShiftMap f i) = h i := by
  simp only [c2ShiftMap, Fin.lastCases_castSucc, hh]

/-- Compatible histories stay compatible across an old measurement with the same outcome `b` on both sides. -/
theorem c2MeasureMap_compat {s c : Nat} {f : Fin s → Fin c} {h : Fin s → Bool} {h' : Fin c → Bool}
    (hh : ∀ i, h' (f i) = h i) (b : Bool) (i : Fin (s+1)) :
    (Fin.lastCases b h' : Fin (c+1) → Bool) (c2MeasureMap f i) = (Fin.lastCases b h : Fin (s+1) → Bool) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [c2MeasureMap_last, Fin.lastCases_last]
  · simp only [c2MeasureMap_castSucc, Fin.lastCases_castSucc, hh]

/-! ## The transform -/

/-- **The Toffoli-free transform.** `c2Transform w p c f` replaces each literal `CCX a b t` of `p` by Jones's
Toffoli `c2JonesStraight n c a b t w` on the scratch wire `w` and keeps every other node. It starts at the new
cursor `c`; `f` sends each incoming old record to its new index, and a record guard `i` reads `f i`. -/
def c2Transform {n : Nat} (w : Wire) : {s e : Nat} → (p : Straight n s e) → (c : Nat) →
    (Fin s → Fin c) → Straight n c (c2Cursor p c)
  | _, _, .done, _, _ => .done
  | _, _, .gate (.literal (.CCX a b t)) next, c, f =>
      (c2JonesStraight n c a b t w).append (c2Transform w next (c+1) (c2ShiftMap f))
  | _, _, .gate (.literal (.X q)) next, c, f => .gate (.literal (.X q)) (c2Transform w next c f)
  | _, _, .gate (.literal (.H q)) next, c, f => .gate (.literal (.H q)) (c2Transform w next c f)
  | _, _, .gate (.literal (.CX q r)) next, c, f => .gate (.literal (.CX q r)) (c2Transform w next c f)
  | _, _, .gate (.literal (.P d k q)) next, c, f => .gate (.literal (.P d k q)) (c2Transform w next c f)
  | _, _, .gate (.whenBit r v g) next, c, f => .gate (.whenBit r v g) (c2Transform w next c f)
  | _, _, .recordGate i v g next, c, f => .recordGate (f i) v g (c2Transform w next c f)
  | _, _, .measure q next, c, f => .measure q (c2Transform w next (c+1) (c2MeasureMap f))

/-- The transform of `p` from its own cursor `s`; the incoming records keep their indices. -/
def c2Program {n s e : Nat} (w : Wire) (p : Straight n s e) : Straight n s (c2Cursor p s) :=
  c2Transform w p s (fun i => i)

/-! ### One node at a time

Each equation carries an explicit `castFinish`, so its right side has its own cursor type and the counters'
equations apply to it unchanged. -/

theorem c2Transform_done {n s : Nat} (w : Wire) (c : Nat) (f : Fin s → Fin c) :
    c2Transform (n := n) w (.done : Straight n s s) c f = .done := rfl

theorem c2Transform_ccx {n s e : Nat} (w a b t : Wire) (next : Straight n s e) (c : Nat)
    (f : Fin s → Fin c) :
    c2Transform w (.gate (.literal (.CCX a b t)) next) c f =
      castFinish (c2Cursor_ccx a b t next c)
        ((c2JonesStraight n c a b t w).append (c2Transform w next (c+1) (c2ShiftMap f))) := rfl

theorem c2Transform_gate {n s e : Nat} (w : Wire) {g : TemplateGate n} (hg : templateLiteralCCX g = 0)
    (next : Straight n s e) (c : Nat) (f : Fin s → Fin c) :
    c2Transform w (.gate g next) c f =
      castFinish (c2Cursor_gate hg next c) (.gate g (c2Transform w next c f)) := by
  cases g with
  | literal g =>
    cases g with
    | CCX a b t => exact absurd hg Nat.one_ne_zero
    | X q => rfl
    | H q => rfl
    | CX q r => rfl
    | P d k q => rfl
  | whenBit r v g => rfl

theorem c2Transform_recordGate {n s e : Nat} (w : Wire) (i : Fin s) (v : Bool) (g : Gate)
    (next : Straight n s e) (c : Nat) (f : Fin s → Fin c) :
    c2Transform w (.recordGate i v g next) c f =
      castFinish (c2Cursor_recordGate i v g next c) (.recordGate (f i) v g (c2Transform w next c f)) := rfl

theorem c2Transform_measure {n s e : Nat} (w q : Wire) (next : Straight n (s+1) e) (c : Nat)
    (f : Fin s → Fin c) :
    c2Transform w (.measure q next) c f =
      castFinish (c2Cursor_measure q next c) (.measure q (c2Transform w next (c+1) (c2MeasureMap f))) := rfl

/-! ### Instantiation, one node at a time (for the transfer, C2d) -/

theorem c2Transform_instantiate_ccx {n s e : Nat} (w a b t : Wire) (next : Straight n s e) (c : Nat)
    (f : Fin s → Fin c) (read : ConstantBit n → Bool) (h' : Fin c → Bool) :
    (c2Transform w (.gate (.literal (.CCX a b t)) next) c f).instantiate read h' =
      ((c2JonesStraight n c a b t w).append (c2Transform w next (c+1) (c2ShiftMap f))).instantiate read h' := by
  rw [c2Transform_ccx, castFinish_instantiate]

theorem c2Transform_instantiate_gate {n s e : Nat} (w : Wire) {g : TemplateGate n}
    (hg : templateLiteralCCX g = 0) (next : Straight n s e) (c : Nat) (f : Fin s → Fin c)
    (read : ConstantBit n → Bool) (h' : Fin c → Bool) :
    (c2Transform w (.gate g next) c f).instantiate read h' =
      .unitary (g.instantiate read) ((c2Transform w next c f).instantiate read h') := by
  rw [c2Transform_gate w hg, castFinish_instantiate]
  rfl

theorem c2Transform_instantiate_recordGate {n s e : Nat} (w : Wire) (i : Fin s) (v : Bool) (g : Gate)
    (next : Straight n s e) (c : Nat) (f : Fin s → Fin c) (read : ConstantBit n → Bool) (h' : Fin c → Bool) :
    (c2Transform w (.recordGate i v g next) c f).instantiate read h' =
      .unitary (if h' (f i) = v then [g] else []) ((c2Transform w next c f).instantiate read h') := by
  rw [c2Transform_recordGate, castFinish_instantiate]
  rfl

theorem c2Transform_instantiate_measure {n s e : Nat} (w q : Wire) (next : Straight n (s+1) e) (c : Nat)
    (f : Fin s → Fin c) (read : ConstantBit n → Bool) (h' : Fin c → Bool) :
    (c2Transform w (.measure q next) c f).instantiate read h' =
      .xMeasureReset q ((c2Transform w next (c+1) (c2MeasureMap f)).instantiate read (Fin.lastCases false h'))
        ((c2Transform w next (c+1) (c2MeasureMap f)).instantiate read (Fin.lastCases true h')) := by
  rw [c2Transform_measure, castFinish_instantiate]
  rfl

/-! ## Jones's Toffoli in front of a continuation -/

theorem c2_literalGates_append {n a b d : Nat} (gs : List Gate) (p : Straight n a b) (q : Straight n b d) :
    (literalGates gs p).append q = literalGates gs (p.append q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [literalGates, Straight.append, ih]

theorem c2_recordGates_append {n a b d : Nat} (i : Fin a) (gs : Circuit) (p : Straight n a b)
    (q : Straight n b d) : (recordGates i gs p).append q = recordGates i gs (p.append q) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [recordGates, Straight.append, ih]

/-- Jones's Toffoli in front of a continuation `q`: the twelve literal gates, the X-measurement of the scratch,
and the controlled-Z correction guarded by the new record. -/
theorem c2JonesStraight_append {n c e : Nat} (a b t w : Wire) (q : Straight n (c+1) e) :
    (c2JonesStraight n c a b t w).append q =
      literalGates (c2AndGadget a b w ++ [.CX w t])
        (.measure w (recordGates (Fin.last c) (controlledZ a b) q)) := by
  rw [c2JonesStraight, c2_literalGates_append, andEraseProgram]
  simp only [Straight.append, c2_recordGates_append]

theorem c2_tCount_controlledZ_ite (a b : Wire) (x : Bool) :
    ShorECDLP.tCount (if x then controlledZ a b else []) = 0 := by
  cases x <;> rfl

/-- The fragment costs 5 T in front of the worse of its two continuations. -/
theorem c2JonesStraight_append_tCount {n c e : Nat} (a b t w : Wire) (q : Straight n (c+1) e)
    (read : ConstantBit n → Bool) (h' : Fin c → Bool) :
    (((c2JonesStraight n c a b t w).append q).instantiate read h').tCount =
      5 + max (q.instantiate read (Fin.lastCases false h')).tCount
        (q.instantiate read (Fin.lastCases true h')).tCount := by
  rw [c2JonesStraight_append, literalGates_tCount, ShorECDLP.tCount_append, c2AndGadget_tCount]
  simp only [Straight.instantiate, AdaptiveCircuit.tCount, recordGates_tCount, c2_tCount_controlledZ_ite,
    Nat.zero_add]
  rfl

theorem literalCCX_c2JonesStraight (n c : Nat) (a b t w : Wire) :
    literalCCX (c2JonesStraight n c a b t w) = 0 := by
  rw [c2JonesStraight, literalCCX_literalGates, literalCCX_andEraseProgram]
  simp [c2AndGadget, c2AndDiag, c2ToffoliWeight]

/-! ## Gate slots, measurements and T -/

theorem c2Transform_gateSlots {n s e : Nat} (w : Wire) (p : Straight n s e) (c : Nat) (f : Fin s → Fin c) :
    (c2Transform w p c f).gateSlots = p.gateSlots + 14 * literalCCX p := by
  induction p generalizing c with
  | done => rfl
  | gate g next ih =>
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_gate w hg, castFinish_gateSlots, Straight.gateSlots, Straight.gateSlots, ih,
        literalCCX, hg]
      omega
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      rw [c2Transform_ccx, castFinish_gateSlots, Straight.gateSlots_append, c2JonesStraight_slots, ih,
        Straight.gateSlots, literalCCX]
      simp only [templateLiteralCCX, c2ToffoliWeight]
      omega
  | recordGate i v g next ih =>
    rw [c2Transform_recordGate, castFinish_gateSlots, Straight.gateSlots, Straight.gateSlots, ih, literalCCX]
    omega
  | measure q next ih =>
    rw [c2Transform_measure, castFinish_gateSlots, Straight.gateSlots, Straight.gateSlots, ih, literalCCX]

theorem c2Transform_measurementCount {n s e : Nat} (w : Wire) (p : Straight n s e) (c : Nat)
    (f : Fin s → Fin c) (read : ConstantBit n → Bool) (h' : Fin c → Bool) :
    ((c2Transform w p c f).instantiate read h').measurementCount = (e - s) + literalCCX p := by
  rw [Straight.measurementCount, c2Cursor_eq]
  omega

/-- **The T count.** On compatible histories (`h' ∘ f = h`), the transform costs exactly `2 * literalCCX p`
less T than `p`, on the worst path. Each Jones gadget costs 5 against 7 on both of its outcomes, and the record
guards of both programs take the same branch. -/
theorem c2Transform_tCount {n s e : Nat} (w : Wire) (p : Straight n s e) (c : Nat) (f : Fin s → Fin c)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (h' : Fin c → Bool) (hh : ∀ i, h' (f i) = h i) :
    ((c2Transform w p c f).instantiate read h').tCount + 2 * literalCCX p =
      (p.instantiate read h).tCount := by
  induction p generalizing c with
  | done => rfl
  | gate g next ih =>
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_instantiate_gate w hg]
      have hn := ih c f h h' hh
      simp only [Straight.instantiate, AdaptiveCircuit.tCount, literalCCX, hg, Nat.zero_add]
      omega
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      rw [c2Transform_instantiate_ccx, c2JonesStraight_append_tCount]
      have h0 := ih (c+1) (c2ShiftMap f) h (Fin.lastCases false h') (c2ShiftMap_compat hh false)
      have h1 := ih (c+1) (c2ShiftMap f) h (Fin.lastCases true h') (c2ShiftMap_compat hh true)
      have hl : literalCCX (Straight.gate (.literal (.CCX a b t)) next) = 1 + literalCCX next := rfl
      have ht : ((Straight.gate (.literal (.CCX a b t)) next).instantiate read h).tCount =
          7 + (next.instantiate read h).tCount := rfl
      rw [hl, ht, Nat.max_def]
      split <;> omega
  | recordGate i v g next ih =>
    rw [c2Transform_instantiate_recordGate, hh]
    have hn := ih c f h h' hh
    simp only [Straight.instantiate, AdaptiveCircuit.tCount, literalCCX]
    omega
  | measure q next ih =>
    rw [c2Transform_instantiate_measure]
    have h0 := ih (c+1) (c2MeasureMap f) (Fin.lastCases false h) (Fin.lastCases false h')
      (c2MeasureMap_compat hh false)
    have h1 := ih (c+1) (c2MeasureMap f) (Fin.lastCases true h) (Fin.lastCases true h')
      (c2MeasureMap_compat hh true)
    simp only [Straight.instantiate, AdaptiveCircuit.tCount, literalCCX]
    rw [Nat.max_def, Nat.max_def]
    split <;> split <;> omega

/-! ## Well-formedness and support -/

/-- **Well-formedness.** A well-formed `p` that never mentions `w` has a well-formed transform: each `CCX` has
distinct operands, and freshness separates them from `w` (D-025). -/
theorem c2Transform_wellFormed {n s e : Nat} (w : Wire) (p : Straight n s e) (hp : p.WellFormed)
    (hw : w ∉ straightWires p) (c : Nat) (f : Fin s → Fin c) : (c2Transform w p c f).WellFormed := by
  induction p generalizing c with
  | done => trivial
  | gate g next ih =>
    have hw' : w ∉ straightWires next := fun hm => hw (List.mem_append_right _ hm)
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_gate w hg, castFinish_wellFormed]
      exact ⟨hp.1, ih hp.2 hw' c f⟩
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      have hab : a ≠ b := hp.1.1
      have hwa : a ≠ w := fun he => hw (by simp [straightWires, templateGateWires, gateWires, he])
      have hwb : b ≠ w := fun he => hw (by simp [straightWires, templateGateWires, gateWires, he])
      have hwt : t ≠ w := fun he => hw (by simp [straightWires, templateGateWires, gateWires, he])
      rw [c2Transform_ccx, castFinish_wellFormed]
      exact straight_append_wellFormed _ _ (c2JonesStraight_wellFormed n c a b t w hab hwa hwb hwt)
        (ih hp.2 hw' (c+1) (c2ShiftMap f))
  | recordGate i v g next ih =>
    have hw' : w ∉ straightWires next := fun hm => hw (List.mem_append_right _ hm)
    rw [c2Transform_recordGate, castFinish_wellFormed]
    exact ⟨hp.1, ih hp.2 hw' c f⟩
  | measure q next ih =>
    have hw' : w ∉ straightWires next := fun hm => hw (List.mem_cons_of_mem _ hm)
    rw [c2Transform_measure, castFinish_wellFormed]
    exact ih hp hw' (c+1) (c2MeasureMap f)

/-- **Support.** The transform mentions only `w` and the wires of `p`. -/
theorem c2Transform_straightWires {n s e : Nat} (w : Wire) (p : Straight n s e) (c : Nat)
    (f : Fin s → Fin c) : straightWires (c2Transform w p c f) ⊆ w :: straightWires p := by
  induction p generalizing c with
  | done => intro x hx; exact absurd hx List.not_mem_nil
  | gate g next ih =>
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_gate w hg, straightWires_castFinish]
      intro x hx
      simp only [straightWires, List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inr (Or.inl hx)
      · rcases List.mem_cons.mp (ih c f hx) with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      rw [c2Transform_ccx, straightWires_castFinish, straightWires_append]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact c2JonesStraight_support n c a b t w _ (by simp [straightWires, templateGateWires, gateWires])
          (by simp [straightWires, templateGateWires, gateWires])
          (by simp [straightWires, templateGateWires, gateWires]) List.mem_cons_self hx
      · rcases List.mem_cons.mp (ih (c+1) (c2ShiftMap f) hx) with hx | hx
        · exact hx ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  | recordGate i v g next ih =>
    rw [c2Transform_recordGate, straightWires_castFinish]
    intro x hx
    simp only [straightWires, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inr (Or.inl hx)
    · rcases List.mem_cons.mp (ih c f hx) with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
  | measure q next ih =>
    rw [c2Transform_measure, straightWires_castFinish]
    intro x hx
    simp only [straightWires, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inr (Or.inl hx)
    · rcases List.mem_cons.mp (ih (c+1) (c2MeasureMap f) hx) with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)

/-- No literal `CCX` remains. -/
theorem literalCCX_c2Transform {n s e : Nat} (w : Wire) (p : Straight n s e) (c : Nat) (f : Fin s → Fin c) :
    literalCCX (c2Transform w p c f) = 0 := by
  induction p generalizing c with
  | done => rfl
  | gate g next ih =>
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2Transform_gate w hg, literalCCX_castFinish, literalCCX, hg, ih]
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      rw [c2Transform_ccx, literalCCX_castFinish, literalCCX_append, literalCCX_c2JonesStraight, ih]
  | recordGate i v g next ih => rw [c2Transform_recordGate, literalCCX_castFinish, literalCCX, ih]
  | measure q next ih => rw [c2Transform_measure, literalCCX_castFinish, literalCCX, ih]

/-! ## From the program's own cursor -/

theorem c2Program_gateSlots {n s e : Nat} (w : Wire) (p : Straight n s e) :
    (c2Program w p).gateSlots = p.gateSlots + 14 * literalCCX p :=
  c2Transform_gateSlots w p s _

/-- **Records.** The transform adds one measurement per literal `CCX`, for every read and history. -/
theorem c2Program_measurementCount {n s e : Nat} (w : Wire) (p : Straight n s e)
    (read : ConstantBit n → Bool) (history : Fin s → Bool) :
    ((c2Program w p).instantiate read history).measurementCount =
      (p.instantiate read history).measurementCount + literalCCX p := by
  rw [c2Program, c2Transform_measurementCount, Straight.measurementCount]

/-- **T, additively.** For every read and incoming history, the transform's worst-path T count plus
`2 * literalCCX p` is the original's. -/
theorem c2Program_tCount {n s e : Nat} (w : Wire) (p : Straight n s e) (read : ConstantBit n → Bool)
    (history : Fin s → Bool) :
    ((c2Program w p).instantiate read history).tCount + 2 * literalCCX p =
      (p.instantiate read history).tCount :=
  c2Transform_tCount w p s _ read history history (fun _ => rfl)

theorem c2Program_tCount_eq {n s e : Nat} (w : Wire) (p : Straight n s e) (read : ConstantBit n → Bool)
    (history : Fin s → Bool) :
    ((c2Program w p).instantiate read history).tCount =
      (p.instantiate read history).tCount - 2 * literalCCX p := by
  have := c2Program_tCount w p read history
  omega

theorem c2Program_wellFormed {n s e : Nat} (w : Wire) (p : Straight n s e) (hp : p.WellFormed)
    (hw : w ∉ straightWires p) : (c2Program w p).WellFormed :=
  c2Transform_wellFormed w p hp hw s _

theorem c2Program_straightWires {n s e : Nat} (w : Wire) (p : Straight n s e) :
    straightWires (c2Program w p) ⊆ insert w (straightWires p) := by
  intro x hx
  exact List.mem_insert_iff.mpr (List.mem_cons.mp (c2Transform_straightWires w p s _ hx))

theorem c2Program_wires {n s e : Nat} (w : Wire) (p : Straight n s e) (read : ConstantBit n → Bool)
    (history : Fin s → Bool) :
    ((c2Program w p).instantiate read history).wires ⊆ insert w (straightWires p) :=
  (straight_instantiate_support _ read history).trans (c2Program_straightWires w p)

theorem literalCCX_c2Program {n s e : Nat} (w : Wire) (p : Straight n s e) :
    literalCCX (c2Program w p) = 0 :=
  literalCCX_c2Transform w p s _

/-! ## The old→new record-index map -/

/-- The literal Toffolis before the `j`-th measurement of `p`; all of them when `p` has at most `j`
measurements. -/
def c2CCXBefore {n : Nat} : {s e : Nat} → Straight n s e → Nat → Nat
  | _, _, .done, _ => 0
  | _, _, .gate g next, j => templateLiteralCCX g + c2CCXBefore next j
  | _, _, .recordGate _ _ _ next, j => c2CCXBefore next j
  | _, _, .measure _ _, 0 => 0
  | _, _, .measure _ next, j+1 => c2CCXBefore next j

/-- **The old→new record-index map** of `c2Program w p` for `p : Straight n s e`. An incoming record `i < s`
stays. The record of the `j`-th measurement of `p` (old index `s + j`) moves up by the literal Toffolis before
that measurement. At and past `e`, `i ↦ i + literalCCX p`. C2d translates both the record guards and the
decoder positions by this one map. -/
def c2RecordIndex {n s e : Nat} (p : Straight n s e) (i : Nat) : Nat :=
  if i < s then i else i + c2CCXBefore p (i - s)

theorem c2CCXBefore_le {n s e : Nat} (p : Straight n s e) (j : Nat) : c2CCXBefore p j ≤ literalCCX p := by
  induction p generalizing j with
  | done => exact Nat.le_refl 0
  | gate g next ih => have := ih j; simp only [c2CCXBefore, literalCCX]; omega
  | recordGate i v g next ih => exact ih j
  | measure q next ih =>
    cases j with
    | zero => exact Nat.zero_le _
    | succ j => exact ih j

theorem c2CCXBefore_mono {n s e : Nat} (p : Straight n s e) {j k : Nat} (hjk : j ≤ k) :
    c2CCXBefore p j ≤ c2CCXBefore p k := by
  induction p generalizing j k with
  | done => exact Nat.le_refl 0
  | gate g next ih => have := ih hjk; simp only [c2CCXBefore]; omega
  | recordGate i v g next ih => exact ih hjk
  | measure q next ih =>
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      cases k with
      | zero => omega
      | succ k => exact ih (by omega)

theorem c2CCXBefore_of_ge {n s e : Nat} (p : Straight n s e) {j : Nat} (hj : e - s ≤ j) :
    c2CCXBefore p j = literalCCX p := by
  induction p generalizing j with
  | done => rfl
  | gate g next ih => simp only [c2CCXBefore, literalCCX, ih hj]
  | recordGate i v g next ih => exact ih hj
  | measure q next ih =>
    have := next.cursor_mono
    cases j with
    | zero => omega
    | succ j => exact ih (by omega)

/-- **Identity below the start cursor.** -/
theorem c2RecordIndex_of_lt {n s e : Nat} (p : Straight n s e) {i : Nat} (hi : i < s) :
    c2RecordIndex p i = i := by
  rw [c2RecordIndex, if_pos hi]

/-- **At and past the old final cursor**, the map adds every literal Toffoli. -/
theorem c2RecordIndex_of_ge {n s e : Nat} (p : Straight n s e) {i : Nat} (hi : e ≤ i) :
    c2RecordIndex p i = i + literalCCX p := by
  have := p.cursor_mono
  rw [c2RecordIndex, if_neg (by omega), c2CCXBefore_of_ge p (by omega)]

/-- **The final cursor.** The old final cursor `e` goes to the new one, `e + literalCCX p`. -/
theorem c2RecordIndex_final {n s e : Nat} (p : Straight n s e) :
    c2RecordIndex p e = c2Cursor p s := by
  rw [c2RecordIndex_of_ge p (Nat.le_refl e), c2Cursor_self]

theorem c2RecordIndex_le {n s e : Nat} (p : Straight n s e) (i : Nat) :
    c2RecordIndex p i ≤ i + literalCCX p := by
  unfold c2RecordIndex
  have := c2CCXBefore_le p (i - s)
  split <;> omega

/-- **Strict monotonicity.** Distinct old records keep their order and stay distinct. -/
theorem c2RecordIndex_strictMono {n s e : Nat} (p : Straight n s e) : StrictMono (c2RecordIndex p) := by
  intro i j hij
  unfold c2RecordIndex
  have := c2CCXBefore_mono p (j := i - s) (k := j - s) (by omega)
  split <;> split <;> omega

/-- An old record lands below the new final cursor. -/
theorem c2RecordIndex_lt {n s e : Nat} (p : Straight n s e) {i : Nat} (hi : i < e) :
    c2RecordIndex p i < c2Cursor p s := by
  rw [← c2RecordIndex_final]
  exact c2RecordIndex_strictMono p hi

/-! ### The threaded map -/

/-- The old→new record map at the end of `p`, threaded exactly as in `c2Transform`. -/
def c2RecordMap {n : Nat} : {s e : Nat} → (p : Straight n s e) → (c : Nat) →
    (Fin s → Fin c) → Fin e → Fin (c2Cursor p c)
  | _, _, .done, _, f => f
  | _, _, .gate (.literal (.CCX _ _ _)) next, c, f => c2RecordMap next (c+1) (c2ShiftMap f)
  | _, _, .gate (.literal (.X _)) next, c, f => c2RecordMap next c f
  | _, _, .gate (.literal (.H _)) next, c, f => c2RecordMap next c f
  | _, _, .gate (.literal (.CX _ _)) next, c, f => c2RecordMap next c f
  | _, _, .gate (.literal (.P _ _ _)) next, c, f => c2RecordMap next c f
  | _, _, .gate (.whenBit _ _ _) next, c, f => c2RecordMap next c f
  | _, _, .recordGate _ _ _ next, c, f => c2RecordMap next c f
  | _, _, .measure _ next, c, f => c2RecordMap next (c+1) (c2MeasureMap f)

theorem c2RecordMap_gate_val {n s e : Nat} {g : TemplateGate n} (hg : templateLiteralCCX g = 0)
    (next : Straight n s e) (c : Nat) (f : Fin s → Fin c) (i : Fin e) :
    (c2RecordMap (.gate g next) c f i).val = (c2RecordMap next c f i).val := by
  cases g with
  | literal g =>
    cases g with
    | CCX a b t => exact absurd hg Nat.one_ne_zero
    | X q => rfl
    | H q => rfl
    | CX q r => rfl
    | P d k q => rfl
  | whenBit r v g => rfl

/-- On incoming records the threaded map is `f`. -/
theorem c2RecordMap_val_of_lt {n s e : Nat} (p : Straight n s e) (c : Nat) (f : Fin s → Fin c) (i : Fin e)
    (hi : i.val < s) : (c2RecordMap p c f i).val = (f ⟨i.val, hi⟩).val := by
  induction p generalizing c with
  | done => rfl
  | gate g next ih =>
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2RecordMap_gate_val hg]
      exact ih c f i hi
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      exact ih (c+1) (c2ShiftMap f) i hi
  | recordGate j v g next ih => exact ih c f i hi
  | @measure st fin q next ih =>
    have hc : (⟨i.val, by omega⟩ : Fin (st + 1)) = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
    refine (ih (c+1) (c2MeasureMap f) i (by omega)).trans ?_
    rw [hc, c2MeasureMap_castSucc, Fin.val_castSucc]

/-- On the records of `p` the threaded map adds the literal Toffolis before each measurement. -/
theorem c2RecordMap_val_of_ge {n s e : Nat} (p : Straight n s e) (c : Nat) (f : Fin s → Fin c) (i : Fin e)
    (hi : s ≤ i.val) : (c2RecordMap p c f i).val = c + (i.val - s) + c2CCXBefore p (i.val - s) := by
  induction p generalizing c with
  | done => have := i.isLt; omega
  | gate g next ih =>
    by_cases hg : templateLiteralCCX g = 0
    · rw [c2RecordMap_gate_val hg, ih c f i hi, c2CCXBefore, hg, Nat.zero_add]
    · obtain ⟨a, b, t, rfl⟩ := c2_eq_ccx_of_templateLiteralCCX hg
      refine (ih (c+1) (c2ShiftMap f) i hi).trans ?_
      simp only [c2CCXBefore, templateLiteralCCX, c2ToffoliWeight]
      omega
  | recordGate j v g next ih => exact (ih c f i hi).trans (by rw [c2CCXBefore])
  | @measure st fin q next ih =>
    rcases Nat.eq_or_lt_of_le hi with heq | hlt
    · have hlast : (⟨i.val, by omega⟩ : Fin (st + 1)) = Fin.last st := Fin.ext heq.symm
      refine (c2RecordMap_val_of_lt next (c+1) (c2MeasureMap f) i (by omega)).trans ?_
      rw [hlast, c2MeasureMap_last, Fin.val_last, ← heq, Nat.sub_self, c2CCXBefore]
      rfl
    · have hk : i.val - st = (i.val - (st+1)) + 1 := by omega
      refine (ih (c+1) (c2MeasureMap f) i hlt).trans ?_
      rw [hk, c2CCXBefore]
      omega

/-- **The threaded map from the program's own cursor is `c2RecordIndex`.** -/
theorem c2RecordMap_self {n s e : Nat} (p : Straight n s e) (i : Fin e) :
    (c2RecordMap p s (fun j => j) i).val = c2RecordIndex p i.val := by
  unfold c2RecordIndex
  split
  · next hi => exact c2RecordMap_val_of_lt p s _ i hi
  · next hi =>
    rw [c2RecordMap_val_of_ge p s _ i (by omega)]
    omega

/-! ### One map for guards and decoder positions

The transform of a suffix is threaded by the record map of its prefix (`c2RecordMap_append_val`), and the
index map of a whole program agrees with that of a prefix on the prefix's records
(`c2RecordIndex_append_of_lt`). So a record guard reached after a prefix `p₁` reads `c2RecordIndex p₁ i`,
which is `c2RecordIndex` of the whole program at `i`, the same map that moves the decoder positions. -/

theorem c2Cursor_append {n a b d : Nat} (p₁ : Straight n a b) (p₂ : Straight n b d) (c : Nat) :
    c2Cursor (p₁.append p₂) c = c2Cursor p₂ (c2Cursor p₁ c) := by
  induction p₁ generalizing c with
  | done => rfl
  | gate g next ih => exact ih p₂ _
  | recordGate j v g next ih => exact ih p₂ c
  | measure q next ih => exact ih p₂ (c+1)

theorem c2RecordMap_append_val {n a b d : Nat} (p₁ : Straight n a b) (p₂ : Straight n b d) (c : Nat)
    (f : Fin a → Fin c) (i : Fin d) :
    (c2RecordMap (p₁.append p₂) c f i).val =
      (c2RecordMap p₂ (c2Cursor p₁ c) (c2RecordMap p₁ c f) i).val := by
  induction p₁ generalizing c with
  | done => rfl
  | gate g next ih =>
    cases g with
    | literal g =>
      cases g with
      | CCX x y z => exact ih p₂ (c+1) (c2ShiftMap f)
      | X q => exact ih p₂ c f
      | H q => exact ih p₂ c f
      | CX q r => exact ih p₂ c f
      | P dir k q => exact ih p₂ c f
    | whenBit r v g => exact ih p₂ c f
  | recordGate j v g next ih => exact ih p₂ c f
  | measure q next ih => exact ih p₂ (c+1) (c2MeasureMap f)

theorem c2CCXBefore_append_of_lt {n a b d : Nat} (p₁ : Straight n a b) (p₂ : Straight n b d) {j : Nat}
    (hj : j < b - a) : c2CCXBefore (p₁.append p₂) j = c2CCXBefore p₁ j := by
  induction p₁ generalizing j with
  | done => omega
  | gate g next ih => simp only [Straight.append, c2CCXBefore, ih p₂ hj]
  | recordGate i v g next ih => exact ih p₂ hj
  | measure q next ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih p₂ (by omega)

/-- The index map of `p₁.append p₂` agrees with that of `p₁` on every record that exists when `p₂` starts. -/
theorem c2RecordIndex_append_of_lt {n a b d : Nat} (p₁ : Straight n a b) (p₂ : Straight n b d) {i : Nat}
    (hi : i < b) : c2RecordIndex (p₁.append p₂) i = c2RecordIndex p₁ i := by
  unfold c2RecordIndex
  split
  · rfl
  · rw [c2CCXBefore_append_of_lt p₁ p₂ (by omega)]

/-! ## Entries -/

/-- C2's entry from `E`: the same coefficient table, the transformed program and its final cursor. -/
def c2Entry (w : Wire) (E : StraightEntry) : StraightEntry where
  coefficients := E.coefficients
  finalCursor := c2Cursor E.program 0
  program := c2Program w E.program

theorem c2Entry_coefficients (w : Wire) (E : StraightEntry) : (c2Entry w E).coefficients = E.coefficients :=
  rfl

theorem c2Entry_finalCursor (w : Wire) (E : StraightEntry) :
    (c2Entry w E).finalCursor = E.finalCursor + literalCCX E.program :=
  c2Cursor_self E.program

theorem c2Entry_instantiate (w : Wire) (E : StraightEntry) (Q : Point) :
    (c2Entry w E).instantiate Q =
      (c2Program w E.program).instantiate (readConstant E.coefficients.get Q) Fin.elim0 := rfl

theorem c2Entry_tModel (w : Wire) (E : StraightEntry) (Q : Point) :
    (resources ((c2Entry w E).instantiate Q)).tModel + 2 * literalCCX E.program =
      (resources (E.instantiate Q)).tModel :=
  c2Program_tCount w E.program _ Fin.elim0

theorem c2Entry_measurements (w : Wire) (E : StraightEntry) (Q : Point) :
    (resources ((c2Entry w E).instantiate Q)).measurements =
      (resources (E.instantiate Q)).measurements + literalCCX E.program :=
  c2Program_measurementCount w E.program _ Fin.elim0

theorem c2Entry_gateSlots (w : Wire) (E : StraightEntry) :
    (c2Entry w E).program.gateSlots = E.program.gateSlots + 14 * literalCCX E.program :=
  c2Program_gateSlots w E.program

theorem c2Entry_wellFormed (w : Wire) (E : StraightEntry) (hE : E.program.WellFormed)
    (hw : w ∉ straightWires E.program) : (c2Entry w E).program.WellFormed :=
  c2Program_wellFormed w E.program hE hw

theorem c2Entry_wires (w : Wire) (E : StraightEntry) (Q : Point) :
    ((c2Entry w E).instantiate Q).wires ⊆ insert w (straightWires E.program) :=
  c2Program_wires w E.program _ Fin.elim0

/-! ## Small instances -/

/-- One literal Toffoli. -/
def c2ExampleOne : Straight 0 0 0 := .gate (.literal (.CCX 0 1 2)) .done

theorem c2ExampleOne_literalCCX : literalCCX c2ExampleOne = 1 := rfl

theorem c2ExampleOne_program :
    c2Program 3 c2ExampleOne = (c2JonesStraight 0 0 0 1 2 3).append .done := rfl

theorem c2ExampleOne_cursor : c2Cursor c2ExampleOne 0 = 1 := rfl

/-- One gate slot, 7 T and no record become 15 slots, 5 T and one record, for every read and history. -/
theorem c2ExampleOne_counts (read : ConstantBit 0 → Bool) (history : Fin 0 → Bool) :
    c2ExampleOne.gateSlots = 1 ∧ (c2Program 3 c2ExampleOne).gateSlots = 15 ∧
      (c2ExampleOne.instantiate read history).tCount = 7 ∧
      ((c2Program 3 c2ExampleOne).instantiate read history).tCount = 5 ∧
      (c2ExampleOne.instantiate read history).measurementCount = 0 ∧
      ((c2Program 3 c2ExampleOne).instantiate read history).measurementCount = 1 := by
  have hs : c2ExampleOne.gateSlots = 1 := rfl
  have ht : (c2ExampleOne.instantiate read history).tCount = 7 := rfl
  have hm : (c2ExampleOne.instantiate read history).measurementCount = 0 := rfl
  have h1 := c2Program_gateSlots 3 c2ExampleOne
  have h2 := c2Program_tCount 3 c2ExampleOne read history
  have h3 := c2Program_measurementCount 3 c2ExampleOne read history
  rw [c2ExampleOne_literalCCX] at h1 h2 h3
  refine ⟨hs, ?_, ht, ?_, hm, ?_⟩ <;> omega

/-- The review's feed-forward test (`research/notes/review-C2.md`): a Toffoli, then two measurements, the
second preceded by an `X` guarded by the first record. -/
def c2ExampleFeed : Straight 0 0 2 :=
  .gate (.literal (.CCX 0 1 2)) (.gate (.literal (.X 0)) (.gate (.literal (.H 0))
    (.measure 0 (.recordGate 0 true (.X 1) (.gate (.literal (.H 1)) (.measure 1 .done))))))

/-- After the transform the guard reads record 1, the image of the old record 0. -/
theorem c2ExampleFeed_program :
    c2Program 3 c2ExampleFeed = (c2JonesStraight 0 0 0 1 2 3).append
      (.gate (.literal (.X 0)) (.gate (.literal (.H 0))
        (.measure 0 (.recordGate 1 true (.X 1) (.gate (.literal (.H 1)) (.measure 1 .done)))))) := rfl

/-- The record map is `[0, 1] ↦ [1, 2]`, and the old final cursor 2 goes to 3. -/
theorem c2ExampleFeed_recordIndex :
    c2RecordIndex c2ExampleFeed 0 = 1 ∧ c2RecordIndex c2ExampleFeed 1 = 2 ∧
      c2RecordIndex c2ExampleFeed 2 = 3 ∧ c2Cursor c2ExampleFeed 0 = 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem c2ExampleFeed_zeroOtherT : ZeroOtherT c2ExampleFeed := ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem c2ExampleFeed_counts (read : ConstantBit 0 → Bool) (history : Fin 0 → Bool) :
    (c2ExampleFeed.instantiate read history).tCount = 7 ∧
      ((c2Program 3 c2ExampleFeed).instantiate read history).tCount = 5 ∧
      ((c2Program 3 c2ExampleFeed).instantiate read history).measurementCount = 3 := by
  have hl : literalCCX c2ExampleFeed = 1 := rfl
  have ht := tCount_eq_of_zeroOtherT c2ExampleFeed c2ExampleFeed_zeroOtherT read history
  have h2 := c2Program_tCount 3 c2ExampleFeed read history
  have h3 := c2Program_measurementCount 3 c2ExampleFeed read history
  have hm := Straight.measurementCount c2ExampleFeed read history
  rw [hl] at ht h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The review's worst-path test: a measurement, a Toffoli, and two phase gates under opposite guards on the
first record. The record before the Toffoli keeps its index. -/
def c2ExampleGuard : Straight 0 0 1 :=
  .measure 0 (.gate (.literal (.CCX 0 1 2)) (.recordGate 0 false (.P .forward 3 0)
    (.recordGate 0 true (.P .forward 2 1) .done)))

/-- The guard on the first record still reads record 0, which precedes the Toffoli. -/
theorem c2ExampleGuard_program :
    c2Program 3 c2ExampleGuard = .measure 0 ((c2JonesStraight 0 1 0 1 2 3).append
      (.recordGate 0 false (.P .forward 3 0) (.recordGate 0 true (.P .forward 2 1) .done))) := rfl

theorem c2ExampleGuard_tCount (read : ConstantBit 0 → Bool) (history : Fin 0 → Bool) :
    (c2ExampleGuard.instantiate read history).tCount = 8 := rfl

/-- The worst path drops from 8 T to 6 (the review's direct enumeration), although `ZeroOtherT` fails. -/
theorem c2ExampleGuard_counts (read : ConstantBit 0 → Bool) (history : Fin 0 → Bool) :
    ((c2Program 3 c2ExampleGuard).instantiate read history).tCount = 6 ∧
      c2RecordIndex c2ExampleGuard 0 = 0 ∧ c2Cursor c2ExampleGuard 0 = 2 := by
  have h := c2Program_tCount 3 c2ExampleGuard read history
  rw [c2ExampleGuard_tCount] at h
  have hl : literalCCX c2ExampleGuard = 1 := rfl
  rw [hl] at h
  exact ⟨by omega, rfl, rfl⟩

/-! ## R34 at the scratch wire 839 (resources only; C2d and C2e remain) -/

attribute [local irreducible] o3bEntry

/-- Jones's Toffoli in every literal `CCX` of R34's program, on the scratch wire 839. -/
def o3bJEntry : StraightEntry := c2Entry 839 o3bEntry

theorem o3bJEntry_wellFormed : o3bJEntry.program.WellFormed := by
  rw [o3bJEntry]
  exact c2Entry_wellFormed 839 o3bEntry o3bEntry_wellFormed o3bEntry_fresh839

theorem o3bJEntry_coefficients : o3bJEntry.coefficients = o3bEntry.coefficients := by
  rw [o3bJEntry]
  exact c2Entry_coefficients 839 o3bEntry

/-- The new final cursor is `877,975,227 + L ≤ 2,991,749,427`. -/
theorem o3bJEntry_finalCursor :
    o3bJEntry.finalCursor = 877975227 + literalCCX o3bEntry.program ∧ o3bJEntry.finalCursor ≤ 2991749427 := by
  have h := c2Entry_finalCursor 839 o3bEntry
  have h2 := o3bEntry_finalCursor
  have hl := literalCCX_o3bEntry_le
  rw [o3bJEntry]
  exact ⟨by omega, by omega⟩

theorem o3bJEntry_tModel (Q : Point) : (resources (o3bJEntry.instantiate Q)).tModel ≤ 10569018759 := by
  have h1 := c2Entry_tModel 839 o3bEntry Q
  have h2 := o3bEntry_tModel Q
  have h3 := literalCCX_o3bEntry_ge
  rw [o3bJEntry]
  omega

theorem o3bJEntry_measurements (Q : Point) :
    (resources (o3bJEntry.instantiate Q)).measurements ≤ 2991749427 := by
  have h1 := c2Entry_measurements 839 o3bEntry Q
  have h2 := o3bEntry_measurements Q
  have h3 := literalCCX_o3bEntry_le
  rw [o3bJEntry]
  omega

theorem o3bJEntry_gateSlots : o3bJEntry.program.gateSlots ≤ 73127175260 := by
  have h1 := c2Entry_gateSlots 839 o3bEntry
  have h2 := o3bEntry_gateSlots
  have h3 := literalCCX_o3bEntry_le
  rw [o3bJEntry]
  omega

/-- B1's 855 labels and the scratch wire. -/
theorem o3bJEntry_qubitCount (Q : Point) : (o3bJEntry.instantiate Q).qubitCount ≤ 856 := by
  have hs : ((c2Entry 839 o3bEntry).instantiate Q).wires ⊆ 839 :: b1Support := by
    intro x hx
    rcases List.mem_insert_iff.mp (c2Entry_wires 839 o3bEntry Q hx) with rfl | hx'
    · exact List.mem_cons_self
    · rw [o3bEntry, c2_straightWires_fixedTableEntry] at hx'
      exact List.mem_cons_of_mem _ (c2_straightWires_o3bRound 0 hx')
  have hfin : ((c2Entry 839 o3bEntry).instantiate Q).wires.toFinset ⊆ (839 :: b1Support).toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hx))
  have hlen : (839 :: b1Support).length = 856 := by rw [List.length_cons, b1Support_length]
  have hc := (Finset.card_le_card hfin).trans ((List.toFinset_card_le _).trans_eq hlen)
  rw [o3bJEntry]
  simpa only [AdaptiveCircuit.qubitCount, List.card_toFinset] using hc

end ShorECDLP.Paper2607_13816.ChallengeMigration
