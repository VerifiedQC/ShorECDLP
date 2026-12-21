import ShorECDLP.Submission.Entrant.Prefix

/-! ### Consolidated from `ParityBank.lean` -/
section
/-! Parity-derived one-hot preparation, following the construction described in public Yukon submission 614eec20-ddf3-45e9-9fc1-e733b9dc098e. The proof below derives each level from the inherited level_partial invariant. -/
namespace ShorECDLP.Entrant.ParityBank
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration MeasuredClear
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def xorScan (hotN : Nat → Wire) (offset : Nat) (target : Wire) : Nat → Circuit
  | 0 => []
  | m+1 => xorScan hotN offset target m ++ [.CX (hotN (m+offset)) target]

theorem xorScan_frame (hotN : Nat → Wire) (offset : Nat) (target w : Wire) (m : Nat)
    (s : BasisState) (hw : w≠target) :
    Classical.run (xorScan hotN offset target m) s w=s w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [xorScan,Classical.run_append]
    simpa [Classical.run,Classical.applyGate,upd,hw] using ih

theorem cx_target (c t : Wire) (s : BasisState) :
    Classical.run [.CX c t] s t=Bool.xor (s t) (s c) := by
  simp [Classical.run,Classical.applyGate,upd]

theorem xorScan_value (hotN : Nat → Wire) (offset : Nat) (target : Wire)
    (m a : Nat) (b : Bool) (s : BasisState)
    (hd : ∀ i,i<m → hotN (i+offset)≠target)
    (hv : ∀ i,i<m → s (hotN (i+offset))=(decide (i=a) && b)) :
    Classical.run (xorScan hotN offset target m) s target =
      Bool.xor (s target) (decide (a<m) && b) := by
  induction m with
  | zero => simp [xorScan,Classical.run]
  | succ m ih =>
    have hi := ih (fun i h => hd i (by omega)) (fun i h => hv i (by omega))
    have hc := xorScan_frame hotN offset target (hotN (m+offset)) m s (hd m (by omega))
    rw [xorScan,Classical.run_append]
    rw [cx_target,hi,hc,hv m (by omega)]
    by_cases ha : a<m
    · have hm : m≠a := by omega
      have ha' : a<m+1 := by omega
      simp [ha,hm,ha']
    · by_cases hm : m=a
      · have ha' : a<m+1 := by omega
        simp [ha,hm,ha']
      · have ha' : ¬a<m+1 := by omega
        simp [ha,hm,ha']

theorem xorScan_tCount (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat) :
    ShorECDLP.tCount (xorScan hotN offset target m)=0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [xorScan,ShorECDLP.tCount_append,ih]
    simp [ShorECDLP.tCount,ShorECDLP.tCost]

theorem xorScan_length (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat) :
    (xorScan hotN offset target m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [xorScan,ih]


def prefixCells (bitsN hotN : Nat → Wire) (j : Nat) : List SplitCell :=
  (List.range (2^j-1)).map fun i => ⟨bitsN j,hotN i,hotN (i+2^j)⟩

def parityLevel (bitsN hotN : Nat → Wire) (j : Nat) : Circuit :=
  splitNetwork (prefixCells bitsN hotN j) ++
    [.CX (bitsN j) (hotN ((2^j-1)+2^j))] ++
    xorScan hotN (2^j) (hotN ((2^j-1)+2^j)) (2^j-1) ++
    [.CX (hotN ((2^j-1)+2^j)) (hotN (2^j-1))]

theorem old_level_last (bitsN hotN : Nat → Wire) (j : Nat) :
    splitNetwork (hotLevelN bitsN hotN j) = splitNetwork (prefixCells bitsN hotN j) ++
      [Gate.CCX (bitsN j) (hotN (2^j-1)) (hotN ((2^j-1)+2^j)),
       Gate.CX (hotN ((2^j-1)+2^j)) (hotN (2^j-1))] := by
  have hp : 0<(2:Nat)^j := by positivity
  have he : 2^j=(2^j-1)+1 := by omega
  unfold hotLevelN
  conv_lhs => rw [he,List.range_succ,List.map_append,splitNetwork_append]
  simp only [List.map_cons,List.map_nil,splitNetwork,List.append_nil,←he]
  rfl

theorem parityLevel_eq (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (j : Nat) (hj : j<b) (a : Nat) (ha : a<2^j) (t : BasisState)
    (ht : ∀ x,x<2^b → t (hotN x)=decide (x=a)) :
    Classical.run (parityLevel bitsN hotN j) t = Classical.run (splitNetwork (hotLevelN bitsN hotN j)) t := by
  have hp : 0<(2:Nat)^j := by positivity
  let m := 2^j-1
  have hm : m<2^j := by dsimp [m]; omega
  have hm' : m+1=2^j := by dsimp [m]; omega
  have hmb : m<2^b := by have := pow_level_lt hj m hm; omega
  have hcb : m+2^j<2^b := pow_level_lt hj m hm
  let target := hotN (m+2^j)
  let parent := hotN m
  let bit := bitsN j
  let u := Classical.run (splitNetwork (prefixCells bitsN hotN j)) t
  let v := Classical.run [.CX bit target] u
  let q := Classical.run (xorScan hotN (2^j) target m) v
  let z := Classical.run [.CCX bit parent target] u
  have hpart := level_partial b bitsN hotN hL j hj a ha t ht m (by omega)
  change (∀ x,x<2^b → u (hotN x)=_) ∧ _ at hpart
  have hubit : u bit=t bit := hpart.2.1 bit (fun x hx => hL.disj j x hj hx)
  have huparent : u parent=decide (m=a) := by
    have h := hpart.1 m hmb
    simpa only [if_neg (show ¬m<m by omega),if_neg (show ¬(2^j≤m ∧ m<2^j+m) by omega)] using h
  have hutarget : u target=false := by
    have h := hpart.1 (m+2^j) hcb
    have h0 : ¬m+2^j<m := by omega
    have h1 : ¬(2^j≤m+2^j ∧ m+2^j<2^j+m) := by omega
    have h2 : ¬m+2^j=a := by omega
    simpa only [if_neg h0,if_neg h1,decide_eq_false h2] using h
  have hparentne : parent≠target := by
    intro he
    have h := hL.inj m (m+2^j) hmb hcb he
    omega
  have hctrl (i : Nat) (hi : i<m) : hotN (i+2^j)≠target := by
    intro he
    have hib := pow_level_lt hj i (by omega : i<2^j)
    have h := hL.inj (i+2^j) (m+2^j) hib hcb he
    omega
  have hchildren (i : Nat) (hi : i<m) : v (hotN (i+2^j))=(decide (i=a) && t bit) := by
    have hib := pow_level_lt hj i (by omega : i<2^j)
    have h := hpart.1 (i+2^j) hib
    have h0 : ¬i+2^j<m := by omega
    have h1 : 2^j ≤ i+2^j ∧ i+2^j<2^j+m := by omega
    have hsub : i+2^j-2^j=i := by omega
    rw [if_neg h0,if_pos h1,hsub] at h
    have he : v (hotN (i+2^j))=u (hotN (i+2^j)) := by
      simp [v,Classical.run,Classical.applyGate,upd,hctrl i hi]
    exact he.trans h
  have hvtarget : v target=t bit := by
    change Classical.run [.CX bit target] u target=t bit
    simp [cx_target,hubit,hutarget]
  have hqtarget : q target=(t bit && decide (m=a)) := by
    have h := xorScan_value hotN (2^j) target m a (t bit) v hctrl hchildren
    change q target=_ at h
    rw [hvtarget] at h
    rw [h]
    by_cases he : m=a
    · have hnot : ¬a<m := by omega
      simp [he,hnot]
    · have hlt : a<m := by omega
      simp [he,hlt]
  have hqz : q=z := by
    funext w
    by_cases hw : w=target
    · subst w
      rw [hqtarget]
      have hz : z target=Bool.xor (u target) (u bit && u parent) := by
        simp [z,Classical.run,Classical.applyGate,upd]
      rw [hz,hutarget,hubit,huparent]
      simp
    · have hq : q w=v w := xorScan_frame hotN (2^j) target w m v hw
      rw [hq]
      simp [v,z,Classical.run,Classical.applyGate,upd,hw]
  have hn : Classical.run (parityLevel bitsN hotN j) t=Classical.run [.CX target parent] q := by
    simp only [parityLevel,Classical.run_append]
    rfl
  have ho : Classical.run (splitNetwork (hotLevelN bitsN hotN j)) t=Classical.run [.CX target parent] z := by
    rw [old_level_last,Classical.run_append]
    rfl
  rw [hn,ho,hqz]


def parityNet (bitsN hotN : Nat → Wire) : Nat → Circuit
  | 0 => []
  | J+1 => parityNet bitsN hotN J ++ parityLevel bitsN hotN J

theorem parityNet_eq (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (t : BasisState) (ht : ∀ x,x<2^b → t (hotN x)=decide (x=0)) :
    ∀ J,J≤b → Classical.run (parityNet bitsN hotN J) t=Classical.run (splitNetwork (hotNetN bitsN hotN J)) t := by
  intro J
  induction J with
  | zero => intro _; rfl
  | succ J ih =>
    intro hJ
    have hi := ih (by omega)
    rw [parityNet,Classical.run_append,hi,hotNetN,splitNetwork_append,Classical.run_append]
    exact parityLevel_eq b bitsN hotN hL J (by omega) (addrN bitsN t J) (addrN_lt bitsN t J)
      _ (net_run b bitsN hotN hL t ht J (by omega)).1

theorem parityLevel_tCount (bitsN hotN : Nat → Wire) (j : Nat) :
    ShorECDLP.tCount (parityLevel bitsN hotN j)=7*(2^j-1) := by
  simp only [parityLevel,ShorECDLP.tCount_append,splitNetwork_tCount,prefixCells,
    List.length_map,List.length_range,xorScan_tCount]
  simp [ShorECDLP.tCount,ShorECDLP.tCost]

theorem parityLevel_length (bitsN hotN : Nat → Wire) (j : Nat) :
    (parityLevel bitsN hotN j).length=3*(2^j-1)+2 := by
  simp only [parityLevel,List.length_append,splitNetwork_length,prefixCells,
    List.length_map,List.length_range,xorScan_length,List.length_cons,List.length_nil]
  omega

theorem parityNet_tCount (bitsN hotN : Nat → Wire) (J : Nat) :
    ShorECDLP.tCount (parityNet bitsN hotN J)+7*J+7=7*2^J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [parityNet,ShorECDLP.tCount_append,parityLevel_tCount,pow_succ]
    have hp : 0<(2:Nat)^J := by positivity
    omega

theorem parityNet_length (bitsN hotN : Nat → Wire) (J : Nat) :
    (parityNet bitsN hotN J).length+J+3=3*2^J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [parityNet,List.length_append,parityLevel_length,pow_succ]
    have hp : 0<(2:Nat)^J := by positivity
    omega

theorem xorScan_hp (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat) :
    Classical.HPFree (xorScan hotN offset target m) := by
  induction m with
  | zero => simp [xorScan]
  | succ m ih => simp [xorScan,ih]

theorem parityLevel_hp (bitsN hotN : Nat → Wire) (j : Nat) : Classical.HPFree (parityLevel bitsN hotN j) := by
  simp [parityLevel,splitNetwork_hp,xorScan_hp]

theorem parityNet_hp (bitsN hotN : Nat → Wire) (J : Nat) : Classical.HPFree (parityNet bitsN hotN J) := by
  induction J with
  | zero => simp [parityNet]
  | succ J ih => simp [parityNet,ih,parityLevel_hp]

theorem cx_frame (c target w : Wire) (s : BasisState) (hw : w≠target) :
    Classical.run [.CX c target] s w=s w := by
  simp [Classical.run,Classical.applyGate,upd,hw]

theorem parityLevel_frame (b : Nat) (bitsN hotN : Nat → Wire) (j : Nat) (hj : j<b)
    (s : BasisState) (w : Wire) (hw : ∀ x,x<2^b → w≠hotN x) :
    Classical.run (parityLevel bitsN hotN j) s w=s w := by
  have hp : 0<(2:Nat)^j := by positivity
  have hm : 2^j-1<2^j := by omega
  have hchild := pow_level_lt hj (2^j-1) hm
  have hparent : 2^j-1<2^b := by omega
  simp only [parityLevel,Classical.run_append]
  rw [cx_frame _ _ _ _ (hw _ hparent),xorScan_frame _ _ _ _ _ _ (hw _ hchild),cx_frame _ _ _ _ (hw _ hchild)]
  apply splitNetwork_frame
  intro c hc
  simp only [prefixCells,List.mem_map,List.mem_range] at hc
  obtain ⟨i,hi,rfl⟩ := hc
  have hic := pow_level_lt hj i (by omega : i<2^j)
  have hip : i<2^b := by omega
  exact ⟨hw i hip,hw (i+2^j) hic⟩

theorem parityNet_frame (b : Nat) (bitsN hotN : Nat → Wire) (J : Nat) (hJ : J≤b)
    (s : BasisState) (w : Wire) (hw : ∀ x,x<2^b → w≠hotN x) :
    Classical.run (parityNet bitsN hotN J) s w=s w := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [parityNet,Classical.run_append,parityLevel_frame b bitsN hotN J (by omega) _ w hw]
    exact ih (by omega)


theorem xorScan_wellFormed (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat)
    (hd : ∀ i,i<m → hotN (i+offset)≠target) : CircuitWellFormed (xorScan hotN offset target m) := by
  induction m with
  | zero => simp [xorScan,CircuitWellFormed]
  | succ m ih =>
    rw [xorScan,circuitWellFormed_append]
    exact ⟨ih (fun i hi => hd i (by omega)),by simp [CircuitWellFormed,Gate.WellFormed,hd m (by omega)]⟩

theorem parityLevel_wellFormed (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (j : Nat) (hj : j<b) : CircuitWellFormed (parityLevel bitsN hotN j) := by
  have hp : 0<(2:Nat)^j := by positivity
  let m := 2^j-1
  have hm : m<2^j := by dsimp [m]; omega
  have hchild := pow_level_lt hj m hm
  have hparent : m<2^b := by omega
  have hprefix : ∀ c∈prefixCells bitsN hotN j,c.Physical := by
    intro c hc
    simp only [prefixCells,List.mem_map,List.mem_range] at hc
    obtain ⟨i,hi,rfl⟩ := hc
    have hic := pow_level_lt hj i (by omega : i<2^j)
    have hip : i<2^b := by omega
    exact ⟨hL.disj j i hj hip,hL.disj j (i+2^j) hj hic,fun he => by
      have h := hL.inj i (i+2^j) hip hic he
      omega⟩
  have hpc : hotN m≠hotN (m+2^j) := by
    intro he
    have h := hL.inj m (m+2^j) hparent hchild he
    omega
  have hxor : ∀ i,i<m → hotN (i+2^j)≠hotN (m+2^j) := by
    intro i hi he
    have hic := pow_level_lt hj i (by omega : i<2^j)
    have h := hL.inj (i+2^j) (m+2^j) hic hchild he
    omega
  simp only [parityLevel,circuitWellFormed_append]
  exact ⟨⟨⟨splitNetwork_wellFormed _ hprefix,
    by simpa [CircuitWellFormed,Gate.WellFormed] using hL.disj j (m+2^j) hj hchild⟩,
    xorScan_wellFormed hotN (2^j) (hotN (m+2^j)) m hxor⟩,
    by simpa [CircuitWellFormed,Gate.WellFormed] using Ne.symm hpc⟩

theorem parityNet_wellFormed (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (J : Nat) (hJ : J≤b) : CircuitWellFormed (parityNet bitsN hotN J) := by
  induction J with
  | zero => simp [parityNet,CircuitWellFormed]
  | succ J ih =>
    rw [parityNet,circuitWellFormed_append]
    exact ⟨ih (by omega),parityLevel_wellFormed b bitsN hotN hL J (by omega)⟩

theorem cx_within (c target : Wire) (S : List Wire) (hc : c∈S) (ht : target∈S) :
    circuitWires [.CX c target] ⊆ S := by
  intro w hw
  simp [circuitWires,gateWires] at hw
  rcases hw with rfl | rfl
  · exact hc
  · exact ht

theorem xorScan_within (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat) (S : List Wire)
    (hc : ∀ i,i<m → hotN (i+offset)∈S) (ht : target∈S) :
    circuitWires (xorScan hotN offset target m) ⊆ S := by
  induction m with
  | zero => simp [xorScan,circuitWires]
  | succ m ih =>
    rw [xorScan,circuitWires_append]
    exact List.append_subset.mpr ⟨ih (fun i hi => hc i (by omega)),cx_within _ _ S (hc m (by omega)) ht⟩

theorem parityLevel_within (b : Nat) (bitsN hotN : Nat → Wire) (j : Nat) (hj : j<b) (S : List Wire)
    (hb : ∀ i,i<b → bitsN i∈S) (hh : ∀ x,x<2^b → hotN x∈S) :
    circuitWires (parityLevel bitsN hotN j) ⊆ S := by
  have hp : 0<(2:Nat)^j := by positivity
  let m := 2^j-1
  have hm : m<2^j := by dsimp [m]; omega
  have hchild := pow_level_lt hj m hm
  have hparent : m<2^b := by omega
  have hprefix : circuitWires (splitNetwork (prefixCells bitsN hotN j)) ⊆ S := by
    apply splitNetwork_within
    intro c hc
    simp only [prefixCells,List.mem_map,List.mem_range] at hc
    obtain ⟨i,hi,rfl⟩ := hc
    have hic := pow_level_lt hj i (by omega : i<2^j)
    have hip : i<2^b := by omega
    exact ⟨hb j hj,hh i hip,hh (i+2^j) hic⟩
  simp only [parityLevel,circuitWires_append,List.append_subset]
  exact ⟨⟨⟨hprefix,cx_within _ _ S (hb j hj) (hh _ hchild)⟩,
    xorScan_within hotN (2^j) (hotN (m+2^j)) m S
      (fun i hi => hh _ (pow_level_lt hj i (by omega))) (hh _ hchild)⟩,
    cx_within _ _ S (hh _ hchild) (hh _ hparent)⟩

theorem parityNet_within (b : Nat) (bitsN hotN : Nat → Wire) (J : Nat) (hJ : J≤b) (S : List Wire)
    (hb : ∀ i,i<b → bitsN i∈S) (hh : ∀ x,x<2^b → hotN x∈S) :
    circuitWires (parityNet bitsN hotN J) ⊆ S := by
  induction J with
  | zero => simp [parityNet,circuitWires]
  | succ J ih =>
    rw [parityNet,circuitWires_append]
    exact List.append_subset.mpr ⟨ih (by omega),parityLevel_within b bitsN hotN J (by omega) S hb hh⟩

#print axioms parityNet_eq
#print axioms parityNet_wellFormed
#print axioms parityNet_within
end
end ShorECDLP.Entrant.ParityBank
end

/-! ### Consolidated from `Bank9.lean` -/
section
/-! Nine-bit instance of the recycled measured-clear bank.

The shipped `MeasuredClear` bank is instantiated at seven low address bits (128 unary wires,
127 split cells). For a measured clear over a `k`-bit address it costs
`(2^7 - 1) + (2^(k-7) - 1)` CCX. This file instantiates the same generic split network
(`hotNetN`, `net_run`, `HotLayout`) at nine low bits (512 unary wires, 511 cells), costing
`(2^9 - 2) + (2^(k-9) - 1)` CCX after specializing the known-one first split. Every declaration is the seven-bit one with the bank
width changed; the generic network, phase lookup and record machinery are shared. -/

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000











/-- Nat-indexed views of the nine low address wires and the 512 unary wires. -/
def lowN9 (low : Fin 9 → Wire) (j : Nat) : Wire := if h : j < 9 then low ⟨j, h⟩ else low 0

def hotNat9 (hot : Fin 512 → Wire) (x : Nat) : Wire := if h : x < 512 then hot ⟨x, h⟩ else hot 0

/-- The low-address bank: nine address bits split into 512 unary wires. -/
def hotNetwork9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) : List SplitCell :=
  hotNetN (lowN9 low) (hotNat9 hot) 9

def slowHotPrepare9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) : Circuit :=
  [.X (hot 0)] ++ splitNetwork (hotNetwork9 low hot)

def hotPrepare9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) : Circuit :=
  [.X (hot 0)] ++ ParityBank.parityNet (lowN9 low) (hotNat9 hot) 9

def hotAddress9 (low : Fin 9 → Wire) (s : BasisState) : Nat := addrN (lowN9 low) s 9

def HotClean9 (hot : Fin 512 → Wire) (s : BasisState) : Prop := ∀ i, s (hot i) = false

theorem hotNetwork_length9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) :
    (hotNetwork9 low hot).length = 511 := by
  simp [hotNetwork9, hotNetN_length]

theorem hotLayout_of9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j) :
    HotLayout 9 (lowN9 low) (hotNat9 hot) := by
  constructor
  · intro x y hx hy he
    have hx' : x < 512 := by simpa using hx
    have hy' : y < 512 := by simpa using hy
    simp only [hotNat9, hx', hy', dite_true] at he
    exact congrArg Fin.val (hi he)
  · intro j x hj hx
    have hx' : x < 512 := by simpa using hx
    simp only [lowN9, hotNat9, hj, hx', dite_true]
    exact hd _ _

theorem mem_hotNetwork9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (c : SplitCell)
    (hc : c ∈ hotNetwork9 low hot) :
    ∃ j : Fin 9, ∃ x y : Fin 512, c = ⟨low j, hot x, hot y⟩ ∧ x ≠ y := by
  obtain ⟨j, i, hj, hi, rfl⟩ := mem_hotNetN _ _ 9 c hc
  have h2 : i + 2^j < 2^9 := pow_level_lt hj i hi
  have h2' : i + 2^j < 512 := by simpa using h2
  have h1 : i < 512 := by omega
  refine ⟨⟨j, hj⟩, ⟨i, h1⟩, ⟨i + 2^j, h2'⟩, ?_, ?_⟩
  · simp [lowN9, hotNat9, hj, h1, h2']
  · intro he
    have := congrArg Fin.val he
    have hp : 0 < 2^j := by positivity
    simp at this

theorem hotNetwork_physical9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j) :
    ∀ c ∈ hotNetwork9 low hot, c.Physical := by
  intro c hc
  obtain ⟨j, x, y, rfl, hxy⟩ := mem_hotNetwork9 low hot c hc
  exact ⟨hd j x, hd j y, fun he => hxy (hi he)⟩

theorem hotStart9 (hot : Fin 512 → Wire) (hi : Function.Injective hot)
    (s : BasisState) (hs : HotClean9 hot s) :
    ∀ x, x < 2^9 → Classical.run [.X (hot 0)] s (hotNat9 hot x) = decide (x = 0) := by
  intro x hx
  have hx' : x < 512 := by simpa using hx
  simp only [hotNat9, hx', dite_true]
  by_cases h0 : x = 0
  · subst h0
    simp [Classical.run, Classical.applyGate, upd, hs 0]
  · have hne : hot ⟨x, hx'⟩ ≠ hot 0 := fun he => h0 (congrArg Fin.val (hi he))
    simp [Classical.run, Classical.applyGate, upd, hne, hs ⟨x, hx'⟩, h0]

theorem hotPrepare_eq9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j,low i≠hot j)
    (s : BasisState) (hs : HotClean9 hot s) :
    Classical.run (hotPrepare9 low hot) s=Classical.run (slowHotPrepare9 low hot) s := by
  rw [hotPrepare9,slowHotPrepare9,Classical.run_append,Classical.run_append,hotNetwork9]
  exact ParityBank.parityNet_eq 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hd)
    _ (hotStart9 hot hi s hs) 9 le_rfl

theorem hotNetwork_ready9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j)
    (s : BasisState) (hs : HotClean9 hot s) :
    NetworkReady (hotNetwork9 low hot) (Classical.run [.X (hot 0)] s) :=
  (net_run 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hd) _ (hotStart9 hot hi s hs) 9 le_rfl).2.2

theorem hotPrepare_marker9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j)
    (s : BasisState) (hs : HotClean9 hot s) (i : Fin 512) :
    Classical.run (hotPrepare9 low hot) s (hot i) = decide (i.val = hotAddress9 low s) := by
  have h := (net_run 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hd) _ (hotStart9 hot hi s hs) 9 le_rfl).1
    i.val (by simp)
  have hhot : hotNat9 hot i.val = hot i := by simp [hotNat9, i.isLt]
  rw [hhot] at h
  rw [hotPrepare_eq9 low hot hi hd s hs, slowHotPrepare9, Classical.run_append, hotNetwork9, h, hotAddress9]
  congr 2
  apply addrN_congr
  intro j hj
  have hj' : j < 9 := hj
  simp only [lowN9, hj', dite_true]
  have hne : low ⟨j, hj'⟩ ≠ hot 0 := hd _ _
  simp [Classical.run, Classical.applyGate, upd, hne]

theorem hotPrepare_frame9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (s : BasisState) (w : Wire) (hw : ∀ i,w≠hot i) :
    Classical.run (hotPrepare9 low hot) s w=s w := by
  rw [hotPrepare9,Classical.run_append,ParityBank.parityNet_frame 9 _ _ 9 le_rfl _ w (by
    intro x hx
    have hx' : x<512 := by simpa using hx
    simpa only [hotNat9,hx',dite_true] using hw ⟨x,hx'⟩)]
  simp [Classical.run,Classical.applyGate,upd,hw]

theorem hotAddress_bound9 (low : Fin 9 → Wire) (s : BasisState) : hotAddress9 low s < 512 := by
  have h := addrN_lt (lowN9 low) s 9
  simpa [hotAddress9] using h

attribute [irreducible] hotNetwork9

def phasePorts9 {n base : Nat} (hot : Fin 512 → Wire)
    (items : List (ClearPort n × Fin base)) : List (RecordPort n base) :=
  items.flatMap fun item => List.ofFn fun i : Fin 512 =>
    ⟨fun h => item.1.ref (512 * h + i.val), item.1.value, item.2, hot i⟩

def logicalPorts9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (hot : Fin 512 → Wire) : List (RecordPort n 2) :=
  phasePorts9 hot (data.zip (outcomes.map boolRecord))

def hotBank9 (hot : Fin 512 → Wire) : List Wire := List.ofFn hot

def fixupSource9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (hotPrepare9 low hot) .done).seq
    ((phaseLookupSource (logicalPorts9 data outcomes hot) scratch read boolHistory
      tree root paths (hotBank9 hot)).seq
      ((eraseNetworkSource (hotNetwork9 low hot)).seq (.unitary [.X (hot 0)] .done)))

def fixupProgram9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) :
    Straight n base (base + recordMeasurements (recordUnaryOps tree root paths) + 511) :=
  (literalProgram (hotPrepare9 low hot)).append
    ((literalProgram ((hotBank9 hot).map Gate.H)).append
      ((recordLookupProgram (phasePorts9 hot (data.zip refs)) scratch
        (recordUnaryOps tree root paths) base (Nat.le_refl base)).append
        ((literalProgram (Circuit.adjoint ((hotBank9 hot).map Gate.H))).append
          (castFinish (by simp [hotNetwork_length9])
            ((eraseNetwork n (hotNetwork9 low hot)
              (base + recordMeasurements (recordUnaryOps tree root paths))).append
              (literalProgram [.X (hot 0)]))))))

def measuredClear9 {n : Nat} (data : List (ClearPort n)) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (start : Nat) :
    Straight n start (start + data.length + (recordMeasurements (recordUnaryOps tree root paths) + 511)) :=
  castFinish (by simp) (measureThen (R := recordMeasurements (recordUnaryOps tree root paths) + 511)
    (fun cursor refs => castFinish (by omega) (fixupProgram9 data refs low hot tree root scratch paths))
    (data.map ClearPort.target) start ([] : List (Fin start)))

def LoadedClear9 {n : Nat} (data : List (ClearPort n)) (read : ConstantBit n → Bool)
    (low : Fin 9 → Wire) (tree : UnaryActionTree) (root : Wire) (s : BasisState) : Prop :=
  ∀ p ∈ data, s p.target = (s root && decide (read (p.ref (512 * tree.routeLabel s + hotAddress9 low s)) = p.value))

theorem phasePorts_targets9 {n base : Nat} (hot : Fin 512 → Wire)
    (items : List (ClearPort n × Fin base)) :
    ∀ p ∈ phasePorts9 hot items, p.target ∈ hotBank9 hot := by
  intro p hp
  obtain ⟨item, _, hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem hotPrepare_hp9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) :
    Classical.HPFree (hotPrepare9 low hot) := by
  simp [hotPrepare9, ParityBank.parityNet_hp]

def fixupFactor9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root : Wire) (s : BasisState) : ℂ :=
  phaseLookupFactor (logicalPorts9 data outcomes hot) read boolHistory tree root
    (Classical.run (hotPrepare9 low hot) s)

theorem fixupSource_coherent9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot)
    (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (hotBank9 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths)
    (hshot : scratch ∉ hotBank9 hot) :
    CoherentlyImplementsOn (fixupSource9 data outcomes read low hot tree root scratch paths)
      (basisIdeal id (fixupFactor9 data outcomes read low hot tree root))
      (fun s => HotClean9 hot s ∧ Clean paths s) := by
  have hp := phasePorts_targets9 hot (data.zip (outcomes.map boolRecord))
  have htarget : ∀ p ∈ logicalPorts9 data outcomes hot, scratch ≠ p.target := by
    intro p hpp he
    exact hshot (he.symm ▸ hp p hpp)
  have hq := phaseLookup_coherent (logicalPorts9 data outcomes hot) scratch read boolHistory
    tree root paths (hotBank9 hot) hl (List.nodup_ofFn.mpr hi) hbank hs hp htarget
  have hpre := (CoherentlyImplementsOn.unitary (hotPrepare9 low hot)
    (fun s => HotClean9 hot s ∧ Clean paths s)).seq hq (by
      intro s hvalid
      rw [run_ket_agrees_classical _ _ (hotPrepare_hp9 low hot)]
      apply supportedOn_ket
      intro w hw
      rw [hotPrepare_frame9 low hot s w (by
        intro i he
        exact List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) (by simp [hw]))]
      exact hvalid.2 w hw)
  have hn := eraseNetwork_coherent (hotNetwork9 low hot) (hotNetwork_physical9 low hot hi hdlow)
  have hpost := hn.seq (CoherentlyImplementsOn.unitary [.X (hot 0)] (fun _ => True)) (by
    intro s hvalid v hv
    trivial)
  have htotal := hpre.seq hpost (by
    intro s hvalid
    simp only [LinearMap.comp_apply]
    rw [run_ket_agrees_classical _ _ (hotPrepare_hp9 low hot), basisIdeal_ket]
    apply supported_smul_state
    apply supportedOn_ket
    exact ⟨Classical.run [.X (hot 0)] s, hotNetwork_ready9 low hot hi hdlow s hvalid.1,
      by rw [hotPrepare_eq9 low hot hi hdlow s hvalid.1]; rfl⟩)
  rw [fixupSource9, ← adaptive_seq_assoc]
  apply htotal.congrIdeal
  intro s hvalid
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [run_ket_agrees_classical _ _ (hotPrepare_hp9 low hot), basisIdeal_ket]
  simp only [map_smul, id_eq]
  rw [run_ket_agrees_classical _ _ (inverseNetwork_hp (hotNetwork9 low hot))]
  rw [hotPrepare_eq9 low hot hi hdlow s hvalid.1, slowHotPrepare9, Classical.run_append,
    inverseNetwork_correct (hotNetwork9 low hot) (hotNetwork_physical9 low hot hi hdlow) _
      (hotNetwork_ready9 low hot hi hdlow s hvalid.1),
    run_ket_agrees_classical _ _ (by simp), classical_x_twice]
  simp only [basisIdeal_ket, id_eq]
  rw [fixupFactor9, hotPrepare_eq9 low hot hi hdlow s hvalid.1, slowHotPrepare9, Classical.run_append]

theorem phasePorts_block9 (p : ClearPort n) (m : Bool) (hot : Fin 512 → Wire)
    (read : ConstantBit n → Bool) (row root : Nat) (s : BasisState) (selected : Fin 512)
    (hm : ∀ i, s (hot i) = decide (i = selected)) :
    xorPhase root (recordTargets (phasePorts9 hot ([(p, boolRecord m)])) row read boolHistory) s =
      if m && (s root && decide (read (p.ref (512 * row + selected.val)) = p.value)) then (-1 : ℂ) else 1 := by
  rw [xorPhase_recordTargets]
  simp only [phasePorts9, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_ofFn,
    List.prod_ofFn, Function.comp_def]
  rw [Finset.prod_eq_single selected]
  · rw [hm selected]
    cases hm0 : m <;> cases hr : s root <;>
      by_cases hrd : read (p.ref (12128 * row + selected.val)) = p.value <;>
      simp [boolHistory, boolRecord]
  · intro i _ hi
    rw [hm i]
    simp [hi]
  · simp

theorem logicalPorts_cons9 (p : ClearPort n) (ps : List (ClearPort n)) (m : Bool)
    (ms : List Bool) (hot : Fin 512 → Wire) :
    logicalPorts9 (p :: ps) (m :: ms) hot = phasePorts9 hot ([(p, boolRecord m)]) ++ logicalPorts9 ps ms hot := by
  simp only [logicalPorts9, List.map_cons, List.zip_cons_cons, phasePorts9, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem phaseFactor_loaded9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (hot : Fin 512 → Wire) (tree : UnaryActionTree) (root : Wire)
    (original prepared : BasisState) (selected : Fin 512)
    (hm : ∀ i, prepared (hot i) = decide (i = selected))
    (hw : ∀ p ∈ data, original p.target =
      (prepared root && decide (read (p.ref (512 * tree.routeLabel prepared + selected.val)) = p.value))) :
    phaseLookupFactor (logicalPorts9 data outcomes hot) read boolHistory tree root prepared =
      registerXPhase (data.map ClearPort.target) outcomes original := by
  unfold phaseLookupFactor
  induction data generalizing outcomes with
  | nil =>
    simp only [logicalPorts9, List.zip_nil_left, phasePorts9, List.flatMap_nil]
    simp [recordTargets, xorPhase, registerXPhase]
  | cons p ps ih =>
    cases outcomes with
    | nil =>
      simp only [logicalPorts9, List.map_nil, List.zip_nil_right, phasePorts9, List.flatMap_nil]
      simp [recordTargets, xorPhase, registerXPhase]
    | cons m ms =>
      rw [logicalPorts_cons9, recordTargets_append, xorPhase_append, phasePorts_block9 p m hot read _ root prepared selected hm,
        ih ms (fun q hq => hw q (by simp [hq]))]
      simp only [List.map_cons, registerXPhase, hw p (by simp)]

theorem phasePorts_cons9 {n base : Nat} (hot : Fin 512 → Wire)
    (item : ClearPort n × Fin base) (items : List (ClearPort n × Fin base)) :
    phasePorts9 hot (item :: items) = phasePorts9 hot ([item]) ++ phasePorts9 hot items := by
  simp only [phasePorts9, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem phasePorts_resolve9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (hot : Fin 512 → Wire) (scratch row control : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) :
    recordLeafCircuit (phasePorts9 hot (data.zip refs)) scratch row control read saved =
      recordLeafCircuit (logicalPorts9 data (refs.map saved) hot) scratch row control read boolHistory := by
  induction data generalizing refs with
  | nil => rfl
  | cons p ps ih =>
    cases refs with
    | nil => rfl
    | cons r rs =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [phasePorts_cons9, logicalPorts_cons9, recordLeafCircuit_append, recordLeafCircuit_append]
      rw [ih rs]
      congr 1
      simp only [phasePorts9, List.flatMap_cons, List.flatMap_nil, List.append_nil, recordLeafCircuit]
      apply flatMap_ofFn_congr
      intro i
      cases hm : saved r <;> simp [boolRecord, boolHistory]

theorem recordSource_resolve9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (hot : Fin 512 → Wire) (scratch : Wire) (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (ops : List RecordLookupOp) :
    recordLookupSource (phasePorts9 hot (data.zip refs)) scratch read saved ops =
      recordLookupSource (logicalPorts9 data (refs.map saved) hot) scratch read boolHistory ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs => simp only [recordLookupSource, ih]
    | leaf row control => simp only [recordLookupSource, phasePorts_resolve9, ih]
    | erase a b t => simp only [recordLookupSource, ih]

theorem fixupProgram_run9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (history : Fin base → Bool) :
    ((fixupProgram9 data refs low hot tree root scratch paths).instantiate read history).run =
      (fixupSource9 data (refs.map history) read low hot tree root scratch paths).run := by
  have hpost (cursor : Nat) (h : Fin cursor → Bool) :
      (((eraseNetwork n (hotNetwork9 low hot) cursor).append
        (literalProgram [.X (hot 0)])).instantiate read h).run =
      ((eraseNetworkSource (hotNetwork9 low hot)).seq (.unitary [.X (hot 0)] .done)).run := by
    rw [append_run_fixed _ _ _ _ _ (fun h => literalProgram_run [.X (hot 0)] read h),
      AdaptiveCircuit.run_seq, eraseNetwork_source, ← AdaptiveCircuit.run_seq]
  have htail (cursor : Nat) (h : Fin cursor → Bool) :
      (((literalProgram (Circuit.adjoint ((hotBank9 hot).map Gate.H))).append
        (castFinish (f := cursor + 511) (by simp [hotNetwork_length9])
          ((eraseNetwork n (hotNetwork9 low hot) cursor).append
            (literalProgram [.X (hot 0)])))).instantiate read h).run =
      (AdaptiveCircuit.unitary (Circuit.adjoint ((hotBank9 hot).map Gate.H))
        ((eraseNetworkSource (hotNetwork9 low hot)).seq (.unitary [.X (hot 0)] .done))).run := by
    rw [literalProgram_append_run]
    apply unitary_run_congr
    rw [castFinish_instantiate, hpost]
  have hsource : fixupSource9 data (refs.map history) read low hot tree root scratch paths =
      .unitary (hotPrepare9 low hot) (.unitary ((hotBank9 hot).map Gate.H)
        ((recordLookupSource (logicalPorts9 data (refs.map history) hot) scratch read boolHistory
          (recordUnaryOps tree root paths)).seq
          (.unitary (Circuit.adjoint ((hotBank9 hot).map Gate.H))
            ((eraseNetworkSource (hotNetwork9 low hot)).seq (.unitary [.X (hot 0)] .done))))) := by
    simp only [fixupSource9, phaseLookupSource, adaptive_seq_assoc, AdaptiveCircuit.seq]
  rw [hsource, fixupProgram9, literalProgram_append_run]
  apply unitary_run_congr
  rw [literalProgram_append_run]
  apply unitary_run_congr
  rw [append_run_fixed _ _ _ _ _ (fun h => htail _ h),
    AdaptiveCircuit.run_seq, recordLookup_run]
  have hh : historyPrefix (Nat.le_refl base) history = history := rfl
  rw [hh, recordSource_resolve9, ← AdaptiveCircuit.run_seq]

theorem measuredClear_run9 {n : Nat} (data : List (ClearPort n))
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (start : Nat) (history : Fin start → Bool) :
    ((measuredClear9 data low hot tree root scratch paths start).instantiate read history).run =
      (measureResetThen (data.map ClearPort.target)
        (fun outcomes => fixupSource9 data outcomes read low hot tree root scratch paths)).run := by
  rw [measuredClear9, castFinish_instantiate,
    measureThen_run _ (fun outcomes => fixupSource9 data outcomes read low hot tree root scratch paths) read
      (by intro cursor refs h; rw [castFinish_instantiate, fixupProgram_run9])]
  rfl

theorem fixupSource_wellFormed9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths) (hshot : scratch ∉ hotBank9 hot) :
    (fixupSource9 data outcomes read low hot tree root scratch paths).WellFormed := by
  rw [fixupSource9]
  apply AdaptiveCircuit.WellFormed.seq
  · refine ⟨?_, trivial⟩
    rw [hotPrepare9, circuitWellFormed_append]
    exact ⟨by simp [CircuitWellFormed, Gate.WellFormed],
      ParityBank.parityNet_wellFormed 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hdlow) 9 le_rfl⟩
  · apply AdaptiveCircuit.WellFormed.seq
    · apply phaseLookupSource_wellFormed _ _ _ _ _ _ _ _ hl hs
      intro p hp he
      exact hshot (he.symm ▸ phasePorts_targets9 hot _ p hp)
    · apply AdaptiveCircuit.WellFormed.seq
      · exact eraseNetworkSource_wellFormed _ (hotNetwork_physical9 low hot hi hdlow)
      · exact ⟨by simp [CircuitWellFormed, Gate.WellFormed], trivial⟩

theorem hotPrepare_tCount9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) :
    ShorECDLP.tCount (hotPrepare9 low hot)=3514 := by
  have h := ParityBank.parityNet_tCount (lowN9 low) (hotNat9 hot) 9
  rw [hotPrepare9,ShorECDLP.tCount_append]
  change 0+ShorECDLP.tCount (ParityBank.parityNet (lowN9 low) (hotNat9 hot) 9)=3514
  norm_num at h
  omega

theorem hotPrepare_length9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) :
    (hotPrepare9 low hot).length=1525 := by
  have h := ParityBank.parityNet_length (lowN9 low) (hotNat9 hot) 9
  rw [hotPrepare9,List.length_append]
  simp only [List.length_cons,List.length_nil]
  norm_num at h
  omega

theorem phasePorts_length9 {n base : Nat} (hot : Fin 512 → Wire) (items : List (ClearPort n × Fin base)) :
    (phasePorts9 hot items).length = 512 * items.length := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    rw [phasePorts_cons9, List.length_append, ih]
    simp only [phasePorts9, List.flatMap_cons, List.flatMap_nil, List.length_append,
      List.length_ofFn, List.length_nil, List.length_cons]
    omega

theorem fixupProgram_tCount9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths)
    (read : ConstantBit n → Bool) (history : Fin base → Bool) :
    ((fixupProgram9 data refs low hot tree root scratch paths).instantiate read history).tCount =
      7 * tree.internalNodes + 3514 := by
  have hpost (cursor : Nat) (h : Fin cursor → Bool) :
      (((eraseNetwork n (hotNetwork9 low hot) cursor).append
        (literalProgram [.X (hot 0)])).instantiate read h).tCount = 0 := by
    rw [append_tCount_fixed _ _ _ _ _ (fun h => literalProgram_tCount [.X (hot 0)] read h), eraseNetwork_tCount]
    rfl
  have htail (cursor : Nat) (h : Fin cursor → Bool) :
      (((literalProgram (Circuit.adjoint ((hotBank9 hot).map Gate.H))).append
        (castFinish (f := cursor + 511) (by simp [hotNetwork_length9])
          ((eraseNetwork n (hotNetwork9 low hot) cursor).append
            (literalProgram [.X (hot 0)])))).instantiate read h).tCount = 0 := by
    rw [literalProgram_append_tCount, castFinish_instantiate, hpost, ShorECDLP.tCount_adjoint, hadamards_tCount]
  simp only [fixupProgram9, literalProgram_append_tCount]
  rw [append_tCount_fixed _ _ _ _ _ (fun h => htail _ h), recordLookup_tCount,
    (recordUnary_counts tree root paths hl 0).2.1, hotPrepare_tCount9, hadamards_tCount]
  omega

theorem measuredClear_tCount9 {n : Nat} (data : List (ClearPort n))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths)
    (read : ConstantBit n → Bool) (start : Nat) (history : Fin start → Bool) :
    ((measuredClear9 data low hot tree root scratch paths start).instantiate read history).tCount =
      7 * (tree.internalNodes + 502) := by
  rw [measuredClear9, castFinish_instantiate, measureThen_tCount _ read (by
    intro cursor refs h
    rw [castFinish_instantiate, fixupProgram_tCount9 data refs low hot tree root scratch paths hl])]
  omega

theorem fixupProgram_slots9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths) :
    (fixupProgram9 data refs low hot tree root scratch paths).gateSlots =
      2048 * min data.length refs.length * tree.leaves + 10 * tree.internalNodes + 4594 := by
  simp only [fixupProgram9, Straight.gateSlots_append, literalProgram_slots, castFinish_gateSlots]
  rw [recordLookup_slots, (recordUnary_counts tree root paths hl _).2.2, eraseNetwork_slots]
  simp only [phasePorts_length9, List.length_zip, hotPrepare_length9, hotBank9,
    List.length_ofFn, List.length_map, Circuit.adjoint, List.length_reverse,
    hotNetwork_length9, List.length_cons, List.length_nil]
  ring



theorem hotNetwork_within9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (S : List Wire)
    (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S) :
    ∀ c ∈ hotNetwork9 low hot, c.bit ∈ S ∧ c.parent ∈ S ∧ c.child ∈ S := by
  intro c hc
  obtain ⟨j, x, y, rfl, _⟩ := mem_hotNetwork9 low hot c hc
  exact ⟨hl _, hh _, hh _⟩

theorem hotPrepare_within9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (S : List Wire)
    (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S) : circuitWires (hotPrepare9 low hot) ⊆ S := by
  rw [hotPrepare9, circuitWires_append]
  exact List.append_subset.mpr ⟨by simpa [circuitWires, gateWires] using hh 0,
    ParityBank.parityNet_within 9 (lowN9 low) (hotNat9 hot) 9 le_rfl S
      (by intro j hj; simpa [lowN9,hj] using hl ⟨j,hj⟩)
      (by
        intro x hx
        have hx' : x<512 := by simpa using hx
        simpa [hotNat9,hx'] using hh ⟨x,hx'⟩)⟩

theorem fixupProgram_within9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths S : List Wire)
    (hr : root ∈ S) (hs : scratch ∈ S) (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S)
    (hi : tree.indexWires ⊆ S) (ha : paths ⊆ S) :
    NaiveChallenge.straightWires (fixupProgram9 data refs low hot tree root scratch paths) ⊆ S := by
  have hb : hotBank9 hot ⊆ S := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hh i
  unfold fixupProgram9
  apply static_within_append
  · rw [literal_static]
    exact hotPrepare_within9 low hot S hl hh
  · apply static_within_append
    · rw [literal_static, hadamards_wires]
      exact hb
    · apply static_within_append
      · rw [recordLookup_static]
        apply recordWireList_within
        exact recordUnary_within _ scratch tree root paths S hr hs hi ha
          (fun p hp => hb (phasePorts_targets9 hot _ p hp))
      · apply static_within_append
        · rw [literal_static, hadamards_adjoint_wires]
          intro w hw
          exact hb (List.mem_reverse.mp hw)
        · rw [static_cast]
          apply static_within_append (eraseNetwork_within n _ _ S (hotNetwork_within9 low hot S hl hh))
          rw [literal_static]
          simpa [circuitWires, gateWires] using hh 0

/-- The generic row reference is exactly the physical little-endian address. -/
theorem splitAddress_value9 (low : Fin 9 → Wire) (high : List Wire) (s : BasisState) :
    512 * (tableAddressTree high 0 1).routeLabel s + hotAddress9 low s =
      tableAddressValue ([lowN9 low 0, lowN9 low 1, lowN9 low 2, lowN9 low 3, lowN9 low 4, lowN9 low 5,
        lowN9 low 6, lowN9 low 7, lowN9 low 8] ++ high) s := by
  simp only [tableAddressTree_route, zero_add, one_mul, List.cons_append, List.nil_append,
    tableAddressValue, hotAddress9, addrN]
  ring

/-- The measured data bank is available to the phase fixup after reset. -/
theorem fixupFactor_recycled9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (hotBank9 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (ha : ∀ w ∈ root :: List.ofFn low ++ tree.indexWires.dedup ++ paths,
      w ∉ data.map ClearPort.target)
    (hh : ∀ i, hot i ∈ data.map ClearPort.target)
    (s : BasisState) (hs : Clean paths s ∧ LoadedClear9 data read low tree root s) :
    fixupFactor9 data outcomes read low hot tree root (clearRegister (data.map ClearPort.target) s) =
      registerXPhase (data.map ClearPort.target) outcomes s := by
  let cleared := clearRegister (data.map ClearPort.target) s
  let prepared := Classical.run (hotPrepare9 low hot) cleared
  have hhot : HotClean9 hot cleared := by
    intro i
    change clearRegister (data.map ClearPort.target) s (hot i) = false
    exact clearRegister_clean _ s _ (hh i)
  have hlow : ∀ i, cleared (low i) = s (low i) := by
    intro i
    have hw : low i ∈ List.ofFn low := List.mem_ofFn.mpr ⟨i, rfl⟩
    exact clearRegister_frame _ _ _ (ha _ (by simp only [List.mem_cons, List.mem_append, hw, or_true, true_or]))
  have haddr : hotAddress9 low cleared = hotAddress9 low s :=
    addrN_congr _ _ _ 9 (fun j hj => by simp only [lowN9, hj, dite_true]; exact hlow _)
  have hframe (w : Wire) (hw : w ∈ root :: tree.indexWires.dedup ++ paths) : prepared w = s w := by
    change Classical.run (hotPrepare9 low hot) cleared w = s w
    rw [hotPrepare_frame9 low hot cleared w (by
      intro i he
      exact List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) hw)]
    apply clearRegister_frame
    apply ha
    simp only [List.mem_cons, List.mem_append] at hw ⊢
    tauto
  have hroute : tree.routeLabel prepared = tree.routeLabel s := by
    apply tree.routeLabel_congr prepared s
    intro w hw
    exact hframe w (by simp [hw])
  let selected : Fin 512 := ⟨hotAddress9 low s, hotAddress_bound9 low s⟩
  apply phaseFactor_loaded9 data outcomes read hot tree root s prepared selected
  · intro i
    simpa only [Fin.ext_iff, haddr] using hotPrepare_marker9 low hot hi hdlow cleared hhot i
  · intro p hp
    rw [hframe root (by simp), hroute]
    exact hs.2 p hp

theorem measuredClear_recycled_coherent9 {n : Nat} (data : List (ClearPort n))
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (hotBank9 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths) (hshot : scratch ∉ hotBank9 hot)
    (hn : (data.map ClearPort.target).Nodup)
    (ha : ∀ w ∈ root :: List.ofFn low ++ tree.indexWires.dedup ++ paths,
      w ∉ data.map ClearPort.target)
    (hh : ∀ i, hot i ∈ data.map ClearPort.target)
    (start : Nat) (history : Fin start → Bool) :
    CoherentlyImplementsOn ((measuredClear9 data low hot tree root scratch paths start).instantiate read history)
      (Finsupp.lmapDomain ℂ ℂ (clearRegister (data.map ClearPort.target)))
      (fun s => Clean paths s ∧ LoadedClear9 data read low tree root s) := by
  unfold CoherentlyImplementsOn
  rw [measuredClear_run9]
  apply measureResetThen_coherent (data.map ClearPort.target)
    (fun outcomes => fixupSource9 data outcomes read low hot tree root scratch paths)
    (fun outcomes => basisIdeal id (fixupFactor9 data outcomes read low hot tree root))
    (fun _ s => HotClean9 hot s ∧ Clean paths s)
    (fun s => Clean paths s ∧ LoadedClear9 data read low tree root s)
    (clearRegister (data.map ClearPort.target)) hn (witness := zeroBasisState)
  · intro outcomes hout
    exact fixupSource_wellFormed9 data outcomes read low hot tree root scratch paths hl hi hdlow hs hshot
  · intro outcomes
    exact fixupSource_coherent9 data outcomes read low hot tree root scratch paths hl hi hdlow hbank hs hshot
  · intro outcomes hout s hvalid
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact clearRegister_clean _ s _ (hh i)
    · intro w hw
      rw [clearRegister_frame _ _ _ (ha w (by simp [hw]))]
      exact hvalid.1 w hw
    · rw [basisIdeal_ket, fixupFactor_recycled9 data outcomes read low hot tree root paths hi hdlow hbank ha hh s hvalid]
      rfl
  · simp [Clean, LoadedClear9, zeroBasisState]

end
end ShorECDLP.Entrant.MeasuredClear

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem fixupProgram_wellFormed9 {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths) (hshot : scratch ∉ hotBank9 hot) :
    (fixupProgram9 data refs low hot tree root scratch paths).WellFormed := by
  have hp := hotNetwork_physical9 low hot hi hdlow
  have hH (ws : List Wire) : CircuitWellFormed (ws.map Gate.H) := by
    intro g hg; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg; trivial
  unfold fixupProgram9
  apply straight_append_wellFormed
  · apply literalProgram_wellFormed
    rw [hotPrepare9,circuitWellFormed_append]
    exact ⟨by simp [CircuitWellFormed,Gate.WellFormed],ParityBank.parityNet_wellFormed 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hdlow) 9 le_rfl⟩
  · apply straight_append_wellFormed
    · exact literalProgram_wellFormed _ (hH _)
    · apply straight_append_wellFormed
      · apply recordLookupProgram_wellFormed
        apply recordUnary_physical _ _ _ _ _ hl
        intro row c hc
        refine ⟨?_,?_⟩
        · intro he; apply hs; subst c; simp only [List.mem_cons,List.mem_append] at hc ⊢; tauto
        · intro p hpm he
          exact hshot (he.symm ▸ phasePorts_targets9 hot _ p hpm)
      · apply straight_append_wellFormed
        · exact literalProgram_wellFormed _ ((circuitWellFormed_adjoint _).mpr (hH _))
        · rw [castFinish_wellFormed]
          exact straight_append_wellFormed _ _ (eraseNetwork_wellFormed n _ hp _)
            (literalProgram_wellFormed _ (by simp [CircuitWellFormed,Gate.WellFormed]))


open AndGadget in
 theorem fixupProgram_residue9 {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) :
    residue (fixupProgram9 data refs low hot tree root scratch paths) = 0 := by
  unfold fixupProgram9
  rw [residue_append,residue_literal_HPFree _ (hotPrepare_hp9 low hot)]
  simp only [residue_append,residue_literal,residue_cast,eraseNetwork_residue,
    recordLookup_residue _ _ _ _ _ (recordUnary_phaseFree tree root paths),Nat.zero_add]
  simp [List.map_map,Function.comp_def,primitivePhaseCost,Circuit.adjoint,List.map_reverse,Gate.adjoint]

open AndGadget in
 theorem measuredClear_residue9 {n} (data : List (ClearPort n))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (start : Nat) :
    residue (measuredClear9 data low hot tree root scratch paths start) = 0 := by
  rw [measuredClear9,residue_cast]
  apply measureThen_residue
  intro cursor refs
  rw [residue_cast]
  exact fixupProgram_residue9 data refs low hot tree root scratch paths


end
end ShorECDLP.Entrant.MeasuredClear
end

/-! ### Consolidated from `PoolHost.lean` -/
section
/-! Shared avoidance and cleanliness proofs for the thirty clean dialog-pool wires `14848..14877`.
None of these wires are touched by any lookup site, unit, corner block, or non-arithmetic helper
of `WEXUnlookup.rowC` or `WEXFast.rowCF`, and all thirty are clean (`false`) at every block
boundary. This simultaneously supports:
1. Replacing wire `10000` in the wide-row lookup path bank with `14848` (-1 qubit, 0 T-cost).
2. Hosting `14877, 14876, 14875, 14874` on untouched flag/finite wires during `arithS`/`SquareOB5`. -/

namespace ShorECDLP.Entrant.PoolHost
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant ECDSAAdd.Arithmetic.CompressedPointDialog
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-- Dialog-pool positions 733..762 (`14848..14877`): clean pool wires unused outside `arithS`/`SquareOB5`. -/
def poolBand : List Wire := List.range' 14848 30

theorem mem_poolBand (w : Wire) : w ∈ poolBand ↔ 14848 ≤ w ∧ w < 14878 := by
  simp only [poolBand, List.mem_range'_1]


def okBand (w : Wire) : Bool := Nat.blt w 14848 || Nat.ble 14878 w

theorem okBand_sound {w : Wire} (h : okBand w = true) : w ∉ poolBand := by
  rw [mem_poolBand]
  simp only [okBand, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  dsimp only [Wire] at *
  omega

def progAvoidB (p : ECDSAAdd.Program) : Bool :=
  p.all fun i => (instrList i).all okBand

def avoidWB {n} : WInstr n → Bool
  | .literal p => progAvoidB p
  | .lookup c ps => (portTargets ps).all okBand && c.all okBand

theorem progAvoidB_sound (p : ECDSAAdd.Program) (h : progAvoidB p = true) :
    ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires p := by
  intro w hw hm
  induction p with
  | nil => simp [ECDSAAdd.wires] at hm
  | cons i p ih =>
    simp only [progAvoidB, List.all_cons, Bool.and_eq_true] at h
    simp only [ECDSAAdd.wires, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact okBand_sound (List.all_eq_true.mp h.1 w (instr_mem i w hm)) hw
    · exact ih h.2 hm

theorem poolBand_not_of (L : List Wire) (hL : L.all okBand = true) :
    ∀ w ∈ poolBand, w ∉ L := by
  intro w hw hm
  exact okBand_sound (List.all_eq_true.mp hL w hm) hw

def AvoidsB (code : WCode 32768) : Prop :=
  (∀ w ∈ poolBand, ∀ p, WInstr.literal p ∈ code → w ∉ ECDSAAdd.wires p) ∧
    (∀ w ∈ poolBand, ∀ c ps, WInstr.lookup c ps ∈ code → w ∉ portTargets ps ∧ ∀ q ∈ c, q ≠ w)

theorem avoidsB_append {a b : WCode 32768} (ha : AvoidsB a) (hb : AvoidsB b) : AvoidsB (a ++ b) := by
  refine ⟨fun w hw p hp => ?_, fun w hw c ps hp => ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · exact ha.1 w hw p h
    · exact hb.1 w hw p h
  · rcases List.mem_append.mp hp with h | h
    · exact ha.2 w hw c ps h
    · exact hb.2 w hw c ps h

theorem avoidsB_sub {a b : WCode 32768} (h : ∀ i ∈ a, i ∈ b) (hb : AvoidsB b) : AvoidsB a :=
  ⟨fun w hw p hp => hb.1 w hw p (h _ hp), fun w hw c ps hp => hb.2 w hw c ps (h _ hp)⟩

theorem avoidsB_lit (p : ECDSAAdd.Program) (h : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires p) :
    AvoidsB (wLiteral (n := 32768) p) := by
  refine ⟨fun w hw q hq => ?_, fun w hw c ps hp => ?_⟩
  · simp only [wLiteral, List.mem_singleton, WInstr.literal.injEq] at hq
    rw [hq]; exact h w hw
  · simp [wLiteral] at hp

theorem avoidsB_lookup {c : Option Wire} {ps : List (LookupPort 32768)}
    (ht : ∀ w ∈ poolBand, w ∉ portTargets ps) (hc : ∀ w ∈ poolBand, ∀ q ∈ c, q ≠ w) :
    AvoidsB [.lookup c ps] := by
  refine ⟨fun _ _ _ hp => by simp at hp, fun w hw c' ps' hp => ?_⟩
  simp only [List.mem_singleton, WInstr.lookup.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact ⟨ht w hw, hc w hw⟩


theorem avoidsB_of_band (code : WCode 32768) (h : code.all avoidWB = true) : AvoidsB code := by
  refine ⟨fun w hw p hp => progAvoidB_sound p (List.all_eq_true.mp h _ hp) w hw,
    fun w hw c ps hp => ?_⟩
  have h0 := List.all_eq_true.mp h _ hp
  simp only [avoidWB, Bool.and_eq_true] at h0
  refine ⟨fun ht => okBand_sound (List.all_eq_true.mp h0.1 w ht) hw, fun q hq e => ?_⟩
  cases c with
  | none => simp at hq
  | some q' =>
    simp only [Option.mem_def, Option.some.injEq] at hq
    subst hq
    simp only [Option.all_some] at h0
    exact okBand_sound h0.2 (e ▸ hw)


theorem poolBand_scrAll : ∀ w ∈ poolBand, w ∉ WEX.scrAllWires := by
  rw [WEX.scrAllWires, WEX.scrWires, pbPairWires_eq, pbShortWires_eq, pbExtraWires_eq]
  exact poolBand_not_of _ (by decide +kernel)

theorem poolBand_yWires : ∀ w ∈ poolBand, w ∉ WEX.yWires := by
  intro w hw h
  have h1 := (WEX.yWires_bounds w h).2
  rw [mem_poolBand] at hw
  dsimp only [Wire] at *
  omega

theorem root_ne_poolBand : ∀ w ∈ poolBand, ∀ q ∈ (some windowRoot : Option Wire), q ≠ w := by
  intro w hw q hq
  rw [Option.mem_def, Option.some.injEq] at hq
  subst hq
  rw [mem_poolBand] at hw
  unfold windowRoot
  dsimp only [Wire] at *
  omega

theorem scrDLookup_avoidsB : AvoidsB [WInstr.lookup (some windowRoot) (WEX.scrDPorts probeRows)] :=
  avoidsB_lookup (by rw [WEX.scrDPorts_targets]; exact poolBand_scrAll) root_ne_poolBand

theorem siteLookup_avoidsB : AvoidsB [WInstr.lookup (some windowRoot) (sitePorts probeRows)] :=
  avoidsB_lookup (by rw [sitePorts_targets]; exact poolBand_scrAll) root_ne_poolBand

theorem cornerLoad_avoidsB : AvoidsB [WInstr.lookup (some windowRoot) (WEX.cornerPorts probeRows)] := by
  refine avoidsB_lookup ?_ root_ne_poolBand
  rw [WEX.cornerPorts_targets]
  intro w hw hm
  rcases List.mem_append.mp hm with h | h
  · exact poolBand_scrAll w hw h
  · exact poolBand_yWires w hw h

theorem yLookup_avoidsB : AvoidsB [WInstr.lookup (some windowRoot) (WEX.yPorts probeRows)] :=
  avoidsB_lookup (by rw [WEX.yPorts_targets]; exact poolBand_yWires) root_ne_poolBand

theorem scrNegP_avoidB : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires WEX.scrNegP :=
  WEX.neg_disjoint (negateYLayout streamLayout) streamLayout.core.equalNegY ECDSAAdd.p SquareReduction.c
    (negateYLayout_widths streamLayout streamLayout_widths).2 poolBand (poolBand_not_of _ (by decide +kernel))

theorem sfxCC_avoidsB : AvoidsB WEX.sfxCC := by
  simp only [WEX.sfxCC, WEX.scrDWires, pbShortWires_eq, pbExtraWires_eq]
  exact avoidsB_of_band _ (by decide +kernel)

theorem streamLayout_infSel : streamLayout.infinitySelect = 19816 := rfl
theorem streamLayout_dblSel : streamLayout.doubleSelect = 19815 := rfl
theorem streamLayout_genSel : streamLayout.genericSelect = 19814 := rfl
theorem streamLayout_eqX : streamLayout.core.equalX = 14111 := rfl
theorem streamLayout_eqNegY : streamLayout.core.equalNegY = 14112 := rfl
theorem streamLayout_dbl : streamLayout.core.double = 14114 := rfl
theorem streamLayout_fin : streamLayout.point.finite = 838 := rfl
theorem streamLayout_yLow : yLow streamLayout = 580 := rfl

private theorem zeroPorts_mem (xs ws : List Wire) (b : ZeroBit) (h : b ∈ zeroPorts xs ws) :
    b.input ∈ xs ∧ b.work ∈ ws := by
  induction xs generalizing ws with
  | nil => simp [zeroPorts] at h
  | cons x xs ih =>
    cases ws with
    | nil => simp [zeroPorts] at h
    | cons w ws =>
      simp only [zeroPorts, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih ws h
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private theorem poolBand_dialogPool_take (k : Nat) (hk : k ≤ 733) :
    ∀ w ∈ poolBand, w ∉ streamLayout.dialogPool.take k := by
  intro w hw hm
  have hp : streamLayout.dialogPool = ((List.range' 4115 5699).map streamWire).take 2613 := rfl
  rw [hp, List.take_take, List.mem_iff_getElem] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  simp only [List.length_take, List.length_map, List.length_range'] at hi
  simp only [List.getElem_take, List.getElem_map, List.getElem_range'] at hw
  rw [mem_poolBand] at hw
  unfold streamWire at hw
  dsimp only [Wire] at *
  split_ifs at hw <;> omega

private theorem poolBand_point_x : ∀ w ∈ poolBand, w ∉ streamLayout.point.x := by
  intro w hw hm
  rw [streamLayout_point] at hm
  simp only [List.mem_range'_1] at hm
  rw [mem_poolBand] at hw
  dsimp only [Wire] at *
  omega

private theorem poolBand_point_y : ∀ w ∈ poolBand, w ∉ streamLayout.point.y := by
  intro w hw hm
  rw [streamLayout_point] at hm
  simp only [List.mem_range'_1] at hm
  rw [mem_poolBand] at hw
  dsimp only [Wire] at *
  omega

private theorem wZeroWith_avoidsB (tail : Wire → WCode 32768) (ht : ∀ u, u ∉ poolBand → AvoidsB (tail u))
    (c : Wire) (hc : c ∉ poolBand) (bs : List ZeroBit)
    (hbs : ∀ b ∈ bs, b.input ∉ poolBand ∧ b.work ∉ poolBand) :
    AvoidsB (wZeroWith tail c bs) := by
  induction bs generalizing c with
  | nil => exact ht c hc
  | cons b bs ih =>
    obtain ⟨hbi, hbw⟩ := hbs b List.mem_cons_self
    have hbs' : ∀ b' ∈ bs, b'.input ∉ poolBand ∧ b'.work ∉ poolBand :=
      fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
    rw [wZeroWith]
    refine avoidsB_append (avoidsB_append ?_ (ih b.work hbw hbs')) ?_
    · refine avoidsB_lit _ fun w hw hm => ?_
      simp only [chainAnd, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at hm
      rcases hm with rfl | (rfl | rfl | rfl) | rfl
      · exact hbi hw
      · exact hc hw
      · exact hbi hw
      · exact hbw hw
      · exact hbi hw
    · refine avoidsB_lit _ fun w hw hm => ?_
      simp only [chainErase, ECDSAAdd.wires, ECDSAAdd.Instr.wires, ECDSAAdd.correctionWires,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hm
      rcases hm with rfl | (rfl | rfl | rfl) | rfl
      · exact hbi hw
      · exact hbw hw
      · exact hc hw
      · exact hbi hw
      · exact hbi hw

theorem scrDMiddle_avoidsB : AvoidsB WEX.scrDMiddle := by
  have hPairW : ∀ w ∈ poolBand, w ∉ WEX.scrPairWires := fun w hw h =>
    poolBand_scrAll w hw (by simp [WEX.scrAllWires, WEX.scrWires, h])
  have hShortW : ∀ w ∈ poolBand, w ∉ WEX.scrShortWires := fun w hw h =>
    poolBand_scrAll w hw (by simp [WEX.scrAllWires, WEX.scrWires, h])
  have hPairT : ∀ w ∈ poolBand, w ∉ WEX.scrPairTargets := by
    intro w hw h
    simp only [WEX.scrPairTargets, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false, streamLayout_fin, streamLayout_yLow] at h
    rcases h with (rfl | h) | rfl
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
    · exact poolBand_point_x w hw h
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
  have hShortT : ∀ w ∈ poolBand, w ∉ WEX.scrShortTargets := by
    intro w hw h
    simp only [WEX.scrShortTargets, List.mem_cons, List.mem_append, streamLayout_fin] at h
    rcases h with (rfl | h) | h
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
    · exact poolBand_point_x w hw h
    · exact poolBand_point_y w hw (List.mem_of_mem_take h)
  have hCxPair : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires (cxList WEX.scrPairWires WEX.scrPairTargets) := by
    intro w hw h
    rcases cxList_wires _ _ _ h with h | h
    · exact hPairW w hw h
    · exact hPairT w hw h
  have hCxShort : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires (cxList WEX.scrShortWires WEX.scrShortTargets) := by
    intro w hw h
    rcases cxList_wires _ _ _ h with h | h
    · exact hShortW w hw h
    · exact hShortT w hw h
  have hZW : AvoidsB (wZeroWith (wPairTailBare (yLow streamLayout) streamLayout.infinitySelect streamLayout.core.equalNegY)
      streamLayout.control (pairPorts streamLayout)) := by
    refine wZeroWith_avoidsB _ ?_ _ ?_ _ ?_
    · intro u hu
      refine avoidsB_lit _ fun w hw hm => ?_
      simp only [wPairTailBare, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false, streamLayout_yLow, streamLayout_infSel,
        streamLayout_eqNegY] at hm
      rw [mem_poolBand] at hw
      dsimp only [Wire, ECDSAAdd.Wire] at *
      rcases hm with (rfl | rfl | rfl) | rfl | (rfl | rfl | rfl)
      · exact hu ((mem_poolBand w).mpr hw)
      · omega
      · omega
      · omega
      · exact hu ((mem_poolBand w).mpr hw)
      · omega
      · omega
    · rw [mem_poolBand, streamLayout_control]; dsimp only [Wire]; omega
    · intro b hb
      obtain ⟨h1, h2⟩ := zeroPorts_mem _ _ b hb
      refine ⟨fun hm => ?_, fun hm => poolBand_dialogPool_take 257 (by omega) _ hm h2⟩
      simp only [ECDSAAdd.Entrant.pairSrc, List.mem_cons, streamLayout_fin] at h1
      rcases h1 with h1 | h1
      · rw [h1, mem_poolBand] at hm; dsimp only [Wire] at *; omega
      · exact poolBand_point_x _ hm h1
  have hScrP2 : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires WEX.scrP2 := by
    intro w hw hm
    rw [WEX.scrP2, zeroControlled_wires] at hm
    simp only [List.mem_toFinset, List.mem_cons, List.mem_flatMap, streamLayout_dbl, streamLayout_dblSel] at hm
    rcases hm with rfl | rfl | ⟨b, hb, hbw⟩
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
    · obtain ⟨h1, h2⟩ := zeroPorts_mem _ _ b hb
      simp only [ZeroBit.wires, List.mem_cons, List.not_mem_nil, or_false] at hbw
      rcases hbw with rfl | rfl
      · simp only [shortSrc, List.mem_cons, List.mem_append, streamLayout_fin] at h1
        rcases h1 with (h1 | h1) | h1
        · rw [h1, mem_poolBand] at hw; dsimp only [Wire] at *; omega
        · exact poolBand_point_x _ hw h1
        · exact poolBand_point_y _ hw (List.mem_of_mem_take h1)
      · exact poolBand_dialogPool_take 258 (by omega) _ hw h2
  rw [WEX.scrDMiddle]
  refine avoidsB_append (avoidsB_append (avoidsB_append (avoidsB_append (avoidsB_append
    (avoidsB_lit _ hCxPair) hZW) ?_) (avoidsB_lit _ hCxShort)) (avoidsB_lit _ hScrP2)) (avoidsB_lit _ hCxShort)
  refine avoidsB_lit _ fun w hw hm => ?_
  simp only [ECDSAAdd.wires_append, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, or_false, streamLayout_yLow] at hm
  rcases hm with hm | rfl
  · exact hCxPair w hw hm
  · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega

theorem gf_avoidB : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires (pointDialogGenericFlag streamLayout) :=
  progAvoidB_sound _ (by decide +kernel)

theorem scrD_avoidsB : AvoidsB scrDSite.code := by
  have hP : AvoidsB (wLiteral (n := 32768) WEX.scrNegP) := avoidsB_lit _ scrNegP_avoidB
  have hNegE : AvoidsB (wLiteral (n := 32768) WEX.scrNegE) := avoidsB_lit _ fun w hw hm => by
    simp only [WEX.scrNegE, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, streamLayout_genSel, streamLayout_eqNegY] at hm
    rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
  have hSw1 : AvoidsB (wLiteral (n := 32768) WEX.scrSw1) := avoidsB_lit _ fun w hw hm => by
    simp only [WEX.scrSw1, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, streamLayout_dblSel, streamLayout_eqNegY] at hm
    rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
  have hW1 : AvoidsB (wLiteral (n := 32768) WEX.scrW1) := avoidsB_lit _ fun w hw hm => by
    simp only [WEX.scrW1, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, streamLayout_infSel, streamLayout_dblSel,
      streamLayout_genSel, streamLayout_eqNegY] at hm
    rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
  have hW2 : AvoidsB (wLiteral (n := 32768) WEX.scrW2) := avoidsB_lit _ fun w hw hm => by
    simp only [WEX.scrW2, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, streamLayout_infSel, streamLayout_dblSel,
      streamLayout_genSel, streamLayout_eqNegY] at hm
    rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
  have hCP : AvoidsB [WInstr.lookup (some streamLayout.doubleSelect) (WEX.scrCPorts probeRows)] := by
    refine avoidsB_lookup ?_ ?_
    · intro w hw hm
      simp only [WEX.scrCPorts, portTargets, List.map_cons, List.map_append, List.mem_cons, List.mem_append,
        streamLayout_fin] at hm
      rcases hm with (rfl | hm) | hm
      · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
      · exact poolBand_point_x w hw (by
          change w ∈ portTargets (indexedPorts streamLayout.point.x (wFields probeRows .x) true) at hm
          rwa [indexed_targets] at hm)
      · exact poolBand_point_y w hw (by
          change w ∈ portTargets (indexedPorts streamLayout.point.y (wFields probeRows .y) true) at hm
          rwa [indexed_targets] at hm)
    · intro w hw q hq
      rw [Option.mem_def, Option.some.injEq] at hq
      subst hq; rw [streamLayout_dblSel, mem_poolBand] at *; dsimp only [Wire] at *; omega
  have hGF : AvoidsB (wLiteral (n := 32768) (pointDialogGenericFlag streamLayout)) := avoidsB_lit _ gf_avoidB
  rw [scrDSite_code, WEX.sfxMidF, WEX.cornersE_split]
  repeat' (with_reducible apply avoidsB_append)
  all_goals first
    | (with_reducible exact hP)
    | exact scrDLookup_avoidsB
    | exact sfxCC_avoidsB
    | exact scrDMiddle_avoidsB
    | (with_reducible exact hNegE)
    | (with_reducible exact hSw1)
    | (with_reducible exact hW1)
    | (with_reducible exact hW2)
    | exact hCP
    | (with_reducible exact hGF)


theorem scrCWrite_avoidB : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires WEX.scrCWrite := by
  have h1 : ∀ w ∈ poolBand, w ∉ [streamLayout.doubleSelect] := by
    intro w hw hm; simp only [streamLayout_dblSel, List.mem_singleton] at hm
    subst hm; rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
  have h2 : ∀ w ∈ poolBand, w ∉ WEX.cSources := by
    rw [WEX.cSources, pbPairWires_eq, WEX.yWires]
    exact poolBand_not_of _ (by decide +kernel)
  have h3 : ∀ w ∈ poolBand, w ∉ WEX.scrDTargets := poolBand_not_of _ (by decide +kernel)
  intro w hw hm
  rcases ccxList_wires _ _ _ _ hm with h | h | h
  · exact h1 w hw (by simp [h])
  · exact h2 w hw h
  · exact h3 w hw h

theorem unit1_avoidsB : AvoidsB WEXUnlookup.cornerUnit₁.code := by
  rw [WEXUnlookup.cornerUnit₁_code, WEX.cornerUnit₁, WEX.cornerPre₁]
  refine avoidsB_append (avoidsB_append cornerLoad_avoidsB ?_) yLookup_avoidsB
  refine ⟨fun w hw p hp => ?_, fun w hw c ps hp => ?_⟩
  · rcases WEX.cornerA1_mem _ hp with h | h
    · exact scrD_avoidsB.1 w hw p (sfxMid_in_scrD _ h)
    · cases h
      exact scrCWrite_avoidB w hw
  · rcases WEX.cornerA1_mem _ hp with h | h
    · exact scrD_avoidsB.2 w hw c ps (sfxMid_in_scrD _ h)
    · cases h

theorem unit2_avoidsB : AvoidsB WEXUnlookup.cornerUnit₂.code := by
  apply avoidsB_sub _ scrD_avoidsB
  intro i hi
  rw [WEXUnlookup.cornerUnit₂_code, WEX.cornerUnit₂] at hi
  rcases List.mem_append.mp hi with h | h
  · exact sfxMid_in_scrD _ (WEX.cornerA2_sub _ h)
  · rw [List.mem_singleton.mp h]
    exact WEXUnlookup.scrD_unload_mem





theorem band_not_poolBand (w : Nat) (h : newBand w) : w ∉ poolBand := by
  rw [mem_poolBand]
  unfold newBand at h
  dsimp only [Wire] at *
  omega

theorem pair1Prog_avoidB : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires pair1Prog :=
  wires_avoid_of pair1Prog_subset (fun w hw h => band_not_poolBand w (lists_band.1 w h) hw)

theorem pair2Prog_avoidB : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires pair2Prog :=
  wires_avoid_of pair2Prog_subset (fun w hw h => band_not_poolBand w (lists_band.2.1 w h) hw)

theorem zrep_avoidB : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires (ECDSAAdd.Frontier.zrep streamLayout) := by
  intro w hw hm
  rcases ECDSAAdd.Frontier.zrep_wires streamLayout _ hm with h | h
  · rw [streamLayout_fin] at h; subst h; rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
  · simp only [streamLayout_point, List.mem_range'_1] at h
    rw [mem_poolBand] at hw
    dsimp only [Wire] at *
    omega

private theorem avoidsB_litConcat (code : WCode 32768) (h : AvoidsB code) :
    ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires (WEX.litConcat code) := by
  induction code with
  | nil => intro w _ hm; simp [WEX.litConcat, ECDSAAdd.wires] at hm
  | cons i code ih =>
    have ht : AvoidsB code := ⟨fun u hu p hp => h.1 u hu p (List.mem_cons_of_mem _ hp),
      fun u hu c ps hp => h.2 u hu c ps (List.mem_cons_of_mem _ hp)⟩
    cases i with
    | literal p =>
      intro w hw hm
      simp only [WEX.litConcat, ECDSAAdd.wires_append, Finset.mem_union] at hm
      rcases hm with hm | hm
      · exact h.1 w hw p List.mem_cons_self hm
      · exact ih ht w hw hm
    | lookup c ps =>
      intro w hw hm
      exact ih ht w hw hm

theorem scrInArith_avoidB : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires scrInArith := by
  apply avoidsB_litConcat WEX.scrInMid
  have hPairW : ∀ w ∈ poolBand, w ∉ WEX.scrPairWires := fun w hw h =>
    poolBand_scrAll w hw (by simp [WEX.scrAllWires, WEX.scrWires, h])
  have hShortW : ∀ w ∈ poolBand, w ∉ WEX.scrShortWires := fun w hw h =>
    poolBand_scrAll w hw (by simp [WEX.scrAllWires, WEX.scrWires, h])
  have hPairT : ∀ w ∈ poolBand, w ∉ WEX.scrPairTargets := by
    intro w hw h
    simp only [WEX.scrPairTargets, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false, streamLayout_fin, streamLayout_yLow] at h
    rcases h with (rfl | h) | rfl
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
    · exact poolBand_point_x w hw h
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
  have hShortT : ∀ w ∈ poolBand, w ∉ WEX.scrShortTargets := by
    intro w hw h
    simp only [WEX.scrShortTargets, List.mem_cons, List.mem_append, streamLayout_fin] at h
    rcases h with (rfl | h) | h
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
    · exact poolBand_point_x w hw h
    · exact poolBand_point_y w hw (List.mem_of_mem_take h)
  have hCxPair : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires (cxList WEX.scrPairWires WEX.scrPairTargets) := by
    intro w hw h
    rcases cxList_wires _ _ _ h with h | h
    · exact hPairW w hw h
    · exact hPairT w hw h
  have hCxShort : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires (cxList WEX.scrShortWires WEX.scrShortTargets) := by
    intro w hw h
    rcases cxList_wires _ _ _ h with h | h
    · exact hShortW w hw h
    · exact hShortT w hw h
  have hZW : AvoidsB (wZeroWith (wPairTailBare (yLow streamLayout) streamLayout.doubleSelect streamLayout.genericSelect)
      streamLayout.control (pairPorts streamLayout)) := by
    refine wZeroWith_avoidsB _ ?_ _ ?_ _ ?_
    · intro u hu
      refine avoidsB_lit _ fun w hw hm => ?_
      simp only [wPairTailBare, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false, streamLayout_yLow, streamLayout_dblSel,
        streamLayout_genSel] at hm
      rw [mem_poolBand] at hw
      dsimp only [Wire, ECDSAAdd.Wire] at *
      rcases hm with (rfl | rfl | rfl) | rfl | (rfl | rfl | rfl)
      · exact hu ((mem_poolBand w).mpr hw)
      · omega
      · omega
      · omega
      · exact hu ((mem_poolBand w).mpr hw)
      · omega
      · omega
    · rw [mem_poolBand, streamLayout_control]; dsimp only [Wire]; omega
    · intro b hb
      obtain ⟨h1, h2⟩ := zeroPorts_mem _ _ b hb
      refine ⟨fun hm => ?_, fun hm => poolBand_dialogPool_take 257 (by omega) _ hm h2⟩
      simp only [ECDSAAdd.Entrant.pairSrc, List.mem_cons, streamLayout_fin] at h1
      rcases h1 with h1 | h1
      · rw [h1, mem_poolBand] at hm; dsimp only [Wire] at *; omega
      · exact poolBand_point_x _ hm h1
  have hScrInP2 : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires WEX.scrInP2 := by
    intro w hw hm
    rw [WEX.scrInP2, zeroControlled_wires] at hm
    simp only [List.mem_toFinset, List.mem_cons, List.mem_flatMap, streamLayout_eqX, streamLayout_eqNegY] at hm
    rcases hm with rfl | rfl | ⟨b, hb, hbw⟩
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
    · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega
    · obtain ⟨h1, h2⟩ := zeroPorts_mem _ _ b hb
      simp only [ZeroBit.wires, List.mem_cons, List.not_mem_nil, or_false] at hbw
      rcases hbw with rfl | rfl
      · simp only [shortSrc, List.mem_cons, List.mem_append, streamLayout_fin] at h1
        rcases h1 with (h1 | h1) | h1
        · rw [h1, mem_poolBand] at hw; dsimp only [Wire] at *; omega
        · exact poolBand_point_x _ hw h1
        · exact poolBand_point_y _ hw (List.mem_of_mem_take h1)
      · exact poolBand_dialogPool_take 258 (by omega) _ hw h2
  rw [WEX.scrInMid]
  refine avoidsB_append (avoidsB_append (avoidsB_append (avoidsB_append (avoidsB_append
    (avoidsB_lit _ hCxPair) hZW) ?_) (avoidsB_lit _ hCxShort)) (avoidsB_lit _ hScrInP2)) (avoidsB_lit _ hCxShort)
  refine avoidsB_lit _ fun w hw hm => ?_
  simp only [ECDSAAdd.wires_append, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, or_false, streamLayout_yLow] at hm
  rcases hm with hm | rfl
  · exact hCxPair w hw hm
  · rw [mem_poolBand] at hw; dsimp only [Wire] at *; omega

theorem site1Arith_avoidB : ∀ w ∈ poolBand, w ∉ ECDSAAdd.wires site1Arith := by
  intro w hw
  simp only [site1Arith, ECDSAAdd.wires_append, Finset.mem_union, not_or]
  exact ⟨⟨⟨scrInArith_avoidB w hw, gf_avoidB w hw⟩, zrep_avoidB w hw⟩, pair1Prog_avoidB w hw⟩

theorem site1_avoidsB : AvoidsB (site1 probeRows).code := by
  rw [site1_code]
  exact avoidsB_append (a := [_]) siteLookup_avoidsB
    (avoidsB_append (a := [_]) (avoidsB_lit site1Arith site1Arith_avoidB) siteLookup_avoidsB)

theorem site2Lookup_avoidsB : AvoidsB [WInstr.lookup (some windowRoot) (site2Ports probeRows)] :=
  avoidsB_lookup (by rw [site2Ports_targets]; exact fun w hw h => poolBand_scrAll w hw (site2_sub _ h)) root_ne_poolBand

theorem site2_avoidsB : AvoidsB (site2 probeRows).code := by
  rw [site2_code]
  exact avoidsB_append (a := [_]) site2Lookup_avoidsB
    (avoidsB_append (a := [_]) (avoidsB_lit pair2Prog pair2Prog_avoidB) site2Lookup_avoidsB)

theorem triple_avoidsB : AvoidsB (constSite streamLayout streamLayout.point.x (wFields probeRows .tripleX)).code := by
  have hw : ∀ w ∈ poolBand, w ∉ (streamLayout.recoveryConstant streamLayout.point.x).wires :=
    poolBand_not_of _ (by decide +kernel)
  have ht : ∀ w ∈ poolBand, w ∉ (streamLayout.recoveryConstant streamLayout.point.x).src :=
    poolBand_not_of _ (by decide +kernel)
  have hg : ∀ w ∈ poolBand, streamLayout.core.generic ≠ w := fun w hwm h =>
    poolBand_not_of [streamLayout.core.generic] (by decide +kernel) w hwm (by simp [h])
  rw [constSite_code]
  refine ⟨fun w hwm p hp => ?_, fun w hwm c ps hp => ?_⟩
  · rcases List.mem_cons.mp hp with h | h
    · cases h
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact wires_avoid_of (MeasuredCanonicalModLayout.program_wires_subset _ _ _) hw w hwm
    · cases List.mem_singleton.mp h
  · have hp' : c = some streamLayout.core.generic ∧
        ps = indexedPorts (streamLayout.recoveryConstant streamLayout.point.x).src (wFields probeRows .tripleX) true := by
      rcases List.mem_cons.mp hp with h | h
      · exact WInstr.lookup.inj h
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact WInstr.lookup.inj (List.mem_singleton.mp h)
    obtain ⟨rfl, rfl⟩ := hp'
    refine ⟨fun hm => ht w hwm (by rw [indexed_targets] at hm; exact hm), fun q hq => ?_⟩
    rw [Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact hg w hwm

theorem rowC_unit_avoidsB (u : UnitSite 32768) (hu : Block2.unit u ∈ WEXUnlookup.rowC) : AvoidsB u.code := by
  rcases List.mem_append.mp hu with h | h
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp h
    cases c with
    | plain code => cases he
    | masked site =>
      cases he
      rcases rowL_masked_cases site (WEXUnlookup.rowHead_sub _ hc) with rfl | rfl | rfl | rfl
      · exact site1_avoidsB
      · exact triple_avoidsB
      · exact site2_avoidsB
      · exact scrD_avoidsB
  · simp only [WEXUnlookup.rowPost3, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
      Block2.unit.injEq] at h
    rcases h with rfl | rfl
    · exact unit1_avoidsB
    · exact unit2_avoidsB




/-! ### Extending 15-bit placed instructions to 16-bit bank with extra path wire `14848` -/

def wideBits : List Wire := WEX.windowBits ++ [871]
def widePathBank : List Wire := PathShare.pathBank ++ [14848]

theorem mem_14848_poolBand : (14848 : Wire) ∈ poolBand := by
  decide

theorem wide_bits_paths_nodup : (wideBits ++ widePathBank).Nodup := by decide +kernel

theorem wide_root_nodup (q : Wire) (hq : q ∈ newSource) (h14848 : q ≠ 14848)
    (hold : (q :: WEX.windowBits ++ PathShare.pathBank).Nodup) :
    (q :: wideBits ++ widePathBank).Nodup := by
  rw [List.cons_append, List.nodup_cons]
  refine ⟨?_, wide_bits_paths_nodup⟩
  intro hm
  have hn := (List.nodup_cons.mp hold).1
  have ha := (WideSigned.Geometry.newSource_away .w16 q hq).1
  simp only [wideBits, widePathBank, List.mem_append, List.mem_singleton] at hm
  rcases hm with (h | h) | h | h
  · exact hn (List.mem_append_left _ h)
  · exact ha (by simpa [WideSigned.Geometry.extra, WideSigned.Geometry.Width.bits] using h)
  · exact hn (List.mem_append_right _ h)
  · exact h14848 h

theorem extend_literal_wide (p : ECDSAAdd.Program)
    (hs : ECDSAAdd.wires p ⊆ newSource.toFinset)
    (h14848 : (14848 : Wire) ∉ ECDSAAdd.wires p)
    (hp : PlacedPair WEX.windowBits PathShare.pathBank windowRoot (WInstr.literal (n := 32768) p)) :
    PlacedPair wideBits widePathBank windowRoot (WInstr.literal (n := 32768) p) := by
  intro v hv hm
  have ha := (WideSigned.Geometry.newSource_away .w16 v (List.mem_toFinset.mp (hs hm))).1
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hp _ (by simp) hm
  rcases List.mem_append.mp hv with hb | hp'
  · rcases List.mem_append.mp hb with h | h
    · exact hp v (by simp [h]) hm
    · exact ha (by simpa [WideSigned.Geometry.extra, WideSigned.Geometry.Width.bits] using h)
  · rcases List.mem_append.mp hp' with h | h
    · exact hp v (by simp [h]) hm
    · rw [List.mem_singleton.mp h] at hm
      exact h14848 hm

theorem extend_lookup_wide (c : Option Wire) (ps : List (LookupPort 32768))
    (hs : (∀ q ∈ c, q ∈ newSource) ∧ portTargets ps ⊆ newSource)
    (h14848 : (14848 : Wire) ∉ portTargets ps ∧ ∀ q ∈ c, q ≠ 14848)
    (hp : PlacedPair WEX.windowBits PathShare.pathBank windowRoot (WInstr.lookup c ps)) :
    PlacedPair wideBits widePathBank windowRoot (WInstr.lookup c ps) := by
  have hq : lookupRoot windowRoot c ∈ newSource := by
    cases c with
    | none =>
      change windowRoot ∈ newSource
      exact newSource_of_bounds [windowRoot] (by decide) (by simp)
    | some q => exact hs.1 q rfl
  have hq48 : lookupRoot windowRoot c ≠ 14848 := by
    cases c with
    | none => decide
    | some q => exact h14848.2 q rfl
  refine ⟨wide_root_nodup _ hq hq48 hp.1, hp.2.1, hp.2.2.1, ?_⟩
  intro v hv ht
  have ha := (WideSigned.Geometry.newSource_away .w16 v (hs.2 ht)).1
  rcases List.mem_cons.mp hv with rfl | hv
  · exact List.disjoint_left.mp hp.2.2.2 (by simp) ht
  rcases List.mem_cons.mp hv with rfl | hv
  · exact List.disjoint_left.mp hp.2.2.2 (by simp) ht
  rcases List.mem_append.mp hv with hb | hp'
  · rcases List.mem_append.mp hb with h | h
    · exact List.disjoint_left.mp hp.2.2.2 (by simp [h]) ht
    · exact ha (by simpa [WideSigned.Geometry.extra, WideSigned.Geometry.Width.bits] using h)
  · rcases List.mem_append.mp hp' with h | h
    · exact List.disjoint_left.mp hp.2.2.2 (by simp [h]) ht
    · rw [List.mem_singleton.mp h] at ht
      exact h14848.1 ht

theorem extend_site_wide (B : PathShare.Bank) (hbits : B.bits = wideBits) (hpaths : B.paths = widePathBank)
    (u : UnitSite 32768) (hu : Block2.unit u ∈ WEXUnlookup.rowC)
    (hg : SiteGeoP PathShare.bank15 u.clear) :
    SiteGeoP B (WideSigned.Rows.site (WideSigned.Geometry.rows .w16) u.clear) := by
  have hsup := WideSigned.Geometry.site_support u hu hg.kind
  have hav := rowC_unit_avoidsB u hu
  have hclr : ∀ i ∈ u.clear.code, i ∈ u.code := by
    intro i hi
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨b, _, he⟩ := List.mem_map.mp h
      cases b with
      | plain _ => cases he
      | masked s => cases he; exact hi
    · simp only [WEXUnlookup.rowPost3, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
        Block2.unit.injEq, false_or, or_false] at h
      rcases h with rfl | rfl <;>
      · simp only [WEXUnlookup.cornerUnit₁, WEXUnlookup.cornerUnit₂, WEXUnlookup.ySite,
          WEXUnlookup.scrDClear, MaskedSite.code, MaskedSite.prefix, UnitSite.code,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
        rcases hi with rfl | rfl <;> simp
  refine ⟨?_, WideSigned.Rows.kind _ _ hg.kind⟩
  intro i hi
  rw [WideSigned.Rows.site_code] at hi
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hi
  have hp := hg.placed old ho
  have hmem := hclr old ho
  cases old with
  | literal p =>
    rw [hbits, hpaths]
    exact extend_literal_wide p (hsup.1 p ho) (hav.1 14848 mem_14848_poolBand p hmem) hp
  | lookup c ps =>
    have he := extend_lookup_wide c ps (hsup.2 c ps ho) (hav.2 14848 mem_14848_poolBand c ps hmem)
      (placed_implies_pair WEX.windowBits PathShare.pathBank windowRoot _ hp)
    have ht : portTargets (WideSigned.Rows.ports (WideSigned.Geometry.rows .w16) ps) = portTargets ps :=
      WideSigned.Rows.targets _ _
    rw [hbits, hpaths]
    exact ⟨he.1, ht ▸ hp.2.1, ht ▸ he.2.2.2⟩

theorem extend_unit_wide (B : PathShare.Bank) (hbits : B.bits = wideBits) (hpaths : B.paths = widePathBank)
    (u : UnitSite 32768) (hu : Block2.unit u ∈ WEXUnlookup.rowC)
    (hg : UnitGeoP PathShare.bank15 u) :
    UnitGeoP B (WideSigned.Rows.unit (WideSigned.Geometry.rows .w16) u) := by
  have hav := rowC_unit_avoidsB u hu
  refine ⟨?_, extend_site_wide B hbits hpaths u hu hg.site⟩
  intro i hi
  rw [WideSigned.Rows.unit_code] at hi
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hi
  have hp := hg.placed old ho
  have hmem : old ∈ erase2 WEXUnlookup.rowC := List.mem_flatMap.mpr ⟨.unit u, hu, ho⟩
  have hext : PlacedPair wideBits widePathBank windowRoot old := by
    cases old with
    | literal p =>
      exact extend_literal_wide p (W15C.rowC_lit_new p hmem) (hav.1 14848 mem_14848_poolBand p ho) hp
    | lookup c ps =>
      exact extend_lookup_wide c ps (W15C.rowC_look_new c ps hmem) (hav.2 14848 mem_14848_poolBand c ps ho) hp
  rw [hbits, hpaths]
  exact WideSigned.Geometry.placed_lift (WideSigned.Geometry.rows .w16) wideBits widePathBank old hext

/-! ### Four-wire flag hosting (`14874..14877` on `14111, 19816, 838, 14112`) -/



def perm4 (w : Wire) : Wire :=
  if w = 14877 then 14111
  else if w = 14111 then 14877
  else if w = 14876 then 19816
  else if w = 19816 then 14876
  else if w = 14875 then 838
  else if w = 838 then 14875
  else if w = 14874 then 14112
  else if w = 14112 then 14874
  else w



def enc4 : ECDSAAdd.Program :=
  [.X 14111,
   .CX 838 19816, .X 19816,
   .CX 14113 838, .CX 19815 838, .CX 19814 838, .CX 14112 838,
   .CX 14112 19815, .CX 14112 19814,
   .CCX 19815 19814 14112]

def dec4 : ECDSAAdd.Program :=
  [.CCX 19815 19814 14112,
   .CX 14112 19814, .CX 14112 19815,
   .CX 14112 838, .CX 19814 838, .CX 19815 838, .CX 14113 838,
   .X 19816, .CX 838 19816,
   .X 14111]

def host4Set (p : ECDSAAdd.Program) : Prop :=
  (14877 ∈ ECDSAAdd.wires p ∨ 14876 ∈ ECDSAAdd.wires p ∨
    14875 ∈ ECDSAAdd.wires p ∨ 14874 ∈ ECDSAAdd.wires p) ∧
  14111 ∉ ECDSAAdd.wires p ∧ 19816 ∉ ECDSAAdd.wires p ∧
  838 ∉ ECDSAAdd.wires p ∧ 14112 ∉ ECDSAAdd.wires p ∧
  19815 ∉ ECDSAAdd.wires p ∧ 19814 ∉ ECDSAAdd.wires p

instance (p : ECDSAAdd.Program) : Decidable (host4Set p) :=
  inferInstanceAs (Decidable
    ((14877 ∈ ECDSAAdd.wires p ∨ 14876 ∈ ECDSAAdd.wires p ∨
      14875 ∈ ECDSAAdd.wires p ∨ 14874 ∈ ECDSAAdd.wires p) ∧
    14111 ∉ ECDSAAdd.wires p ∧ 19816 ∉ ECDSAAdd.wires p ∧
    838 ∉ ECDSAAdd.wires p ∧ 14112 ∉ ECDSAAdd.wires p ∧
    19815 ∉ ECDSAAdd.wires p ∧ 19814 ∉ ECDSAAdd.wires p))

def hostBlock7 (p : ECDSAAdd.Program) : ECDSAAdd.Program :=
  if host4Set p then
    enc4 ++ progRelabel perm4 (hostBlock3 p) ++ dec4
  else hostBlock3 p

def hostExtra (p : ECDSAAdd.Program) : Nat :=
  if host4Set p then 2 else 0



theorem hostBlock7_meas (p : ECDSAAdd.Program) :
    ECDSAAdd.measurementCount (hostBlock7 p) = ECDSAAdd.measurementCount p := by
  unfold hostBlock7
  split_ifs
  · simp [ECDSAAdd.measurementCount_append, enc4, dec4, ECDSAAdd.measurementCount,
      relabel_meas, hostBlock3_meas]
  · exact hostBlock3_meas p

theorem hostBlock7_toffoli (p : ECDSAAdd.Program) :
    ECDSAAdd.toffoliCount (hostBlock7 p) = ECDSAAdd.toffoliCount p + hostExtra p := by
  unfold hostBlock7 hostExtra
  split_ifs
  · simp only [ECDSAAdd.toffoliCount_append, relabel_toffoli, hostBlock3_toffoli]
    have h1 : ECDSAAdd.toffoliCount enc4 = 1 := rfl
    have h2 : ECDSAAdd.toffoliCount dec4 = 1 := rfl
    omega
  · simp [hostBlock3_toffoli]





def FlagInv7 (b : BasisState) : Prop :=
  b 14111 = true ∧
  b 19816 = !b 838 ∧
  b 838 = (b 14113 ^^ b 19815 ^^ b 19814 ^^ b 14112) ∧
  (b 19815 = true → b 19814 = false) ∧
  (b 14112 = true → b 19815 = false ∧ b 19814 = false)

def Clean4 (b : BasisState) : Prop :=
  b 14877 = false ∧ b 14876 = false ∧ b 14875 = false ∧ b 14874 = false












/-! ### `hostCode7`, `HostOK7`, `CodeHost7`, and `rowC_host7` -/

def hostCode7 {n} (code : WCode n) : WCode n :=
  if code.all isLit then
    [.literal (hostBlock7 (ECDSAAdd.Baselines.normalizeProgram (litProg code)))]
  else normalizeW code

def hostCodeExtra {n} (code : WCode n) : Nat :=
  if code.all isLit then
    hostExtra (ECDSAAdd.Baselines.normalizeProgram (litProg code))
  else 0

theorem hostCode7_eq_host {n} {code : WCode n} (h : code.all isLit = true) :
    hostCode7 code = [.literal (hostBlock7 (ECDSAAdd.Baselines.normalizeProgram (litProg code)))] := by
  simp [hostCode7, h]

theorem hostCode7_eq_norm {n} {code : WCode n} (h : ¬ code.all isLit = true) :
    hostCode7 code = normalizeW code := by
  simp [hostCode7, h]

theorem hostCode7_layouts {n} (bits paths : List Wire) (root : Wire) (code : WCode n)
    (hl : LookupLayouts bits paths root (normalizeW code)) : LookupLayouts bits paths root (hostCode7 code) := by
  by_cases h : code.all isLit = true
  · rw [hostCode7_eq_host h]
    exact ⟨hl.1, fun c ps hm => by simp at hm⟩
  · rw [hostCode7_eq_norm h]
    exact hl

theorem hostCode7_counts {n} (bits paths : List Wire) (root : Wire) (code : WCode n) :
    codeRecords bits paths root (hostCode7 code) = codeRecords bits paths root (normalizeW code) ∧
    literalToffolis (hostCode7 code) = literalToffolis (normalizeW code) + hostCodeExtra code ∧
    traversals (hostCode7 code) = traversals code := by
  by_cases h : code.all isLit = true
  · rw [hostCode7_eq_host h]
    obtain ⟨h1, h2, -, h4⟩ := litProg_counts bits paths root code ((allLit_iff code).mp h)
    refine ⟨?_, ?_, ?_⟩
    · simp only [codeRecords, h1, hostBlock7_meas, ECDSAAdd.Baselines.normalize_measurements, Nat.add_zero]
    · simp only [literalToffolis, hostCodeExtra, h, ↓reduceIte, h2, hostBlock7_toffoli, Nat.add_zero]
    · simp only [traversals, h4]
  · rw [hostCode7_eq_norm h]
    refine ⟨rfl, ?_, traversals_normalize code⟩
    simp [hostCodeExtra, h]




def HostOK4 {n} : Block2 n → ECDSAAdd.State → Prop
  | .plain code, st =>
      host4Set (litProg code) →
        FlagInv7 st.basis ∧ Clean4 st.basis ∧
        ∀ m, Clean4 (ECDSAAdd.run (litProg code) m st).basis ∧
          (ECDSAAdd.run (litProg code) m st).basis 14113 = st.basis 14113
  | .unit _, _ => True


def CodeHost4 {n} (read : ConstantBit n → Bool) (address : Nat) : Code n → ECDSAAdd.State → Prop
  | [], _ => True
  | b :: code, st => HostOK4 (toBlock2 b) st ∧
      ∀ m, m.length = ECDSAAdd.measurementCount (blockReference read address b) →
        CodeHost4 read address code (ECDSAAdd.run (blockReference read address b) m st)

def CodeHost4_2 {n} (read : ConstantBit n → Bool) (address : Nat) : Code2 n → ECDSAAdd.State → Prop
  | [], _ => True
  | b :: code, st => HostOK4 b st ∧
      ∀ m, m.length = ECDSAAdd.measurementCount (blockReference2 read address b) →
        CodeHost4_2 read address code (ECDSAAdd.run (blockReference2 read address b) m st)



theorem host4_append {n} (read : ConstantBit n → Bool) (address : Nat) (a b : Code n)
    (st : ECDSAAdd.State) (ha : CodeHost4 read address a st)
    (hb : ∀ m, m.length = ECDSAAdd.measurementCount (reference read address a) →
      CodeHost4 read address b (ECDSAAdd.run (reference read address a) m st)) :
    CodeHost4 read address (a ++ b) st := by
  induction a generalizing st with
  | nil => simpa [CodeHost4, ECDSAAdd.run] using hb [] rfl
  | cons x xs ih =>
    refine ⟨ha.1, ?_⟩
    intro m hm
    apply ih _ (ha.2 m hm)
    intro tail ht
    have hc := hb (m ++ tail) (by simp [ECDSAAdd.measurementCount_append, hm, ht])
    rw [reference_cons, run_append_records _ _ m tail st hm] at hc
    exact hc











structure CheckedH4 {n} (read : ConstantBit n → Bool) (address : Nat)
    (Pre : BasisState → Prop) (code : Code n) (Post : BasisState → Prop) : Prop where
  checked : Checked read address Pre code Post
  host4 : ∀ st, Pre st.basis → CodeHost4 read address code st

namespace CheckedH4
variable {n : Nat} {read : ConstantBit n → Bool} {address : Nat}
variable {A B C : BasisState → Prop} {a b : Code n}

theorem seq (ha : CheckedH4 read address A a B) (hb : CheckedH4 read address B b C) :
    CheckedH4 read address A (a ++ b) C :=
  ⟨ha.checked.seq hb.checked, fun st hs => host4_append read address a b st (ha.host4 st hs)
    (fun m _ => hb.host4 _ (ha.checked.correct st m hs).2)⟩



end CheckedH4


attribute [local irreducible] ECDSAAdd.run








/-! ### Support retirement and compaction for the 4 newly hosted wires (`1612` narrow, `1613` wide) -/

def retiredH7 (w : Nat) : Prop :=
  retiredH w ∨ w = 14877 ∨ w = 14876 ∨ w = 14875 ∨ w = 14874
instance : DecidablePred retiredH7 := fun w =>
  inferInstanceAs (Decidable (retiredH w ∨ w = 14877 ∨ w = 14876 ∨ w = 14875 ∨ w = 14874))




























def blockExtra {n} : Block2 n → Nat
  | .plain code => hostCodeExtra code
  | .unit _ => 0

def codeExtra {n} : Code2 n → Nat
  | [] => 0
  | b :: code => blockExtra b + codeExtra code






/-! ### Hosted narrow blocks (`PathShare.Bank`) using `hostCode7` -/

def blockProgH7 {n} (B : PathShare.Bank) (b : Block2 n) (start : Nat) :
    Straight n start (start + blockRecP2 B b) :=
  match b with
  | .plain code => castFinish (congrArg (fun k => start + k) (hostCode7_counts B.bits B.paths windowRoot code).1)
      (compile B.bits B.paths windowRoot (hostCode7 code) start)
  | .unit u => blockProgP2 B (.unit u) start


def blockTP7 {n} (B : PathShare.Bank) : Block2 n → Nat
  | .plain code => blockTP2 B (.plain code) + hostCodeExtra code
  | .unit u => blockTP2 B (.unit u)









end
end ShorECDLP.Entrant.PoolHost
end

/-! ### Consolidated from `TightSupport.lean` -/
section
namespace ShorECDLP.Entrant.TightSupport
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare WideSigned WideSigned.Fast16
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local irreducible] List.ofFn WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear ECDSAAdd.Baselines.normalizeProgram


namespace FastSite
open WideSigned.Fast16.FastSite
variable {n : Nat} (f : FastSite n)



end FastSite

namespace FastSite1
open WideSigned.Fast16.FastSite1
variable {n : Nat} (f : FastSite1 n)



end FastSite1







attribute [local irreducible] WideSigned.Row16.code WideSigned.Fast16.fprog
  Straight.instantiate AdaptiveCircuit.run































/-! ### Narrow-window compaction transport (`PoolHost.piH7`, `< 1612`) -/



















end
end ShorECDLP.Entrant.TightSupport
end

/-! ### Consolidated from `WideBank8.lean` -/
section
/-! Balanced eight-bit bank for the sixteen-bit clears of the wide (seventeen-bit) window rows.

Every masked clear of a wide row is a recycled measured clear over the sixteen address bits
`855..869, 871`. The shipped bank splits them seven low / nine high, costing
`(2^7 - 1) + (2^9 - 1) = 638` CCX per clear. This file instantiates the generic split network at
eight low bits (256 unary wires, 255 cells) with an eight-wire high tree, costing `254 + 255 = 502` after specializing the known-one first split.

The 256 hot wires are the first 256 cleared targets (`headD + i`), and the phase scratch is the
ninth wire `14840` of the old clear path bank, which the eight-level tree no longer uses. The
scratch is only a dirty ancilla of `mixedCircuit`, so it need not be a cleared target.

Everything bank-independent (site geometry, swap networks, select code, frame, sign) is imported;
only the declarations whose definitions contain the clear are re-instantiated below. -/

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Nat-indexed views of the eight low address wires and the 256 unary wires. -/
def lowN8 (low : Fin 8 → Wire) (j : Nat) : Wire := if h : j < 8 then low ⟨j, h⟩ else low 0

def hotNat8 (hot : Fin 256 → Wire) (x : Nat) : Wire := if h : x < 256 then hot ⟨x, h⟩ else hot 0

/-- The low-address bank: eight address bits split into 256 unary wires. -/
def hotNetwork8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) : List SplitCell :=
  hotNetN (lowN8 low) (hotNat8 hot) 8

def slowHotPrepare8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) : Circuit :=
  [.X (hot 0)] ++ splitNetwork (hotNetwork8 low hot)

def hotPrepare8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) : Circuit :=
  [.X (hot 0)] ++ ParityBank.parityNet (lowN8 low) (hotNat8 hot) 8

def hotAddress8 (low : Fin 8 → Wire) (s : BasisState) : Nat := addrN (lowN8 low) s 8

def HotClean8 (hot : Fin 256 → Wire) (s : BasisState) : Prop := ∀ i, s (hot i) = false

theorem hotNetwork_length8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) :
    (hotNetwork8 low hot).length = 255 := by
  simp [hotNetwork8, hotNetN_length]

theorem hotLayout_of8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j) :
    HotLayout 8 (lowN8 low) (hotNat8 hot) := by
  constructor
  · intro x y hx hy he
    have hx' : x < 256 := by simpa using hx
    have hy' : y < 256 := by simpa using hy
    simp only [hotNat8, hx', hy', dite_true] at he
    exact congrArg Fin.val (hi he)
  · intro j x hj hx
    have hx' : x < 256 := by simpa using hx
    simp only [lowN8, hotNat8, hj, hx', dite_true]
    exact hd _ _

theorem mem_hotNetwork8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (c : SplitCell)
    (hc : c ∈ hotNetwork8 low hot) :
    ∃ j : Fin 8, ∃ x y : Fin 256, c = ⟨low j, hot x, hot y⟩ ∧ x ≠ y := by
  obtain ⟨j, i, hj, hi, rfl⟩ := mem_hotNetN _ _ 8 c hc
  have h2 : i + 2^j < 2^8 := pow_level_lt hj i hi
  have h2' : i + 2^j < 256 := by simpa using h2
  have h1 : i < 256 := by omega
  refine ⟨⟨j, hj⟩, ⟨i, h1⟩, ⟨i + 2^j, h2'⟩, ?_, ?_⟩
  · simp [lowN8, hotNat8, hj, h1, h2']
  · intro he
    have := congrArg Fin.val he
    have hp : 0 < 2^j := by positivity
    simp at this

theorem hotNetwork_physical8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j) :
    ∀ c ∈ hotNetwork8 low hot, c.Physical := by
  intro c hc
  obtain ⟨j, x, y, rfl, hxy⟩ := mem_hotNetwork8 low hot c hc
  exact ⟨hd j x, hd j y, fun he => hxy (hi he)⟩

theorem hotStart8 (hot : Fin 256 → Wire) (hi : Function.Injective hot)
    (s : BasisState) (hs : HotClean8 hot s) :
    ∀ x, x < 2^8 → Classical.run [.X (hot 0)] s (hotNat8 hot x) = decide (x = 0) := by
  intro x hx
  have hx' : x < 256 := by simpa using hx
  simp only [hotNat8, hx', dite_true]
  by_cases h0 : x = 0
  · subst h0
    simp [Classical.run, Classical.applyGate, upd, hs 0]
  · have hne : hot ⟨x, hx'⟩ ≠ hot 0 := fun he => h0 (congrArg Fin.val (hi he))
    simp [Classical.run, Classical.applyGate, upd, hne, hs ⟨x, hx'⟩, h0]

theorem hotPrepare_eq8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j,low i≠hot j)
    (s : BasisState) (hs : HotClean8 hot s) :
    Classical.run (hotPrepare8 low hot) s=Classical.run (slowHotPrepare8 low hot) s := by
  rw [hotPrepare8,slowHotPrepare8,Classical.run_append,Classical.run_append,hotNetwork8]
  exact ParityBank.parityNet_eq 8 (lowN8 low) (hotNat8 hot) (hotLayout_of8 low hot hi hd)
    _ (hotStart8 hot hi s hs) 8 le_rfl

theorem hotNetwork_ready8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j)
    (s : BasisState) (hs : HotClean8 hot s) :
    NetworkReady (hotNetwork8 low hot) (Classical.run [.X (hot 0)] s) :=
  (net_run 8 (lowN8 low) (hotNat8 hot) (hotLayout_of8 low hot hi hd) _ (hotStart8 hot hi s hs) 8 le_rfl).2.2

theorem hotPrepare_marker8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j)
    (s : BasisState) (hs : HotClean8 hot s) (i : Fin 256) :
    Classical.run (hotPrepare8 low hot) s (hot i) = decide (i.val = hotAddress8 low s) := by
  have h := (net_run 8 (lowN8 low) (hotNat8 hot) (hotLayout_of8 low hot hi hd) _ (hotStart8 hot hi s hs) 8 le_rfl).1
    i.val (by simp)
  have hhot : hotNat8 hot i.val = hot i := by simp [hotNat8, i.isLt]
  rw [hhot] at h
  rw [hotPrepare_eq8 low hot hi hd s hs, slowHotPrepare8, Classical.run_append, hotNetwork8, h, hotAddress8]
  congr 2
  apply addrN_congr
  intro j hj
  have hj' : j < 8 := hj
  simp only [lowN8, hj', dite_true]
  have hne : low ⟨j, hj'⟩ ≠ hot 0 := hd _ _
  simp [Classical.run, Classical.applyGate, upd, hne]

theorem hotPrepare_frame8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (s : BasisState) (w : Wire) (hw : ∀ i,w≠hot i) :
    Classical.run (hotPrepare8 low hot) s w=s w := by
  rw [hotPrepare8,Classical.run_append,ParityBank.parityNet_frame 8 _ _ 8 le_rfl _ w (by
    intro x hx
    have hx' : x<256 := by simpa using hx
    simpa only [hotNat8,hx',dite_true] using hw ⟨x,hx'⟩)]
  simp [Classical.run,Classical.applyGate,upd,hw]

theorem hotAddress_bound8 (low : Fin 8 → Wire) (s : BasisState) : hotAddress8 low s < 256 := by
  have h := addrN_lt (lowN8 low) s 8
  simpa [hotAddress8] using h

attribute [irreducible] hotNetwork8

def phasePorts8 {n base : Nat} (hot : Fin 256 → Wire)
    (items : List (ClearPort n × Fin base)) : List (RecordPort n base) :=
  items.flatMap fun item => List.ofFn fun i : Fin 256 =>
    ⟨fun h => item.1.ref (256 * h + i.val), item.1.value, item.2, hot i⟩

def logicalPorts8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (hot : Fin 256 → Wire) : List (RecordPort n 2) :=
  phasePorts8 hot (data.zip (outcomes.map boolRecord))

def hotBank8 (hot : Fin 256 → Wire) : List Wire := List.ofFn hot

def fixupSource8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (hotPrepare8 low hot) .done).seq
    ((phaseLookupSource (logicalPorts8 data outcomes hot) scratch read boolHistory
      tree root paths (hotBank8 hot)).seq
      ((eraseNetworkSource (hotNetwork8 low hot)).seq (.unitary [.X (hot 0)] .done)))

def fixupProgram8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) :
    Straight n base (base + recordMeasurements (recordUnaryOps tree root paths) + 255) :=
  (literalProgram (hotPrepare8 low hot)).append
    ((literalProgram ((hotBank8 hot).map Gate.H)).append
      ((recordLookupProgram (phasePorts8 hot (data.zip refs)) scratch
        (recordUnaryOps tree root paths) base (Nat.le_refl base)).append
        ((literalProgram (Circuit.adjoint ((hotBank8 hot).map Gate.H))).append
          (castFinish (by simp [hotNetwork_length8])
            ((eraseNetwork n (hotNetwork8 low hot)
              (base + recordMeasurements (recordUnaryOps tree root paths))).append
              (literalProgram [.X (hot 0)]))))))

def measuredClear8 {n : Nat} (data : List (ClearPort n)) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (start : Nat) :
    Straight n start (start + data.length + (recordMeasurements (recordUnaryOps tree root paths) + 255)) :=
  castFinish (by simp) (measureThen (R := recordMeasurements (recordUnaryOps tree root paths) + 255)
    (fun cursor refs => castFinish (by omega) (fixupProgram8 data refs low hot tree root scratch paths))
    (data.map ClearPort.target) start ([] : List (Fin start)))


theorem phasePorts_targets8 {n base : Nat} (hot : Fin 256 → Wire)
    (items : List (ClearPort n × Fin base)) :
    ∀ p ∈ phasePorts8 hot items, p.target ∈ hotBank8 hot := by
  intro p hp
  obtain ⟨item, _, hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem hotPrepare_hp8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) :
    Classical.HPFree (hotPrepare8 low hot) := by
  simp [hotPrepare8, ParityBank.parityNet_hp]

def fixupFactor8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root : Wire) (s : BasisState) : ℂ :=
  phaseLookupFactor (logicalPorts8 data outcomes hot) read boolHistory tree root
    (Classical.run (hotPrepare8 low hot) s)

theorem fixupSource_coherent8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot)
    (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (hotBank8 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths)
    (hshot : scratch ∉ hotBank8 hot) :
    CoherentlyImplementsOn (fixupSource8 data outcomes read low hot tree root scratch paths)
      (basisIdeal id (fixupFactor8 data outcomes read low hot tree root))
      (fun s => HotClean8 hot s ∧ Clean paths s) := by
  have hp := phasePorts_targets8 hot (data.zip (outcomes.map boolRecord))
  have htarget : ∀ p ∈ logicalPorts8 data outcomes hot, scratch ≠ p.target := by
    intro p hpp he
    exact hshot (he.symm ▸ hp p hpp)
  have hq := phaseLookup_coherent (logicalPorts8 data outcomes hot) scratch read boolHistory
    tree root paths (hotBank8 hot) hl (List.nodup_ofFn.mpr hi) hbank hs hp htarget
  have hpre := (CoherentlyImplementsOn.unitary (hotPrepare8 low hot)
    (fun s => HotClean8 hot s ∧ Clean paths s)).seq hq (by
      intro s hvalid
      rw [run_ket_agrees_classical _ _ (hotPrepare_hp8 low hot)]
      apply supportedOn_ket
      intro w hw
      rw [hotPrepare_frame8 low hot s w (by
        intro i he
        exact List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) (by simp [hw]))]
      exact hvalid.2 w hw)
  have hn := eraseNetwork_coherent (hotNetwork8 low hot) (hotNetwork_physical8 low hot hi hdlow)
  have hpost := hn.seq (CoherentlyImplementsOn.unitary [.X (hot 0)] (fun _ => True)) (by
    intro s hvalid v hv
    trivial)
  have htotal := hpre.seq hpost (by
    intro s hvalid
    simp only [LinearMap.comp_apply]
    rw [run_ket_agrees_classical _ _ (hotPrepare_hp8 low hot), basisIdeal_ket]
    apply supported_smul_state
    apply supportedOn_ket
    exact ⟨Classical.run [.X (hot 0)] s, hotNetwork_ready8 low hot hi hdlow s hvalid.1,
      by rw [hotPrepare_eq8 low hot hi hdlow s hvalid.1]; rfl⟩)
  rw [fixupSource8, ← adaptive_seq_assoc]
  apply htotal.congrIdeal
  intro s hvalid
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [run_ket_agrees_classical _ _ (hotPrepare_hp8 low hot), basisIdeal_ket]
  simp only [map_smul, id_eq]
  rw [run_ket_agrees_classical _ _ (inverseNetwork_hp (hotNetwork8 low hot))]
  rw [hotPrepare_eq8 low hot hi hdlow s hvalid.1, slowHotPrepare8, Classical.run_append,
    inverseNetwork_correct (hotNetwork8 low hot) (hotNetwork_physical8 low hot hi hdlow) _
      (hotNetwork_ready8 low hot hi hdlow s hvalid.1),
    run_ket_agrees_classical _ _ (by simp), classical_x_twice]
  simp only [basisIdeal_ket, id_eq]
  rw [fixupFactor8, hotPrepare_eq8 low hot hi hdlow s hvalid.1, slowHotPrepare8, Classical.run_append]

theorem phasePorts_block8 (p : ClearPort n) (m : Bool) (hot : Fin 256 → Wire)
    (read : ConstantBit n → Bool) (row root : Nat) (s : BasisState) (selected : Fin 256)
    (hm : ∀ i, s (hot i) = decide (i = selected)) :
    xorPhase root (recordTargets (phasePorts8 hot ([(p, boolRecord m)])) row read boolHistory) s =
      if m && (s root && decide (read (p.ref (256 * row + selected.val)) = p.value)) then (-1 : ℂ) else 1 := by
  rw [xorPhase_recordTargets]
  simp only [phasePorts8, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_ofFn,
    List.prod_ofFn, Function.comp_def]
  rw [Finset.prod_eq_single selected]
  · rw [hm selected]
    cases hm0 : m <;> cases hr : s root <;>
      by_cases hrd : read (p.ref (256 * row + selected.val)) = p.value <;>
      simp [boolHistory, boolRecord]
  · intro i _ hi
    rw [hm i]
    simp [hi]
  · simp

theorem logicalPorts_cons8 (p : ClearPort n) (ps : List (ClearPort n)) (m : Bool)
    (ms : List Bool) (hot : Fin 256 → Wire) :
    logicalPorts8 (p :: ps) (m :: ms) hot = phasePorts8 hot ([(p, boolRecord m)]) ++ logicalPorts8 ps ms hot := by
  simp only [logicalPorts8, List.map_cons, List.zip_cons_cons, phasePorts8, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem phaseFactor_loaded8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (hot : Fin 256 → Wire) (tree : UnaryActionTree) (root : Wire)
    (original prepared : BasisState) (selected : Fin 256)
    (hm : ∀ i, prepared (hot i) = decide (i = selected))
    (hw : ∀ p ∈ data, original p.target =
      (prepared root && decide (read (p.ref (256 * tree.routeLabel prepared + selected.val)) = p.value))) :
    phaseLookupFactor (logicalPorts8 data outcomes hot) read boolHistory tree root prepared =
      registerXPhase (data.map ClearPort.target) outcomes original := by
  unfold phaseLookupFactor
  induction data generalizing outcomes with
  | nil =>
    simp only [logicalPorts8, List.zip_nil_left, phasePorts8, List.flatMap_nil]
    simp [recordTargets, xorPhase, registerXPhase]
  | cons p ps ih =>
    cases outcomes with
    | nil =>
      simp only [logicalPorts8, List.map_nil, List.zip_nil_right, phasePorts8, List.flatMap_nil]
      simp [recordTargets, xorPhase, registerXPhase]
    | cons m ms =>
      rw [logicalPorts_cons8, recordTargets_append, xorPhase_append, phasePorts_block8 p m hot read _ root prepared selected hm,
        ih ms (fun q hq => hw q (by simp [hq]))]
      simp only [List.map_cons, registerXPhase, hw p (by simp)]

theorem phasePorts_cons8 {n base : Nat} (hot : Fin 256 → Wire)
    (item : ClearPort n × Fin base) (items : List (ClearPort n × Fin base)) :
    phasePorts8 hot (item :: items) = phasePorts8 hot ([item]) ++ phasePorts8 hot items := by
  simp only [phasePorts8, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem phasePorts_resolve8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (hot : Fin 256 → Wire) (scratch row control : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) :
    recordLeafCircuit (phasePorts8 hot (data.zip refs)) scratch row control read saved =
      recordLeafCircuit (logicalPorts8 data (refs.map saved) hot) scratch row control read boolHistory := by
  induction data generalizing refs with
  | nil => rfl
  | cons p ps ih =>
    cases refs with
    | nil => rfl
    | cons r rs =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [phasePorts_cons8, logicalPorts_cons8, recordLeafCircuit_append, recordLeafCircuit_append]
      rw [ih rs]
      congr 1
      simp only [phasePorts8, List.flatMap_cons, List.flatMap_nil, List.append_nil, recordLeafCircuit]
      apply flatMap_ofFn_congr
      intro i
      cases hm : saved r <;> simp [boolRecord, boolHistory]

theorem recordSource_resolve8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (hot : Fin 256 → Wire) (scratch : Wire) (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (ops : List RecordLookupOp) :
    recordLookupSource (phasePorts8 hot (data.zip refs)) scratch read saved ops =
      recordLookupSource (logicalPorts8 data (refs.map saved) hot) scratch read boolHistory ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs => simp only [recordLookupSource, ih]
    | leaf row control => simp only [recordLookupSource, phasePorts_resolve8, ih]
    | erase a b t => simp only [recordLookupSource, ih]

theorem fixupProgram_run8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (history : Fin base → Bool) :
    ((fixupProgram8 data refs low hot tree root scratch paths).instantiate read history).run =
      (fixupSource8 data (refs.map history) read low hot tree root scratch paths).run := by
  have hpost (cursor : Nat) (h : Fin cursor → Bool) :
      (((eraseNetwork n (hotNetwork8 low hot) cursor).append
        (literalProgram [.X (hot 0)])).instantiate read h).run =
      ((eraseNetworkSource (hotNetwork8 low hot)).seq (.unitary [.X (hot 0)] .done)).run := by
    rw [append_run_fixed _ _ _ _ _ (fun h => literalProgram_run [.X (hot 0)] read h),
      AdaptiveCircuit.run_seq, eraseNetwork_source, ← AdaptiveCircuit.run_seq]
  have htail (cursor : Nat) (h : Fin cursor → Bool) :
      (((literalProgram (Circuit.adjoint ((hotBank8 hot).map Gate.H))).append
        (castFinish (f := cursor + 255) (by simp [hotNetwork_length8])
          ((eraseNetwork n (hotNetwork8 low hot) cursor).append
            (literalProgram [.X (hot 0)])))).instantiate read h).run =
      (AdaptiveCircuit.unitary (Circuit.adjoint ((hotBank8 hot).map Gate.H))
        ((eraseNetworkSource (hotNetwork8 low hot)).seq (.unitary [.X (hot 0)] .done))).run := by
    rw [literalProgram_append_run]
    apply unitary_run_congr
    rw [castFinish_instantiate, hpost]
  have hsource : fixupSource8 data (refs.map history) read low hot tree root scratch paths =
      .unitary (hotPrepare8 low hot) (.unitary ((hotBank8 hot).map Gate.H)
        ((recordLookupSource (logicalPorts8 data (refs.map history) hot) scratch read boolHistory
          (recordUnaryOps tree root paths)).seq
          (.unitary (Circuit.adjoint ((hotBank8 hot).map Gate.H))
            ((eraseNetworkSource (hotNetwork8 low hot)).seq (.unitary [.X (hot 0)] .done))))) := by
    simp only [fixupSource8, phaseLookupSource, adaptive_seq_assoc, AdaptiveCircuit.seq]
  rw [hsource, fixupProgram8, literalProgram_append_run]
  apply unitary_run_congr
  rw [literalProgram_append_run]
  apply unitary_run_congr
  rw [append_run_fixed _ _ _ _ _ (fun h => htail _ h),
    AdaptiveCircuit.run_seq, recordLookup_run]
  have hh : historyPrefix (Nat.le_refl base) history = history := rfl
  rw [hh, recordSource_resolve8, ← AdaptiveCircuit.run_seq]

theorem measuredClear_run8 {n : Nat} (data : List (ClearPort n))
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (start : Nat) (history : Fin start → Bool) :
    ((measuredClear8 data low hot tree root scratch paths start).instantiate read history).run =
      (measureResetThen (data.map ClearPort.target)
        (fun outcomes => fixupSource8 data outcomes read low hot tree root scratch paths)).run := by
  rw [measuredClear8, castFinish_instantiate,
    MeasuredClear.measureThen_run _ (fun outcomes => fixupSource8 data outcomes read low hot tree root scratch paths) read
      (by intro cursor refs h; rw [castFinish_instantiate, fixupProgram_run8])]
  rfl


theorem hotPrepare_tCount8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) :
    ShorECDLP.tCount (hotPrepare8 low hot)=1729 := by
  have h := ParityBank.parityNet_tCount (lowN8 low) (hotNat8 hot) 8
  rw [hotPrepare8,ShorECDLP.tCount_append]
  change 0+ShorECDLP.tCount (ParityBank.parityNet (lowN8 low) (hotNat8 hot) 8)=1729
  norm_num at h
  omega

theorem hotPrepare_length8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) :
    (hotPrepare8 low hot).length=758 := by
  have h := ParityBank.parityNet_length (lowN8 low) (hotNat8 hot) 8
  rw [hotPrepare8,List.length_append]
  simp only [List.length_cons,List.length_nil]
  norm_num at h
  omega

theorem phasePorts_length8 {n base : Nat} (hot : Fin 256 → Wire) (items : List (ClearPort n × Fin base)) :
    (phasePorts8 hot items).length = 256 * items.length := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    rw [phasePorts_cons8, List.length_append, ih]
    simp only [phasePorts8, List.flatMap_cons, List.flatMap_nil, List.length_append,
      List.length_ofFn, List.length_nil, List.length_cons]
    omega

theorem fixupProgram_tCount8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths)
    (read : ConstantBit n → Bool) (history : Fin base → Bool) :
    ((fixupProgram8 data refs low hot tree root scratch paths).instantiate read history).tCount =
      7 * tree.internalNodes + 1729 := by
  have hpost (cursor : Nat) (h : Fin cursor → Bool) :
      (((eraseNetwork n (hotNetwork8 low hot) cursor).append
        (literalProgram [.X (hot 0)])).instantiate read h).tCount = 0 := by
    rw [append_tCount_fixed _ _ _ _ _ (fun h => literalProgram_tCount [.X (hot 0)] read h), eraseNetwork_tCount]
    rfl
  have htail (cursor : Nat) (h : Fin cursor → Bool) :
      (((literalProgram (Circuit.adjoint ((hotBank8 hot).map Gate.H))).append
        (castFinish (f := cursor + 255) (by simp [hotNetwork_length8])
          ((eraseNetwork n (hotNetwork8 low hot) cursor).append
            (literalProgram [.X (hot 0)])))).instantiate read h).tCount = 0 := by
    rw [literalProgram_append_tCount, castFinish_instantiate, hpost, ShorECDLP.tCount_adjoint, hadamards_tCount]
  simp only [fixupProgram8, literalProgram_append_tCount]
  rw [append_tCount_fixed _ _ _ _ _ (fun h => htail _ h), recordLookup_tCount,
    (recordUnary_counts tree root paths hl 0).2.1, hotPrepare_tCount8, hadamards_tCount]
  omega

theorem measuredClear_tCount8 {n : Nat} (data : List (ClearPort n))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths)
    (read : ConstantBit n → Bool) (start : Nat) (history : Fin start → Bool) :
    ((measuredClear8 data low hot tree root scratch paths start).instantiate read history).tCount =
      7 * (tree.internalNodes + 247) := by
  rw [measuredClear8, castFinish_instantiate, measureThen_tCount _ read (by
    intro cursor refs h
    rw [castFinish_instantiate, fixupProgram_tCount8 data refs low hot tree root scratch paths hl])]
  omega

theorem fixupProgram_slots8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths) :
    (fixupProgram8 data refs low hot tree root scratch paths).gateSlots =
      1024 * min data.length refs.length * tree.leaves + 10 * tree.internalNodes + 2291 := by
  simp only [fixupProgram8, Straight.gateSlots_append, literalProgram_slots, castFinish_gateSlots]
  rw [recordLookup_slots, (recordUnary_counts tree root paths hl _).2.2, eraseNetwork_slots]
  simp only [phasePorts_length8, List.length_zip, hotPrepare_length8, hotBank8,
    List.length_ofFn, List.length_map, Circuit.adjoint, List.length_reverse,
    hotNetwork_length8, List.length_cons, List.length_nil]
  ring


/-- Unlike the seven- and nine-bit instances the scratch wire is not required to be a cleared
target: `mixedCircuit` uses it as a dirty ancilla, so it is listed separately. -/
def clearSupport8 {n : Nat} (data : List (ClearPort n)) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) : List Wire :=
  data.map ClearPort.target ++ List.ofFn low ++ hotBank8 hot ++ (root :: tree.indexWires.dedup ++ paths) ++ [scratch]

theorem hotNetwork_within8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (S : List Wire)
    (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S) :
    ∀ c ∈ hotNetwork8 low hot, c.bit ∈ S ∧ c.parent ∈ S ∧ c.child ∈ S := by
  intro c hc
  obtain ⟨j, x, y, rfl, _⟩ := mem_hotNetwork8 low hot c hc
  exact ⟨hl _, hh _, hh _⟩

theorem hotPrepare_within8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (S : List Wire)
    (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S) : circuitWires (hotPrepare8 low hot) ⊆ S := by
  rw [hotPrepare8, circuitWires_append]
  exact List.append_subset.mpr ⟨by simpa [circuitWires, gateWires] using hh 0,
    ParityBank.parityNet_within 8 (lowN8 low) (hotNat8 hot) 8 le_rfl S
      (by intro j hj; simpa [lowN8,hj] using hl ⟨j,hj⟩)
      (by
        intro x hx
        have hx' : x<256 := by simpa using hx
        simpa [hotNat8,hx'] using hh ⟨x,hx'⟩)⟩

theorem fixupProgram_within8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths S : List Wire)
    (hr : root ∈ S) (hs : scratch ∈ S) (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S)
    (hi : tree.indexWires ⊆ S) (ha : paths ⊆ S) :
    NaiveChallenge.straightWires (fixupProgram8 data refs low hot tree root scratch paths) ⊆ S := by
  have hb : hotBank8 hot ⊆ S := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hh i
  unfold fixupProgram8
  apply static_within_append
  · rw [literal_static]
    exact hotPrepare_within8 low hot S hl hh
  · apply static_within_append
    · rw [literal_static, hadamards_wires]
      exact hb
    · apply static_within_append
      · rw [recordLookup_static]
        apply recordWireList_within
        exact recordUnary_within _ scratch tree root paths S hr hs hi ha
          (fun p hp => hb (phasePorts_targets8 hot _ p hp))
      · apply static_within_append
        · rw [literal_static, hadamards_adjoint_wires]
          intro w hw
          exact hb (List.mem_reverse.mp hw)
        · rw [static_cast]
          apply static_within_append (eraseNetwork_within n _ _ S (hotNetwork_within8 low hot S hl hh))
          rw [literal_static]
          simpa [circuitWires, gateWires] using hh 0

/-- The generic row reference is exactly the physical little-endian address. -/
theorem splitAddress_value8 (low : Fin 8 → Wire) (high : List Wire) (s : BasisState) :
    256 * (tableAddressTree high 0 1).routeLabel s + hotAddress8 low s =
      tableAddressValue ([lowN8 low 0, lowN8 low 1, lowN8 low 2, lowN8 low 3, lowN8 low 4, lowN8 low 5,
        lowN8 low 6, lowN8 low 7] ++ high) s := by
  simp only [tableAddressTree_route, zero_add, one_mul, List.cons_append, List.nil_append,
    tableAddressValue, hotAddress8, addrN]
  ring



end
end ShorECDLP.Entrant.MeasuredClear

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem fixupProgram_wellFormed8 {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths) (hshot : scratch ∉ hotBank8 hot) :
    (fixupProgram8 data refs low hot tree root scratch paths).WellFormed := by
  have hp := hotNetwork_physical8 low hot hi hdlow
  have hH (ws : List Wire) : CircuitWellFormed (ws.map Gate.H) := by
    intro g hg; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg; trivial
  unfold fixupProgram8
  apply straight_append_wellFormed
  · apply literalProgram_wellFormed
    rw [hotPrepare8,circuitWellFormed_append]
    exact ⟨by simp [CircuitWellFormed,Gate.WellFormed],ParityBank.parityNet_wellFormed 8 (lowN8 low) (hotNat8 hot) (hotLayout_of8 low hot hi hdlow) 8 le_rfl⟩
  · apply straight_append_wellFormed
    · exact literalProgram_wellFormed _ (hH _)
    · apply straight_append_wellFormed
      · apply recordLookupProgram_wellFormed
        apply recordUnary_physical _ _ _ _ _ hl
        intro row c hc
        refine ⟨?_,?_⟩
        · intro he; apply hs; subst c; simp only [List.mem_cons,List.mem_append] at hc ⊢; tauto
        · intro p hpm he
          exact hshot (he.symm ▸ phasePorts_targets8 hot _ p hpm)
      · apply straight_append_wellFormed
        · exact literalProgram_wellFormed _ ((circuitWellFormed_adjoint _).mpr (hH _))
        · rw [castFinish_wellFormed]
          exact straight_append_wellFormed _ _ (eraseNetwork_wellFormed n _ hp _)
            (literalProgram_wellFormed _ (by simp [CircuitWellFormed,Gate.WellFormed]))


open AndGadget in
 theorem fixupProgram_residue8 {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) :
    residue (fixupProgram8 data refs low hot tree root scratch paths) = 0 := by
  unfold fixupProgram8
  rw [residue_append,residue_literal_HPFree _ (hotPrepare_hp8 low hot)]
  simp only [residue_append,residue_literal,residue_cast,eraseNetwork_residue,
    recordLookup_residue _ _ _ _ _ (recordUnary_phaseFree tree root paths),Nat.zero_add]
  simp [List.map_map,Function.comp_def,primitivePhaseCost,Circuit.adjoint,List.map_reverse,Gate.adjoint]



end
end ShorECDLP.Entrant.MeasuredClear

/-! ### Deferred phase fixups: generic measurement lemma and fixup-factor algebra -/

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem normSq_resetMagnitude (m : Nat) :
    Complex.normSq (registerXResetMagnitude m) = (1 / 2 : ℝ) ^ m := by
  rw [registerXResetMagnitude, map_pow, Complex.normSq_ofReal, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem registerXPhase_square (targets : List Wire) (outcomes : List Bool) (s : BasisState) :
    registerXPhase targets outcomes s * registerXPhase targets outcomes s = 1 := by
  induction targets generalizing outcomes with
  | nil => simp [registerXPhase]
  | cons t ts ih =>
    cases outcomes with
    | nil => simp [registerXPhase]
    | cons o os =>
      rw [registerXPhase, mul_mul_mul_comm, ih]
      cases o <;> cases s t <;> norm_num

/-- A register measure/reset followed by an outcome-dependent continuation, in simulation form:
every continuation branch, prefixed by the register's Kraus map, satisfies `P` with coefficient
`2^(-m/2)` times its own input-independent coefficient. -/
theorem measureResetThen_sim (targets : List Wire) (next : List Bool → AdaptiveCircuit)
    (Q : List Bool → InstrumentBranch → ℂ → Prop) (P : InstrumentBranch → ℂ → Prop)
    (hn : ∀ o, o.length = targets.length →
      ∃ cs : List ℂ, List.Forall₂ (Q o) (next o).run cs ∧ (cs.map Complex.normSq).sum = 1)
    (hlift : ∀ o, o.length = targets.length → ∀ b c, Q o b c →
      P ⟨o ++ b.history, b.kraus.comp (xResetRegisterKraus targets o)⟩
        (registerXResetMagnitude targets.length * c)) :
    ∃ cs : List ℂ, List.Forall₂ P (measureResetThen targets next).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  have hrun : (measureResetThen targets next).run =
      (boolTranscripts targets.length).flatMap (fun o => (next o).run.map
        (fun b => (⟨o ++ b.history, b.kraus.comp (xResetRegisterKraus targets o)⟩ : InstrumentBranch))) :=
    run_measureResetThen targets next
  rw [hrun]
  have key : ∀ outs : List (List Bool), (∀ o ∈ outs, o.length = targets.length) →
      ∃ cs : List ℂ, List.Forall₂ P (outs.flatMap (fun o => (next o).run.map
          (fun b => (⟨o ++ b.history, b.kraus.comp (xResetRegisterKraus targets o)⟩ : InstrumentBranch)))) cs ∧
        (cs.map Complex.normSq).sum =
          (outs.length : ℝ) * Complex.normSq (registerXResetMagnitude targets.length) := by
    intro outs
    induction outs with
    | nil => intro _; exact ⟨[], .nil, by simp⟩
    | cons o os ih =>
      intro hall
      obtain ⟨c1, h1, m1⟩ := hn o (hall o (by simp))
      obtain ⟨c2, h2, m2⟩ := ih (fun v hv => hall v (by simp [hv]))
      refine ⟨c1.map (fun c => registerXResetMagnitude targets.length * c) ++ c2, ?_, ?_⟩
      · rw [List.flatMap_cons]
        apply List.rel_append _ h2
        apply List.forall₂_map_left_iff.mpr
        apply List.forall₂_map_right_iff.mpr
        exact h1.imp (fun b c hb => hlift o (hall o (by simp)) b c hb)
      · rw [List.map_append, List.sum_append, m2, List.map_map]
        have hm : (c1.map (Complex.normSq ∘ fun c => registerXResetMagnitude targets.length * c)) =
            c1.map (fun c => Complex.normSq (registerXResetMagnitude targets.length) * Complex.normSq c) := by
          apply List.map_congr_left
          intro c _
          simp [Complex.normSq_mul]
        rw [hm, List.sum_map_mul_left, m1, List.length_cons]
        push_cast
        ring
  obtain ⟨cs, h, m⟩ := key _ (fun o ho => mem_boolTranscripts_length ho)
  refine ⟨cs, h, ?_⟩
  rw [m, boolTranscripts_length, normSq_resetMagnitude, Nat.cast_pow, ← mul_pow]
  norm_num

theorem fixupFactor8_append {n : Nat} (d1 d2 : List (ClearPort n)) (o1 o2 : List Bool)
    (h : o1.length = d1.length) (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root : Wire) (s : BasisState) :
    fixupFactor8 (d1 ++ d2) (o1 ++ o2) read low hot tree root s =
      fixupFactor8 d1 o1 read low hot tree root s * fixupFactor8 d2 o2 read low hot tree root s := by
  have hz : (d1 ++ d2).zip ((o1 ++ o2).map boolRecord) = d1.zip (o1.map boolRecord) ++ d2.zip (o2.map boolRecord) := by
    rw [List.map_append]
    exact List.zip_append (by simp [h])
  simp only [fixupFactor8, phaseLookupFactor, logicalPorts8, hz, phasePorts8, List.flatMap_append,
    recordTargets_append, xorPhase_append]

/-- A deferred clear's phase, evaluated at a later state whose root and address agree. -/
theorem fixupFactor8_loaded {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (hotBank8 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (t u : BasisState) (hhot : HotClean8 hot t)
    (hw : ∀ p ∈ data, u p.target =
      (t root && decide (read (p.ref (256 * tree.routeLabel t + hotAddress8 low t)) = p.value))) :
    fixupFactor8 data outcomes read low hot tree root t =
      registerXPhase (data.map ClearPort.target) outcomes u := by
  let prepared := Classical.run (hotPrepare8 low hot) t
  have hframe (w : Wire) (hw : w ∈ root :: tree.indexWires.dedup ++ paths) : prepared w = t w :=
    hotPrepare_frame8 low hot t w (by
      intro i he
      exact List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) hw)
  have hroute : tree.routeLabel prepared = tree.routeLabel t := by
    apply tree.routeLabel_congr prepared t
    intro w hw
    exact hframe w (by simp [hw])
  let selected : Fin 256 := ⟨hotAddress8 low t, hotAddress_bound8 low t⟩
  apply phaseFactor_loaded8 data outcomes read hot tree root u prepared selected
  · intro i
    simpa only [Fin.ext_iff] using hotPrepare_marker8 low hot hi hdlow t hhot i
  · intro p hp
    rw [hframe root (by simp), hroute]
    exact hw p hp

end
end ShorECDLP.Entrant.MeasuredClear

/-! ### The eight-bit clear on a sixteen-bit window bank -/

namespace ShorECDLP.Entrant.WideBank8
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- The eight low address bits `855..862`. -/
def low8 (i : Fin 8) : Wire := 855 + i.val


/-- The phase bank of a site: its first 256 cleared targets. -/
def hot8 {n} (site : MaskedSite n) : Fin 256 → Wire := fun i => scratch site + i.val

/-- The phase scratch of every eight-bit clear: the ninth wire of the old clear path bank. -/
def scratch8 : Wire := 14840



structure BankOK (B : PathShare.Bank) : Prop where
  split : ∀ s : BasisState, 256 * (tableAddressTree B.high 0 1).routeLabel s + MeasuredClear.hotAddress8 low8 s =
    tableAddressValue B.bits s
  high : ∀ w ∈ B.high, 862 ≤ w ∧ w < 10000
  index : (tableAddressTree B.high 0 1).indexWires.dedup = B.high
  nodup : (B.high ++ B.hp).Nodup
  len : B.high.length ≤ B.hp.length
  sub : ∀ w ∈ B.hp, w ∈ B.paths
  out : ∀ w ∈ B.hp, 871 ≤ w
  bitsLen : B.bits.length ≤ B.paths.length
  scr : scratch8 ∈ B.paths ∧ scratch8 ∉ B.hp

-- WideSigned.Bank.clear_coherent_bank at eight low bits, with the dirty scratch `14840`.

def clearP {n} (B : Bank) (site : MaskedSite n) (start : Nat) :=
  MeasuredClear.measuredClear8 (clearData site.ports) low8 (hot8 site) (tableAddressTree B.high 0 1)
    site.guard scratch8 B.hp start

def clearSourceP {n} (B : Bank) (read : ConstantBit n → Bool) (site : MaskedSite n) : AdaptiveCircuit :=
  (clearP B site 0).instantiate read Fin.elim0

theorem clearP_run {n} (B : Bank) (read : ConstantBit n → Bool) (site : MaskedSite n)
    (start : Nat) (history : Fin start → Bool) :
    ((clearP B site start).instantiate read history).run = (clearSourceP B read site).run := by
  simp only [clearP,clearSourceP,MeasuredClear.measuredClear_run8]



theorem site_tree_nodup {n} (B : Bank) (hB : BankOK B) (site : MaskedSite n) (hg : SiteGeoP B site) :
    (site.guard :: B.high ++ B.hp).Nodup := by
  have hlast := hg.placed (.lookup (some site.guard) site.ports) (by simp [MaskedSite.code])
  dsimp only [Placed] at hlast
  have hn := hlast.1
  simp only [lookupRoot, Option.getD_some, List.cons_append, List.nodup_cons] at hn
  have hgl := (kind_facts site hg.kind).2.2.2.2.2.1
  rw [List.cons_append, List.nodup_cons]
  refine ⟨fun h => ?_, hB.nodup⟩
  rcases List.mem_append.mp h with h | h
  · have := hB.high _ h
    rcases hgl with e | e <;> rw [e] at this <;> dsimp only [Wire] at this <;> omega
  · exact hn.1 (List.mem_append_right _ (hB.sub _ h))

theorem geo_lay {n} (B : Bank) (hB : BankOK B) (b : Block n) (hg : BlockGeoP B b) : BlockLay B b := by
  cases b with
  | plain code =>
    have hg' : LitAvoid B.bits code := hg
    refine ⟨hB.bitsLen, ?_⟩
    intro c ps hm
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
    obtain ⟨p, rfl, -⟩ := hg' j hj
    simp [normalizeWInstr] at he
  | masked site =>
    have hg' : SiteGeoP B site := hg
    have hp : ∀ i ∈ site.prefix, PlacedPair B.bits B.paths windowRoot i := by
      intro i hi; exact placed_implies_pair _ _ _ _ (hg'.placed i (List.mem_append_left _ hi))
    exact ⟨pair_layouts_of_placed _ _ _ _ hB.bitsLen (pair_placed_normalize _ _ _ _ hp),
      tableAddressTree_layout B.high B.hp site.guard 0 1 hB.len (site_tree_nodup B hB site hg')⟩


theorem clearP_tCount {n} (read : ConstantBit n → Bool) (B : Bank) (site : MaskedSite n)
    (hl : (tableAddressTree B.high 0 1).Layout site.guard B.hp) (start : Nat) (history : Fin start → Bool) :
    ((clearP B site start).instantiate read history).tCount =
      7 * ((tableAddressTree B.high 0 1).internalNodes + 247) := by
  unfold clearP
  exact MeasuredClear.measuredClear_tCount8 _ _ _ _ _ _ _ hl read start history



/-! #### Units on the eight-bit bank -/

def blockRecP2 {n} (B : Bank) : Block2 n → Nat
  | .plain code => codeRecords B.bits B.paths windowRoot (normalizeW code)
  | .unit u => codeRecords B.bits B.paths windowRoot (normalizeW u.pre) +
      u.clear.ports.length + (MeasuredClear.recordMeasurements
        (MeasuredClear.recordUnaryOps (tableAddressTree B.high 0 1) u.clear.guard B.hp)+255)

def blockProgP2 {n} (B : Bank) (b : Block2 n) (start : Nat) : Straight n start (start+blockRecP2 B b) :=
  match b with
  | .plain code => compile B.bits B.paths windowRoot (normalizeW code) start
  | .unit u => castFinish (by simp [blockRecP2,clearData]; omega)
      ((compile B.bits B.paths windowRoot (normalizeW u.pre) start).append
        (clearP B u.clear (start+codeRecords B.bits B.paths windowRoot (normalizeW u.pre))))

def recordsP2 {n} (B : Bank) : Code2 n → Nat
  | [] => 0
  | b::code => blockRecP2 B b + recordsP2 B code

def programP2 {n} (B : Bank) : (code : Code2 n) → (start : Nat) → Straight n start (start+recordsP2 B code)
  | [], _ => .done
  | b::code, start => castFinish (by simp [recordsP2]; omega)
      ((blockProgP2 B b start).append (programP2 B code (start+blockRecP2 B b)))

def blockSourceP2 {n} (B : Bank) (read : ConstantBit n → Bool) : Block2 n → AdaptiveCircuit
  | .plain code => source read B.bits B.paths windowRoot (normalizeW code)
  | .unit u => (source read B.bits B.paths windowRoot (normalizeW u.pre)).seq (clearSourceP B read u.clear)

theorem blockProgP2_run {n} (B : Bank) (read : ConstantBit n → Bool) (b : Block2 n)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgP2 B b start).instantiate read history).run = (blockSourceP2 B read b).run := by
  cases b with
  | plain code => exact compile_run read _ _ _ _ _ _
  | unit u =>
    rw [blockProgP2,castFinish_instantiate,append_run_fixed _ _ _ _ _ (fun h => clearP_run B read u.clear _ h),
      AdaptiveCircuit.run_seq,compile_run]
    simp only [blockSourceP2,AdaptiveCircuit.run_seq]


theorem geo_lay2 {n} (B : Bank) (hB : BankOK B) (b : Block2 n) (hg : BlockGeoP2 B b) : BlockLay2 B b := by
  cases b with
  | plain code => exact geo_lay B hB (.plain code) hg
  | unit u =>
    have hg' : UnitGeoP B u := hg
    have hp : ∀ i ∈ u.pre, PlacedPair B.bits B.paths windowRoot i := by
      intro i hi; exact hg'.placed i (List.mem_append_left _ hi)
    exact ⟨pair_layouts_of_placed _ _ _ _ hB.bitsLen (pair_placed_normalize _ _ _ _ hp),
      tableAddressTree_layout B.high B.hp u.clear.guard 0 1 hB.len (site_tree_nodup B hB u.clear hg'.site)⟩

def blockTP2 {n} (B : Bank) : Block2 n → Nat
  | .plain code => literalToffolis (normalizeW code) + traversals code * (2^B.bits.length - 1)
  | .unit u => literalToffolis (normalizeW u.pre) + traversals u.pre * (2^B.bits.length - 1) +
      ((tableAddressTree B.high 0 1).internalNodes + 247)

def codeTP2 {n} (B : Bank) : Code2 n → Nat
  | [] => 0
  | b::code => blockTP2 B b + codeTP2 B code

theorem blockProgP2_tCount {n} (read : ConstantBit n → Bool) (B : Bank) (b : Block2 n) (hl : BlockLay2 B b)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgP2 B b start).instantiate read history).tCount = 7 * blockTP2 B b := by
  cases b with
  | plain code =>
    have hl' : LookupLayouts B.bits B.paths windowRoot (normalizeW code) := hl
    rw [blockProgP2, WEX.compile_tCount read _ _ _ _ hl' start history, traversals_normalize]
    simp only [blockTP2]; ring
  | unit u =>
    obtain ⟨h1, h2⟩ := hl
    rw [blockProgP2, castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => clearP_tCount read B u.clear h2 _ h),
      WEX.compile_tCount read _ _ _ _ h1 start history, traversals_normalize]
    simp only [blockTP2]; ring

def blockSP2 {n} (B : Bank) : Block2 n → Nat
  | .plain code => codeSlots B.bits (normalizeW code)
  | .unit u => codeSlots B.bits (normalizeW u.pre) +
      (1024 * u.clear.ports.length * (tableAddressTree B.high 0 1).leaves +
        10 * (tableAddressTree B.high 0 1).internalNodes + 2291)

def codeSP2 {n} (B : Bank) : Code2 n → Nat
  | [] => 0
  | b::code => blockSP2 B b + codeSP2 B code



/-! #### Hosted blocks on the eight-bit bank (with 7-wire hosting via `PoolHost.hostCode7`) -/

def blockProgH {n} (B : Bank) (b : Block2 n) (start : Nat) : Straight n start (start + blockRecP2 B b) :=
  match b with
  | .plain code => castFinish (congrArg (fun k => start + k) (PoolHost.hostCode7_counts B.bits B.paths windowRoot code).1)
      (compile B.bits B.paths windowRoot (PoolHost.hostCode7 code) start)
  | .unit u => blockProgP2 B (.unit u) start

def blockSourceH {n} (B : Bank) (read : ConstantBit n → Bool) : Block2 n → AdaptiveCircuit
  | .plain code => source read B.bits B.paths windowRoot (PoolHost.hostCode7 code)
  | .unit u => blockSourceP2 B read (.unit u)


theorem blockProgH_run {n} (B : Bank) (read : ConstantBit n → Bool) (b : Block2 n)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgH B b start).instantiate read history).run = (blockSourceH B read b).run := by
  cases b with
  | plain code =>
    rw [blockProgH, castFinish_instantiate]
    exact compile_run read _ _ _ _ _ _
  | unit u => exact blockProgP2_run B read (.unit u) start history



theorem blockH_tCount {n} (read : ConstantBit n → Bool) (B : Bank) (b : Block2 n) (hl : BlockLay2 B b)
    (start : Nat) (history : Fin start → Bool) :
    ((blockProgH B b start).instantiate read history).tCount = 7 * (blockTP2 B b + PoolHost.blockExtra b) := by
  cases b with
  | plain code =>
    have hl' : LookupLayouts B.bits B.paths windowRoot (normalizeW code) := hl
    obtain ⟨-, e2, e3⟩ := PoolHost.hostCode7_counts B.bits B.paths windowRoot code
    rw [blockProgH, castFinish_instantiate,
      WEX.compile_tCount read _ _ _ _ (PoolHost.hostCode7_layouts _ _ _ code hl') start history, e2, e3]
    simp only [blockTP2, PoolHost.blockExtra]; ring
  | unit u =>
    simpa [PoolHost.blockExtra] using blockProgP2_tCount read B (.unit u) hl start history



end
end ShorECDLP.Entrant.WideBank8

/-! ### The deferred tail of a fast site on the eight-bit bank -/

namespace ShorECDLP.Entrant.WideBank8
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
open MeasuredClear (ClearPort)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-- Records of one fixup on the bank. -/
def fuseRec {n} (B : Bank) (site : MaskedSite n) : Nat :=
  MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps (tableAddressTree B.high 0 1) site.guard B.hp) + 255

/-- The site clear whose fixup also carries the deferred ports `gd`, read from records `refs`. -/
def fusedFix {n} (B : Bank) (site : MaskedSite n) (gd : List (ClearPort n)) (start : Nat)
    (refs : List (Fin start)) : Straight n start (start + site.ports.length + fuseRec B site) :=
  castFinish (by simp [clearData]) (MeasuredClear.measureThen (R := fuseRec B site)
    (fun cursor rs => castFinish (by simp only [fuseRec]; omega)
      (MeasuredClear.fixupProgram8 (gd ++ clearData site.ports) rs low8 (hot8 site)
        (tableAddressTree B.high 0 1) site.guard scratch8 B.hp))
    ((clearData site.ports).map ClearPort.target) start refs)

def tailRec {n} (B : Bank) (site : MaskedSite n) : Nat :=
  codeRecords B.bits B.paths windowRoot (normalizeW site.arithmetic) + (site.ports.length + fuseRec B site)

/-- Measure the deferred register `gd` now (it is reset for reuse); its phase is repaid by the
site clear after the arithmetic. -/
def deferTail {n} (B : Bank) (site : MaskedSite n) (gd : List (ClearPort n)) (start : Nat) :
    Straight n start (start + gd.length + tailRec B site) :=
  castFinish (by simp) (MeasuredClear.measureThen (R := tailRec B site)
    (fun cursor grefs => castFinish (by simp only [tailRec]; omega)
      ((compile B.bits B.paths windowRoot (normalizeW site.arithmetic) cursor).append
        (fusedFix B site gd (cursor + codeRecords B.bits B.paths windowRoot (normalizeW site.arithmetic))
          (grefs.map (Fin.castLE (Nat.le_add_right _ _))))))
    (gd.map ClearPort.target) start List.nil)

def fusedFixSource {n} (B : Bank) (read : ConstantBit n → Bool) (site : MaskedSite n)
    (gd : List (ClearPort n)) (og : List Bool) : AdaptiveCircuit :=
  measureResetThen ((clearData site.ports).map ClearPort.target) (fun os =>
    MeasuredClear.fixupSource8 (gd ++ clearData site.ports) (og ++ os) read low8 (hot8 site)
      (tableAddressTree B.high 0 1) site.guard scratch8 B.hp)

def deferSource {n} (B : Bank) (read : ConstantBit n → Bool) (site : MaskedSite n)
    (gd : List (ClearPort n)) : AdaptiveCircuit :=
  measureResetThen (gd.map ClearPort.target) (fun og =>
    (source read B.bits B.paths windowRoot (normalizeW site.arithmetic)).seq (fusedFixSource B read site gd og))

theorem fusedFix_run {n} (B : Bank) (read : ConstantBit n → Bool) (site : MaskedSite n)
    (gd : List (ClearPort n)) (start : Nat) (refs : List (Fin start)) (history : Fin start → Bool) :
    ((fusedFix B site gd start refs).instantiate read history).run =
      (fusedFixSource B read site gd (refs.map history)).run := by
  rw [fusedFix, castFinish_instantiate,
    MeasuredClear.measureThen_run _ (fun outcomes => MeasuredClear.fixupSource8 (gd ++ clearData site.ports) outcomes read
      low8 (hot8 site) (tableAddressTree B.high 0 1) site.guard scratch8 B.hp) read
      (by intro cursor rs h; rw [castFinish_instantiate, MeasuredClear.fixupProgram_run8])]
  rfl

theorem deferTail_run {n} (B : Bank) (read : ConstantBit n → Bool) (site : MaskedSite n)
    (gd : List (ClearPort n)) (start : Nat) (history : Fin start → Bool) :
    ((deferTail B site gd start).instantiate read history).run = (deferSource B read site gd).run := by
  rw [deferTail, castFinish_instantiate,
    MeasuredClear.measureThen_run _ (fun og => (source read B.bits B.paths windowRoot (normalizeW site.arithmetic)).seq
      (fusedFixSource B read site gd og)) read]
  · simp only [List.map_nil, List.nil_append]
    rfl
  · intro cursor grefs h
    rw [castFinish_instantiate,
      MeasuredClear.append_run_prefix _ _ read (Nat.le_refl cursor) h h rfl (fusedFixSource B read site gd (grefs.map h)),
      AdaptiveCircuit.run_seq, compile_run, ← AdaptiveCircuit.run_seq]
    intro h' hh'
    rw [fusedFix_run, List.map_map]
    congr 2
    rw [← hh']
    rfl

/-! #### Geometry of a site clear on a bank -/


/-! #### Simulation of the fused fixup -/



/-! #### Arithmetic, then the fused clear -/

/-- The site's guard survives its arithmetic: it is the window root, or the arithmetic is one
literal program that never touches it. -/
def GuardKept {n} (site : MaskedSite n) : Prop :=
  site.guard = windowRoot ∨ ∃ p, site.arithmetic = [.literal p] ∧ site.guard ∉ ECDSAAdd.wires p

theorem guardKept_run {n} (read : ConstantBit n → Bool) (B : Bank) (site : MaskedSite n) (hk : GuardKept site)
    (hp : ∀ i ∈ site.arithmetic, PlacedPair B.bits B.paths windowRoot i) (a : Nat) (st : ECDSAAdd.State)
    (hs : SimulationValid B.bits B.paths windowRoot a st) (m : List Bool) :
    (ECDSAAdd.run ((specialize site.arithmetic a).instantiate read) m st).basis site.guard = st.basis site.guard := by
  rcases hk with h | ⟨p, hp', hw⟩
  · rw [h, (strict_preserves read B.bits B.paths site.arithmetic a hp st hs m).2.2, hs.2.2]
  · rw [hp']
    show (ECDSAAdd.run ((specialize (wLiteral p) a).instantiate read) m st).basis site.guard = _
    rw [specialize_literal, ECDSAAdd.ShorPort.Tmpl.instantiate_lit]
    exact ECDSAAdd.run_preserves_outside p m st _ hw





/-! #### Resources of the deferred tail -/

theorem fusedFix_tCount {n} (read : ConstantBit n → Bool) (B : Bank) (site : MaskedSite n)
    (gd : List (ClearPort n)) (hl : (tableAddressTree B.high 0 1).Layout site.guard B.hp)
    (start : Nat) (refs : List (Fin start)) (history : Fin start → Bool) :
    ((fusedFix B site gd start refs).instantiate read history).tCount =
      7 * (tableAddressTree B.high 0 1).internalNodes + 1729 := by
  rw [fusedFix, castFinish_instantiate, MeasuredClear.measureThen_tCount _ read (by
    intro cursor rs h
    rw [castFinish_instantiate, MeasuredClear.fixupProgram_tCount8 _ rs low8 (hot8 site) _ site.guard
      scratch8 B.hp hl])]

theorem deferTail_tCount {n} (read : ConstantBit n → Bool) (B : Bank) (site : MaskedSite n)
    (gd : List (ClearPort n)) (hl : (tableAddressTree B.high 0 1).Layout site.guard B.hp)
    (hal : LookupLayouts B.bits B.paths windowRoot (normalizeW site.arithmetic))
    (start : Nat) (history : Fin start → Bool) :
    ((deferTail B site gd start).instantiate read history).tCount =
      7 * literalToffolis (normalizeW site.arithmetic) +
        7 * traversals (normalizeW site.arithmetic) * (2 ^ B.bits.length - 1) +
        (7 * (tableAddressTree B.high 0 1).internalNodes + 1729) := by
  rw [deferTail, castFinish_instantiate, MeasuredClear.measureThen_tCount _ read (by
    intro cursor grefs h
    rw [castFinish_instantiate, append_tCount_fixed _ _ _ _ _ (fun h' => fusedFix_tCount read B site gd hl _ _ h'),
      compile_tCount read _ _ _ _ hal])]






/-- The triple site's arithmetic is one uncontrolled constant addition on the dialog pool, which
never touches its guard `generic`. -/
theorem guard_not_program (L : ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout) (c p : Nat) (w : Wire)
    (hw : w ∉ L.wires) : w ∉ ECDSAAdd.wires (L.program c p) :=
  fun h => hw (List.mem_toFinset.mp (L.program_wires_subset c p h))

theorem triple_guardKept : GuardKept WEXFast.tripleSite := by
  have hw : streamLayout.core.generic ∉ (streamLayout.recoveryConstant streamLayout.point.x).wires := by
    decide +kernel
  exact Or.inr ⟨(streamLayout.recoveryConstant streamLayout.point.x).program
    ECDSAAdd.Arithmetic.SquareReduction.c ECDSAAdd.p, rfl, guard_not_program _ _ _ _ hw⟩

/-- The second fast site is guarded by the window root. -/
theorem site2_guardKept : GuardKept WEXFast.site2F.site := Or.inl rfl

/-! #### Deferring one unit clear into the next unit's clear

Two adjacent units whose clears are guarded by the window root share the guard and the address
of their phase fixups. The first unit's register is measured (and reset) where its clear used to
be, but its phase is repaid by the second unit's clear, after the second unit's prefix. -/

/-- A unit read as a site whose arithmetic is the unit's prefix. -/
def unitTail {n} (u : UnitSite n) : MaskedSite n := ⟨u.clear.guard, u.clear.ports, u.pre⟩






end
end ShorECDLP.Entrant.WideBank8

namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
def windowBits : List Wire := List.range' 855 15 ++ [871]
def pathBank : List Wire := List.range' 14832 15 ++ [14848]
/-- The eight high address bits; the low eight `855..862` feed the hot bank. -/
def high : List Wire := List.range' 863 7 ++ [871]
/-- The clear path bank is the first eight bank wires; the ninth, `14840`, is the dirty scratch. -/
def bank15 : PathShare.Bank := ⟨windowBits, high, List.range' 14832 8, pathBank⟩
theorem high_nodes : (tableAddressTree high 0 1).internalNodes = 255 := by
  have h := tableAddressTree_nodes high 0 1
  rw [show high.length = 8 from rfl] at h
  omega
theorem splitAddress (s : BasisState) :
    256 * (tableAddressTree high 0 1).routeLabel s + MeasuredClear.hotAddress8 low8 s =
      tableAddressValue windowBits s := by
  exact MeasuredClear.splitAddress_value8 low8 high s
theorem bank15_ok : BankOK bank15 where
  split := splitAddress
  high := by intro v hv; simp only [bank15, high, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_range'_1] at hv; dsimp only [Wire] at *; omega
  index := tableAddressTree_index _ _ _ (by decide)
  nodup := by decide
  len := by decide
  sub := by intro v hv; simp only [bank15, pathBank, List.mem_range'_1, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; dsimp only [Wire] at *; omega
  out := by intro v hv; simp only [bank15, List.mem_range'_1] at hv; dsimp only [Wire] at *; omega
  bitsLen := by decide
  scr := by
    refine ⟨?_, ?_⟩
    · simp only [bank15, pathBank, scratch8, List.mem_append, List.mem_range'_1]; omega
    · simp only [bank15, scratch8, List.mem_range'_1]; omega

theorem row16_geo (b : Block2 65536) (hb : b ∈ Geometry.row .w16) :
    BlockGeoP2 bank15 b := by
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hb
  cases old with
  | plain c =>
    exact Geometry.row_geometry .w16 _ (List.mem_map.mpr ⟨.plain c, ho, rfl⟩)
  | unit u =>
    exact PoolHost.extend_unit_wide bank15 rfl rfl u ho (PathShare.rowC_geo15 _ ho)
end
end ShorECDLP.Entrant.WideBank8.Fast16

section
namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open AndGadget WEXCredit Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ### Controlled swap layers -/

/-- Pairwise controlled swaps of two aligned registers. -/
def swapLayer (c : Wire) : List Wire → List Wire → ECDSAAdd.Program
  | a :: as, b :: bs => cswap c a b ++ swapLayer c as bs
  | _, _ => []

theorem swapLayer_meas (c : Wire) : ∀ as bs : List Wire, ECDSAAdd.measurementCount (swapLayer c as bs) = 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    rw [swapLayer, ECDSAAdd.measurementCount_append, swapLayer_meas c as bs]
    rfl

theorem swapLayer_toff (c : Wire) : ∀ as bs : List Wire,
    ECDSAAdd.toffoliCount (swapLayer c as bs) = min as.length bs.length
  | [], _ => by simp [swapLayer, ECDSAAdd.toffoliCount]
  | _ :: _, [] => by simp [swapLayer, ECDSAAdd.toffoliCount]
  | a :: as, b :: bs => by
    rw [swapLayer, ECDSAAdd.toffoliCount_append, swapLayer_toff c as bs]
    have h1 : ECDSAAdd.toffoliCount (cswap c a b) = 1 := rfl
    simp only [List.length_cons]
    omega

theorem swapLayer_slots (c : Wire) : ∀ as bs : List Wire,
    ECDSAAdd.Challenge.gateSlots (swapLayer c as bs) = 3 * min as.length bs.length
  | [], _ => by simp [swapLayer, ECDSAAdd.Challenge.gateSlots]
  | _ :: _, [] => by simp [swapLayer, ECDSAAdd.Challenge.gateSlots]
  | a :: as, b :: bs => by
    rw [swapLayer, ECDSAAdd.Challenge.gateSlots_append, swapLayer_slots c as bs]
    have h3 : ECDSAAdd.Challenge.gateSlots (cswap c a b) = 3 := rfl
    simp only [List.length_cons]
    omega

theorem swapLayer_wires (c : Wire) : ∀ as bs : List Wire,
    ECDSAAdd.wires (swapLayer c as bs) ⊆ (c :: as ++ bs).toFinset
  | [], _ => by simp [swapLayer, ECDSAAdd.wires]
  | _ :: _, [] => by simp [swapLayer, ECDSAAdd.wires]
  | a :: as, b :: bs => by
    rw [swapLayer, ECDSAAdd.wires_append]
    apply Finset.union_subset
    · have hw3 : ECDSAAdd.wires (cswap c a b) = [c,a,b].toFinset := by
        ext w; simp [cswap, ECDSAAdd.wires, ECDSAAdd.Instr.wires]; tauto
      rw [hw3]
      intro w hw
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases hw with rfl | rfl | rfl <;> simp
    · intro w hw
      have h := swapLayer_wires c as bs hw
      simp only [List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h | h <;> simp [h]

theorem swapLayer_valid (c : Wire) : ∀ as bs : List Wire, c ∉ as ++ bs → (as ++ bs).Nodup →
    ∀ i ∈ swapLayer c as bs, ECDSAAdd.Challenge.instructionValid i
  | [], _, _, _ => by simp [swapLayer]
  | _ :: _, [], _, _ => by simp [swapLayer]
  | a :: as, b :: bs, hc, hn => by
    have hca : c ≠ a := fun h => hc (by simp [h])
    have hcb : c ≠ b := fun h => hc (by simp [h])
    have hc' : c ∉ as ++ bs := fun h => hc (by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at h ⊢; tauto)
    have hn1 := List.nodup_cons.mp (by simpa only [List.cons_append] using hn)
    have hab : a ≠ b := fun h => hn1.1 (by simp [h])
    have hn' : (as ++ bs).Nodup := hn1.2.sublist ((List.sublist_cons_self b bs).append_left as)
    intro i hi
    rw [swapLayer, List.mem_append] at hi
    rcases hi with hi | hi
    · simp only [cswap, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact Ne.symm hab
      · exact ⟨hca, hcb, hab⟩
      · exact Ne.symm hab
    · exact swapLayer_valid c as bs hc' hn' i hi

/-- Both registers of a layer are permuted in place; wires outside are untouched. -/
theorem swapLayer_run (c : Wire) : ∀ (as bs : List Wire), c ∉ as ++ bs → (as ++ bs).Nodup →
    as.length = bs.length → ∀ (s : ECDSAAdd.State) (m : List Bool),
    (ECDSAAdd.run (swapLayer c as bs) m s).phase = s.phase ∧
    (∀ w, w ∉ as → w ∉ bs → (ECDSAAdd.run (swapLayer c as bs) m s).basis w = s.basis w) ∧
    (∀ i (ha : i < as.length) (hb : i < bs.length),
      (ECDSAAdd.run (swapLayer c as bs) m s).basis (getElem as i ha) =
        (if s.basis c then s.basis (getElem bs i hb) else s.basis (getElem as i ha)) ∧
      (ECDSAAdd.run (swapLayer c as bs) m s).basis (getElem bs i hb) =
        (if s.basis c then s.basis (getElem as i ha) else s.basis (getElem bs i hb)))
  | [], bs, _, _, _, s, m => by
    refine ⟨rfl, fun _ _ _ => rfl, ?_⟩
    intro i ha
    simp at ha
  | a :: as, [], _, _, hl, _, _ => by simp at hl
  | a :: as, b :: bs, hc, hn, hl, s, m => by
    have hca : c ≠ a := fun h => hc (by simp [h])
    have hcb : c ≠ b := fun h => hc (by simp [h])
    have hc' : c ∉ as ++ bs := fun h => hc (by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at h ⊢; tauto)
    have hn1 := List.nodup_cons.mp (by simpa only [List.cons_append] using hn)
    have hab : a ≠ b := fun h => hn1.1 (by simp [h])
    have ha_as : a ∉ as := fun h => hn1.1 (by simp [h])
    have ha_bs : a ∉ bs := fun h => hn1.1 (by simp [h])
    have hn2 := List.nodup_cons.mp (List.nodup_append_comm.mp hn1.2)
    have hb_bs : b ∉ bs := fun h => hn2.1 (by simp [h])
    have hb_as : b ∉ as := fun h => hn2.1 (by simp [h])
    have hn' : (as ++ bs).Nodup := hn1.2.sublist ((List.sublist_cons_self b bs).append_left as)
    have hl' : as.length = bs.length := by simpa using hl
    have hnd : [c, a, b].Nodup := by simp [hca, hcb, hab]
    rw [swapLayer, ECDSAAdd.run_append]
    have hm0 : ECDSAAdd.measurementCount (cswap c a b) = 0 := rfl
    rw [hm0, List.take_zero, List.drop_zero]
    obtain ⟨hp, hf, hA, hB⟩ := cswap_correct c a b hnd s List.nil
    obtain ⟨ihp, ihf, ihz⟩ := swapLayer_run c as bs hc' hn' hl' (ECDSAAdd.run (cswap c a b) List.nil s) m
    refine ⟨ihp.trans hp, ?_, ?_⟩
    · intro w hw1 hw2
      have hwa : w ≠ a := fun h => hw1 (by simp [h])
      have hwb : w ≠ b := fun h => hw2 (by simp [h])
      rw [ihf w (fun h => hw1 (by simp [h])) (fun h => hw2 (by simp [h])), hf w hwa hwb]
    · intro i ha hb
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [ihf a ha_as ha_bs, ihf b hb_as hb_bs, hA, hB]
        exact ⟨rfl, rfl⟩
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hja : j < as.length := by simpa using ha
        have hjb : j < bs.length := by simpa using hb
        obtain ⟨h1, h2⟩ := ihz j hja hjb
        have hma : getElem as j hja ∈ as := List.getElem_mem hja
        have hmb : getElem bs j hjb ∈ bs := List.getElem_mem hjb
        rw [h1, h2, hf c hca hcb, hf (getElem as j hja) (fun h => ha_as (h ▸ hma)) (fun h => hb_as (h ▸ hma)),
          hf (getElem bs j hjb) (fun h => ha_bs (h ▸ hmb)) (fun h => hb_bs (h ▸ hmb))]
        exact ⟨rfl, rfl⟩

/-! ### Fast sites -/

/-- A masked site with three garbage registers aligned with its ports. -/
structure FastSite (n : Nat) where
  site : MaskedSite n
  g1 : List Wire
  g2 : List Wire
  g3 : List Wire

/-- Ports of one register, reading row `rowOf a` at the compiled address `a`. -/
def regPorts {n} (rowOf : Nat → Nat) (ports : List (LookupPort n)) (g : List Wire) :
    List (LookupPort n) :=
  List.zipWith (fun (p : LookupPort n) (w : Wire) => ⟨fun a => p.ref (rowOf a), p.value, w⟩) ports g

theorem regPorts_targets {n} (rowOf : Nat → Nat) : ∀ (ports : List (LookupPort n)) (g : List Wire),
    g.length = ports.length → portTargets (regPorts rowOf ports g) = g
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, w :: g, h => by
    have e : regPorts rowOf (p :: ps) (w :: g) =
        ⟨fun a => p.ref (rowOf a), p.value, w⟩ :: regPorts rowOf ps g := rfl
    rw [e]
    simp only [portTargets, List.map_cons]
    exact congrArg (List.cons w) (regPorts_targets rowOf ps g (by simpa using h))

namespace FastSite
variable {n : Nat} (f : FastSite n)

def garb : List Wire := f.g1 ++ f.g2 ++ f.g3
def ghot (i : Fin 256) : Wire := f.g1.headD 0 + i.val

def rowOf1 (a : Nat) : Nat := 4 * (a / 4) + (1 - a % 2)
def rowOf2 (a : Nat) : Nat := 4 * (a / 4) + 2 * (1 - a / 2 % 2) + a % 2
def rowOf3 (a : Nat) : Nat := 4 * (a / 4) + 3 - a % 2

def selPorts : List (LookupPort n) :=
  f.site.ports.map (fun p => ⟨fun h => p.ref (4 * h), p.value, p.target⟩) ++
  regPorts (fun h => 4 * h + 1) f.site.ports f.g1 ++ regPorts (fun h => 4 * h + 2) f.site.ports f.g2 ++
  regPorts (fun h => 4 * h + 3) f.site.ports f.g3

def garbPorts : List (LookupPort n) :=
  regPorts rowOf1 f.site.ports f.g1 ++ regPorts rowOf2 f.site.ports f.g2 ++ regPorts rowOf3 f.site.ports f.g3

def swapNet : ECDSAAdd.Program :=
  swapLayer 855 (portTargets f.site.ports) f.g1 ++ swapLayer 855 f.g2 f.g3 ++
    swapLayer 856 (portTargets f.site.ports) f.g2

def selCode : WCode n := [.lookup (some f.site.guard) f.selPorts]

end FastSite

def selBits : List Wire := List.range' 857 13 ++ [871]
def selPaths : List Wire := List.range' 14834 13 ++ [14848]
/-- The clear path bank of the garbage clears: the first eight bank wires (`bank15.hp`). -/
def bankHp : List Wire := List.range' 14832 8


/-- Geometry of a fast site at width 15. -/
structure FastGeometry {n} (f : FastSite n) : Prop where
  site : SiteGeoP bank15 f.site
  len1 : f.g1.length = f.site.ports.length
  len2 : f.g2.length = f.site.ports.length
  len3 : f.g3.length = f.site.ports.length
  nodup : (portTargets f.site.ports ++ f.garb).Nodup
  bounds : ∀ w ∈ f.garb, 14115 ≤ w ∧ oldWork w
  free : ∀ w ∈ f.garb, (w < 14832 ∨ 14847 ≤ w) ∧ w ≠ 14848
  head : f.g1.headD 0 ∈ f.g1
  bank : ∀ i : Fin 256, f.ghot i ∈ f.g1

namespace FastSite
variable {n : Nat} (f : FastSite n)

@[simp] theorem portTargets_append (a b : List (LookupPort n)) : portTargets (a ++ b) = portTargets a ++ portTargets b := by
  simp [portTargets]

theorem selPorts_targets (hg : FastGeometry f) : portTargets f.selPorts = portTargets f.site.ports ++ f.garb := by
  simp only [selPorts, portTargets_append, regPorts_targets _ _ _ hg.len1, regPorts_targets _ _ _ hg.len2,
    regPorts_targets _ _ _ hg.len3, garb, List.append_assoc]
  congr 1
  simp [portTargets, List.map_map, Function.comp_def]

theorem garbPorts_targets (hg : FastGeometry f) : portTargets f.garbPorts = f.garb := by
  simp only [garbPorts, portTargets_append, regPorts_targets _ _ _ hg.len1, regPorts_targets _ _ _ hg.len2,
    regPorts_targets _ _ _ hg.len3, garb]

theorem garbPorts_length (hg : FastGeometry f) : f.garbPorts.length = f.garb.length := by
  have h := congrArg List.length (garbPorts_targets f hg)
  simpa [portTargets] using h


theorem garb_length (hg : FastGeometry f) : f.garb.length = 3 * f.site.ports.length := by
  simp only [garb, List.length_append, hg.len1, hg.len2, hg.len3]
  omega

theorem swapNet_meas : ECDSAAdd.measurementCount f.swapNet = 0 := by
  simp [swapNet, ECDSAAdd.measurementCount_append, swapLayer_meas]




/-- Facts drawn from the geometry. -/
theorem facts (hg : FastGeometry f) :
    (portTargets f.site.ports).Nodup ∧ (∀ w ∈ portTargets f.site.ports, 14115 ≤ w ∧ oldWork w) ∧
    (f.site.guard = 14113 ∨ f.site.guard = 10015) ∧ f.site.ports.length ≤ 771 ∧
    f.garb.Nodup ∧ (∀ w ∈ f.garb, w ∉ portTargets f.site.ports) ∧
    (∀ w ∈ portTargets f.site.ports ++ f.garb, 14115 ≤ w ∧ oldWork w) := by
  obtain ⟨hn, hbd, -, -, -, hgd, hlen⟩ := kind_facts f.site hg.site.kind
  have hnd := List.nodup_append.mp hg.nodup
  refine ⟨hn, hbd, hgd, hlen, hnd.2.1, ?_, ?_⟩
  · intro w hw hm
    exact hnd.2.2 w hm w hw rfl
  · intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hbd w h
    · exact hg.bounds w h



theorem guard_lt (hg : FastGeometry f) : f.site.guard < 14115 := by
  rcases (facts f hg).2.2.1 with h | h <;> rw [h] <;> decide

theorem bank_not_targets (hg : FastGeometry f) : ∀ w ∈ pathBank, w ∉ portTargets f.site.ports := by
  intro w hw ht
  have hlast := hg.site.placed (.lookup (some f.site.guard) f.site.ports) (by simp [MaskedSite.code])
  dsimp only [Placed] at hlast
  exact List.disjoint_left.mp hlast.2.2
    (show w ∈ windowRoot :: lookupRoot windowRoot (some f.site.guard) :: bank15.bits ++ bank15.paths by
      simp [bank15, hw]) ht

theorem bank_not_garb (hg : FastGeometry f) : ∀ w ∈ pathBank, w ∉ f.garb := by
  intro w hw hm
  have := hg.free w hm
  have hbd := (hg.bounds w hm).1
  simp only [pathBank, List.mem_range'_1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  dsimp only [Wire] at *
  omega

theorem sel_free (hg : FastGeometry f) : ∀ w ∈ portTargets f.site.ports ++ f.garb, (w < 14832 ∨ 14847 ≤ w) ∧ w ≠ 14848 := by
  intro w hw
  by_contra h
  have hb : w ∈ pathBank := by
    simp only [pathBank, List.mem_range'_1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; dsimp only [Wire] at *; omega
  rcases List.mem_append.mp hw with h1 | h1
  · exact bank_not_targets f hg w hb h1
  · exact bank_not_garb f hg w hb h1

theorem site_bank_layout (hg : FastGeometry f) : (tableAddressTree high 0 1).Layout f.site.guard bankHp := by
  apply tableAddressTree_layout _ _ _ _ _ (by decide +kernel)
  rcases (facts f hg).2.2.1 with h | h <;> rw [h] <;> decide +kernel

end FastSite

/-! ### The compiled fast block -/

namespace FastSite
variable {n : Nat} (f : FastSite n)

def selProgram (start : Nat) := compile selBits selPaths windowRoot f.selCode start

def swapProgram (start : Nat) : Straight n start (start + 0) :=
  literalFixed f.swapNet 0 ((literal_meas (n := n) _).trans f.swapNet_meas) start

end FastSite

/-- A masked site with one garbage register aligned with its ports. -/
structure FastSite1 (n : Nat) where
  site : MaskedSite n
  g1 : List Wire

def selBits1 : List Wire := List.range' 856 14 ++ [871]
def selPaths1 : List Wire := List.range' 14833 14 ++ [14848]


namespace FastSite1
variable {n : Nat} (f : FastSite1 n)

def garb : List Wire := f.g1
def ghot (i : Fin 256) : Wire := f.g1.headD 0 + i.val
def rowOf1 (a : Nat) : Nat := 2 * (a / 2) + (1 - a % 2)

def selPorts : List (LookupPort n) :=
  f.site.ports.map (fun p => ⟨fun h => p.ref (2 * h), p.value, p.target⟩) ++
  regPorts (fun h => 2 * h + 1) f.site.ports f.g1

def garbPorts : List (LookupPort n) := regPorts rowOf1 f.site.ports f.g1

def swapNet : ECDSAAdd.Program := swapLayer 855 (portTargets f.site.ports) f.g1

def selCode : WCode n := [.lookup (some f.site.guard) f.selPorts]

end FastSite1

/-- Geometry of a two-register fast site at width 15. -/
structure FastGeometry1 {n} (f : FastSite1 n) : Prop where
  site : SiteGeoP bank15 f.site
  len1 : f.g1.length = f.site.ports.length
  nodup : (portTargets f.site.ports ++ f.garb).Nodup
  bounds : ∀ w ∈ f.garb, 14115 ≤ w ∧ oldWork w
  free : ∀ w ∈ f.garb, (w < 14832 ∨ 14847 ≤ w) ∧ w ≠ 14848
  head : f.g1.headD 0 ∈ f.g1
  bank : ∀ i : Fin 256, f.ghot i ∈ f.g1

namespace FastSite1
variable {n : Nat} (f : FastSite1 n)

theorem selPorts_targets (hg : FastGeometry1 f) : portTargets f.selPorts = portTargets f.site.ports ++ f.garb := by
  simp only [selPorts, FastSite.portTargets_append, regPorts_targets _ _ _ hg.len1, garb]
  congr 1
  simp [portTargets, List.map_map, Function.comp_def]

theorem garbPorts_targets (hg : FastGeometry1 f) : portTargets f.garbPorts = f.garb := by
  simp only [garbPorts, regPorts_targets _ _ _ hg.len1, garb]

theorem garbPorts_length (hg : FastGeometry1 f) : f.garbPorts.length = f.garb.length := by
  have h := congrArg List.length (garbPorts_targets f hg)
  simpa [portTargets] using h


theorem garb_length (hg : FastGeometry1 f) : f.garb.length = f.site.ports.length := by
  simp only [garb, hg.len1]

theorem swapNet_meas : ECDSAAdd.measurementCount f.swapNet = 0 := by
  simp [swapNet, swapLayer_meas]




theorem facts (hg : FastGeometry1 f) :
    (portTargets f.site.ports).Nodup ∧ (∀ w ∈ portTargets f.site.ports, 14115 ≤ w ∧ oldWork w) ∧
    (f.site.guard = 14113 ∨ f.site.guard = 10015) ∧ f.site.ports.length ≤ 771 ∧
    f.garb.Nodup ∧ (∀ w ∈ f.garb, w ∉ portTargets f.site.ports) ∧
    (∀ w ∈ portTargets f.site.ports ++ f.garb, 14115 ≤ w ∧ oldWork w) := by
  obtain ⟨hn, hbd, -, -, -, hgd, hlen⟩ := kind_facts f.site hg.site.kind
  have hnd := List.nodup_append.mp hg.nodup
  refine ⟨hn, hbd, hgd, hlen, hnd.2.1, ?_, ?_⟩
  · intro w hw hm
    exact hnd.2.2 w hm w hw rfl
  · intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hbd w h
    · exact hg.bounds w h


theorem guard_lt (hg : FastGeometry1 f) : f.site.guard < 14115 := by
  rcases (facts f hg).2.2.1 with h | h <;> rw [h] <;> decide

theorem bank_not_targets (hg : FastGeometry1 f) : ∀ w ∈ pathBank, w ∉ portTargets f.site.ports := by
  intro w hw ht
  have hlast := hg.site.placed (.lookup (some f.site.guard) f.site.ports) (by simp [MaskedSite.code])
  dsimp only [Placed] at hlast
  exact List.disjoint_left.mp hlast.2.2
    (show w ∈ windowRoot :: lookupRoot windowRoot (some f.site.guard) :: bank15.bits ++ bank15.paths by
      simp [bank15, hw]) ht

theorem bank_not_garb (hg : FastGeometry1 f) : ∀ w ∈ pathBank, w ∉ f.garb := by
  intro w hw hm
  have := hg.free w hm
  have hbd := (hg.bounds w hm).1
  simp only [pathBank, List.mem_range'_1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  dsimp only [Wire] at *
  omega

theorem sel_free (hg : FastGeometry1 f) : ∀ w ∈ portTargets f.site.ports ++ f.garb, (w < 14832 ∨ 14847 ≤ w) ∧ w ≠ 14848 := by
  intro w hw
  by_contra h
  have hb : w ∈ pathBank := by
    simp only [pathBank, List.mem_range'_1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; dsimp only [Wire] at *; omega
  rcases List.mem_append.mp hw with h1 | h1
  · exact bank_not_targets f hg w hb h1
  · exact bank_not_garb f hg w hb h1

theorem site_bank_layout (hg : FastGeometry1 f) : (tableAddressTree high 0 1).Layout f.site.guard bankHp := by
  apply tableAddressTree_layout _ _ _ _ _ (by decide +kernel)
  rcases (facts f hg).2.2.1 with h | h <;> rw [h] <;> decide +kernel

def selProgram (start : Nat) := compile selBits1 selPaths1 windowRoot f.selCode start

def swapProgram (start : Nat) : Straight n start (start + 0) :=
  literalFixed f.swapNet 0 ((literal_meas (n := n) _).trans f.swapNet_meas) start

end FastSite1

end
end ShorECDLP.Entrant.WideBank8.Fast16
end
/-! ### Semantics of the fast load -/

section
namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open AndGadget WEXCredit Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

theorem mem_regPorts {n} (rowOf : Nat → Nat) (ports : List (LookupPort n)) (g : List Wire)
    (i : Nat) (hi : i < ports.length) (hgi : i < g.length) :
    (⟨fun a => (getElem ports i hi).ref (rowOf a), (getElem ports i hi).value, getElem g i hgi⟩ : LookupPort n) ∈
      regPorts rowOf ports g := by
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp [regPorts]; omega, ?_⟩
  simp [regPorts, List.getElem_zipWith]

theorem of_mem_regPorts {n} (rowOf : Nat → Nat) (ports : List (LookupPort n)) (g : List Wire)
    (q : LookupPort n) (hq : q ∈ regPorts rowOf ports g) :
    ∃ i, ∃ (hi : i < ports.length) (hgi : i < g.length),
      q = ⟨fun a => (getElem ports i hi).ref (rowOf a), (getElem ports i hi).value, getElem g i hgi⟩ := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hq
  simp only [regPorts, List.length_zipWith] at hi
  refine ⟨i, by omega, by omega, ?_⟩
  rw [← he]
  simp [regPorts, List.getElem_zipWith]

namespace FastSite
variable {n : Nat} (f : FastSite n)

/-- Register `g`, aligned with `ports`, holds the word of row `r` under flag `flag`. -/
def Holds (read : ConstantBit n → Bool) (ports : List (LookupPort n)) (g : List Wire) (r : Nat)
    (flag : Bool) (s : BasisState) : Prop :=
  ∀ i (hi : i < ports.length) (hgi : i < g.length),
    s (getElem g i hgi) = (flag && decide (read ((getElem ports i hi).ref r) = (getElem ports i hi).value))

theorem holds_frame (read : ConstantBit n → Bool) (ports : List (LookupPort n)) (g : List Wire) (r : Nat)
    (flag : Bool) (s t : BasisState) (h : Holds read ports g r flag s) (hf : ∀ w ∈ g, t w = s w) :
    Holds read ports g r flag t := by
  intro i hi hgi
  rw [hf _ (List.getElem_mem hgi)]
  exact h i hi hgi


theorem holds_swap (read : ConstantBit n → Bool) (ports : List (LookupPort n)) (as bs : List Wire)
    (c : Wire) (r₁ r₂ : Nat) (flag : Bool) (s : ECDSAAdd.State) (m : List Bool)
    (hc : c ∉ as ++ bs) (hn : (as ++ bs).Nodup) (ha : as.length = ports.length) (hb : bs.length = ports.length)
    (h1 : Holds read ports as r₁ flag s.basis) (h2 : Holds read ports bs r₂ flag s.basis) :
    Holds read ports as (if s.basis c then r₂ else r₁) flag (ECDSAAdd.run (swapLayer c as bs) m s).basis ∧
    Holds read ports bs (if s.basis c then r₁ else r₂) flag (ECDSAAdd.run (swapLayer c as bs) m s).basis := by
  obtain ⟨-, -, hz⟩ := swapLayer_run c as bs hc hn (ha.trans hb.symm) s m
  constructor
  · intro i hi hai
    have hbi : i < bs.length := by omega
    rw [(hz i hai hbi).1]
    cases s.basis c
    · simpa using h1 i hi hai
    · simpa using h2 i hi hbi
  · intro i hi hbi
    have hai : i < as.length := by omega
    rw [(hz i hai hbi).2]
    cases s.basis c
    · simpa using h2 i hi hbi
    · simpa using h1 i hi hai







end FastSite

namespace FastSite1
variable {n : Nat} (f : FastSite1 n)
/-! Semantics. -/






end FastSite1

end
end ShorECDLP.Entrant.WideBank8.Fast16
end
/-! ### The garbage clear and the fast block simulation -/

section
namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open AndGadget WEXCredit Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

namespace FastSite
variable {n : Nat} (f : FastSite n)

theorem sel_placed (hg : FastGeometry f) :
    Placed selBits selPaths windowRoot (WInstr.lookup (n := n) (some f.site.guard) f.selPorts) := by
  obtain ⟨hn, hbd, hgd, hlen, hgn, hdisj, hall⟩ := facts f hg
  have hglt := guard_lt f hg
  refine ⟨?_, ?_, ?_⟩
  · show (f.site.guard :: selBits ++ selPaths).Nodup
    rcases hgd with e | e <;> rw [e] <;> decide +kernel
  · rw [selPorts_targets f hg]; exact hg.nodup
  · apply List.disjoint_left.mpr
    intro w hw hm
    rw [selPorts_targets f hg] at hm
    have h1 := (hall w hm).1
    have h2 := sel_free f hg w hm
    have hr : windowRoot = 10015 := rfl
    simp only [List.mem_cons, List.mem_append, selBits, selPaths, List.mem_range'_1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, lookupRoot,
      Option.getD, hr] at hw
    dsimp only [Wire] at *
    omega

theorem sel_layouts (hg : FastGeometry f) : LookupLayouts selBits selPaths windowRoot f.selCode :=
  pair_layouts_of_placed selBits selPaths windowRoot f.selCode (by decide)
    (fun i hi => by
      simp only [FastSite.selCode, List.mem_singleton] at hi
      subst hi
      exact placed_implies_pair _ _ _ _ (sel_placed f hg))

theorem arith_pair (hg : FastGeometry f) :
    ∀ i ∈ f.site.arithmetic, PlacedPair windowBits pathBank windowRoot i := fun i hi =>
  placed_implies_pair _ _ _ _ (hg.site.placed i (List.mem_append_left _ (List.mem_cons_of_mem _ hi)))

theorem arith_layouts (hg : FastGeometry f) :
    LookupLayouts windowBits pathBank windowRoot (normalizeW f.site.arithmetic) :=
  pair_layouts_of_placed _ _ _ _ (by simp [windowBits, pathBank])
    (pair_placed_normalize _ _ _ _ (arith_pair f hg))

theorem sel_records (hg : FastGeometry f) : codeRecords selBits selPaths windowRoot f.selCode = 16383 := by
  have h := single_lookup_records selBits selPaths windowRoot (some f.site.guard) f.selPorts (by decide)
    (sel_placed f hg).1
  simpa [FastSite.selCode] using h



/-! The garbage clear. -/



/-! The staged simulation. -/




end FastSite

namespace FastSite1
variable {n : Nat} (f : FastSite1 n)

theorem sel_placed (hg : FastGeometry1 f) :
    Placed selBits1 selPaths1 windowRoot (WInstr.lookup (n := n) (some f.site.guard) f.selPorts) := by
  obtain ⟨hn, hbd, hgd, hlen, hgn, hdisj, hall⟩ := facts f hg
  have hglt := guard_lt f hg
  refine ⟨?_, ?_, ?_⟩
  · show (f.site.guard :: selBits1 ++ selPaths1).Nodup
    rcases hgd with e | e <;> rw [e] <;> decide +kernel
  · rw [selPorts_targets f hg]; exact hg.nodup
  · apply List.disjoint_left.mpr
    intro w hw hm
    rw [selPorts_targets f hg] at hm
    have h1 := (hall w hm).1
    have h2 := sel_free f hg w hm
    have hr : windowRoot = 10015 := rfl
    simp only [List.mem_cons, List.mem_append, selBits1, selPaths1, List.mem_range'_1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, lookupRoot,
      Option.getD, hr] at hw
    dsimp only [Wire] at *
    omega

theorem sel_layouts (hg : FastGeometry1 f) : LookupLayouts selBits1 selPaths1 windowRoot f.selCode :=
  pair_layouts_of_placed selBits1 selPaths1 windowRoot f.selCode (by decide)
    (fun i hi => by
      simp only [FastSite1.selCode, List.mem_singleton] at hi
      subst hi
      exact placed_implies_pair _ _ _ _ (sel_placed f hg))

theorem arith_pair (hg : FastGeometry1 f) :
    ∀ i ∈ f.site.arithmetic, PlacedPair windowBits pathBank windowRoot i := fun i hi =>
  placed_implies_pair _ _ _ _ (hg.site.placed i (List.mem_append_left _ (List.mem_cons_of_mem _ hi)))

theorem arith_layouts (hg : FastGeometry1 f) :
    LookupLayouts windowBits pathBank windowRoot (normalizeW f.site.arithmetic) :=
  pair_layouts_of_placed _ _ _ _ (by simp [windowBits, pathBank])
    (pair_placed_normalize _ _ _ _ (arith_pair f hg))

theorem sel_records (hg : FastGeometry1 f) : codeRecords selBits1 selPaths1 windowRoot f.selCode = 32767 := by
  have h := single_lookup_records selBits1 selPaths1 windowRoot (some f.site.guard) f.selPorts (by decide)
    (sel_placed f hg).1
  simpa [FastSite1.selCode] using h








end FastSite1

end
end ShorECDLP.Entrant.WideBank8.Fast16
end

/-! ### Resources of one fast site on the pool bank, against the unit it replaces -/

section
namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open AndGadget WEXCredit Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram

/-- The unit a fast site replaces: the site's own load and arithmetic, then its measured clear. -/
def siteUnit {n} (site : MaskedSite n) : UnitSite n := ⟨site.prefix, site⟩


theorem prefix_split {n} (site : MaskedSite n) :
    site.prefix = [WInstr.lookup (some site.guard) site.ports] ++ site.arithmetic := rfl

theorem bank_tree_nodes : (tableAddressTree bank15.high 0 1).internalNodes = 255 := high_nodes


theorem bank_pair_len : windowBits.length ≤ pathBank.length := by decide

theorem lookup_records_bank {n} (c : Option Wire) (ps : List (LookupPort n)) :
    literalRecords (normalizeW ([WInstr.lookup c ps] : WCode n)) = 0 ∧
      traversals (normalizeW ([WInstr.lookup c ps] : WCode n)) = 1 := by
  simp [normalizeW, normalizeWInstr, literalRecords, traversals]

namespace FastSite
variable {n : Nat} (f : FastSite n)

theorem site_layout_bank (hg : FastGeometry f) :
    (tableAddressTree bank15.high 0 1).Layout f.site.guard bank15.hp := site_bank_layout f hg

theorem prefix_layouts (hg : FastGeometry f) :
    LookupLayouts windowBits pathBank windowRoot (normalizeW f.site.prefix) :=
  pair_layouts_of_placed _ _ _ _ bank_pair_len
    (pair_placed_normalize _ _ _ _ (fun i hi =>
      placed_implies_pair _ _ _ _ (hg.site.placed i (List.mem_append_left _ hi))))





def fastSlack : Nat := 262144 * f.garb.length + 3 * ECDSAAdd.Challenge.gateSlots f.swapNet

end FastSite

namespace FastSite1
variable {n : Nat} (f : FastSite1 n)

theorem site_layout_bank (hg : FastGeometry1 f) :
    (tableAddressTree bank15.high 0 1).Layout f.site.guard bank15.hp := site_bank_layout f hg

theorem prefix_layouts (hg : FastGeometry1 f) :
    LookupLayouts windowBits pathBank windowRoot (normalizeW f.site.prefix) :=
  pair_layouts_of_placed _ _ _ _ bank_pair_len
    (pair_placed_normalize _ _ _ _ (fun i hi =>
      placed_implies_pair _ _ _ _ (hg.site.placed i (List.mem_append_left _ hi))))




def fastSlack : Nat := 262144 * f.garb.length + 3 * ECDSAAdd.Challenge.gateSlots f.swapNet

end FastSite1

end
end ShorECDLP.Entrant.WideBank8.Fast16
end

/-! ### Fused fast sites on the eight-bit bank -/

namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open AndGadget WEXCredit Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
open MeasuredClear (ClearPort)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

namespace FastSite
variable {n : Nat} (f : FastSite n)

/-- Records of the fused fast block: select, swap, then the deferred tail. -/
def fusedRecords : Nat :=
  codeRecords selBits selPaths windowRoot f.selCode + 0 + (f.garbPorts.length + tailRec bank15 f.site)

def fusedProgram (start : Nat) : Straight n start (start + f.fusedRecords) :=
  castFinish (by simp only [fusedRecords, clearData, List.length_map]; omega)
    (((f.selProgram start).append
      (f.swapProgram (start + codeRecords selBits selPaths windowRoot f.selCode))).append
      (deferTail bank15 f.site (clearData f.garbPorts) (start + codeRecords selBits selPaths windowRoot f.selCode + 0)))

def fusedSource (read : ConstantBit n → Bool) : AdaptiveCircuit :=
  ((source read selBits selPaths windowRoot f.selCode).seq (literalSource f.swapNet)).seq
    (deferSource bank15 read f.site (clearData f.garbPorts))

theorem fusedProgram_run (read : ConstantBit n → Bool) (start : Nat) (history : Fin start → Bool) :
    ((f.fusedProgram start).instantiate read history).run = (f.fusedSource read).run := by
  rw [fusedProgram, castFinish_instantiate, swapProgram, selProgram,
    append_run_fixed _ _ _ _ _ (fun h => deferTail_run bank15 read f.site _ _ h), AdaptiveCircuit.run_seq,
    append_run_fixed _ _ _ _ _ (fun h => literalFixed_run (n := n) _ _ _ _ read h), AdaptiveCircuit.run_seq,
    compile_run]
  simp only [fusedSource, AdaptiveCircuit.run_seq]



attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram

def fusedTP : Nat :=
  16383 + ECDSAAdd.toffoliCount f.swapNet +
    (literalToffolis (normalizeW f.site.arithmetic) + traversals f.site.arithmetic * 65535) + 502

theorem fused_tCount (read : ConstantBit n → Bool) (hg : FastGeometry f) (start : Nat) (history : Fin start → Bool) :
    ((f.fusedProgram start).instantiate read history).tCount = 7 * f.fusedTP := by
  rw [fusedProgram, castFinish_instantiate, swapProgram, selProgram,
    append_tCount_fixed _ _ _ _ _ (fun h => deferTail_tCount read bank15 f.site _ (site_layout_bank f hg)
      (arith_layouts f hg) _ h),
    append_tCount_fixed _ _ _ _ _ (fun h => literalFixed_tCount (n := n) _ _ _ _ read h),
    compile_tCount read selBits selPaths windowRoot _ (sel_layouts f hg), traversals_normalize, bank_tree_nodes]
  simp only [fusedTP, FastSite.selCode, literalToffolis, traversals, selBits, bank15, windowBits,
    List.length_range', List.length_append, List.length_cons, List.length_nil]
  norm_num
  try ring


theorem fused_records_relation (hg : FastGeometry f) :
    f.fusedRecords + (49152 - f.garb.length) = blockRecP2 bank15 (.unit (siteUnit f.site)) := by
  have hsel := sel_records f hg
  have hgl := garbPorts_length f hg
  have hlen := garb_length f hg
  have hpl := (facts f hg).2.2.2.1
  have hcr := (MeasuredClear.recordUnary_counts _ _ _ (site_layout_bank f hg) 0).1
  rw [bank_tree_nodes] at hcr
  have hcr' : MeasuredClear.recordMeasurements
      (MeasuredClear.recordUnaryOps (tableAddressTree high 0 1) f.site.guard bankHp) = 255 := hcr
  have hpre := codeRecords_eq _ _ _ _ (prefix_layouts f hg)
  have hari := codeRecords_eq _ _ _ _ (arith_layouts f hg)
  have hlr : literalRecords (normalizeW f.site.prefix) = literalRecords (normalizeW f.site.arithmetic) := by
    rw [prefix_split, normalize_append, literalRecords_append, (lookup_records_bank _ _).1, Nat.zero_add]
  have htr : traversals (normalizeW f.site.prefix) = traversals (normalizeW f.site.arithmetic) + 1 := by
    rw [prefix_split, normalize_append, traversals_append, (lookup_records_bank _ _).2]
    omega
  have hb : 2 ^ windowBits.length - 1 = 65535 := by simp [windowBits]
  simp only [blockRecP2, siteUnit, FastSite.fusedRecords, tailRec, fuseRec, hsel, hgl, hcr, hcr', hpre, hari, hlr, htr, hb]
  simp only [show bank15.bits = windowBits from rfl, show bank15.paths = pathBank from rfl, hb] at hpre hari ⊢
  omega




end FastSite

namespace FastSite1
variable {n : Nat} (f : FastSite1 n)

def fusedRecords : Nat :=
  codeRecords selBits1 selPaths1 windowRoot f.selCode + 0 + (f.garbPorts.length + tailRec bank15 f.site)

def fusedProgram (start : Nat) : Straight n start (start + f.fusedRecords) :=
  castFinish (by simp only [fusedRecords, clearData, List.length_map]; omega)
    (((f.selProgram start).append
      (f.swapProgram (start + codeRecords selBits1 selPaths1 windowRoot f.selCode))).append
      (deferTail bank15 f.site (clearData f.garbPorts) (start + codeRecords selBits1 selPaths1 windowRoot f.selCode + 0)))

def fusedSource (read : ConstantBit n → Bool) : AdaptiveCircuit :=
  ((source read selBits1 selPaths1 windowRoot f.selCode).seq (literalSource f.swapNet)).seq
    (deferSource bank15 read f.site (clearData f.garbPorts))

theorem fusedProgram_run (read : ConstantBit n → Bool) (start : Nat) (history : Fin start → Bool) :
    ((f.fusedProgram start).instantiate read history).run = (f.fusedSource read).run := by
  rw [fusedProgram, castFinish_instantiate, swapProgram, selProgram,
    append_run_fixed _ _ _ _ _ (fun h => deferTail_run bank15 read f.site _ _ h), AdaptiveCircuit.run_seq,
    append_run_fixed _ _ _ _ _ (fun h => literalFixed_run (n := n) _ _ _ _ read h), AdaptiveCircuit.run_seq,
    compile_run]
  simp only [fusedSource, AdaptiveCircuit.run_seq]



attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram

def fusedTP : Nat :=
  32767 + ECDSAAdd.toffoliCount f.swapNet +
    (literalToffolis (normalizeW f.site.arithmetic) + traversals f.site.arithmetic * 65535) + 502

theorem fused_tCount (read : ConstantBit n → Bool) (hg : FastGeometry1 f) (start : Nat) (history : Fin start → Bool) :
    ((f.fusedProgram start).instantiate read history).tCount = 7 * f.fusedTP := by
  rw [fusedProgram, castFinish_instantiate, swapProgram, selProgram,
    append_tCount_fixed _ _ _ _ _ (fun h => deferTail_tCount read bank15 f.site _ (site_layout_bank f hg)
      (arith_layouts f hg) _ h),
    append_tCount_fixed _ _ _ _ _ (fun h => literalFixed_tCount (n := n) _ _ _ _ read h),
    compile_tCount read selBits1 selPaths1 windowRoot _ (sel_layouts f hg), traversals_normalize, bank_tree_nodes]
  simp only [fusedTP, FastSite1.selCode, literalToffolis, traversals, selBits1, bank15, windowBits,
    List.length_range', List.length_append, List.length_cons, List.length_nil]
  norm_num
  try ring


theorem fused_records_relation (hg : FastGeometry1 f) :
    f.fusedRecords + (32768 - f.garb.length) = blockRecP2 bank15 (.unit (siteUnit f.site)) := by
  have hsel := sel_records f hg
  have hgl := garbPorts_length f hg
  have hlen := garb_length f hg
  have hpl := (facts f hg).2.2.2.1
  have hcr := (MeasuredClear.recordUnary_counts _ _ _ (site_layout_bank f hg) 0).1
  rw [bank_tree_nodes] at hcr
  have hcr' : MeasuredClear.recordMeasurements
      (MeasuredClear.recordUnaryOps (tableAddressTree high 0 1) f.site.guard bankHp) = 255 := hcr
  have hpre := codeRecords_eq _ _ _ _ (prefix_layouts f hg)
  have hari := codeRecords_eq _ _ _ _ (arith_layouts f hg)
  have hlr : literalRecords (normalizeW f.site.prefix) = literalRecords (normalizeW f.site.arithmetic) := by
    rw [prefix_split, normalize_append, literalRecords_append, (lookup_records_bank _ _).1, Nat.zero_add]
  have htr : traversals (normalizeW f.site.prefix) = traversals (normalizeW f.site.arithmetic) + 1 := by
    rw [prefix_split, normalize_append, traversals_append, (lookup_records_bank _ _).2]
    omega
  have hb : 2 ^ windowBits.length - 1 = 65535 := by simp [windowBits]
  simp only [blockRecP2, siteUnit, FastSite1.fusedRecords, tailRec, fuseRec, hsel, hgl, hcr, hcr', hpre, hari, hlr, htr, hb]
  simp only [show bank15.bits = windowBits from rfl, show bank15.paths = pathBank from rfl, hb] at hpre hari ⊢
  omega




end FastSite1

end
end ShorECDLP.Entrant.WideBank8.Fast16

namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
end ShorECDLP.Entrant.WideBank8.Fast16

/-! ### A pair of adjacent units with one fused clear

The second unit's clear also repays the first unit's clear: the first register is still measured
and reset at its old position, but only one phase fixup runs, after the second prefix. -/
namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open AndGadget WEXCredit Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
open MeasuredClear (ClearPort)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

structure UnitPair (n : Nat) where
  u₁ : UnitSite n
  u₂ : UnitSite n

namespace UnitPair
variable {n : Nat} (q : UnitPair n)

/-- The first unit's register, whose phase is deferred. -/
def gd : List (ClearPort n) := clearData q.u₁.clear.ports

def Geo : Prop :=
  UnitGeoP bank15 q.u₁ ∧ UnitGeoP bank15 q.u₂ ∧ q.u₁.clear.guard = windowRoot ∧ q.u₂.clear.guard = windowRoot

def pairRecords : Nat :=
  codeRecords bank15.bits bank15.paths windowRoot (normalizeW q.u₁.pre) +
    (q.gd.length + tailRec bank15 (unitTail q.u₂))

def pairProgram (start : Nat) : Straight n start (start + q.pairRecords) :=
  castFinish (by simp only [pairRecords]; omega)
    ((compile bank15.bits bank15.paths windowRoot (normalizeW q.u₁.pre) start).append
      (deferTail bank15 (unitTail q.u₂) q.gd
        (start + codeRecords bank15.bits bank15.paths windowRoot (normalizeW q.u₁.pre))))

def pairSource (read : ConstantBit n → Bool) : AdaptiveCircuit :=
  (source read bank15.bits bank15.paths windowRoot (normalizeW q.u₁.pre)).seq
    (deferSource bank15 read (unitTail q.u₂) q.gd)

theorem pairProgram_run (read : ConstantBit n → Bool) (start : Nat) (history : Fin start → Bool) :
    ((q.pairProgram start).instantiate read history).run = (q.pairSource read).run := by
  rw [pairProgram, castFinish_instantiate,
    append_run_fixed _ _ _ _ _ (fun h => deferTail_run bank15 read (unitTail q.u₂) q.gd _ h),
    AdaptiveCircuit.run_seq, compile_run]
  simp only [pairSource, AdaptiveCircuit.run_seq]



/-- Toffoli units of the pair: both prefixes and one clear. -/
def pairTP : Nat :=
  literalToffolis (normalizeW q.u₁.pre) + traversals q.u₁.pre * (2 ^ bank15.bits.length - 1) +
    blockTP2 bank15 (.unit q.u₂)

/-- The clear the pair saves. -/
def pairSave : Nat := (tableAddressTree bank15.high 0 1).internalNodes + 247

/-- The records the pair saves: the first clear's fixup ancillas. -/
def pairRSave : Nat :=
  MeasuredClear.recordMeasurements
    (MeasuredClear.recordUnaryOps (tableAddressTree bank15.high 0 1) q.u₁.clear.guard bank15.hp) + 255

theorem pair_tCount (read : ConstantBit n → Bool) (hg : q.Geo) (start : Nat) (history : Fin start → Bool) :
    ((q.pairProgram start).instantiate read history).tCount = 7 * q.pairTP := by
  obtain ⟨h1, -⟩ := geo_lay2 bank15 bank15_ok (.unit q.u₁) hg.1
  obtain ⟨h2, h2t⟩ := geo_lay2 bank15 bank15_ok (.unit q.u₂) hg.2.1
  rw [pairProgram, castFinish_instantiate,
    append_tCount_fixed _ _ _ _ _ (fun h => deferTail_tCount read bank15 (unitTail q.u₂) q.gd h2t h2 _ h),
    WEX.compile_tCount read _ _ _ _ h1 start history]
  simp only [pairTP, blockTP2, unitTail, traversals_normalize]
  ring


theorem pair_records_relation :
    q.pairRecords + q.pairRSave = blockRecP2 bank15 (.unit q.u₁) + blockRecP2 bank15 (.unit q.u₂) := by
  simp only [pairRecords, pairRSave, blockRecP2, tailRec, fuseRec, gd, clearData, List.length_map, unitTail]
  omega


attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram



end UnitPair

end
end ShorECDLP.Entrant.WideBank8.Fast16

namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram

inductive FBlock2 (n : Nat) where
  | std (b : Block2 n)
  | fast (f : FastSite n)
  | fast1 (f : FastSite1 n)
  | pair (q : UnitPair n)
abbrev FCode2 (n : Nat) := List (FBlock2 n)

/-- The `Code2` blocks a fast block replaces. -/
def FBlock2.forgetL {n} : FBlock2 n → Code2 n
  | .std b => (b :: [])
  | .fast f => (Block2.unit (siteUnit f.site) :: [])
  | .fast1 f => (Block2.unit (siteUnit f.site) :: [])
  | .pair q => (Block2.unit q.u₁ :: Block2.unit q.u₂ :: [])

def fforget {n} (code : FCode2 n) : Code2 n := code.flatMap FBlock2.forgetL

@[simp] theorem fforget_cons {n} (b : FBlock2 n) (code : FCode2 n) :
    fforget (b :: code) = b.forgetL ++ fforget code := by
  simp [fforget]

@[simp] theorem fforget_append {n} (a b : FCode2 n) : fforget (a ++ b) = fforget a ++ fforget b := by
  simp [fforget, List.flatMap_append]





theorem recordsP2_append {n} (B : Bank) (a b : Code2 n) :
    recordsP2 B (a ++ b) = recordsP2 B a + recordsP2 B b := by
  induction a with
  | nil => simp [recordsP2]
  | cons x a ih => simp [recordsP2, ih, Nat.add_assoc]


def fblockRec {n} : FBlock2 n → Nat
  | .std b => blockRecP2 bank15 b
  | .fast f => f.fusedRecords
  | .fast1 f => f.fusedRecords
  | .pair q => q.pairRecords

def fblockProg {n} : (b : FBlock2 n) → (start : Nat) → Straight n start (start + fblockRec b)
  | .std b, start => blockProgH bank15 b start
  | .fast f, start => f.fusedProgram start
  | .fast1 f, start => f.fusedProgram start
  | .pair q, start => q.pairProgram start

def frecs {n} : FCode2 n → Nat
  | [] => 0
  | b :: code => fblockRec b + frecs code

def fprog {n} : (code : FCode2 n) → (start : Nat) → Straight n start (start + frecs code)
  | [], _ => .done
  | b :: code, start => castFinish (by simp [frecs]; omega)
      ((fblockProg b start).append (fprog code (start + fblockRec b)))

def fblockSrc {n} (read : ConstantBit n → Bool) : FBlock2 n → AdaptiveCircuit
  | .std b => blockSourceH bank15 read b
  | .fast f => f.fusedSource read
  | .fast1 f => f.fusedSource read
  | .pair q => q.pairSource read

def fsrc {n} (read : ConstantBit n → Bool) : FCode2 n → AdaptiveCircuit
  | [] => .done
  | b :: code => (fblockSrc read b).seq (fsrc read code)

theorem fblockProg_run {n} (read : ConstantBit n → Bool) (b : FBlock2 n) (start : Nat)
    (history : Fin start → Bool) :
    ((fblockProg b start).instantiate read history).run = (fblockSrc read b).run := by
  cases b with
  | std b => exact blockProgH_run bank15 read b start history
  | fast f => exact f.fusedProgram_run read start history
  | fast1 f => exact f.fusedProgram_run read start history
  | pair q => exact q.pairProgram_run read start history

theorem fprog_run {n} (read : ConstantBit n → Bool) (code : FCode2 n) (start : Nat)
    (history : Fin start → Bool) :
    ((fprog code start).instantiate read history).run = (fsrc read code).run := by
  induction code generalizing start with
  | nil => rfl
  | cons b code ih =>
    rw [fprog, castFinish_instantiate, append_run_fixed _ _ _ _ _ (ih _), AdaptiveCircuit.run_seq, fblockProg_run]
    simp only [fsrc, AdaptiveCircuit.run_seq]

/-! Geometry, the clean-bank premise and the per-block simulation. -/

def FBlockGeo {n} : FBlock2 n → Prop
  | .std b => BlockGeoP2 bank15 b
  | .fast f => FastGeometry f ∧ GuardKept f.site
  | .fast1 f => FastGeometry1 f ∧ GuardKept f.site
  | .pair q => q.Geo










/-! Resources against the forgotten `Code2` program. -/

def fblockTP {n} : FBlock2 n → Nat
  | .std b => blockTP2 bank15 b + PoolHost.blockExtra b
  | .fast f => f.fusedTP
  | .fast1 f => f.fusedTP
  | .pair q => q.pairTP

def fcodeTP {n} : FCode2 n → Nat
  | [] => 0
  | b :: code => fblockTP b + fcodeTP code

def fblockSave {n} : FBlock2 n → Nat
  | .std _ => 0
  | .fast f => 49152 - ECDSAAdd.toffoliCount f.swapNet
  | .fast1 f => 32768 - ECDSAAdd.toffoliCount f.swapNet
  | .pair _ => UnitPair.pairSave

def fsave {n} : FCode2 n → Nat
  | [] => 0
  | b :: code => fblockSave b + fsave code

def fblockRSave {n} : FBlock2 n → Nat
  | .std _ => 0
  | .fast f => 49152 - f.garb.length
  | .fast1 f => 32768 - f.garb.length
  | .pair q => q.pairRSave

def frsave {n} : FCode2 n → Nat
  | [] => 0
  | b :: code => fblockRSave b + frsave code

def fblockSlack {n} : FBlock2 n → Nat
  | .std _ => 26
  | .fast f => f.fastSlack
  | .fast1 f => f.fastSlack
  | .pair _ => 52

def fslack {n} : FCode2 n → Nat
  | [] => 0
  | b :: code => fblockSlack b + fslack code

theorem fblock_tCount {n} (read : ConstantBit n → Bool) (b : FBlock2 n) (hg : FBlockGeo b)
    (start : Nat) (history : Fin start → Bool) :
    ((fblockProg b start).instantiate read history).tCount = 7 * fblockTP b := by
  cases b with
  | std b => exact blockH_tCount read bank15 b (geo_lay2 bank15 bank15_ok b hg) start history
  | fast f => exact f.fused_tCount read hg.1 start history
  | fast1 f => exact f.fused_tCount read hg.1 start history
  | pair q => exact q.pair_tCount read hg start history

theorem fprog_tCount {n} (read : ConstantBit n → Bool) (code : FCode2 n) (hg : ∀ b ∈ code, FBlockGeo b)
    (start : Nat) (history : Fin start → Bool) :
    ((fprog code start).instantiate read history).tCount = 7 * fcodeTP code := by
  induction code generalizing start with
  | nil => simp [fprog, frecs, fcodeTP, Straight.instantiate, AdaptiveCircuit.tCount]
  | cons b code ih =>
    rw [fprog, castFinish_instantiate,
      append_tCount_fixed _ _ _ _ _ (fun h => ih (fun d hd => hg d (by simp [hd])) _ h),
      fblock_tCount read b (hg b (by simp))]
    simp only [fcodeTP]; ring


theorem frecs_relation {n} (code : FCode2 n) (hg : ∀ b ∈ code, FBlockGeo b) :
    frecs code + frsave code = recordsP2 bank15 (fforget code) := by
  induction code with
  | nil => rfl
  | cons b code ih =>
    have ih' := ih (fun d hd => hg d (by simp [hd]))
    have hb : fblockRec b + fblockRSave b = recordsP2 bank15 b.forgetL := by
      have hgb := hg b (by simp)
      cases b with
      | std b => simp [fblockRec, fblockRSave, FBlock2.forgetL, recordsP2]
      | fast f =>
        have h := f.fused_records_relation hgb.1
        simp only [fblockRec, fblockRSave, FBlock2.forgetL, recordsP2]
        omega
      | fast1 f =>
        have h := f.fused_records_relation hgb.1
        simp only [fblockRec, fblockRSave, FBlock2.forgetL, recordsP2]
        omega
      | pair q =>
        have h := q.pair_records_relation
        simp only [fblockRec, fblockRSave, FBlock2.forgetL, recordsP2]
        omega
    simp only [frecs, frsave, fforget_cons, recordsP2_append]
    omega





/-! Moving between a fused pair and its two standard units. -/

theorem fforget_pair {n} (pre post : FCode2 n) (q : UnitPair n) :
    fforget (pre ++ FBlock2.pair q :: post) =
      fforget (pre ++ FBlock2.std (.unit q.u₁) :: FBlock2.std (.unit q.u₂) :: post) := by
  simp [FBlock2.forgetL]





theorem frsave_pair {n} (pre post : FCode2 n) (q : UnitPair n) :
    frsave (pre ++ FBlock2.pair q :: post) =
      frsave (pre ++ FBlock2.std (.unit q.u₁) :: FBlock2.std (.unit q.u₂) :: post) + q.pairRSave := by
  induction pre with
  | nil => simp only [List.nil_append, frsave, fblockRSave]; omega
  | cons x pre ih => simp only [List.cons_append, frsave]; omega


end
end ShorECDLP.Entrant.WideBank8.Fast16

namespace ShorECDLP.Entrant.WideBank8.Row16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] WEXFast.rowCF WEXUnlookup.rowC Fast16.fprog
  Straight.WellFormed Straight.instantiate AdaptiveCircuit.run

def rows : Nat → Fin 65536 := Geometry.rows .w16
def fast (f : WEXFast.FastSite 32768) : Fast16.FastSite 65536 :=
  ⟨Rows.site rows f.site, f.g1, f.g2, f.g3⟩
def fast1 (f : WEXFast.FastSite1 32768) : Fast16.FastSite1 65536 :=
  ⟨Rows.site rows f.site, f.g1⟩
def lift : WEXFast.FBlock2 32768 → Fast16.FBlock2 65536
  | .std b => .std (Rows.block rows b)
  | .fast f => .fast (fast f)
  | .fast1 f => .fast1 (fast1 f)
/-- The row before the corner fusion: the narrow fast row lifted block by block. -/
def code₀ : Fast16.FCode2 65536 := WEXFast.rowCF.map lift

theorem forget_lift (b : WEXFast.FBlock2 32768) :
    (lift b).forgetL = (Rows.block rows b.forget :: []) := by
  cases b with
  | std b => rfl
  | fast f =>
    simp [lift, fast, Fast16.FBlock2.forgetL, WEXFast.FBlock2.forget, Fast16.siteUnit,
      WEXFast.siteUnit, Rows.block, Rows.unit, Rows.site, Rows.code, Rows.instr, MaskedSite.prefix]
  | fast1 f =>
    simp [lift, fast1, Fast16.FBlock2.forgetL, WEXFast.FBlock2.forget, Fast16.siteUnit,
      WEXFast.siteUnit, Rows.block, Rows.unit, Rows.site, Rows.code, Rows.instr, MaskedSite.prefix]

theorem fforget_lift (c : WEXFast.FCode2 32768) :
    Fast16.fforget (c.map lift) = Rows.blocks rows (WEXFast.fforget c) := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    rw [List.map_cons, Fast16.fforget_cons, ih, forget_lift]
    rfl

theorem forget₀ : Fast16.fforget code₀ = Geometry.row .w16 := by
  rw [code₀, fforget_lift, WEXFast.fforget_rowCF]
  rfl

theorem tripleF_bank8 : ∀ i : Fin 256, WEXFast.tripleF.g1.headD 0 + i.val ∈ WEXFast.tripleF.g1 := by
  intro i
  have hi := i.isLt
  show (List.range' 14371 256).headD 0 + i.val ∈ List.range' 14371 256
  rw [show (List.range' 14371 256).headD 0 = 14371 from rfl, List.mem_range'_1]
  omega

theorem site2F_bank8 : ∀ i : Fin 256, WEXFast.site2F.g1.headD 0 + i.val ∈ WEXFast.site2F.g1 := by
  intro i
  have hi := i.isLt
  show (List.range' 14115 258 ++ List.range' 14884 254).headD 0 + i.val ∈
    List.range' 14115 258 ++ List.range' 14884 254
  rw [show (List.range' 14115 258 ++ List.range' 14884 254).headD 0 = 14115 from rfl, List.mem_append,
    List.mem_range'_1]
  left
  omega

theorem fast_geometry (f : WEXFast.FastSite 32768) (hg : WEXFast.FastGeometry f)
    (hm : Block2.unit (WEXFast.siteUnit f.site) ∈ WEXUnlookup.rowC)
    (h48 : ∀ w ∈ f.garb, w ≠ 14848)
    (hb8 : ∀ i : Fin 256, f.g1.headD 0 + i.val ∈ f.g1) : Fast16.FastGeometry (fast f) := by
  refine ⟨PoolHost.extend_site_wide Fast16.bank15 rfl rfl (WEXFast.siteUnit f.site) hm hg.site, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [fast, Rows.site, Rows.ports] using hg.len1
  · simpa [fast, Rows.site, Rows.ports] using hg.len2
  · simpa [fast, Rows.site, Rows.ports] using hg.len3
  · simpa only [fast, Rows.site, Rows.targets, Fast16.FastSite.garb, WEXFast.FastSite.garb] using hg.nodup
  · exact hg.bounds
  · exact fun w hw => ⟨hg.free w hw, h48 w hw⟩
  · exact hg.head
  · exact hb8

theorem fast1_geometry (f : WEXFast.FastSite1 32768) (hg : WEXFast.FastGeometry1 f)
    (hm : Block2.unit (WEXFast.siteUnit f.site) ∈ WEXUnlookup.rowC)
    (h48 : ∀ w ∈ f.garb, w ≠ 14848)
    (hb8 : ∀ i : Fin 256, f.g1.headD 0 + i.val ∈ f.g1) : Fast16.FastGeometry1 (fast1 f) := by
  refine ⟨PoolHost.extend_site_wide Fast16.bank15 rfl rfl (WEXFast.siteUnit f.site) hm hg.site, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [fast1, Rows.site, Rows.ports] using hg.len1
  · simpa only [fast1, Rows.site, Rows.targets, Fast16.FastSite1.garb, WEXFast.FastSite1.garb] using hg.nodup
  · exact hg.bounds
  · exact fun w hw => ⟨hg.free w hw, h48 w hw⟩
  · exact hg.head
  · exact hb8

/-- Lifting to sixteen-bit rows keeps the guard and the literal arithmetic. -/
theorem guardKept_lift (s : MaskedSite 32768) (h : GuardKept s) : GuardKept (Rows.site rows s) := by
  rcases h with h | ⟨p, hp, hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, by simp only [Rows.site, Rows.code, hp, List.map_cons, List.map_nil, Rows.instr], hw⟩

theorem tripleF_no48 : ∀ w ∈ WEXFast.tripleF.garb, w ≠ 14848 := by
  intro w hw
  simp only [WEXFast.FastSite.garb, WEXFast.tripleF, List.mem_append, List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

theorem site2F_no48 : ∀ w ∈ WEXFast.site2F.garb, w ≠ 14848 := by
  intro w hw
  simp only [WEXFast.FastSite1.garb, WEXFast.site2F, WEXFast.site2G, List.mem_append, List.mem_range'_1] at hw
  dsimp only [Wire] at *
  omega

theorem geometry₀ : ∀ b ∈ code₀, Fast16.FBlockGeo b := by
  intro b hb
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hb
  cases old with
  | std b =>
    have hm : b ∈ WEXUnlookup.rowC := by
      rw [← WEXFast.fforget_rowCF]
      exact List.mem_map.mpr ⟨.std b, ho, rfl⟩
    cases b with
    | plain c =>
      exact Geometry.row_geometry .w16 _ (List.mem_map.mpr ⟨.plain c, hm, rfl⟩)
    | unit u =>
      exact PoolHost.extend_unit_wide Fast16.bank15 rfl rfl u hm (PathShare.rowC_geo15 _ hm)
  | fast f =>
    have he := WEXFast.fast_mem_rowCF f ho
    subst f
    exact ⟨fast_geometry _ WEXFast.tripleF_geometry WEXFast.triple_unit_mem tripleF_no48 tripleF_bank8,
      guardKept_lift _ triple_guardKept⟩
  | fast1 f =>
    have he := WEXFast.fast1_mem_rowCF f ho
    subst f
    exact ⟨fast1_geometry _ WEXFast.site2F_geometry WEXFast.site2_unit_mem site2F_no48 site2F_bank8,
      guardKept_lift _ site2_guardKept⟩






/-! The corner fusion: the corner's `y` clear is deferred into its comparison clear. -/

def corner : Fast16.UnitPair 65536 :=
  ⟨Rows.unit rows WEXUnlookup.cornerUnit₁, Rows.unit rows WEXUnlookup.cornerUnit₂⟩

def headF : WEXFast.FCode2 32768 :=
  (WEXUnlookup.rowPre3.map toBlock2).map WEXFast.FBlock2.std ++
    (WEXFast.fgeneric3 ++ (WEXFast.FBlock2.std (.plain WEX.cornerNeg) :: []))

def tailF : WEXFast.FCode2 32768 :=
  (WEXFast.FBlock2.std (.plain WEX.sfxTailF) :: WEXFast.FBlock2.std (.plain (wLiteral [.X 838])) :: [])

theorem code₀_split : code₀ = headF.map lift ++
    Fast16.FBlock2.std (.unit corner.u₁) :: Fast16.FBlock2.std (.unit corner.u₂) :: tailF.map lift := by
  rw [code₀, WEXFast.rowCF]
  simp [headF, tailF, corner, WEXUnlookup.rowPost3, lift, Rows.block]

def code : Fast16.FCode2 65536 := headF.map lift ++ Fast16.FBlock2.pair corner :: tailF.map lift

theorem mem_code₀ (b : Fast16.FBlock2 65536) (hb : b ∈ code) (hp : ∀ q, b ≠ .pair q) : b ∈ code₀ := by
  rw [code, List.mem_append, List.mem_cons] at hb
  rw [code₀_split, List.mem_append, List.mem_cons, List.mem_cons]
  rcases hb with hb | rfl | hb
  · exact Or.inl hb
  · exact absurd rfl (hp corner)
  · exact Or.inr (Or.inr (Or.inr hb))

theorem corner₁_mem : Fast16.FBlock2.std (.unit corner.u₁) ∈ code₀ := by
  rw [code₀_split]
  exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl rfl))

theorem corner₂_mem : Fast16.FBlock2.std (.unit corner.u₂) ∈ code₀ := by
  rw [code₀_split]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))

theorem corner_geo : corner.Geo :=
  ⟨geometry₀ _ corner₁_mem, geometry₀ _ corner₂_mem, rfl, rfl⟩

theorem forget : Fast16.fforget code = Geometry.row .w16 := by
  rw [code, Fast16.fforget_pair, ← code₀_split, forget₀]

theorem geometry : ∀ b ∈ code, Fast16.FBlockGeo b := by
  intro b hb
  by_cases hp : ∀ q, b ≠ .pair q
  · exact geometry₀ b (mem_code₀ b hb hp)
  · push_neg at hp
    obtain ⟨q, rfl⟩ := hp
    rw [code, List.mem_append, List.mem_cons] at hb
    rcases hb with hb | hb | hb
    · obtain ⟨old, -, he⟩ := List.mem_map.mp hb
      cases old <;> cases he
    · cases hb
      exact corner_geo
    · obtain ⟨old, -, he⟩ := List.mem_map.mp hb
      cases old <;> cases he


def program (start : Nat) := Fast16.fprog code start



theorem tCount (read : ConstantBit 65536 → Bool) (start : Nat) (history : Fin start → Bool) :
    ((program start).instantiate read history).tCount = 7 * Fast16.fcodeTP code :=
  Fast16.fprog_tCount read code geometry start history

end
end ShorECDLP.Entrant.WideBank8.Row16

namespace ShorECDLP.Entrant.WideBank8.Counts
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare Geometry
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  ECDSAAdd.Baselines.normalizeProgram literalToffolis literalRecords normalizeW

theorem lift_metrics {n} (r : Nat → Fin n) (c : WCode 32768) :
    literalToffolis (Rows.code r c) = literalToffolis c ∧
    literalRecords (Rows.code r c) = literalRecords c ∧
    traversals (Rows.code r c) = traversals c := by
  induction c with
  | nil => simp [Rows.code, literalToffolis, literalRecords, traversals]
  | cons i c ih =>
    cases i <;> simpa [Rows.code, Rows.instr, literalToffolis, literalRecords, traversals] using ih




end
end ShorECDLP.Entrant.WideBank8.Counts

namespace ShorECDLP.Entrant.WideBank8.Counts
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
attribute [local irreducible] codeTP2 WEXUnlookup.ccx2 literalToffolis normalizeW


end
end ShorECDLP.Entrant.WideBank8.Counts

namespace ShorECDLP.Entrant.WideBank8.Row16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] code Fast16.fprog WEXFast.rowCF WEXUnlookup.rowC
  ECDSAAdd.toffoliCount ECDSAAdd.Baselines.normalizeProgram literalToffolis normalizeW
  Fast16.fcodeTP Fast16.fsave WEXFast.fcodeTP WEXUnlookup.ccx2 codeTP2








end
end ShorECDLP.Entrant.WideBank8.Row16

namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram

namespace FastSite
variable {n : Nat} (f : FastSite n)

end FastSite

namespace FastSite1
variable {n : Nat} (f : FastSite1 n)

end FastSite1

-- Conditional arithmetic only. The actual final bounds/certificate are required.
end
end ShorECDLP.Entrant.WideBank8.Fast16

namespace ShorECDLP.Entrant.WideBank8.Fast16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram

end
end ShorECDLP.Entrant.WideBank8.Fast16

namespace ShorECDLP.Entrant.WideBank8.Row16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] code Fast16.fprog Straight.instantiate AdaptiveCircuit.run











end
end ShorECDLP.Entrant.WideBank8.Row16

namespace ShorECDLP.Entrant.WideBank8.Counts
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] codeRecords lookupMeasurements portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps
  ECDSAAdd.measurementCount ECDSAAdd.Baselines.normalizeProgram literalRecords normalizeW

theorem records_formula {n} (B : PathShare.Bank) (c : Code2 n)
    (hl : ∀ b ∈ c, BlockLay2 B b) :
    recordsP2 B c + masks2 c * (2 ^ B.bits.length - 1) =
      literalRecords (normalizeW (erase2 c)) + traversals (erase2 c) * (2 ^ B.bits.length - 1) +
        lens2 c + masks2 c * ((tableAddressTree B.high 0 1).internalNodes + 255) := by
  induction c with
  | nil => simp [recordsP2, masks2, erase2, normalizeW, literalRecords, traversals, lens2]
  | cons b c ih =>
    have hb : blockRecP2 B b + blockMasks2 b * (2 ^ B.bits.length - 1) =
        literalRecords (normalizeW b.code) + traversals b.code * (2 ^ B.bits.length - 1) +
          blockLen2 b + blockMasks2 b * ((tableAddressTree B.high 0 1).internalNodes + 255) := by
      have hlb := hl b (by simp)
      cases b with
      | plain p =>
        rw [blockRecP2, codeRecords_eq _ _ _ _ hlb, traversals_normalize]
        simp [blockMasks2, blockLen2, Block2.code]
      | unit u =>
        rcases hlb with ⟨hpre, hclear⟩
        rw [blockRecP2, codeRecords_eq _ _ _ _ hpre,
          (MeasuredClear.recordUnary_counts _ _ _ hclear 0).1, traversals_normalize]
        simp only [blockMasks2, blockLen2, Block2.code, UnitSite.code, normalize_append,
          literalRecords_append, traversals_append, Nat.one_mul]
        simp [normalizeW, normalizeWInstr, literalRecords, traversals]
        ring
    have hi := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    simp only [recordsP2, masks2, lens2, erase2_cons, normalize_append,
      literalRecords_append, traversals_append, Nat.add_mul]
    omega

theorem lift_record_metrics {n} (r : Nat → Fin n) (c : Code2 32768) :
    masks2 (Rows.blocks r c) = masks2 c ∧ lens2 (Rows.blocks r c) = lens2 c := by
  induction c with
  | nil => exact ⟨rfl, rfl⟩
  | cons b c ih =>
    cases b <;> simpa [Rows.blocks, Rows.block, Rows.unit, Rows.site, Rows.ports,
      masks2, lens2, blockMasks2, blockLen2] using ih

theorem lift_normal_records {n} (r : Nat → Fin n) (c : WCode 32768) :
    literalRecords (normalizeW (Rows.code r c)) = literalRecords (normalizeW c) := by
  rw [literalRecords_normalize, literalRecords_normalize, (lift_metrics r c).2.1]

theorem lifted_records {n} (r : Nat → Fin n) (B : PathShare.Bank) (c : Code2 32768)
    (hl : ∀ b ∈ Rows.blocks r c, BlockLay2 B b) :
    recordsP2 B (Rows.blocks r c) + masks2 c * (2 ^ B.bits.length - 1) =
      literalRecords (normalizeW (erase2 c)) + traversals (erase2 c) * (2 ^ B.bits.length - 1) +
        lens2 c + masks2 c * ((tableAddressTree B.high 0 1).internalNodes + 255) := by
  have h := records_formula B (Rows.blocks r c) hl
  rw [(lift_record_metrics r c).1, (lift_record_metrics r c).2, Rows.erase_blocks,
    lift_normal_records, (lift_metrics r (erase2 c)).2.2] at h
  exact h

theorem records_change {n} (r : Nat → Fin n) (B : PathShare.Bank) (c : Code2 32768)
    (hl : ∀ b ∈ Rows.blocks r c, BlockLay2 B b)
    (hold : ∀ b ∈ c, BlockLay2 PathShare.bank15 b)
    (hb : B.bits.length = 16) (hn : (tableAddressTree B.high 0 1).internalNodes = 255)
    (hm : masks2 c = 5) (ht : traversals (erase2 c) = 9) :
    recordsP2 B (Rows.blocks r c) = PathShare.recordsP2 PathShare.bank15 c + 131712 := by
  have hw := lifted_records r B c hl
  have ho := WideSigned.Counts.records_formula PathShare.bank15 c hold
  rw [hb, hn, hm, ht] at hw
  rw [hm, ht, show PathShare.bank15.bits.length = 15 from rfl,
    show (tableAddressTree PathShare.bank15.high 0 1).internalNodes = 255 from WEXUnlookup.high_nodes] at ho
  omega

end
end ShorECDLP.Entrant.WideBank8.Counts

namespace ShorECDLP.Entrant.WideBank8.Counts
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] ECDSAAdd.Baselines.normalizeProgram Bridge.tmplSlots literalT





end
end ShorECDLP.Entrant.WideBank8.Counts

namespace ShorECDLP.Entrant.WideBank8.Row16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] code WEXFast.rowCF WEXUnlookup.rowC
  WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps
  ECDSAAdd.measurementCount ECDSAAdd.Baselines.normalizeProgram literalRecords normalizeW
  Fast16.frecs Fast16.frsave recordsP2 masks2 lens2

theorem record_saving₀ : Fast16.frsave code₀ = 80640 := by
  have hstd (c : WEXUnlookup.Code2 32768) :
      Fast16.frsave ((c.map WEXFast.FBlock2.std).map lift) = 0 := by
    induction c with
    | nil => simp [Fast16.frsave]
    | cons b c ih => simpa [Fast16.frsave, Fast16.fblockRSave, lift] using ih
  have happ (a b : Fast16.FCode2 65536) :
      Fast16.frsave (a ++ b) = Fast16.frsave a + Fast16.frsave b := by
    induction a with
    | nil => simp [Fast16.frsave]
    | cons x a ih => simp [Fast16.frsave, ih, Nat.add_assoc]
  have h1 : (fast WEXFast.tripleF).garb.length = 768 := by
    simpa only [fast, Fast16.FastSite.garb, WEXFast.FastSite.garb] using WEXFast.tripleF_garb_length
  have h2 : (fast1 WEXFast.site2F).garb.length = 512 := by
    simpa only [fast1, Fast16.FastSite1.garb, WEXFast.FastSite1.garb] using WEXFast.site2F_garb_length
  rw [code₀, WEXFast.rowCF, List.map_append, List.map_append, happ, happ, hstd, hstd]
  simp only [WEXFast.fgeneric3, List.map_cons, List.map_nil, lift, Fast16.frsave,
    Fast16.fblockRSave, h1, h2]

theorem record_saving : Fast16.frsave code = 81150 := by
  rw [code, Fast16.frsave_pair, ← code₀_split, record_saving₀]
  have hcr := (MeasuredClear.recordUnary_counts _ _ _
    (geo_lay2 Fast16.bank15 Fast16.bank15_ok (.unit corner.u₁) corner_geo.1).2 0).1
  rw [Fast16.bank_tree_nodes] at hcr
  simp only [Fast16.UnitPair.pairRSave]
  omega

theorem record_arith (fresh standard old : Nat)
    (hfast : fresh + 81150 = standard)
    (hnew : standard = old + 131712) (hold : old = 1692440) :
    fresh = 1743002 := by omega

theorem row_records : Fast16.frecs code = 1743002 := by
  have hf := Fast16.frecs_relation code geometry
  rw [record_saving, forget] at hf
  have hn := Counts.records_change rows Fast16.bank15 WEXUnlookup.rowC
    (fun b hb => geo_lay2 Fast16.bank15 Fast16.bank15_ok b (Fast16.row16_geo b hb))
    W15C.lay15 rfl Fast16.high_nodes WEXUnlookup.rowC_masks WEXUnlookup.rowC_measures.2.1
  exact record_arith _ _ _ hf hn W15C.rowC_recordsP

end
end ShorECDLP.Entrant.WideBank8.Row16

namespace ShorECDLP.Entrant.WideBank8.Row16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] code WEXFast.rowCF WEXUnlookup.rowC
  codeSlots literalSlotSum portTotal traversals normalizeW ECDSAAdd.Baselines.normalizeProgram
  Fast16.fprog Fast16.fslack codeSP2 masks2 lens2





end
end ShorECDLP.Entrant.WideBank8.Row16

namespace ShorECDLP.Entrant.WideBank8.Row16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
attribute [local irreducible] program Fast16.fprog code Fast16.frecs Fast16.fcodeTP
  ECDSAAdd.Baselines.normalizeProgram WEX.codeRecords Nat.add Nat.mul

def fixedProgram (start : Nat) : Straight 65536 start (start + 1743002) :=
  castFinish (congrArg (fun m => start + m) row_records) (program start)

attribute [local irreducible] fixedProgram

theorem fixed_run (read : ConstantBit 65536 → Bool) (start : Nat) (hist : Fin start → Bool) :
    ((fixedProgram start).instantiate read hist).run = ((program start).instantiate read hist).run := by
  rw [fixedProgram, castFinish_instantiate]




end
end ShorECDLP.Entrant.WideBank8.Row16

namespace ShorECDLP.Entrant.WideBank8.Signed16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] Straight.instantiate Straight.WellFormed AdaptiveCircuit.run
  Frame16.program Fast16.fprog Row16.program Row16.code Fast16.frecs Fast16.fcodeTP WEXFast.rowCF WEXUnlookup.rowC
  WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram Nat.add Nat.mul

local notation "signedCredit16" => (2 * Body.signCredit + Fast16.fcodeTP Row16.code)

def program (start : Nat) : Straight 65536 start (start + 1743514) :=
  castFinish (congrArg (fun m => start + m) (by decide : 512 + 1743002 = 1743514))
    (Frame16.program 1743002 Row16.fixedProgram start)

attribute [local irreducible] program

def rowSource (coeffs : Fin 65536 → PointCoeff) (Q : Point) : AdaptiveCircuit :=
  Fast16.fsrc (readConstant coeffs Q) Row16.code
def source (coeffs : Fin 65536 → PointCoeff) (Q : Point) : AdaptiveCircuit :=
  (Body.prefixSource .w16).seq ((Body.signSource.seq ((rowSource coeffs Q).seq Body.signSource)).seq
    (Body.suffixSource .w16))



theorem run (coeffs : Fin 65536 → PointCoeff) (Q : Point) (start : Nat) (history : Fin start → Bool) :
    ((program start).instantiate (readConstant coeffs Q) history).run = (source coeffs Q).run := by
  rw [program, castFinish_instantiate]
  have hr (j : Nat) (hist : Fin j → Bool) :
      ((Row16.fixedProgram j).instantiate (readConstant coeffs Q) hist).run = (rowSource coeffs Q).run := by
    rw [Row16.fixed_run, Row16.program, Fast16.fprog_run]
    rfl
  simpa only [source] using Frame16.run 1743002 Row16.fixedProgram (rowSource coeffs Q)
    (readConstant coeffs Q) hr start history







end
end ShorECDLP.Entrant.WideBank8.Signed16

/-! ### Tight support of the re-balanced wide window -/

namespace ShorECDLP.Entrant.WideBank8.Fast16.Tight
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare WideSigned
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local irreducible] List.ofFn WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram


namespace FastSite
open ShorECDLP.Entrant.WideBank8.Fast16.FastSite
variable {n : Nat} (f : FastSite n)


end FastSite

namespace FastSite1
open ShorECDLP.Entrant.WideBank8.Fast16.FastSite1
variable {n : Nat} (f : FastSite1 n)


end FastSite1




attribute [local irreducible] Row16.code fprog
  Straight.instantiate AdaptiveCircuit.run






end
end ShorECDLP.Entrant.WideBank8.Fast16.Tight

namespace ShorECDLP.Entrant.WideBank8.Signed16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare Single Single.Distribution
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] program Row16.program fourierOutcomes AdaptiveCircuit.run



end
end ShorECDLP.Entrant.WideBank8.Signed16

namespace ShorECDLP.Entrant.WideBank8.Signed16
open ShorECDLP.Entrant.WideSigned
open Quantum Challenge Secp256k1 AndGadget WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] program Row16.program ECDSAAdd.Baselines.normalizeProgram
  ECDSAAdd.Challenge.gateSlots literalT Bridge.tmplSlots Frame16.program Row16.code Fast16.frecs


end
end ShorECDLP.Entrant.WideBank8.Signed16

/-! # Deferred garbage fixups on the narrow (width-15) rows

Each narrow fast site measures its garbage register at once (the register is reset for reuse) but
repays that measurement's phase inside the site clear after the arithmetic: the clear's fixup carries
the garbage ports as well as its own. The measurement, the arithmetic and the fused fixup are proved
as one unit (`tail_sim7`); the deferred phase is read from the guard and the address at fixup time,
which the arithmetic leaves unchanged. -/

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000



end
end ShorECDLP.Entrant.MeasuredClear

/-! ### The deferred tail of a narrow fast site -/

namespace ShorECDLP.Entrant.WEXFast.Defer
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open WEX WEXUnlookup PathShare
open MeasuredClear (ClearPort)
open WideBank8 (GuardKept guardKept_run)
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def fuseRec {n} (B : Bank) (site : MaskedSite n) : Nat :=
  MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps (tableAddressTree B.high 0 1) site.guard B.hp) + 127

def fusedFix {n} (B : Bank) (site : MaskedSite n) (gd : List (ClearPort n)) (start : Nat)
    (refs : List (Fin start)) : Straight n start (start + site.ports.length + fuseRec B site) :=
  castFinish (by simp [clearData]) (MeasuredClear.measureThen (R := fuseRec B site)
    (fun cursor rs => castFinish (by simp only [fuseRec]; omega)
      (MeasuredClear.fixupProgram (gd ++ clearData site.ports) rs low (clearHot site)
        (tableAddressTree B.high 0 1) site.guard (scratch site) B.hp))
    ((clearData site.ports).map ClearPort.target) start refs)

def tailRec {n} (B : Bank) (site : MaskedSite n) : Nat :=
  codeRecords B.bits B.paths windowRoot (normalizeW site.arithmetic) + (site.ports.length + fuseRec B site)

def deferTail {n} (B : Bank) (site : MaskedSite n) (gd : List (ClearPort n)) (start : Nat) :
    Straight n start (start + gd.length + tailRec B site) :=
  castFinish (by simp) (MeasuredClear.measureThen (R := tailRec B site)
    (fun cursor grefs => castFinish (by simp only [tailRec]; omega)
      ((compile B.bits B.paths windowRoot (normalizeW site.arithmetic) cursor).append
        (fusedFix B site gd (cursor + codeRecords B.bits B.paths windowRoot (normalizeW site.arithmetic))
          (grefs.map (Fin.castLE (Nat.le_add_right _ _))))))
    (gd.map ClearPort.target) start List.nil)



















/-! #### Deferring one unit clear into the next unit's clear (narrow bank) -/




end
end ShorECDLP.Entrant.WEXFast.Defer

/-! ### Fused narrow fast sites -/

section
namespace ShorECDLP.Entrant.WEXFast
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
open AndGadget WEXCredit
open MeasuredClear (ClearPort)
open WideBank8 (GuardKept)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false


namespace FastSite
variable {n : Nat} (f : FastSite n)

def fusedRecords : Nat :=
  codeRecords selBits selPaths windowRoot f.selCode + 0 + (f.garbPorts.length + Defer.tailRec bank15 f.site)

def fusedProgram (start : Nat) : Straight n start (start + f.fusedRecords) :=
  castFinish (by simp only [fusedRecords, clearData, List.length_map]; omega)
    (((f.selProgram start).append
      (f.swapProgram (start + codeRecords selBits selPaths windowRoot f.selCode))).append
      (Defer.deferTail bank15 f.site (clearData f.garbPorts)
        (start + codeRecords selBits selPaths windowRoot f.selCode + 0)))





attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear ECDSAAdd.Baselines.normalizeProgram

def fusedTP : Nat :=
  8191 + ECDSAAdd.toffoliCount f.swapNet +
    (literalToffolis (normalizeW f.site.arithmetic) + traversals f.site.arithmetic * 32767) + 375








end FastSite

namespace FastSite1
variable {n : Nat} (f : FastSite1 n)

def fusedRecords : Nat :=
  codeRecords selBits1 selPaths1 windowRoot f.selCode + 0 + (f.garbPorts.length + Defer.tailRec bank15 f.site)

def fusedProgram (start : Nat) : Straight n start (start + f.fusedRecords) :=
  castFinish (by simp only [fusedRecords, clearData, List.length_map]; omega)
    (((f.selProgram start).append
      (f.swapProgram (start + codeRecords selBits1 selPaths1 windowRoot f.selCode))).append
      (Defer.deferTail bank15 f.site (clearData f.garbPorts)
        (start + codeRecords selBits1 selPaths1 windowRoot f.selCode + 0)))





attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear ECDSAAdd.Baselines.normalizeProgram

def fusedTP : Nat :=
  16383 + ECDSAAdd.toffoliCount f.swapNet +
    (literalToffolis (normalizeW f.site.arithmetic) + traversals f.site.arithmetic * 32767) + 375








end FastSite1

end
end ShorECDLP.Entrant.WEXFast
end

/-! ### Narrow rows with fused fast sites -/

section
namespace ShorECDLP.Entrant.WEXFast
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
open WideBank8 (GuardKept)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear ECDSAAdd.Baselines.normalizeProgram

def gblockRec {n} : FBlock2 n → Nat
  | .std b => blockRecP2 bank15 b
  | .fast f => f.fusedRecords
  | .fast1 f => f.fusedRecords

def gblockProg {n} : (b : FBlock2 n) → (start : Nat) → Straight n start (start + gblockRec b)
  | .std b, start => PoolHost.blockProgH7 bank15 b start
  | .fast f, start => f.fusedProgram start
  | .fast1 f, start => f.fusedProgram start

def grecs {n} : FCode2 n → Nat
  | [] => 0
  | b :: code => gblockRec b + grecs code

def gprog {n} : (code : FCode2 n) → (start : Nat) → Straight n start (start + grecs code)
  | [], _ => .done
  | b :: code, start => castFinish (by simp [grecs]; omega)
      ((gblockProg b start).append (gprog code (start + gblockRec b)))















def gblockTP {n} : FBlock2 n → Nat
  | .std b => PoolHost.blockTP7 bank15 b
  | .fast f => f.fusedTP
  | .fast1 f => f.fusedTP

def gcodeTP {n} : FCode2 n → Nat
  | [] => 0
  | b :: code => gblockTP b + gcodeTP code















end
end ShorECDLP.Entrant.WEXFast
end

section
namespace ShorECDLP.Entrant.WEXFast
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.ShorPort ECDSAAdd.Entrant
open WideBank8 (GuardKept)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear ECDSAAdd.Baselines.normalizeProgram





end
end ShorECDLP.Entrant.WEXFast
end

/-! ### Narrow rows: a pair of adjacent units with one fused clear -/

namespace ShorECDLP.Entrant.WEXFast
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup PathShare
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.ControlledPointLayout ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort ECDSAAdd.Entrant
open MeasuredClear (ClearPort)
open WideBank8 (GuardKept)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

structure UnitPair7 (n : Nat) where
  u₁ : UnitSite n
  u₂ : UnitSite n

namespace UnitPair7
variable {n : Nat} (q : UnitPair7 n)

def gd : List (ClearPort n) := clearData q.u₁.clear.ports


def pairRecords : Nat :=
  codeRecords bank15.bits bank15.paths windowRoot (normalizeW q.u₁.pre) +
    (q.gd.length + Defer.tailRec bank15 (WideBank8.unitTail q.u₂))

def pairProgram (start : Nat) : Straight n start (start + q.pairRecords) :=
  castFinish (by simp only [pairRecords]; omega)
    ((compile bank15.bits bank15.paths windowRoot (normalizeW q.u₁.pre) start).append
      (Defer.deferTail bank15 (WideBank8.unitTail q.u₂) q.gd
        (start + codeRecords bank15.bits bank15.paths windowRoot (normalizeW q.u₁.pre))))





def pairTP : Nat :=
  literalToffolis (normalizeW q.u₁.pre) + traversals q.u₁.pre * (2 ^ bank15.bits.length - 1) +
    blockTP2 bank15 (.unit q.u₂)







attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram




end UnitPair7

/-! #### Narrow codes with fused pairs -/

attribute [local irreducible] WEX.codeRecords lookupMeasurements WEX.portOps tableAddressTree
  MeasuredClear.recordMeasurements MeasuredClear.recordUnaryOps WEX.compile Bridge.translate
  MeasuredClear.measuredClear MeasuredClear.measuredClear8 ECDSAAdd.Baselines.normalizeProgram

inductive HBlock (n : Nat) where
  | blk (b : FBlock2 n)
  | pair (q : UnitPair7 n)
abbrev HCode (n : Nat) := List (HBlock n)

def HBlock.forgetL {n} : HBlock n → Code2 n
  | .blk b => b.forget :: []
  | .pair q => Block2.unit q.u₁ :: Block2.unit q.u₂ :: []

def hforget {n} (code : HCode n) : Code2 n := code.flatMap HBlock.forgetL

@[simp] theorem hforget_cons {n} (b : HBlock n) (code : HCode n) :
    hforget (b :: code) = b.forgetL ++ hforget code := by
  simp [hforget]

@[simp] theorem hforget_append {n} (a b : HCode n) : hforget (a ++ b) = hforget a ++ hforget b := by
  simp [hforget, List.flatMap_append]





def hblockRec {n} : HBlock n → Nat
  | .blk b => gblockRec b
  | .pair q => q.pairRecords

def hblockProg {n} : (b : HBlock n) → (start : Nat) → Straight n start (start + hblockRec b)
  | .blk b, start => gblockProg b start
  | .pair q, start => q.pairProgram start

def hrecs {n} : HCode n → Nat
  | [] => 0
  | b :: code => hblockRec b + hrecs code

def hprog {n} : (code : HCode n) → (start : Nat) → Straight n start (start + hrecs code)
  | [], _ => .done
  | b :: code, start => castFinish (by simp [hrecs]; omega)
      ((hblockProg b start).append (hprog code (start + hblockRec b)))














def hblockTP {n} : HBlock n → Nat
  | .blk b => gblockTP b
  | .pair q => q.pairTP

def hcodeTP {n} : HCode n → Nat
  | [] => 0
  | b :: code => hblockTP b + hcodeTP code














/-! Moving between a fused pair and its two standard units. -/











end
end ShorECDLP.Entrant.WEXFast

/-! ### The narrow body with fused fast sites -/

namespace ShorECDLP.Entrant.WEXFast.W15G
open Quantum Challenge AndGadget WEXCredit Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup WEXFast
open ShorECDLP.Entrant.Schedule33.Flexible ShorECDLP.Entrant.PathShare
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false




/-! The corner fusion on the narrow row. -/



























attribute [local irreducible] gprog gblockProg hprog hblockProg blockProgP2 clearP WEX.compile Bridge.translate
  ECDSAAdd.Baselines.normalizeProgram ECDSAAdd.toffoliCount ECDSAAdd.measurementCount WEX.codeRecords
  WEX.literalToffolis WEX.normalizeW ccx2 gcodeTP hcodeTP Nat.add Nat.mul



























end
end ShorECDLP.Entrant.WEXFast.W15G
end
