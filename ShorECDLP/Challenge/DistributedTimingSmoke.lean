import ShorECDLP.Challenge.DistributedArithmetic
import ShorECDLP.Challenge.FleetReport
import ShorECDLP.Challenge.DistributedSmoke

namespace ShorECDLP.Distributed.Smoke
open Quantum

def exampleTiming : Timing where
  cliffordUs := 2
  tUs := 7
  ccxUs := 11
  measureResetUs := 3
  broadcastUs := 6

-- Adjacent blocks impose no barrier. Moving wire 1 changes only the schedule.
private def split : Program where
  nodes := [[0], [1, 2]]
  pairs := []
  body := .unitary [.P .forward 3 0] (.unitary [.P .inverse 3 1] .done)

private def colocated : Program := { split with nodes := [[0, 1], [2]] }

example : split.resources = colocated.resources := by decide
example : split.score? exampleTiming ⟨2, 2, 0, 2⟩ = some 7 := by decide
example : colocated.score? exampleTiming ⟨2, 2, 0, 2⟩ = some 14 := by decide

-- The bit arrives at 9. The receiver's T finishes at 7 (or 12), then H costs 2.
private def overlap : Program where
  nodes := [[0], [1]]
  pairs := []
  body := .unitary [.P .forward 3 1] (.xMeasureReset 0 .done (.unitary [.H 1] .done))

example : overlap.timeUs exampleTiming = 11 := by decide
example : overlap.timeUs { exampleTiming with tUs := 12 } = 14 := by decide

-- Terminal bits reach every peer. The owner can start its own T at 3.
example : (Program.mk ([[0], [1]]) ([]) (.xMeasureReset 0 .done .done)).timeUs exampleTiming = 9 := by decide
example : (Program.mk ([[0], [1]]) ([]) (.xMeasureReset 0
    (.unitary [.P .forward 3 0] .done) .done)).timeUs exampleTiming = 10 := by decide

-- One node pays five Clifford durations and a measurement, with no broadcast delay.
example : (Program.mk ([[0, 1]]) ([]) (.unitary
    [.X 0, .H 1, .CX 0 1, .P .forward 1 0, .P .inverse 2 1]
    (.xMeasureReset 1 .done .done))).timeUs exampleTiming = 13 := by decide

theorem opposite_ranked : Ranked bell exampleTiming limits opposite 7 :=
  ⟨opposite_certificate, by decide⟩

example : opposite.score? exampleTiming limits = some 7 := by decide
example : opposite.score? exampleTiming { limits with tGates := 1 } = none := by decide
example : ({ opposite with body := .unitary [.CX 0 1] .done } : Program).score? exampleTiming limits =
    none := by decide

-- The CCX branch finishes at 20. With slower Cliffords the other branch wins at 21.
example : feedForward.score? exampleTiming ⟨3, 3, 2, 8⟩ = some 20 := by decide
example : feedForward.timeUs { exampleTiming with cliffordUs := 6 } = 21 := by decide

-- The supplied pair alone already satisfies the fixed-state Bell specification.
def idleBell : Program := { opposite with body := .unitary [] .done }

theorem idleBell_ranked : Ranked bell exampleTiming limits idleBell 0 := by
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  change [(([] : List Bool), Quantum.run (prepare [(0, 1)]) (ket zeroBasisState))] = _
  rw [prepare_pair zeroBasisState 0 1 (by decide) rfl rfl]

-- Addition in ℤ/2ℤ on wires 0 and 1 leaves every other wire untouched.
def allInputs (_ : BasisState) : Prop := True

def addBit (s : BasisState) : BasisState := s[1 ↦ Bool.xor (s 1) (s 0)]

def bitAdder : Program where
  nodes := [[0, 1]]
  pairs := []
  body := .unitary [.CX 0 1] .done

theorem bitAdder_correct : Implements bitAdder allInputs addBit := by
  refine ⟨⟨zeroBasisState, trivial⟩, ?_⟩
  intro s _
  change [(([] : List Bool), applyGate (.CX 0 1) (ket s))] = _
  rw [applyGate_CX_ket]
  rfl

def idleAdder : Program := { bitAdder with body := .unitary [] .done }

theorem idleAdder_incorrect : ¬ Implements idleAdder allInputs addBit := by
  intro h
  let x := zeroBasisState[0 ↦ true]
  have hstate : ket x = ket (addBit x) := congrArg Prod.snd (List.cons.inj (h.basis x trivial)).1
  have hne : x ≠ addBit x := by
    intro heq
    have : false = true := congrFun heq 1
    contradiction
  have hamp := congrArg (fun ψ : State => ψ x) hstate
  simp [ket_ne hne.symm] at hamp

theorem same_zero_output : bitAdder.output = idleAdder.output := by
  change [(([] : List Bool), applyGate (.CX 0 1) (ket zeroBasisState))] =
    [(([] : List Bool), ket zeroBasisState)]
  rw [applyGate_CX_ket]
  have hz : zeroBasisState[1 ↦ Bool.xor (zeroBasisState 1) (zeroBasisState 0)] =
      zeroBasisState := by
    funext i
    by_cases hi : i = 1
    · subst i; rfl
    · exact upd_other _ _ _ hi
  rw [hz]

def adderLimits : Budget := ⟨2, 1, 0, 0⟩

theorem bitAdder_ranked : RankedOperation allInputs addBit exampleTiming adderLimits bitAdder 2 :=
  ⟨rfl, bitAdder_correct, by decide⟩

example : idleAdder.score? exampleTiming adderLimits = some 0 := by decide

theorem idleAdder_not_ranked (us : Nat) :
    ¬ RankedOperation allInputs addBit exampleTiming adderLimits idleAdder us :=
  fun h => idleAdder_incorrect h.correct

-- An estimate, a different program's proof or a different time cannot fill this goal.
example : RankedOperation allInputs addBit exampleTiming adderLimits bitAdder 2 := by
  fail_if_success exact FleetReport.nominal .shared
  fail_if_success exact idleBell_ranked
  fail_if_success exact bitAdder_ranked.atZero trivial
  exact bitAdder_ranked

example : ¬ RankedOperation allInputs addBit exampleTiming adderLimits bitAdder 0 := by
  intro h
  have bad := h.score
  exact (by decide : bitAdder.score? exampleTiming adderLimits ≠ some 0) bad

def bitValue (w : Wire) (s : BasisState) : Fin 2 := if s w then 1 else 0

theorem addBit_group (s : BasisState) :
    bitValue 1 (addBit s) = bitValue 1 s + bitValue 0 s := by
  simp only [bitValue, addBit, upd_same]
  cases s 1 <;> cases s 0 <;> decide

/-- Any accepted implementation of this operation needs at least 2 μs under
the example profile, including programs using other layouts or budgets. -/
theorem bitAdder_lower_bound {p : Program} {us : Nat} {cap : Budget}
    (h : RankedOperation allInputs addBit exampleTiming cap p us) : 2 ≤ us := by
  apply h.addition_minGate_le (bitValue 1) (bitValue 0)
  · exact ⟨zeroBasisState[0 ↦ true], trivial, by change (1 : Fin 2) ≠ 0; decide⟩
  · exact fun s _ => addBit_group s

/-- The example attains the bound even when competitors can use any budget. -/
theorem bitAdder_optimal : IsLeast {us : Nat | ∃ (p : Program) (cap : Budget),
    RankedOperation allInputs addBit exampleTiming cap p us} 2 := by
  refine ⟨⟨bitAdder, adderLimits, bitAdder_ranked⟩, ?_⟩
  rintro _ ⟨_, _, h⟩
  exact bitAdder_lower_bound h

-- The witness must lie in the evaluator's domain.
example : RankedOperation (fun s => s 0 = false) addBit exampleTiming adderLimits idleAdder 0 := by
  refine ⟨rfl, ⟨⟨zeroBasisState, rfl⟩, ?_⟩, by decide⟩
  intro s hs
  have heq : addBit s = s := by
    funext i
    by_cases hi : i = 1
    · subst i; simp [addBit, hs]
    · exact upd_other _ _ _ hi
  rw [heq]
  rfl

-- With a free Clifford, even the correct adder can finish at zero.
example : RankedOperation allInputs addBit { exampleTiming with cliffordUs := 0 }
    adderLimits bitAdder 0 := ⟨rfl, bitAdder_correct, by decide⟩

end ShorECDLP.Distributed.Smoke
