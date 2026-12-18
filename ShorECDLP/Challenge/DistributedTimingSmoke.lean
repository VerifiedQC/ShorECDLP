import ShorECDLP.Challenge.DistributedTiming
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

end ShorECDLP.Distributed.Smoke
