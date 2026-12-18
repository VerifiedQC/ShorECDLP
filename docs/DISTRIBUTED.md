# Distributed quantum circuit time and budgets

**Rank by the smallest worst-case completion time D.** The evaluator fixes
a hardware profile, an output specification, and four independent limits.
A submission provides nodes, initial Bell pairs, an adaptive circuit,
and proofs of the output specification and all four limits. Lean computes
D from the same circuit. One second equals 1,000,000 microseconds.

| Budget field | Quantity bounded |
| --- | --- |
| `qubitsPerNode` | Largest number of allocated logical qubits on any one node |
| `nodeCount` | Number of provisioned machines, including idle machines |
| `bellPairs` | Number of preshared Φ⁺ pairs, including unused pairs |
| `tGates` | Total logical T and T† cost across all nodes on the most expensive measurement path |

Multiplying the first two fields gives the capacity of a fleet of identical
nodes. Programs with the same four costs may have different completion times.

Each pair occupies one slot on each of two different nodes. Its halves are
ordinary wires once execution starts. There is no instruction to refresh a
pair, send a qubit, or apply a gate across nodes. Measurement results may
control subsequent actions anywhere. This model counts logical resources.
Classical communication incurs a latency set by the hardware profile.

## How the clocks work

[DistributedTiming.lean](../ShorECDLP/Challenge/DistributedTiming.lean)
defines a clock for each node. All start at zero with the Bell pairs already
shared. One node runs gates in program order on one serial gate engine.
Different nodes can work concurrently. Splitting a list into adjacent
unitary blocks preserves elapsed time by `elapsed_append`.

1. Add each gate's duration to its own node's clock.
2. For a measurement on node A, add the measurement and reset duration to
   A's clock. Call this time m. A may use the result immediately.
3. Broadcast the bit to all other nodes with latency L. Each remote clock
   becomes `max(local clock, m + L)`. This allows previously issued work to
   overlap the broadcast. Every continuation waits for that bit.
4. At a leaf, take the largest node clock. This includes delivery of the
   final bit to every node. At a measurement, take the larger completion
   time of the two continuations. The resulting D bounds every output
   history by `Program.historyUs_le`.

The profile specifies integer microseconds for a Clifford gate, T or T†,
CCX, measurement with reset, and a broadcast. CCX has a separate duration
even though it costs seven T gates. The model assumes simultaneous broadcast
to all peers without contention. The clock covers the circuit and broadcasts.
It excludes preparation of the initial pairs and external postprocessing.

For example, take illustrative durations of 2, 7, 11, 3 and 6 μs respectively.
Two T gates on distinct nodes finish in **7 μs**. Place both on one node and
they take **14 μs**. The [regression examples](../ShorECDLP/Challenge/DistributedTimingSmoke.lean)
give both circuits the same costs (2, 2, 0, 2). If a measurement starts at
zero on one node, its bit reaches the other at 3 + 6 = 9 μs. A dependent
Hadamard after a local T finishes at max(7, 9) + 2 = **11 μs**.

## Read a result

The [two-node example](../ShorECDLP/Challenge/DistributedSmoke.lean) shares
one Φ⁺ pair. The two nodes apply T and T† respectively. Their phases cancel
on the joint state. Lean checks that the output is still Φ⁺ and that this
program fits the following budget.

```lean
import ShorECDLP.Challenge.DistributedTimingSmoke
open ShorECDLP.Distributed ShorECDLP.Distributed.Smoke

#eval opposite.report
-- some { qubitsPerNode := 1, nodeCount := 2, bellPairs := 1, tGates := 2 }
#eval opposite.score? exampleTiming limits
-- some 7
#check opposite_ranked
-- Ranked bell exampleTiming limits opposite 7
```

`Program.score?` returns a time only when the layout, gates and budgets
pass. `Ranked spec hw cap p us` additionally checks the output proof and
binds `us` to the computed time. The evaluator compares only certified scores.

The two gates count as two even if they run simultaneously. The separate
three-node example uses allocations `[1, 3, 1]` and two pairs. Its measurement
branches cost 8 and 2. The report gives 8 T gates and a maximum of 3 qubits
per node. A cap of 2 qubits per node fails even though six slots in total
would exceed the five requested.

## Model and contract

- [Framework/Distributed.lean](../ShorECDLP/Framework/Distributed.lean)
  assigns every wire to a unique node. The model initializes all wires at
  zero and applies H and CX to each disjoint supply edge to define Φ⁺. The
  existing `AdaptiveCircuit` semantics then runs the local operations and
  X-basis measurement/reset branches. The output records each measurement
  history and its unnormalized state. The squared norms sum to one.
- [Challenge/Distributed.lean](../ShorECDLP/Challenge/Distributed.lean)
  defines `Program.report`, `Program.Fits` and `Certificate spec cap p`.
  An illegal layout or circuit gives `none`. A legal program gives its
  computed resource tuple. `Fits` checks legality and all four caps.
  `Certificate` additionally requires a proof of `spec p.output`.
  The evaluator fixes the specification and caps before considering a
  submission. A budget check alone establishes no functional result.

The logical gate convention charges 7 for CCX, 1 for T or T†, and 0 for
Clifford gates, measurement and reset. This is a fixed pricing convention.
For dyadic P gates, exponents 0 through 2 are Clifford, and exponent 3 is
T or T†. Higher exponents require explicit synthesis into supported gates.
The single-machine framework's original phase costs remain unchanged.

The T bound includes every branch in the syntax tree, even if its Born
probability is zero. `Program.Fits.history` bounds each output record.
`Program.Legal.qubits_le`, `Program.Legal.pairSlots` and
`Program.Fits.slots` connect the wire count and Bell endpoints to the
allocated capacity. Slots stay allocated after a reset and may be reused
under the same label.

## Verification

```sh
lake --wfail build ShorECDLP.Challenge.DistributedTimingSmoke
python3 scripts/challenge/gate.py --replay ShorECDLP.Framework.Distributed
python3 scripts/challenge/gate.py --replay ShorECDLP.Challenge.Distributed
python3 scripts/challenge/gate.py --replay ShorECDLP.Challenge.DistributedSmoke
python3 scripts/challenge/gate.py --replay ShorECDLP.Challenge.DistributedTiming
python3 scripts/challenge/gate.py --replay ShorECDLP.Challenge.DistributedTimingSmoke
```

This branch adds a general circuit contract. The existing single-machine
judge and submissions are unchanged. The examples certify small circuits.
They provide no resource estimate or success proof for distributed Shor.
