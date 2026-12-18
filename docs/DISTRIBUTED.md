# Distributed quantum circuit budgets

A submission provides a list of nodes, the endpoints of the Bell pairs shared
at startup, and an adaptive circuit. The contract checks four limits on this
one program. It also requires the program to meet a separately fixed output
specification.

| Budget field | Quantity bounded |
| --- | --- |
| `qubitsPerNode` | Largest number of allocated logical qubits on any one node |
| `nodeCount` | Number of provisioned machines, including idle machines |
| `bellPairs` | Number of preshared Φ⁺ pairs, including unused pairs |
| `tGates` | Total logical T and T† cost across all nodes on the most expensive measurement path |

The four limits apply independently. Multiplying the first two gives the
capacity of a fleet of identical nodes. It does not measure elapsed time
or define a ranking.

Each pair occupies one slot on each of two different nodes. Its halves are
ordinary wires once execution starts. There is no instruction to refresh a
pair, send a qubit, or apply a gate across nodes. Measurement results may
control subsequent actions anywhere. The model assumes free classical
communication and counts logical resources only. It gives no latency,
throughput or physical error-correction estimate.

## Read a result

The [two-node example](../ShorECDLP/Challenge/DistributedSmoke.lean) shares
one Φ⁺ pair. The two nodes apply T and T† respectively. Their phases cancel
on the joint state. Lean checks that the output is still Φ⁺ and that this
program fits the following budget.

```lean
import ShorECDLP.Challenge.DistributedSmoke
open ShorECDLP.Distributed ShorECDLP.Distributed.Smoke

#eval opposite.report
-- some { qubitsPerNode := 1, nodeCount := 2, bellPairs := 1, tGates := 2 }
#check opposite_certificate
-- Certificate bell limits opposite
```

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
lake --wfail build ShorECDLP.Challenge.DistributedSmoke
python3 scripts/challenge/gate.py --replay ShorECDLP.Framework.Distributed
python3 scripts/challenge/gate.py --replay ShorECDLP.Challenge.Distributed
python3 scripts/challenge/gate.py --replay ShorECDLP.Challenge.DistributedSmoke
```

This branch adds a general circuit contract. The existing single-machine
judge and submissions are unchanged. The examples certify small circuits.
They provide no resource estimate or success proof for distributed Shor.
