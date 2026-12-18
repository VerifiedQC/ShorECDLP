# Comparing the three published fleets

Under the paper's assumptions, the 13 machines together reserve **272.34
machine-seconds** during the main online computation. One machine takes
about 272.34 seconds to do its 13 windows. The 13 machines each spend about
20.95 seconds on one window in parallel. The two configurations have the
same nominal machine-time and logical-qubit-time for this part of the work.

| Profile | Machines | Logical qubits allocated | Elapsed seconds | Machine-seconds | Logical qubit-seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| Single | 1 | 1,457 | 272.34 | 272.34 | 396,797.28 |
| Shared, quantum network | 13 | 18,941 | 20.95 | 272.34 | 396,797.28 |
| Independent, classical network | 37 | 53,909 | 20.95 | 775.12 | 1,129,346.11 |

## What the time covers

[Section I.2](https://arxiv.org/html/2612.13694v1#S1.SS2) gives an estimated
1,200,000 Toffolis for arithmetic and 196,608 for lookup per window. At
15 μs each, the nominal product is 20,949,120 μs. The first count is rounded.
The [CSV](fleet-window.csv) keeps all digits so the multiplication is reproducible.

[Table 2](https://arxiv.org/pdf/2612.13694v1#page=17) supplies the machine
counts and 1,457 logical qubits per machine for the window computation.
The table above reserves every slot until the last machine finishes. It
excludes advance preparation, network equipment, physical error correction
and final classical processing. [Figure 1(c)](https://arxiv.org/pdf/2612.13694v1#page=4)
describes subsecond classical processing separately. The paper's estimate
of about 21 seconds carries no exact completion guarantee.

The CSV marks the shared fleet's total cross-node Bell pairs and all total
T counts as unknown. Network type alone does not determine Bell-pair use.
A Toffoli count alone does not determine the complete circuit's T count.

## Adding delays

Let W be the nominal elapsed time in the table. Let H be the largest extra
delay on any node after removing overlap with other work. Let R be the
remaining processing time after the entire fleet is released. If all N
machines stay reserved until the last one finishes, the model gives

- elapsed time = W + H + R
- machine-time = N × (W + H)
- logical-qubit-time = 1,457 × N × (W + H).

If the single machine and the shared fleet both incur H seconds of extra
delay, the shared fleet consumes an additional 12 × H machine-seconds
relative to the single machine. Work after release changes only elapsed time.

Run from the repository root with the pinned Lean toolchain.

```sh
bash scripts/fleet-report.sh
bash scripts/fleet-report.sh --extra-us 250000 750000 100000 300000
python3 scripts/test-fleet-report.py
```

The second command supplies lower and upper bounds in microseconds,
first for each node's extra delay, then for processing after release.
These illustrative assumptions give **21.299120 to 21.999120 seconds** for
the shared fleet. See the [example CSV](fleet-delay-example.csv). Replace
these four assumptions with the applicable bounds for a given scenario.

## What Lean checks

[FleetReport.lean](../ShorECDLP/Challenge/FleetReport.lean) uses the same
maximum over node clocks as the [circuit timing model](DISTRIBUTED.md).
`nominal` proves the three products. `projection_bounds` proves that both
endpoints enclose each metric whenever every node's delay and the remaining
processing time lie in their respective intervals. Nodes can incur different
delays. `shared_extra_machineUs` proves the 12 × H comparison.

The report takes window costs as inputs. It has no circuit, success
probability or eligible score. A [circuit correctness proof](DISTRIBUTED.md#arithmetic-correctness)
must refer to the same program whose execution time is computed. None of
the rows supplies that proof for a distributed program.
