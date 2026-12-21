# Challenge: a verified distributed quantum circuit for ECDLP on secp256k1

Tracker: #462. Licensed under Apache 2.0 (see `LICENSE`, `NOTICE`).
For the full multi-QPU execution, placement, EPR-generation, and teleportation model, see [docs/DISTRIBUTED.md](DISTRIBUTED.md).

## Task

Give a distributed multi-QPU quantum circuit that, for every public point `Q = d • G ≠ 0` on secp256k1,
recovers `d` with probability at least 99 % from the all-zero state. The circuit, its QPU placement,
its resource bounds, and its correctness proof are checked by Lean 4; the protected judge extracts
and prints the kernel-verified metrics.

## What you submit

Edit only `ShorECDLP/Submission/Entrant/`. In namespace `ShorECDLP.Entrant` define:

| Name | Type |
|---|---|
| `entry` | `ShorECDLP.Challenge.DistributedEntry` |
| `layout` | `ShorECDLP.Challenge.DecodeLayout` |
| `bounds` | `ShorECDLP.Challenge.DistributedBounds` |
| `certificate` | `ShorECDLP.Challenge.DistributedCertificate officialDistributedLimits layout entry bounds` |

The shipped `Entrant/Main.lean` wraps the 3-QPU Distributed Naive baseline (`ShorECDLP.Submission.Naive.Distributed.Certificate`) and is a complete working example.

A submission is **data that does not depend on `Q`**:

1. **QPU layout** (`qpus : QpuLayout`): a disjoint partition of global logical wires across QPU nodes.
   Determines `numQpus` and `maxQubitsPerQpu`.
2. **Coefficient table** `[(a₀, b₀), …]`. The judge computes `Pᵢ = aᵢ • G + bᵢ • Q` and exposes
   the fields `x`, `y`, `infinity`, `−x`, `−y`, `3x` (mod p).
3. **Distributed straight-line program** (`DistributedStraight`) over single-QPU local gates
   (`X`, `H`, `CX`, `CCX`, `P(dir, k)`), X-basis measure-and-reset (`measure`), and reusable
   mid-circuit EPR pair generation (`epr a b`, modeled as Z-basis reset on `a, b` followed by `H; CX`).
   - Every quantum gate must act strictly within a **single QPU**; cross-QPU multi-qubit gates are rejected.
   - A local gate may be optional only by being switched by one bit of one constant field (`whenBit`)
     or by one earlier measurement bit from any QPU (`recordGate`, modeling LOCC classical feed-forward).
   - No branching, jumps, or program generation.
4. **Decoder layout** (`DecodeLayout`): fixed record positions plus a protected decoder kind and parameters.
   The judge parses the record, generates candidates with its own algorithm, and accepts the first
   `c` with `c • G = Q`.
   - `wrappedShift`: at most `2·(n / 2^rightBits + 2)` candidates per trial (2607.13816 baseline).
   - `nearestPair`: rounds both samples to nearest numerators; at most 1 candidate per trial (Naive).
5. **A Lean proof** of the protected `DistributedCertificate`: organizer limits, well-formedness,
   local QPU placement, all six distributed resource bounds for every `Q`, and success ≥ 99 %
   through the protected `verifiedCandidate`.

You cannot supply any function of `Q`, of constant values, or of the measurement record: in Lean
such a function could compute `d` classically at no counted cost.

## Organizer limits (`officialDistributedLimits : DistributedLimits`, protected)

| Limit | Field | Value |
|---|---|---:|
| Candidate checks (whole program) | `candidateChecks` | `56·(2^49+2)` ≈ 2^55 (`budget55`) |
| Gate slots (including untriggered optional slots) | `gateSlots` | 4,000,000,000,000,000 (4·10^15, provisional) |
| Measurements | `measurements` | 47,471,340,504 (provisional) |
| Coefficient rows | `coefficientRows` | 983,040 |
| Cross-QPU EPR pairs | `entanglement` | 4,000,000,000,000,000 (4·10^15, provisional) |
| Number of QPUs | `maxQpus` | 1,000,000 |

## Metrics

All metrics are recorded from the same instantiated distributed circuit via `distributedResources`.
The judge prints the declared, proved `DistributedBounds` of the whole program (all repetitions summed),
worst case over measurement outcomes and over `Q`.

| Metric (`DistributedBounds` field) | Judge JSON Key | Notes |
|---|---|---|
| T-model count (`tModel`) | `score_tModel` | `CCX` = 7, every `P` = 1 (including k = 1, 2: write Z as H·X·H) |
| All primitive gates (`allGates`) | `allGates` | Total executed local primitive gates across all QPUs |
| Quantum entanglement (`entanglement`) | `entanglement` | Cross-QPU EPR pairs generated via `.epr` |
| Number of QPUs (`numQpus`) | `numQpus` | Total QPU nodes in `qpus` |
| Max qubits per QPU (`maxQubitsPerQpu`) | `maxQubitsPerQpu` | Maximum logical qubits hosted on any single QPU |
| Measurements (`measurements`) | `measurements` | Total measurement records written across all rounds |
| Toffoli & non-Clifford upper bounds | `toffoli_derived_upper_bound`, `nonClifford_derived_upper_bound` | Derived via `DistributedCertificate.extend` directly from `DistributedBounds` (`tModel / 7` and `allGates`), or tighter via `DistributedExtendedCertificate` |
| Organizer limits | `gateSlots_limit`, `entanglement_limit`, `maxQpus_limit`, `coefficientRows_limit`, `candidateChecks_limit` | Protected limits from `officialDistributedLimits` |

Cost-model limits: each rotation costs 1 regardless of angle; rotation synthesis, photonic link noise,
and distillation overhead are not modelled. Scores are formal results in this abstract distributed
cost model, not hardware estimates.

## Rules

- Locked: everything outside `ShorECDLP/Submission/Entrant/` (toolchain, lakefile, manifest,
  `scripts/`, Framework, Math, Challenge, Judge, baselines).
- The submitted certificate and its data may depend only on `propext`,
  `Classical.choice`, and `Quot.sound`. `sorry`, new axioms, and `debug.skipKernelTC` are rejected;
  entrant compiled modules are replayed against trusted dependencies by the kernel (`leanchecker`).
- The trusted judge constructs the required acceptance expression (`DistributedCertificate` and,
  when present, `DistributedExtendedCertificate`) directly as kernel `Expr`s and checks their types
  with the kernel. It never elaborates acceptance syntax after importing entrant macros. Metrics are
  kernel-reduced; `#eval` and `@[implemented_by]` native replacements are not used.

## Baselines

| Submission | QPUs | Max Qubits / QPU | T-model | All Gates | Entanglement (EPR) | Measurements | Status |
|---|---:|---:|---:|---:|---:|---:|---|
| 3-QPU Distributed Naive | 3 | 206,624 | 8,918,039,383,771,648 | 3,620,864,829,683,712 | 26,624 | 5,452,200 | certified through the distributed judge |
| Single-QPU Naive (legacy reference) | 1 | 206,624 | 8,918,039,383,771,648 | 3,620,864,829,523,968 | 0 | 5,385,536 | single-QPU reference baseline |
| arXiv:2607.13816 streaming | 1 | ≤ 854 (paper claim) | — | — | 0 | ≤ 47,471,340,504 | migration in progress |

In the 3-QPU Distributed Naive baseline, QPU 0 hosts the Oracle Engine (206,624 qubits),
QPU 1 hosts the A-Register & IQFT-A (258 qubits), and QPU 2 hosts the B-Register & IQFT-B (258 qubits).
See [docs/DISTRIBUTED.md](DISTRIBUTED.md) for the per-round teleportation and measurement breakdown.

## Running the judge

```sh
CANDIDATE=/worker/source TRUSTED_REPO=/trusted/repository TRUSTED_TREE=<full tree hash> \
  CANDIDATE_BUILDER=/runner/isolated-build \
  /trusted/repository/scripts/benchmark.sh
```

### Source boundary

It checks the editable boundary (`docs/CHALLENGE_EDITABLE_BOUNDARY.md`) before any build cache is
restored. The evaluator-owned `CANDIDATE_BUILDER` adapter receives the candidate root,
trusted root, and protected verification-script path as separate arguments. It must restore
trusted dependencies, run verification with `SHORECDLP_ROOT` set to the candidate, and terminate
all worker processes before returning a frozen build output. The trusted repository must be
read-only to that worker. The adapter is deployment-specific and is not provided by this repo;
this script alone is not a sandbox.

### Build-artifact boundary

The controller copies trusted dependency artifacts and replaces only the Entrant subtree from
the stopped worker. It rejects symlinks in worker artifact paths. It then independently replays
that snapshot, imports declarations without loading entrant extensions, performs the kernel
acceptance check, and reports JSON metrics. Candidate-produced protected artifacts are ignored.
The trusted dependency artifacts must be built and validated from the pinned `TRUSTED_TREE`
and pinned toolchain before serving submissions; an arbitrary pre-existing build cache is not
a trusted dependency set. The controller's environment, toolchain, trusted artifacts, and snapshot must remain inaccessible
to candidate processes throughout this phase.

For the shipped, trusted example only, after building the root library:

```sh
lake env lean --run scripts/challenge/judge.lean
```

`lake build ShorECDLP.Judge.Main` alone does **not** admit a submission; that module contains
only protected predicates. The standalone controller performs admission.

Optional tighter diagnostics use `ShorECDLP.Entrant.extendedBounds : ExtendedBounds` and
`extendedCertificate : DistributedExtendedCertificate officialDistributedLimits layout entry bounds extendedBounds`.
Both must be present and pass the same syntax-free kernel type and axiom checks. Otherwise
`DistributedCertificate.extend` derives Toffoli ≤ T-model/7 and non-Clifford ≤ `bounds.allGates`
directly from the proved `DistributedBounds`. JSON names
explicitly distinguish these derived upper bounds and organizer limits from exact counts.

Runtime prerequisite: use Python **3.10 or newer** for the runner scripts (place it on `PATH` as `python3`), and the Lean/Lake version pinned by `lean-toolchain`.
