# ShorECDLP (Distributed Multi-QPU)

> **Challenge:** see [docs/CHALLENGE.md](docs/CHALLENGE.md) for the verified distributed-circuit challenge (with Eigen Labs) and [docs/DISTRIBUTED.md](docs/DISTRIBUTED.md) for the realistic distributed multi-QPU model. Apache 2.0, see `LICENSE` and `NOTICE`.

A verified, end-to-end resource estimate for Shor's algorithm on the **elliptic-curve
discrete-logarithm problem (ECDLP)** over **secp256k1** — the quantum attack on ECDSA
as used by Bitcoin — extended to a **realistic distributed multi-QPU setting**.

## What this is

The deliverable is a distributed multi-QPU circuit family we *construct* together with
machine-checked theorems about **that exact same circuit**:

- **functional correctness**, end-to-end (for every public point `Q = d • G ≠ 0` on
  secp256k1, the circuit implements the ECDLP period-finding oracle and recovers `d`
  with probability ≥ 99 %);
- **physical QPU locality, interconnect topology, and dedicated communication ports**
  (`NetworkPlaced`: every unitary gate executes locally within a single QPU, and every
  cross-QPU `.epr a b` connects topologically adjacent distinct QPUs under
  `InterconnectTopology` using dedicated per-QPU communication ports `commPorts[i] ⊆ qpus[i]`,
  with LOCC classical feed-forward tracked explicitly); and
- **end-to-end distributed resource bounds**, all proved on the same `DistributedEntry`:
  - **gate counts** (leaderboard-compatible `tModel`, realistic Clifford-free &
    Ross–Selinger rotation-synthesis-aware `realisticTModel`, total primitive gates
    `allGates`, plus derived/optional Toffoli and non-Clifford upper bounds),
  - **quantum & classical cross-QPU communication** (`entanglement` in cross-QPU EPR pairs
    and deduplicated `crossQpuCbits` in cross-QPU classical bits),
  - **hardware layout & port budgets** (`numQpus`, `totalQubits`, `maxQubitsPerQpu`, and
    `maxCommQubitsPerQpu`), and
  - **total measurements** (`measurements`).

The point is the *kind of evidence*, not the size of the number: the counted distributed
circuit is the very circuit proved correct (one and the same program term). That is the
substantive difference from resource estimates that transcribe a formula as an assumption,
or that rely on executable checks rather than machine-checked proof.

## Realistic Distributed Setting (Step 1)

`ShorECDLP.Framework.CostModel`, `ShorECDLP.Framework.Distributed`, and
`ShorECDLP.Challenge.Distributed` enforce a hardware-realistic distributed model while
preserving backwards compatibility with the Yukon #1 `tModel` metric:

1. **Realistic T-cost (`realisticTModel`) alongside `tModel`**:
   - Clifford gates (`X`, `H`, `CX`) and Clifford phase rotations `P _ k _` (`k ≤ 2`: `I, Z, S, S†`) cost **`0`**.
   - `T` / `T†` (`P _ 3 _`) costs **`1`**.
   - Small-angle dyadic rotations `P _ k _` (`k ≥ 4`) cost **`3 * k`** (Ross–Selinger synthesis).
   - Unitary Toffoli `CCX` costs **`7`**.
2. **Physical Interconnect Topology & Dedicated Communication Ports (`InterconnectTopology`, `commPorts`, `NetworkPlaced`)**:
   - Supported topologies: `.allToAll` (optical switch), `.ring`, and `.grid2D rows cols`.
   - Every `.epr a b` must bridge topologically adjacent distinct QPUs using dedicated
     communication ports (`commPorts[i] ⊆ qpus[i]`), enforced with anti-gaming invariants
     (`qpusAllNonempty`, `commPortsAligned`, `commPortsSubset`, `maxQubitsBudget`, `maxCommBudget`).
3. **Cross-QPU Classical Bits (`crossQpuCbits`)**:
   - Counts deduplicated `(recordIdx, dstQpu)` pairs across all `recordGate`s whose measuring QPU
     differs from the target gate QPU (recovering the exact `1 ebit + 2 cbits` law per teleportation).
4. **Named Realistic Hardware Tracks & Hardware Profiles**:
   - **Tracks**: `Track-S` (`trackSmallLimits`: `≤ 100` qubits/QPU, `≤ 8` comm ports/QPU),
     `Track-M` (`trackMediumLimits`: `≤ 200` qubits/QPU, `≤ 8` comm ports/QPU),
     `Track-L` (`trackLargeLimits`: `≤ 500` qubits/QPU, `≤ 16` comm ports/QPU), and
     `Open` (`officialDistributedLimits`: `≤ 1,000,000` qubits/QPU, `≤ 1,000,000` comm ports/QPU).
   - **Hardware profiles**: `ionOpticalProfile` (`wGate=1, wT=10, wEpr=100, wCbit=5`) and
     `superconductingProfile` (`wGate=1, wT=15, wEpr=15, wCbit=2`), scoring each verified
     `DistributedBounds` by `weightedWork` and `spacetimeVolume = totalQubits × weightedWork`.

See [docs/DISTRIBUTED.md](docs/DISTRIBUTED.md) for full formal definitions and semantics.

## Scope of this version

This branch provides two end-to-end formally verified distributed secp256k1 Shor submissions:

### 1. 8-QPU Batched Distributed Yukon #1 (`ShorECDLP.Entrant.Schedule27Distributed`) — Active Entrant (`Track-M`)

Compiles the Yukon #1 secp256k1 ShorECDLP submission (`Schedule27Actual`, `1,355` logical qubits,
`159,375,397` T-model) onto **8 balanced QPUs** on an `.allToAll` optical switch
(`maxQubitsPerQpu = 172`, `maxCommQubitsPerQpu = 2` — formally certified against both
**`Track-M`** (`trackMediumLimits`) and `Open` (`officialDistributedLimits`)) using a formally
verified **Shared-Control Cat-State Batched Distributed Compiler**
(`ShorECDLP/Submission/Entrant/BatchedCompiler.lean`) paired with partition-aware arithmetic EPR
accounting (`ShorECDLP/Submission/Entrant/ArithmeticEpr.lean`) and hub-QPU cross-QPU classical-bit
bounds (`ShorECDLP/Submission/Entrant/CbitsBounds.lean`), cutting inter-QPU entanglement by
**14.2×** vs. 4-QPU unbatched (`9.0B → 635M` EPR pairs; **2.52×** tighter via partition-aware
`progEpr` + batched `clQromLoad`) and tightening `crossQpuCbits` by **49.5×** to **`≤ 1.57B`**
(via `compileBatched_crossQpuCbits_le` + hub-QPU decomposition `2 × 635M + 300M`), with **zero
`tModel` overhead**, **`realisticTModel` within `0.4%` of `tModel`**, and exact Born-mass
preservation (`≥ 99 %`):

- **QPU 0 (`172` qubits, `2` comm ports)**: global control & unary-address hub (`qWire`, `yWire`, `rootWire`, `guardWire`, `bankW 17`, `pathBank15`, `fixPaths`, `fixScratch`, `ybCl0/1`, `r0Prepare` / readout / reset)
- **QPUs 1–4 (`172, 172, 171, 171` qubits, `2` comm ports each)**: 64-bit limb-aligned slices of `pointX` + `pointY` + arithmetic workspace
- **QPUs 5–7 (`171, 171, 171` qubits, `2` comm ports each)**: `hot8`/`hot9` measured-clear target banks & Y-blinding workspace

### 2. 3-QPU Distributed Naive Baseline (`ShorECDLP.Submission.Naive.Distributed.Certificate`) — `Open` Track

The `Submission/Naive` tree provides both the single-QPU Naive construction and the
**3-QPU Distributed Naive secp256k1 baseline** on a `.ring` interconnect (`Open` track):

- **QPU 0 (Oracle Engine)**: 206,624 qubits (`513` comm ports)
- **QPU 1 (A-Register & IQFT-A)**: 258 qubits (`257` comm ports)
- **QPU 2 (B-Register & IQFT-B)**: 258 qubits (`257` comm ports)

### Side-by-Side Comparison (`NaiveDistributed` vs. `Schedule27Distributed`)

| Metric | 3-QPU Naive Ring (`NaiveDistributed`) | **8-QPU Batched Yukon #1 (`Schedule27Distributed`)** |
|---|---:|---:|
| `topology` | `.ring` | **`.allToAll`** (optical switch) |
| `qualified_track` | `Open` | **`Track-M`** (also certified for `Open`) |
| `numQpus` | 3 | **8** |
| `totalQubits` | 207,140 | **1,371** (`1,355` data + `16` comm) |
| `maxQubitsPerQpu` | 206,624 | **172** (`172, 172, 172, 171×5`) |
| `maxCommQubitsPerQpu` | 513 | **2** |
| `tModel` | 8,918,039,383,771,648 | **159,375,397** (exact Yukon #1 record) |
| `realisticTModel` | 8,918,039,823,181,944 | **≤ 160,000,000** (within `0.4%` of `tModel`) |
| `allGates` | 3,620,864,829,683,712 | **≤ 1,004,000,000,000** |
| `entanglement` (EPR pairs) | 26,624 | **≤ 635,000,000** |
| `crossQpuCbits` | 53,248 (`2 × 26,624`) | **≤ 1,570,000,000** |
| `measurements` | 5,452,200 | **≤ 9,170,000,000** |
| `ionOptical` `weightedWork` | 92,801,263,064,431,792 (`9.280×10¹⁶`) | **1,076,950,000,000** (`1.077×10¹²`) |
| `ionOptical` `spacetimeVolume` | 19,222,853,631,166,401,394,880 (`1.922×10²²`) | **1,476,498,450,000,000** (`1.476×10¹⁵`) |
| `superconducting` `weightedWork` | 137,391,462,177,918,728 (`1.374×10¹⁷`) | **1,019,065,000,000** (`1.019×10¹²`) |
| `superconducting` `spacetimeVolume` | 28,459,267,475,534,085,317,920 (`2.846×10²²`) | **1,397,138,115,000,000** (`1.397×10¹⁵`) |
| Recovery probability | ≥ 99% | **≥ 99%** |

Historical Yukon #1 scaling (single-QPU → 4-QPU unbatched → 8-QPU batched):

| Configuration | `numQpus` | Total Qubits | `maxQubitsPerQpu` | `tModel` | `entanglement` (EPR) | `allGates` | `measurements` |
|---|---:|---:|---:|---:|---:|---:|---:|
| Yukon #1 Single-QPU | 1 | 1,355 | 1,355 | 159,375,397 | 0 | ≤ 1,000B | 7.9B |
| 4-QPU Unbatched (`a640371`) | 4 | 1,363 | 341 | 159,375,397 | 9,000,000,000 | 1,054B | 25.9B |
| **8-QPU Batched (`Track-M`, Active)** | **8** | **1,371** | **172** | **159,375,397** | **≤ 635,000,000** | **≤ 1,004B** | **≤ 9.17B** |

The Naive baseline is intentionally the **simplest, un-optimized** distributed construction — a
starting point using generic modular reduction, Fermat inversion, un-windowed double-and-add,
and Clifford-only quantum teleportation between register QPUs and the oracle engine. Each
alternative implementation lives in an isolated submission tree over the same shared
mathematical problem and generic framework. `Submission/2607_13816` is reserved for the
space-efficient construction from arXiv:2607.13816v2. See `ShorECDLP/Framework/CostModel.lean`
and [docs/DISTRIBUTED.md](docs/DISTRIBUTED.md) for how to read resource bounds.

## Build & Fast Partition Iteration

```bash
lake exe cache get   # fetch the pinned Mathlib cache
lake build
```

For iterating on new multi-QPU partitions or compiler passes without touching the frozen core
secp256k1 Shor proofs:

1. **Sub-millisecond proxy evaluation** (`~0.7 ms` per partition, exact match with Lean's
   `ArithmeticEpr` model):
   ```bash
   python3 scripts/distributed/proxy_eval.py --preset owner8 --verify
   ```
2. **Edit only the thin 201-line partition entry** (`ShorECDLP/Submission/Entrant/Schedule27Distributed.lean`),
   passing any hub-QPU `DistTopology` into the one-call generic certificate constructor
   `Schedule27BatchedEpr.schedule27_certificate_of_hub`.
3. **Incremental Lean rebuild (`~25 s` wall) & judge check**:
   ```bash
   lake build ShorECDLP.Submission.Entrant.Schedule27Distributed ShorECDLP.Submission.Entrant.Main
   lake env lean --run scripts/challenge/judge.lean
   ```

Toolchain: `leanprover/lean4:v4.28.0`; Mathlib pinned to the same revision as
[VerifiedQC/ForShor](https://github.com/VerifiedQC/ForShor).

## Documentation

- [Realistic distributed multi-QPU model, tracks, profiles, and verified submissions](docs/DISTRIBUTED.md)
- [Distributed verified-circuit challenge specification](docs/CHALLENGE.md)
- [Implementation plan and proof status](docs/PLAN.md)
- [Verified reversible arithmetic: a bottom-up textbook](docs/ARITHMETIC.md)
- [Arithmetic module and API guide](ShorECDLP/Submission/Naive/Arithmetic/README.md)
- [Pinned paper generator, schedules, vectors, and quarantined claims](ShorECDLP/Submission/2607_13816/REFERENCE.md)

## Status

Both the 8-QPU Batched Yukon #1 entrant (`Track-M` + `Open`) and the 3-QPU Distributed Naive
baseline (`Open`) are formally verified end-to-end for correctness, success probability, gate
counts (`tModel`, `realisticTModel`, `allGates`), cross-QPU quantum and classical communication
(`entanglement`, `crossQpuCbits`), interconnect topology & dedicated communication ports
(`NetworkPlaced`, `maxCommQubitsPerQpu`), and per-QPU qubit capacity for the exact same program
term. The independent arXiv:2607.13816v2 implementation has its source split, coherent adaptive
semantics, and measurement-uncomputation canary implemented; the remaining construction
phases are tracked in [the implementation plan](docs/PLAN.md).
