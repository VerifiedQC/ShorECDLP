# Distributed Shor ECDLP Model

This document specifies the realistic distributed multi-QPU execution, network placement, entanglement, classical communication, hardware track, and cost-profile model implemented in `ShorECDLP.Framework.CostModel`, `ShorECDLP.Framework.Distributed`, and `ShorECDLP.Challenge.Distributed`, and demonstrated by both the 3-QPU Naive ring baseline (`ShorECDLP.Submission.Naive.Distributed.Certificate`) and the 8-QPU Batched Yukon #1 entrant (`ShorECDLP.Entrant.Schedule27Distributed`).

## 1. Motivation

Scalable quantum architectures distribute computation across multiple networked Quantum Processing Units (QPUs) linked by photonic or cryogenic interconnects that generate shared Bell/EPR pairs on dedicated communication ports and exchange classical measurement outcomes (LOCC — Local Operations and Classical Communication).

In this repository, a single Lean program term `e : DistributedEntry` is simultaneously proved to satisfy:

1. **Functional correctness**: for every public point `Q = d • G ≠ 0` on secp256k1, executing `e` from the all-zero state and decoding its measurement history through the protected `verifiedCandidate` recovers `d` with probability at least 99 %.
2. **Physical QPU locality, interconnect topology, and dedicated communication ports (`NetworkPlaced`)**: every quantum gate acts strictly on wires residing on a single QPU; every `.epr a b` bridges two **topologically adjacent distinct QPUs** under `e.topology` using their **dedicated per-QPU communication ports** (`commPorts[i] ⊆ qpus[i]`).
3. **End-to-end distributed resource bounds**: both leaderboard-compatible `tModel` and realistic rotation-synthesis-aware `realisticTModel`, total primitive gates (`allGates`, plus derived/optional `toffoli` and `nonClifford`), cross-QPU EPR pairs (`entanglement`), deduplicated cross-QPU classical bits (`crossQpuCbits`), QPU count (`numQpus`), total physical qubits (`totalQubits`), per-QPU qubit capacity (`maxQubitsPerQpu`), per-QPU communication port budget (`maxCommQubitsPerQpu`), and total measurements (`measurements`) are proved for the **same** instantiated circuit.

---

## 2. QPU Layout, Interconnect Topology, and Communication Ports

### QPU Layout (`QpuLayout`)

A distributed partition is declared by `qpus : QpuLayout` (`List (List Wire)`), assigning a list of physical wire labels to each QPU:

- `qpus[i]` lists the logical wires owned by QPU `i`.
- Three derived layout metrics come directly from `qpus`:
  - `numQpus = qpus.length`: total number of QPU nodes.
  - `totalQubits = qpus.flatten.length`: total allocated physical qubits across all QPUs.
  - `maxQubitsPerQpu = peakQubits qpus`: maximum number of physical qubits hosted on any single QPU.

### Physical Interconnect Topology (`InterconnectTopology`)

Cross-QPU entanglement generation is constrained by an explicit first-order physical interconnect graph (`ShorECDLP.Distributed.InterconnectTopology`):

| Constructor | Physical Model | Adjacency Rule (`topo.adjacent n i j`) |
|---|---|---|
| `.allToAll` | Reconfigurable optical switch | `i ≠ j` |
| `.ring` | Nearest-neighbor ring interconnect | `0 < n ∧ i ≠ j ∧ ((i + 1) % n = j ∨ (j + 1) % n = i)` |
| `.grid2D rows cols` | Nearest-neighbor 2D mesh (row-major) | `rows * cols = n ∧ 0 < cols ∧ i ≠ j` and Manhattan distance `1` in `(i / cols, i % cols)` |

`InterconnectTopology.adjacent_ne` and `InterconnectTopology.adjacent_symm` guarantee that adjacency is irreflexive (no self-EPR) and symmetric.

### Dedicated Communication Ports (`commPorts`) and `NetworkPlaced`

Each QPU `i` declares a dedicated subset of communication port wires `commPorts[i] ⊆ qpus[i]`, with `maxCommQubitsPerQpu = peakQubits commPorts`. Under `NetworkPlaced qpus topo commPorts`:

- Every unitary gate acts strictly within a single QPU `ws ∈ qpus`.
- Every `.measure w` targets a wire `w ∈ qpus.flatten`.
- Every `.epr a b` connects wires `a ∈ commPorts[i]` and `b ∈ commPorts[j]` on two **topologically adjacent distinct QPUs** (`topo.adjacent qpus.length i j = true`).

### Anti-Gaming Certificate Invariants

`DistributedCertificate` enforces the following structural invariants on every accepted entry so submissions cannot inflate QPU counts with dummy nodes, reuse arbitrary compute qubits as undeclared optical ports, or exceed hardware track budgets:

| Certificate Field | Enforced Invariant |
|---|---|
| `qpusNonempty` | `e.qpus ≠ []` (at least one QPU) |
| `qpusAllNonempty` | `∀ ws ∈ e.qpus, ws ≠ []` (no empty dummy QPU nodes) |
| `qpusDisjoint` | `e.qpus.flatten.Nodup` (pairwise disjoint wire ownership, no duplicate wires) |
| `commPortsAligned` | `e.commPorts.length = e.qpus.length` (one port list per QPU) |
| `commPortsSubset` | `∀ i, e.commPorts[i] ⊆ e.qpus[i]` (communication ports are real qubits counted in QPU capacity) |
| `maxQubitsBudget` | `peakQubits e.qpus ≤ limits.maxQubitsPerQpu` |
| `maxCommBudget` | `peakQubits e.commPorts ≤ limits.maxCommQubitsPerQpu` |
| `placed` | `e.program.NetworkPlaced e.qpus e.topology e.commPorts` |

---

## 3. Distributed Program Syntax, Semantics & Classical Communication

A submission provides a closed, `Q`-independent `DistributedEntry`:

| Field | Type | Role |
|---|---|---|
| `qpus` | `QpuLayout` | Partition of wires across QPUs |
| `topology` | `InterconnectTopology` | Physical interconnect graph (`.allToAll`, `.ring`, or `.grid2D rows cols`) |
| `commPorts` | `QpuLayout` | Dedicated per-QPU communication port wires (`commPorts[i] ⊆ qpus[i]`) |
| `coefficients` | `List PointCoeff` | Fixed table `[(a₀, b₀), …]`; the judge evaluates `Pᵢ = aᵢ • G + bᵢ • Q` |
| `finalCursor` | `Nat` | Static total number of measurements across every path |
| `program` | `DistributedStraight coefficients.length 0 finalCursor` | First-order straight-line distributed program |

`DistributedStraight` has five constructors:

| Constructor | Semantics & Placement Rule |
|---|---|
| `.done` | Terminate execution (`cursor` unchanged). |
| `.gate g next` | Apply a fixed primitive gate (`TemplateGate.literal`) or a constant-table-switched gate (`TemplateGate.whenBit`). All wires touched by `g` must belong to the **same QPU**. |
| `.recordGate (record : Fin start) value g next` | **LOCC classical feed-forward**: conditionally apply local primitive gate `g` when earlier measurement bit `record` equals `value`. `g` must act within a **single QPU**, while `record` may originate from any QPU (counted in `crossQpuCbits` when cross-QPU). |
| `.measure w next` | Perform an X-basis measure-and-reset on wire `w` (owned by some QPU), appending the classical result bit to the record (`start → start + 1`). |
| `.epr a b next` | **Cross-QPU entanglement generation**: reset and prepare a fresh Bell state on dedicated communication port wires `a ∈ commPorts[i]` and `b ∈ commPorts[j]` belonging to topologically adjacent distinct QPUs `i, j` (see §4). |

### Local Gate Placement

All unitary operations (`X`, `H`, `CX`, `CCX`, `P(dir, k)`) are strictly local to one QPU. Any multi-qubit gate (`CX`, `CCX`) whose wires span different QPUs violates `NetworkPlaced` and is rejected.

### LOCC Classical Feed-Forward & Cross-QPU Classical Bits (`crossQpuCbits`)

Classical feed-forward is enforced to be causal by dependent types: `recordGate` indexes the measurement record with `record : Fin start`, where `start` is the number of measurements executed prior to that instruction, and because `DistributedStraight` is straight-line, entrant-supplied callbacks cannot inspect the record.

To measure classical interconnect bandwidth alongside quantum entanglement, `ShorECDLP.Challenge.Distributed` tracks **cross-QPU classical bits (`crossQpuCbits`)**:

- Each measurement records its owning QPU (`wireOwner? qpus w` via `recordOwners`).
- Every `.recordGate i _ g` whose target gate QPU (`gateOwner? qpus g = some dq`) differs from the QPU that produced measurement `i` (`measOwners i = some sq`, `sq ≠ dq`) emits the message `(i.val, dq)` into `crossQpuMsgs`.
- `crossQpuCbits = (p.crossQpuMsgs qpus Fin.elim0).dedup.length` deduplicates `(recordIdx, dstQpu)` pairs so each distinct classical bit transmitted from a source QPU to a destination QPU is counted **once** — even if the destination QPU conditions multiple local gates on that bit.
- This recovers the exact textbook **`1 ebit + 2 cbits`** law per teleported qubit (`2` distinct measurement records from QPU `i` sent to QPU `j`), and satisfies the proved universal bound `crossQpuCbits ≤ finalCursor * (numQpus - 1)` (`DistributedStraight.crossQpuCbits_le_mul_cursor`).

---

## 4. Physically Sound Reusable Mid-Circuit EPR Generation (`epr a b`)

The `.epr a b` instruction is the sole primitive capable of creating quantum entanglement across distinct QPUs. Its semantics are designed to be both **physically sound** and **reusable**:

1. **Z-basis reset on `a` and `b`**: before entangling the two communication ports, both `a` and `b` are reset in the computational (Z) basis to `|0⟩` via `zResetKraus`. This ensures that reusing a communication port across multiple rounds cannot silently overwrite or smuggle an arbitrary unknown quantum state without physical decoherence.
2. **Bell-state preparation (`H a; CX a b`)**: after resetting `(a, b)` to `|00⟩`, the primitive prepares the maximally entangled EPR pair
   $$|\Phi^+\rangle_{ab} = \frac{|00\rangle + |11\rangle}{\sqrt{2}}.$$
3. **Entanglement accounting**: each `.epr a b` instruction (which `NetworkPlaced` restricts to communication ports on topologically adjacent distinct QPUs) increments `entanglement` by `1` (1 cross-QPU EPR pair / ebit). Local gates, local measurements, and classical feed-forward contribute `0` to `entanglement`.

Reusing dedicated communication ports via `.epr` keeps both `maxQubitsPerQpu` and `maxCommQubitsPerQpu` small (for example, `2` communication ports per QPU in `Schedule27Distributed`) while accurately charging every mid-circuit EPR pair consumed across the entire algorithm.

---

## 5. Quantum Teleportation Primitive

Transferring an arbitrary single-qubit state from source wire `s` on QPU `i` to target wire `b` on an adjacent QPU `j` is built purely from the distributed primitives above (no extra axiom or non-local gate):

1. **Entangle**: execute `.epr a b` on communication ports `a ∈ commPorts[i]` and `b ∈ commPorts[j]`, consuming **1 EPR pair**.
2. **Local Bell measurement on QPU `i`**: apply local `CX s a` and `H a` (converting the Z-basis parity readout of `a` into the framework's native X-basis measure-and-reset), then `.measure s` (recording `m₁`) and `.measure a` (recording `m₂`).
3. **LOCC Pauli correction on QPU `j`**:
   - Apply local `X b` conditioned on `m₂` via `.recordGate` (1 cross-QPU cbit: `(m₂, j)`).
   - Apply local `Z = H · X · H` on `b` conditioned on `m₁` via local `H b`, `.recordGate` (`X b`), and `H b` (1 cross-QPU cbit: `(m₁, j)`).

Per teleported qubit, the verified resource cost is:

| Resource | Cost per Teleported Qubit |
|---|---:|
| Cross-QPU EPR pairs (`entanglement`) | 1 |
| Cross-QPU classical bits (`crossQpuCbits`) | 2 (`m₁` and `m₂` sent to QPU `j`) |
| Local primitive gates (`allGates`) | 6 (`CX`, `H`, `X`, `H`, `X`, `H`) |
| Abstract T-model (`tModel`) | 0 (Clifford-only) |
| Realistic T-model (`realisticTModel`) | 0 (Clifford-only) |
| Measurements (`measurements`) | 2 |

Because teleportation uses only Clifford gates (`CX`, `H`, `X`), distributing a circuit via teleportation adds **zero** `tModel` and **zero** `realisticTModel` overhead.

---

## 6. Cost Models, Bounds, Hardware Tracks, and Cost Profiles

### Abstract `tModel` vs. Realistic Clifford- & Rotation-Synthesis-Aware `realisticTModel`

To preserve exact leaderboard comparability with the original Yukon #1 single-QPU score while preventing unbounded-precision dyadic phase rotations from being priced as a single T-gate, `ShorECDLP.Framework.CostModel` defines **both** cost models on the exact same circuit:

| Primitive Gate | `tCost` (`tModel`) | `realisticTCost` (`realisticTModel`) | Rationale |
|---|---:|---:|---|
| `X`, `H`, `CX` | `0` | `0` | Clifford gates (free in fault-tolerant T-count) |
| `P _ k _` with `k ≤ 2` (`I, Z, S, S†`) | `1` | `0` | Clifford phase rotations (`0` T-gates) |
| `P _ 3 _` (`T`, `T†`) | `1` | `1` | Native non-Clifford `T` / `T†` gate |
| `P _ k _` with `k ≥ 4` (`±2π / 2^k`) | `1` | `3 * k` | Ross–Selinger-style synthesis cost for small-angle rotations |
| `CCX` (Toffoli) | `7` | `7` | Standard unitary 7-T Toffoli decomposition |

### Claimed & Verified Bounds (`DistributedBounds`)

`distributedResources qpus dc : DistributedResources` computes the protected circuit metrics from the **same** instantiated distributed circuit `dc` under layout `qpus`. An entrant declares ten upper bounds in `DistributedBounds` (in field order) and proves `DistributedCertificate limits layout entry bounds`:

| Field | Judge JSON Key | Meaning |
|---|---|---|
| `tModel` | `score_tModel` | Worst-case abstract T-model count (`CCX` = 7, any `P` = 1; Yukon #1 compatibility) |
| `realisticTModel` | `realisticTModel` | Worst-case realistic T-count (Clifford `P` (`k ≤ 2`) = 0, `T` (`k = 3`) = 1, `P` (`k ≥ 4`) = `3 * k`, `CCX` = 7) |
| `allGates` | `allGates` | Worst-case total executed primitive gates across all QPUs |
| `entanglement` | `entanglement` | Worst-case cross-QPU EPR pairs generated via `.epr` |
| `crossQpuCbits` | `crossQpuCbits` | Distinct `(recordIdx, dstQpu)` cross-QPU classical bits transmitted via `recordGate` |
| `numQpus` | `numQpus` | Number of QPU nodes declared in `qpus` |
| `totalQubits` | `totalQubits` | Total physical qubits allocated across all QPUs (`qpus.flatten.length`) |
| `maxQubitsPerQpu` | `maxQubitsPerQpu` | Maximum physical qubits hosted on any single QPU (`peakQubits qpus`) |
| `maxCommQubitsPerQpu` | `maxCommQubitsPerQpu` | Maximum dedicated communication ports hosted on any single QPU (`peakQubits commPorts`) |
| `measurements` | `measurements` | Total measurements executed across all rounds |

The judge (`scripts/challenge/judge.lean`) also emits `topology` (`"allToAll"`, `"ring"`, or `"grid2D(RxC)"`), `qualified_track` (`"Track-S"`, `"Track-M"`, `"Track-L"`, or `"Open"`), `ionOptical_weightedWork`, `ionOptical_spacetimeVolume`, `superconducting_weightedWork`, and `superconducting_spacetimeVolume`.

Optional tighter diagnostics (`ExtendedBounds`: `toffoli` and `nonClifford`) can be proved via `DistributedExtendedCertificate`; otherwise `DistributedCertificate.extend` derives conservative upper bounds directly from `DistributedBounds` (`toffoli ≤ tModel / 7` and `nonClifford ≤ allGates`, with `toffoliCount_mul_seven_le_realisticTCount` also linking `toffoli` to `realisticTModel`).

### Named Realistic Hardware Tracks (`DistributedLimits`)

To incentivize modular multi-QPU architectures with bounded per-QPU qubit and optical-port budgets, `ShorECDLP.Challenge.Distributed` defines four named hardware tracks sharing the same global admission ceilings (`gateSlots ≤ 4 × 10¹⁵`, `measurements ≤ 47,471,340,504`, `coefficientRows ≤ 983,040`, `candidateChecks ≤ budget55 = 56·(2⁴⁹ + 2)`, `entanglement ≤ 4 × 10¹⁵`, `maxQpus ≤ 1,000,000`):

| Track | Lean Definition | `maxQubitsPerQpu` Limit | `maxCommQubitsPerQpu` Limit | Target Hardware Class |
|---|---|---:|---:|---|
| **`Track-S`** | `trackSmallLimits` | `100` | `8` | Small modular QPUs |
| **`Track-M`** | `trackMediumLimits` | `200` | `8` | Medium modular QPUs |
| **`Track-L`** | `trackLargeLimits` | `500` | `16` | Large modular QPUs |
| **`Open`** | `officialDistributedLimits` | `1,000,000` | `1,000,000` | Unrestricted baseline / open admission |

`DistributedCertificate.weakenLimits` lifts any certificate proved under a stricter track (e.g. `trackMediumLimits`) into any looser track (e.g. `officialDistributedLimits`) with zero re-proof overhead.

### Parameterized Hardware Profiles (`HardwareProfile`)

To compare compute-dominated vs. communication-dominated distributed architectures on a single kernel-verified footing, `HardwareProfile` maps any certified `b : DistributedBounds` to:

$$\text{weightedWork}(p, b) = w_{\text{Gate}} \cdot \text{allGates} + w_T \cdot \text{realisticTModel} + w_{\text{Epr}} \cdot \text{entanglement} + w_{\text{Cbit}} \cdot \text{crossQpuCbits}$$
$$\text{spacetimeVolume}(p, b) = \text{totalQubits} \times \text{weightedWork}(p, b)$$

Two reference hardware profiles are built into `ShorECDLP.Challenge.Distributed`:

| Profile | Lean Definition | `wGate` | `wT` | `wEpr` | `wCbit` | Hardware Model |
|---|---|---:|---:|---:|---:|---|
| **Ion / Optical** | `ionOpticalProfile` | `1` | `10` | `100` | `5` | Modular trapped-ion / neutral-atom with optical switch (communication-dominated) |
| **Superconducting** | `superconductingProfile` | `1` | `15` | `15` | `2` | Cryo-linked superconducting surface-code modules (compute/comm balanced) |

---

## 7. 3-QPU Distributed Naive secp256k1 Baseline (`NaiveDistributed`)

The reference distributed submission lives in `ShorECDLP.Submission.Naive.Distributed.Certificate` (namespace `ShorECDLP.NaiveDistributed`) and distributes the 26-round Naive secp256k1 Shor circuit across **3 QPUs** on a **`.ring`** interconnect (qualified for the **`Open`** track):

```mermaid
flowchart LR
    QPU1["QPU 1: A-Register & IQFT-A (258 qubits, 257 comm ports)"]
    QPU0["QPU 0: Oracle Engine (206,624 qubits, 513 comm ports)"]
    QPU2["QPU 2: B-Register & IQFT-B (258 qubits, 257 comm ports)"]

    QPU1 <-->|"512 EPR + 1,024 cbits / round"| QPU0
    QPU2 <-->|"512 EPR + 1,024 cbits / round"| QPU0
```

- **QPU 0 (Oracle Engine — 206,624 qubits, 513 comm ports)**: holds the secp256k1 elliptic-curve scalar-multiplication oracle workspace and register staging wires (`comm0` plus `bitcoinAReg ++ bitcoinBReg`).
- **QPU 1 (A-Register & IQFT-A — 258 qubits, 257 comm ports)**: prepares the 256-qubit `a` superposition register, teleports it into QPU 0 for the oracle query, receives it back via teleportation, and executes the local inverse QFT and readout (`comm1` plus `remoteAReg`).
- **QPU 2 (B-Register & IQFT-B — 258 qubits, 257 comm ports)**: mirrors QPU 1 for the 256-qubit `b` register and local IQFT-B (`comm2` plus `remoteBReg`).
- **Topology**: `.ring` on 3 nodes (QPU 0 is ring-adjacent to both QPU 1 and QPU 2).

### Verified Resource Summary (26 Rounds)

| Metric | Per Round | Total (26 Rounds) |
|---|---:|---:|
| `topology` / `qualified_track` | `.ring` | **`Open`** |
| `numQpus` / `totalQubits` | 3 / 207,140 | **3** / **207,140** |
| `maxQubitsPerQpu` / `maxCommQubitsPerQpu` | 206,624 / 513 | **206,624** / **513** |
| `tModel` | 343,001,514,760,448 | **8,918,039,383,771,648** |
| `realisticTModel` | 343,001,531,660,844 | **8,918,039,823,181,944** |
| `allGates` | 139,264,031,910,912 *(139,264,031,904,768 + 6,144 teleport)* | **3,620,864,829,683,712** |
| `entanglement` (cross-QPU EPR pairs) | 1,024 *(512 A-reg + 512 B-reg)* | **26,624** |
| `crossQpuCbits` | 2,048 *(exact `2 × 1,024`)* | **53,248** *(exact `2 × 26,624`)* |
| `measurements` | 209,700 *(2,048 teleport + 512 readout + 207,140 reset)* | **5,452,200** |
| `toffoli` (extended upper bound) | — | **1,274,005,626,253,092** |
| `nonClifford` (extended upper bound) | — | **3,620,864,829,683,712** |
| `ionOptical` `weightedWork` / `spacetimeVolume` | — | **92,801,263,064,431,792** / **19,222,853,631,166,401,394,880** |
| `superconducting` `weightedWork` / `spacetimeVolume` | — | **137,391,462,177,918,728** / **28,459,267,475,534,085,317,920** |

> [!NOTE]
> Exact `distributedNaiveBounds` and `distributedNaiveExtendedBounds` are checked directly by the Lean kernel in `ShorECDLP.Submission.Naive.Distributed.Certificate`. Notice that `crossQpuCbits = 53,248 = 2 × 26,624` hits the exact `1 ebit + 2 cbits` teleportation bound.

### Comparison: Single-QPU vs. 3-QPU Distributed Naive

| Metric | Single-QPU Naive | 3-QPU Distributed Naive | Delta |
|---|---:|---:|---:|
| `tModel` | 8,918,039,383,771,648 | 8,918,039,383,771,648 | 0 |
| `realisticTModel` | 8,918,039,823,181,944 | 8,918,039,823,181,944 | 0 |
| `allGates` | 3,620,864,829,523,968 | 3,620,864,829,683,712 | +159,744 |
| `entanglement` (EPR pairs) | 0 | 26,624 | +26,624 |
| `crossQpuCbits` | 0 | 53,248 | +53,248 |
| `numQpus` | 1 | 3 | +2 |
| `maxQubitsPerQpu` | 206,624 | 206,624 | 0 |
| `maxCommQubitsPerQpu` | 0 | 513 | +513 |
| `measurements` | 5,385,536 | 5,452,200 | +66,664 |

---

## 8. 8-QPU Shared-Control Cat-State Batched Yukon #1 (`Schedule27Distributed`)

The active entrant in `ShorECDLP.Submission.Entrant.Main` compiles the Yukon #1 secp256k1 Shor submission (`Schedule27Actual`, `1,355` logical qubits, `159,375,397` T-model) onto **8 balanced QPUs** over an **`.allToAll`** optical switch with **`maxQubitsPerQpu = 172`** and **`maxCommQubitsPerQpu = 2`** — formally certified against both **`Track-M`** (`trackMediumLimits`: `≤ 200` qubits/QPU, `≤ 8` comm ports/QPU) and **`Open`** (`officialDistributedLimits`).

Compared to single-QPU Yukon #1 and the earlier 4-QPU unbatched compiler, it achieves a **7.9× reduction** in per-QPU qubit capacity vs. single-QPU (and **2× smaller** than 4-QPU) while **simultaneously reducing inter-QPU entanglement by 14.2×** (`9,000,000,000 → 635,000,000` EPR pairs; **2.52×** tighter via partition-aware `progEpr` + batched `clQromLoad`) and tightening cross-QPU classical communication by **49.5×** to **`≤ 1,570,000,000` cbits** (via `compileBatched_crossQpuCbits_le` + hub-QPU decomposition `2 × 635M + 300M`), with **`realisticTModel ≤ 160,000,000`** (within **`0.4%`** of `tModel = 159,375,397`).

### Shared-Control Cat-State Batched Compiler (`BatchedCompiler.lean`)

In `Schedule27`, the dominant entanglement bottlenecks under per-gate compilation (`DistributedCompiler.lean`) are the QROM/table-lookup fan-outs (`ss2Compiled`, `ss3Compiled`, `compiledFixup16`, `compiledFixup17`), where a single unary-address control qubit `c` on QPU 0 drives `256` to `512` consecutive `CX` or classically-controlled `CZ` (`H; CX; H`) gates targeting remote QPUs.

Instead of paying `1` EPR pair per remote gate, `BatchedCompiler.lean` formally proves a **shared-control cat-state batching pass** (`compileBatchedEntry_certificate`):

1. **Burst detection**: scans contiguous `CX` bursts (from `portLeaf` / `clCXWord`) and 4-gate `mixedCX` bursts (`H t; recordGate CX(c,t); H t` from `recordLeaf`) sharing the same control qubit `c`.
2. **Cat-state fan-out (`1` EPR pair per touched remote QPU, not per gate)**: creates at most one cat-entangled proxy on each distinct remote QPU touched by the burst (`≤ 7` EPR pairs across all 8 QPUs, regardless of whether the burst hits `256` or `512` target wires!), executes all burst gates locally against each QPU's proxy using its `2` dedicated communication ports, and uncomputes the cat state cleanly via X-basis measurement + LOCC `Z` correction.
3. **Exact Born-mass, zero `tModel` overhead, and tight `realisticTModel`**: all cat-entangler / disentangler steps are Clifford-only (`tModel` unchanged at `159,375,397`; `realisticTModel ≤ 160,000,000`, within `0.4%` of `tModel` because `Schedule27`'s rotation synthesis overhead is tiny relative to its Toffoli/`T` budget), and `compileBatchedEntry_certificate` lifts the single-QPU `Schedule27Actual.certificate` into an end-to-end `DistributedCertificate` with identical secp256k1 recovery probability (`≥ 99 %`).

### Semantic 8-QPU Partition (`Schedule27Distributed.lean`)

Total physical qubits: `1,371` (`1,355` logical data wires + `16` dedicated reusable communication ports, `2` per QPU):

- **QPU 0 (`170 + 2 = 172` qubits, `2` comm ports)**: global control & unary-address hub (`0..130` incl. `qWire`, `yWire`, `cl0`, `cl1`; `836..872` incl. `rootWire`, `guardWire`, `pathBank15`, `bankW 17`, `fixPaths8/9`, `fixScratch`; `1044..1045` `ybCl0/1`). Keeps unary address trees, `signEncode`/`signDecode`, `r0Prepare` / readout / reset, and classical Y-blinding engines local (`0` ebits).
- **QPUs 1–4 (`172, 172, 171, 171` qubits, `2` comm ports each)**: four 64-bit limb-aligned slices pairing corresponding 64-bit limbs of `pointX` (`263..518`) and `pointY` (`580..835`) with arithmetic workspace.
- **QPUs 5–7 (`171, 171, 171` qubits, `2` comm ports each)**: `hot8_1355` / `hot9_1355` measured-clear target banks and Y-blinding workspace.

### Entrant Distributed Compiler & Layered Module Architecture

To keep coupling low, cohesion high, and incremental rebuilds fast without touching the frozen core secp256k1 Shor proofs, the distributed Entrant layer is split into cleanly separated, topology-generic proof modules plus a thin 201-line concrete partition entry:

| Module | Lines | Coupling / Genericity | Role & Key Proved Bounds |
|---|---:|---|---|
| `ShorECDLP/Submission/Entrant/DistributedCompiler.lean` | ~990 | Generic (`DistTopology`) | Base per-gate distributed compiler, `DistTopology`, `straightCrossCbits`, and the hub-QPU decomposition theorem `straightCrossCbits_le_nonQpu`. |
| `ShorECDLP/Submission/Entrant/BatchedCompiler.lean` | ~1,300 | Generic (`DistTopology`) | Shared-control cat-state batching pass (including batched `clQromLoad`), `compileBatched_crossQpuCbits_le` (`crossQpuCbits ≤ 2 * epr + straightCrossCbits`), and end-to-end certificate lifter `compileBatchedEntry_certificate`. |
| `ShorECDLP/Submission/Entrant/ArithmeticEpr.lean` | ~900 | Generic (`owner : Nat → Fin K`) | Exact partition-aware `progEpr` model for `ECDSAAdd.Program` (proved equal to `compiledEpr` when `topo.owner q = topo.owner y`) plus tight bounds on `pmDivPhys`, `pmMulPhys`, `lowQSquare`, `exactRSub`, `windowedModAdd`, and `lowQCondNegY`. |
| `ShorECDLP/Submission/Entrant/CbitsBounds.lean` | ~1,050 | Generic (`HubQpuAssumptions`) | Hub-QPU decomposition (`nonQpuMeas ≤ 25,000,000` and `nonQpuTargetCbits ≤ 275,000,000`) proving `straightCrossCbits_entry27_le ≤ 300,000,000`, which combines with `compileBatched_crossQpuCbits_le` to bound `crossQpuCbits ≤ 2 * epr + 300,000,000`. |
| `ShorECDLP/Submission/Entrant/PhaseSynthesis.lean` | 781 | Topology-independent | Proves `Schedule27Actual.entry` phase-synthesis & slot bounds (`entry27_straightUnder`, `entry27_gateSlots_le`, `entry27_finalCursor_le`, `entry27_straightPhaseLe`, `entry27_straightPhase4Slots_le`) once, independent of any QPU layout. |
| `ShorECDLP/Submission/Entrant/BatchedLifting.lean` | 3,062 | Generic (`DistTopology`) | Partition-generic structural lifting lemmas for `batchedEpr` across `portOps`, `recordLookup`, `clCXWord`, `unaryIterSome`, `axisCat`, `andFwd`, `andUncomp`, and `split6_4` (`NoCCX`, `StraightTransform`, strong barriers). |
| `ShorECDLP/Submission/Entrant/Schedule27BatchedEpr.lean` | 1,776 | Generic (`HubQpuAssumptions`) | Parameterized Schedule27 batched-EPR theorem `batchedEpr_entry27_of_hub` (`≤ 369,000,000 + 24,462 * R`) and one-call generic certificate constructor `schedule27_certificate_of_hub` for any hub-QPU `DistTopology` and `DistributedLimits`. |
| `ShorECDLP/Submission/Entrant/Schedule27Distributed.lean` | **201** | Concrete `owner8` (`Track-M`) | Thin partition entry defining `owner8` / `topo8`, proving `HubQpuAssumptions topo8 0` and `pmReplayFixedTickEpr ≤ 10,800`, and assembling `trackMediumCertificate` + `certificate` via `schedule27_certificate_of_hub` (**`~25 s`** incremental rebuild). |
| `scripts/distributed/proxy_eval.py` | 722 | Python 3 (zero deps) | Sub-millisecond (`~0.7 ms`) partition evaluator implementing the exact `ArithmeticEpr` / `HubQpuAssumptions` / `HardwareProfile` formulas for rapid search before invoking Lean. |

### Fast Partition-Iteration Workflow

Because all heavy proofs live in frozen, cached generic modules (`PhaseSynthesis`, `BatchedLifting`, `Schedule27BatchedEpr`, `ArithmeticEpr`, `CbitsBounds`), testing a new QPU partition does not require editing or recompiling the core Shor/ECDSA proofs:

1. **Screen candidates in `< 1 ms`** with `scripts/distributed/proxy_eval.py` (exact integer parity with Lean's `ArithmeticEpr` verified via `--verify`):
   ```bash
   python3 scripts/distributed/proxy_eval.py --preset owner8 --verify
   ```
2. **Instantiate the thin partition entry** (`ShorECDLP/Submission/Entrant/Schedule27Distributed.lean`, 201 lines) by supplying `owner`, `topo`, `HubQpuAssumptions`, `peakQubits`, and `pmReplayFixedTickEpr ≤ R` to `Schedule27BatchedEpr.schedule27_certificate_of_hub`.
3. **Verify incrementally in seconds** (`~25 s` wall-clock, `~4.7 s` elaboration):
   ```bash
   lake build ShorECDLP.Submission.Entrant.Schedule27Distributed ShorECDLP.Submission.Entrant.Main
   lake env lean --run scripts/challenge/judge.lean
   ```

---

## 9. Side-by-Side Comparison: `NaiveDistributed` vs. `Schedule27Distributed`

| Metric | 3-QPU Naive Ring (`NaiveDistributed`) | **8-QPU Batched Yukon #1 (`Schedule27Distributed`)** |
|---|---:|---:|
| `topology` | `.ring` | **`.allToAll`** (optical switch) |
| `qualified_track` | `Open` | **`Track-M`** (`trackMediumLimits` & `officialDistributedLimits`) |
| `numQpus` | 3 | **8** |
| `totalQubits` | 207,140 | **1,371** (`1,355` data + `16` comm) |
| `maxQubitsPerQpu` | 206,624 | **172** (`172, 172, 172, 171×5`) |
| `maxCommQubitsPerQpu` | 513 | **2** |
| `tModel` | 8,918,039,383,771,648 | **159,375,397** (exact Yukon #1 world record) |
| `realisticTModel` | 8,918,039,823,181,944 | **≤ 160,000,000** (within `0.4%` of `tModel`) |
| `allGates` | 3,620,864,829,683,712 | **≤ 1,004,000,000,000** |
| `entanglement` (EPR pairs) | 26,624 | **≤ 635,000,000** |
| `crossQpuCbits` | 53,248 *(exact `2 × 26,624`)* | **≤ 1,570,000,000** *(`2 × 635M + 300M` hub-QPU bound)* |
| `measurements` | 5,452,200 | **≤ 9,170,000,000** |
| `ionOptical` `weightedWork` | 92,801,263,064,431,792 (`9.280 × 10¹⁶`) | **1,076,950,000,000** (`1.077 × 10¹²`) — **86,170× lower** |
| `ionOptical` `spacetimeVolume` | 19,222,853,631,166,401,394,880 (`1.922 × 10²²`) | **1,476,498,450,000,000** (`1.476 × 10¹⁵`) — **1.30 × 10⁷× lower** |
| `superconducting` `weightedWork` | 137,391,462,177,918,728 (`1.374 × 10¹⁷`) | **1,019,065,000,000** (`1.019 × 10¹²`) — **134,821× lower** |
| `superconducting` `spacetimeVolume` | 28,459,267,475,534,085,317,920 (`2.846 × 10²²`) | **1,397,138,115,000,000** (`1.397 × 10¹⁵`) — **2.04 × 10⁷× lower** |
| Recovery probability | ≥ 99% | **≥ 99%** |

### Historical Yukon #1 Scaling Context

| Metric | Yukon #1 Single-QPU | 4-QPU Unbatched (`a640371`) | **8-QPU Batched (`Schedule27Distributed`)** |
|---|---:|---:|---:|
| `numQpus` | 1 | 4 | **8** |
| `totalQubits` (data + comm) | 1,355 | 1,363 | **1,371** (`1,355 + 16`) |
| `maxQubitsPerQpu` | 1,355 | 341 (`341..340`) | **172** (`172, 172, 172, 171×5`) |
| `tModel` | 159,375,397 | 159,375,397 | **159,375,397** (0 T-overhead) |
| `entanglement` (EPR pairs) | 0 | 9,000,000,000 | **≤ 635,000,000** (**14.2× less**) |
| `allGates` | ≤ 1,000,000,000,000 | 1,054,000,000,000 | **≤ 1,004,000,000,000** (`10¹² + 6 × 635×10⁶`) |
| `measurements` | 7,900,000,000 | 25,900,000,000 | **≤ 9,170,000,000** (`7.9×10⁹ + 2 × 635×10⁶`) |

> [!NOTE]
> `tModel` counts `CCX = 7` and every `P = 1` (`X`, `H`, `CX` cost `0`), while `realisticTModel` makes Clifford phases (`k ≤ 2`) free (`0`), keeps `T/T†` (`k = 3`) at `1`, charges Ross–Selinger synthesis `3 * k` for small-angle rotations (`k ≥ 4`), and keeps `CCX = 7`. `allGates` counts every primitive gate including Cliffords. In `Schedule27Distributed`, `10¹²` of `allGates` comes from the upstream single-QPU `full27Cat_slots` Clifford-dominated upper bound, and the remaining `≤ 4 × 10⁹` comes from the `6` Clifford gates per cat-entangler ebit (`6 × 635 × 10⁶ = 3.81 × 10⁹`).
