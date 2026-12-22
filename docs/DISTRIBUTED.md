# Distributed Shor ECDLP Model

This document specifies the distributed multi-QPU execution, placement, entanglement, and resource model implemented in `ShorECDLP.Challenge.Distributed` and demonstrated by the 3-QPU Naive baseline in `ShorECDLP.Submission.Naive.Distributed.Certificate`.

## 1. Motivation

Scalable quantum architectures distribute computation across multiple networked Quantum Processing Units (QPUs) linked by photonic or modular interconnects that generate shared Bell/EPR pairs and exchange classical measurement outcomes (LOCC — Local Operations and Classical Communication).

In this repository, a single Lean program term `e : DistributedEntry` is simultaneously proved to satisfy:

1. **Functional correctness**: for every public point `Q = d • G ≠ 0` on secp256k1, executing `e` from the all-zero state and decoding its measurement history through the protected `verifiedCandidate` recovers `d` with probability at least 99 %.
2. **Physical QPU locality**: every quantum gate acts strictly on wires residing on a single QPU; all cross-QPU quantum correlation passes exclusively through explicit EPR-pair generation primitives.
3. **End-to-end distributed resource bounds**: gate counts (`tModel`, `allGates`, plus derived/optional `toffoli` and `nonClifford`), cross-QPU entanglement consumption (`entanglement`), number of QPUs (`numQpus`), per-QPU qubit capacity (`maxQubitsPerQpu`), and total measurements (`measurements`) are proved for the **same** instantiated circuit.

---

## 2. QPU Layout (`QpuLayout`)

A distributed topology is declared by a `QpuLayout` (a partition of global logical wire indices into QPU nodes):

- Each entry `qpus[i]` lists the logical wires owned by QPU `i`.
- Valid layouts are **pairwise disjoint** with no duplicate wire assignments: every wire belongs to at most one QPU.
- Two topology metrics are derived directly from `qpus`:
  - `numQpus`: total number of QPU nodes (`qpus.length`).
  - `maxQubitsPerQpu`: maximum number of logical qubits allocated to any single QPU.

---

## 3. Distributed Program Syntax & Semantics

A submission provides a closed, `Q`-independent `DistributedEntry`:

| Field | Type | Role |
|---|---|---|
| `qpus` | `QpuLayout` | Partition of wires across QPUs |
| `coefficients` | `List PointCoeff` | Fixed table `[(a₀, b₀), …]`; the judge evaluates `Pᵢ = aᵢ • G + bᵢ • Q` |
| `finalCursor` | `Nat` | Static total number of measurements across every path |
| `program` | `DistributedStraight coefficients.length 0 finalCursor` | First-order straight-line distributed program |

`DistributedStraight` has five constructors:

| Constructor | Semantics & Placement Rule |
|---|---|
| `.done` | Terminate execution (`cursor` unchanged). |
| `.gate g next` | Apply a fixed primitive gate (`TemplateGate.literal`) or a constant-table-switched gate (`TemplateGate.whenBit`). All wires touched by `g` must belong to the **same QPU**. |
| `.recordGate (record : Fin start) value g next` | **LOCC classical feed-forward**: conditionally apply local primitive gate `g` when earlier measurement bit `record` equals `value`. `g` must act within a **single QPU**, while `record` may originate from any QPU. |
| `.measure w next` | Perform an X-basis measure-and-reset on wire `w` (owned by some QPU), appending the classical result bit to the record (`start → start + 1`). |
| `.epr a b next` | **Cross-QPU entanglement generation**: prepare a fresh Bell state on distinct wires `a` and `b` (see §5). |

### Local Gate Placement

All unitary operations (`X`, `H`, `CX`, `CCX`, `P(dir, k)`) are strictly local to one QPU. Any multi-qubit gate (`CX`, `CCX`) whose wires span different QPUs violates the placement predicate required by `DistributedCertificate` and is rejected.

### LOCC Classical Feed-Forward (`measure` + `recordGate`)

Classical communication between QPUs is free of entanglement cost and is enforced to be causal by dependent types:

- `recordGate` indexes the measurement record with `record : Fin start`, where `start` is the number of measurements executed prior to that instruction. Reading an unmeasured future index is a compile-time type error.
- Because `DistributedStraight` is straight-line (no submitted callbacks, jumps, or branch subtrees), the measurement record cannot be inspected by entrant-supplied classical functions.

---

## 4. Physically Sound Reusable Mid-Circuit EPR Generation (`epr a b`)

The `.epr a b` instruction is the sole primitive capable of creating quantum entanglement across distinct QPUs. Its semantics are designed to be both **physically sound** and **reusable**:

1. **Z-basis reset on `a` and `b`**: before entangling the two communication wires, both `a` and `b` are reset in the computational (Z) basis to `|0⟩`. This ensures that reusing a communication wire across multiple teleportation rounds cannot silently erase or overwrite an arbitrary unknown quantum state without physical decoherence.
2. **Bell-state preparation (`H a; CX a b`)**: after resetting `(a, b)` to `|00⟩`, the primitive prepares the maximally entangled EPR pair
   $$|\Phi^+\rangle_{ab} = \frac{|00\rangle + |11\rangle}{\sqrt{2}}.$$
3. **Entanglement accounting**: each `.epr a b` instruction whose endpoints `a` and `b` reside on **different QPUs** increments the `entanglement` resource counter by `1` (1 cross-QPU EPR pair). Local gates, local measurements, and classical feed-forward contribute `0` to `entanglement`.

Reusing dedicated communication buffer wires via `.epr` keeps `maxQubitsPerQpu` small (for example, 258 qubits on each register QPU in the Naive baseline) while accurately charging every mid-circuit EPR pair consumed across all 26 Shor rounds.

---

## 5. Quantum Teleportation Primitive

Transferring an arbitrary single-qubit state from source wire `s` on QPU `i` to target wire `b` on QPU `j` is built purely from the distributed primitives above (no extra axiom or non-local gate):

1. **Entangle**: execute `.epr a b` on communication wire `a` (on QPU `i`) and target wire `b` (on QPU `j`), consuming **1 EPR pair**.
2. **Local Bell measurement on QPU `i`**: apply local `CX s a` and `H a` (converting the Z-basis parity readout of `a` into the framework's native X-basis measure-and-reset), then `.measure s` (recording `m₁`) and `.measure a` (recording `m₂`).
3. **LOCC Pauli correction on QPU `j`**:
   - Apply local `X b` conditioned on `m₂` via `.recordGate`.
   - Apply local `Z = H · X · H` on `b` conditioned on `m₁` via local `H b`, `.recordGate` (`X b`), and `H b`.

Per teleported qubit, the verified resource cost is:

| Resource | Cost per Teleported Qubit |
|---|---:|
| Cross-QPU EPR pairs (`entanglement`) | 1 |
| Local primitive gates (`allGates`) | 6 (`CX`, `H`, `X`, `H`, `X`, `H`) |
| T-model cost (`tModel`) | 0 (Clifford-only) |
| Measurements (`measurements`) | 2 |

Because teleportation uses only Clifford gates (`CX`, `H`, `X`), distributing a circuit via teleportation adds **zero** T-model overhead (`tModel` is unchanged).

---

## 6. Metrics, Bounds, and Official Limits

`distributedResources qpus dc : DistributedResources` computes all protected metrics from the **same** instantiated distributed circuit `dc` under layout `qpus`:

- `tModel`, `allGates`, `entanglement`, `numQpus`, `maxQubitsPerQpu`, `measurements`, `toffoli`, `nonClifford`.

### Claimed & Verified Bounds (`DistributedBounds`)

An entrant declares six upper bounds (in field order) and proves `DistributedCertificate officialDistributedLimits layout entry bounds`:

| Field | Judge JSON Key | Meaning |
|---|---|---|
| `tModel` | `score_tModel` | Worst-case abstract T-model count (`CCX` = 7, `P` = 1) |
| `allGates` | `allGates` | Worst-case total executed primitive gates across all QPUs |
| `entanglement` | `entanglement` | Worst-case cross-QPU EPR pairs generated via `.epr` |
| `numQpus` | `numQpus` | Number of QPU nodes declared in `qpus` |
| `maxQubitsPerQpu` | `maxQubitsPerQpu` | Maximum logical qubits hosted on any single QPU |
| `measurements` | `measurements` | Total measurements executed across all rounds |

Optional tighter diagnostics (`ExtendedBounds`: `toffoli` and `nonClifford`) can be proved via `DistributedExtendedCertificate`; otherwise `DistributedCertificate.extend` derives conservative upper bounds directly from the proved `DistributedBounds` (`toffoli ≤ tModel / 7` and `nonClifford ≤ allGates`).

### Official Admission Limits (`officialDistributedLimits : DistributedLimits`)

| Limit Field | Judge JSON Key | Official Value |
|---|---|---:|
| `gateSlots` | `gateSlots_limit` | `4,000,000,000,000,000` (4·10^15) |
| `measurements` | *(checked in cert)* | `47,471,340,504` |
| `coefficientRows` | `coefficientRows_limit` | `983,040` |
| `candidateChecks` | `candidateChecks_limit` | `56·(2^49 + 2)` (`budget55`) |
| `entanglement` | `entanglement_limit` | `4,000,000,000,000,000` (4·10^15) |
| `maxQpus` | `maxQpus_limit` | `1,000,000` |

---

## 7. 3-QPU Distributed Naive secp256k1 Baseline

The reference distributed submission lives in `ShorECDLP.Submission.Naive.Distributed.Certificate` (namespace `ShorECDLP.NaiveDistributed`) and distributes the 26-round Naive secp256k1 Shor circuit across **3 QPUs**:

```mermaid
flowchart LR
    QPU1["QPU 1: A-Register & IQFT-A (258 qubits)"]
    QPU0["QPU 0: Oracle Engine (206,624 qubits)"]
    QPU2["QPU 2: B-Register & IQFT-B (258 qubits)"]

    QPU1 <-->|"512 EPR pairs / round (256 in + 256 out)"| QPU0
    QPU2 <-->|"512 EPR pairs / round (256 in + 256 out)"| QPU0
```

- **QPU 0 (Oracle Engine — 206,624 qubits)**: holds the secp256k1 elliptic-curve scalar-multiplication oracle workspace and register staging wires.
- **QPU 1 (A-Register & IQFT-A — 258 qubits)**: prepares the 256-qubit `a` superposition register, teleports it into QPU 0 for the oracle query, receives it back via teleportation, and executes the local inverse QFT and readout (256 register qubits + 2 communication buffer qubits).
- **QPU 2 (B-Register & IQFT-B — 258 qubits)**: mirrors QPU 1 for the 256-qubit `b` register and local IQFT-B (256 register qubits + 2 communication buffer qubits).

### Verified Resource Summary (26 Rounds)

| Metric | Per Round | Total (26 Rounds) |
|---|---:|---:|
| `tModel` (`score_tModel`) | 343,001,514,760,448 | **8,918,039,383,771,648** |
| `allGates` | 139,264,031,910,912 *(139,264,031,904,768 + 6,144 teleport)* | **3,620,864,829,683,712** |
| `entanglement` (cross-QPU EPR pairs) | 1,024 *(512 A-reg + 512 B-reg)* | **26,624** |
| `numQpus` | 3 | **3** |
| `maxQubitsPerQpu` | 206,624 *(QPU 0)* | **206,624** |
| `measurements` | 209,700 *(2,048 teleport + 512 readout + 207,140 reset)* | **5,452,200** |
| `toffoli` (extended upper bound) | — | **1,274,005,626,253,092** |
| `nonClifford` (extended upper bound) | — | **3,620,864,829,683,712** |

> [!NOTE]
> Exact `allGates` and `measurements` totals are checked directly by the Lean kernel in `ShorECDLP.Submission.Naive.Distributed.Certificate` (`distributedNaiveBounds` and `distributedNaiveExtendedBounds`). If the baseline's per-round reset or teleportation schedule changes, the kernel-checked `distributedNaiveBounds` values are authoritative.

### Comparison: Single-QPU vs. 3-QPU Distributed Naive

| Metric | Single-QPU Naive | 3-QPU Distributed Naive | Delta |
|---|---:|---:|---:|
| `tModel` | 8,918,039,383,771,648 | 8,918,039,383,771,648 | 0 |
| `allGates` | 3,620,864,829,523,968 | 3,620,864,829,683,712 | +159,744 |
| `entanglement` (EPR pairs) | 0 | 26,624 | +26,624 |
| `numQpus` | 1 | 3 | +2 |
| `maxQubitsPerQpu` | 206,624 | 206,624 | 0 |
| `measurements` | 5,385,536 | 5,452,200 | +66,664 |

---

## 8. 8-QPU Shared-Control Cat-State Batched Yukon #1 (`Schedule27Distributed`)

The active entrant in `ShorECDLP.Submission.Entrant.Main` compiles the Yukon #1 secp256k1 Shor submission (`Schedule27Actual`, `1,355` logical qubits, `159,375,397` T-model) onto **8 balanced QPUs** (`maxQubitsPerQpu = 172` — a **7.9× reduction** in per-QPU qubit capacity vs. single-QPU Yukon #1 and **2× smaller** than the 4-QPU unbatched compiler) while **simultaneously reducing inter-QPU entanglement by 5.6×** (`9,000,000,000 → 1,600,000,000` EPR pairs).

### Shared-Control Cat-State Batched Compiler (`BatchedCompiler.lean`)

In `Schedule27`, the dominant entanglement bottlenecks under per-gate compilation (`DistributedCompiler.lean`) are the QROM/table-lookup fan-outs (`ss2Compiled`, `ss3Compiled`, `compiledFixup16`, `compiledFixup17`), where a single unary-address control qubit `c` on QPU 0 drives `256` to `512` consecutive `CX` or classically-controlled `CZ` (`H; CX; H`) gates targeting remote QPUs.

Instead of paying `1` EPR pair per remote gate, `BatchedCompiler.lean` formally proves a **shared-control cat-state batching pass** (`compileBatchedEntry_certificate`):

1. **Burst detection**: scans contiguous `CX` bursts (from `portLeaf` / `clCXWord`) and 4-gate `mixedCX` bursts (`H t; recordGate CX(c,t); H t` from `recordLeaf`) sharing the same control qubit `c`.
2. **Cat-state fan-out (`1` EPR pair per touched remote QPU, not per gate)**: creates at most one cat-entangled proxy on each distinct remote QPU touched by the burst (`≤ 7` EPR pairs across all 8 QPUs, regardless of whether the burst hits `256` or `512` target wires!), executes all burst gates locally against each QPU's proxy, and uncomputes the cat state cleanly via X-basis measurement + LOCC `Z` correction.
3. **Exact Born-mass & zero T-model overhead**: all cat-entangler / disentangler steps are Clifford-only (`tModel` unchanged at `159,375,397`), and `compileBatchedEntry_certificate` lifts the single-QPU `Schedule27Actual.certificate` into an end-to-end `DistributedCertificate` with identical secp256k1 recovery probability (`≥ 99 %`).

This achieves a concrete positive example where **total qubits increase slightly** (`1,355 → 1,363 → 1,371` due to `2` comm ancillae per QPU), **per-QPU qubit capacity drops sharply** (`1,355 → 341 → 172`), AND **cross-QPU entanglement drops by 5.6×** (`9.0B → 1.6B`) at the same time.

### Semantic 8-QPU Partition (`Schedule27Distributed.lean`)

Total physical qubits: `1,371` (`1,355` logical data wires + `16` reusable communication ancillae, 2 per QPU):

- **QPU 0 (`170 + 2 = 172` qubits)**: global control & unary-address hub (`0..130` incl. `qWire`, `yWire`, `cl0`, `cl1`; `836..872` incl. `rootWire`, `guardWire`, `pathBank15`, `bankW 17`, `fixPaths8/9`, `fixScratch`; `1044..1045` `ybCl0/1`). Keeps unary address trees, `signEncode`/`signDecode`, `r0Prepare` / readout / reset, and classical Y-blinding engines local (`0` ebits).
- **QPUs 1–4 (`172, 172, 171, 171` qubits)**: four 64-bit limb-aligned slices pairing corresponding 64-bit limbs of `pointX` (`263..518`) and `pointY` (`580..835`) with arithmetic workspace.
- **QPUs 5–7 (`171, 171, 171` qubits)**: `hot8_1355` / `hot9_1355` measured-clear target banks and Y-blinding workspace.

### Comparison: Single-QPU vs. 3-QPU Naive vs. 4-QPU Unbatched vs. 8-QPU Batched

| Metric | Yukon #1 Single-QPU | 3-QPU Naive | 4-QPU Unbatched (`a640371`) | **8-QPU Batched (`Schedule27Distributed`)** |
|---|---:|---:|---:|---:|
| `numQpus` | 1 | 3 | 4 | **8** |
| Total qubits (data + comm) | 1,355 | 207,140 | 1,363 | **1,371** (`1,355 + 16`) |
| `maxQubitsPerQpu` | 1,355 | 206,624 | 341 (`341..340`) | **172** (`172, 172, 172, 171×5`) |
| `tModel` (`score_tModel`) | 159,375,397 | 8,918,039,383,771,648 | 159,375,397 | **159,375,397** (0 T-overhead) |
| `entanglement` (EPR pairs) | 0 | 26,624 | 9,000,000,000 | **1,600,000,000** (**5.6× less**) |
| `allGates` | ≤ 1,000,000,000,000 | 3,620,864,829,683,712 | 1,054,000,000,000 | **1,010,000,000,000** (`10¹² + 6 × 1.6×10⁹`) |
| `measurements` | 7,900,000,000 | 5,452,200 | 25,900,000,000 | **11,100,000,000** (`7.9×10⁹ + 2 × 1.6×10⁹`) |
| Recovery probability | ≥ 99% | ≥ 99% | ≥ 99% | **≥ 99%** |

> [!NOTE]
> `tModel` counts only non-Clifford gates (`CCX = 7`, `P = 1`; `X`, `H`, `CX` cost `0`), whereas `allGates` counts every primitive gate including Cliffords. In `Schedule27Distributed`, `10¹²` of `allGates` comes from the upstream single-QPU `full27Cat_slots` Clifford-dominated upper bound, and the remaining `≤ 10 × 10⁹` comes from the `6` Clifford gates per cat-entangler ebit (`6 × 1.6 × 10⁹ = 9.6 × 10⁹`).
