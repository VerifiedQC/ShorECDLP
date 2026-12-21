# ShorECDLP (Distributed Multi-QPU)

> **Challenge:** see [docs/CHALLENGE.md](docs/CHALLENGE.md) for the verified distributed-circuit challenge (with Eigen Labs) and [docs/DISTRIBUTED.md](docs/DISTRIBUTED.md) for the distributed multi-QPU model. Apache 2.0, see `LICENSE` and `NOTICE`.

A verified, end-to-end resource estimate for Shor's algorithm on the **elliptic-curve
discrete-logarithm problem (ECDLP)** over **secp256k1** — the quantum attack on ECDSA
as used by Bitcoin — extended to a **distributed multi-QPU setting**.

## What this is

The deliverable is a distributed multi-QPU circuit family we *construct* together with
machine-checked theorems about **that exact same circuit**:

- **functional correctness**, end-to-end (for every public point `Q = d • G ≠ 0` on
  secp256k1, the circuit implements the ECDLP period-finding oracle and recovers `d`
  with probability ≥ 99 %);
- **physical QPU locality** (every quantum gate executes locally within a single QPU,
  with cross-QPU interaction restricted to explicit EPR generation and LOCC classical
  feed-forward); and
- **end-to-end distributed resource bounds**, all proved on the same `DistributedEntry`:
  - **gate counts** (abstract T-model count `tModel` and total primitive gates `allGates`,
    plus derived/optional Toffoli and non-Clifford upper bounds),
  - **quantum entanglement amount** (`entanglement`, counted in cross-QPU EPR pairs),
  - **number of QPUs** (`numQpus`),
  - **maximum logical qubits per QPU** (`maxQubitsPerQpu`), and
  - **total measurements** (`measurements`).

The point is the *kind of evidence*, not the size of the number: the counted distributed
circuit is the very circuit proved correct (one and the same program term). That is the
substantive difference from resource estimates that transcribe a formula as an assumption,
or that rely on executable checks rather than machine-checked proof.

## Scope of this version

The `Submission/Naive` tree provides both the single-QPU Naive construction and the
**3-QPU Distributed Naive secp256k1 baseline** (`ShorECDLP.Submission.Naive.Distributed.Certificate`):

- **QPU 0 (Oracle Engine)**: 206,624 qubits
- **QPU 1 (A-Register & IQFT-A)**: 258 qubits
- **QPU 2 (B-Register & IQFT-B)**: 258 qubits
- **26-round verified bounds**: `tModel` = 8,918,039,383,771,648; `allGates` = 3,620,864,829,683,712;
  `entanglement` = 26,624 cross-QPU EPR pairs; `numQpus` = 3; `maxQubitsPerQpu` = 206,624;
  `measurements` = 5,452,200.

It is intentionally the **simplest, un-optimized** distributed construction — a starting
point using generic modular reduction, Fermat inversion, un-windowed double-and-add, and
Clifford-only quantum teleportation between register QPUs and the oracle engine. Each
alternative implementation lives in an isolated submission tree over the same shared
mathematical problem and generic framework. `Submission/2607_13816` is reserved for the
space-efficient construction from arXiv:2607.13816v2. See `ShorECDLP/Framework/CostModel.lean`
and [docs/DISTRIBUTED.md](docs/DISTRIBUTED.md) for how to read resource bounds.

## Build

```
lake exe cache get   # fetch the pinned Mathlib cache
lake build
```

Toolchain: `leanprover/lean4:v4.28.0`; Mathlib pinned to the same revision as
[VerifiedQC/ForShor](https://github.com/VerifiedQC/ForShor).

## Documentation

- [Distributed multi-QPU model, EPR semantics, and 3-QPU Naive baseline](docs/DISTRIBUTED.md)
- [Distributed verified-circuit challenge specification](docs/CHALLENGE.md)
- [Implementation plan and proof status](docs/PLAN.md)
- [Verified reversible arithmetic: a bottom-up textbook](docs/ARITHMETIC.md)
- [Arithmetic module and API guide](ShorECDLP/Submission/Naive/Arithmetic/README.md)
- [Pinned paper generator, schedules, vectors, and quarantined claims](ShorECDLP/Submission/2607_13816/REFERENCE.md)

## Status

The single-QPU Naive and 3-QPU Distributed Naive secp256k1 submissions are specified for
end-to-end machine verification of correctness, success probability, gate counts,
cross-QPU entanglement, QPU topology, and per-QPU qubit capacity for the same program.
The independent arXiv:2607.13816v2 implementation has its source split, coherent adaptive
semantics, and measurement-uncomputation canary implemented; the remaining construction
phases are tracked in [the implementation plan](docs/PLAN.md).
