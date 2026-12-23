#!/usr/bin/env python3
"""Fast zero-dependency proxy evaluator for multi-QPU Schedule27 wire partitions.

Faithfully mirrors the Lean kernel-verified cost model in:
  - ShorECDLP/Submission/Entrant/Schedule27Distributed.lean  (`owner8`, `topo8`, window bounds)
  - ShorECDLP/Submission/Entrant/ArithmeticEpr.lean          (`pmDivFixedTickEpr`, `pmMulFixedTickEpr`, `pmReplayFixedTickEpr`)
  - ShorECDLP/Submission/Entrant/CbitsBounds.lean            (`HubQpuAssumptions`, `300,000,000` intrinsic cbits)
  - ShorECDLP/Submission/Entrant/BatchedCompiler.lean        (`allGates`, `measurements`, `crossQpuCbits` lifting)
  - ShorECDLP/Challenge/Distributed.lean                     (`HardwareProfile`, Track-S/M/L limits)

Evaluates any candidate wire partition `owner : 0..1354 -> 0..K-1` in milliseconds.

Partition JSON formats supported by `--partition <file.json>`:
  1. Direct list of 1,355 QPU IDs: `[q_0, q_1, ..., q_1354]`
  2. Half-open interval rules `[[start, end, qpu], ...]` covering `0..1354`
  3. Object wrapper `{"owner": [...]}` or `{"intervals": [[start, end, qpu], ...]}`
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Exact Schedule27 Constants & Physical Wire Maps (verified against Lean)
# ---------------------------------------------------------------------------

DATA_QUBITS = 1355
COMM_QUBITS_PER_QPU = 2
HUB_MAX_QPUS = 8

# Fixed Schedule27 single-QPU kernel-verified resource baselines
T_MODEL = 159_375_397
REALISTIC_T_MODEL = 160_000_000
BASE_GATE_SLOTS = 1_000_000_000_000
BASE_MEASUREMENTS = 7_900_000_000
INTRINSIC_CROSS_QPU_CBITS = 300_000_000

# secp256k1 reduction constant `cNat = 2^32 + 977`
C_NAT = (1 << 32) + 977

# Exact HubQpuAssumptions wire sets (from CbitsBounds.lean & Schedule27Core.lean)
HUB_LO_RANGE = (0, 131)      # 0..130 (qWire=0, yWire=1, cl0, cl1, ...)
HUB_CTRL_RANGE = (836, 873)  # 836..872 (rootWire, guardWire, pathBank15, spare0/1, bankW 17)
YB_CL0 = 1044
YB_CL1 = 1045

# Exact physical wire lists for `pmYReg.map pmToPhys`, `pmRReg.map pmToPhys`,
# `pmCarry.map pmToPhys`, and `pmToPhys pmSc0..pmSc5` (extracted directly from Lean).
PM_Y_REG_PHYS: Tuple[int, ...] = tuple(range(580, 580 + 256))

PM_R_REG_PHYS: Tuple[int, ...] = (
    263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
    279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294,
    295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310,
    311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326,
    327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342,
    343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358,
    359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374,
    375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390,
    391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406,
    407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 1097, 1098, 1099,
    1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115,
    1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131,
    1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147,
    1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 962, 964, 967, 969, 972, 974, 977, 979,
    982, 984, 987, 989, 992, 994, 997, 999, 1002, 1004, 1007, 1009, 1012, 1014, 1017, 1019,
    1022, 1024, 1027, 1029, 1032, 1034, 1037, 1039, 1042, 1044, 1047, 1049, 1052, 1054, 1057, 1059,
)

PM_CARRY_PHYS: Tuple[int, ...] = (
    1062, 1064, 1067, 1069, 1072, 1074, 1077, 1079, 1082, 1084, 1087, 1089, 1092, 1094, 1353, 1351,
    1348, 1346, 1343, 1341, 1338, 1336, 1333, 1331, 1328, 1326, 1323, 1321, 1318, 1316, 1313, 1311,
    1308, 1306, 1303, 1301, 1298, 1296, 1293, 1291, 1288, 1286, 1283, 1281, 1278, 1276, 1273, 1271,
    1268, 1266, 1263, 1261, 1258, 1256, 1253, 1251, 1248, 1246, 1243, 1241, 1238, 1236, 1233, 1231,
    1228, 1226, 1223, 1221, 1218, 1216, 1213, 1211, 1208, 1206, 1203, 1201, 1198, 1196, 1193, 1191,
    1188, 1186, 1183, 1181, 1178, 1176,
)

PM_SC0_PHYS = 1173
PM_SC1_PHYS = 1171
PM_SC2_PHYS = 1168
PM_SC3_PHYS = 1166
PM_SC4_PHYS = 1163
PM_SC5_PHYS = 1161

# Exact half-open interval rules for `Schedule27Distributed.owner8`
OWNER8_INTERVALS: Tuple[Tuple[int, int, int], ...] = (
    (0, 131, 0),
    (131, 173, 1),
    (173, 215, 2),
    (215, 256, 3),
    (256, 263, 4),
    (263, 327, 1),
    (327, 391, 2),
    (391, 455, 3),
    (455, 553, 4),
    (553, 580, 5),
    (580, 644, 1),
    (644, 708, 2),
    (708, 772, 3),
    (772, 836, 4),
    (836, 873, 0),
    (873, 1015, 5),
    (1015, 1044, 6),
    (1044, 1046, 0),
    (1046, 1186, 6),
    (1186, 1355, 7),
)


# ---------------------------------------------------------------------------
# Partition Builders & Loaders
# ---------------------------------------------------------------------------


def build_owner_from_intervals(intervals: Sequence[Sequence[int]]) -> List[int]:
    """Expand half-open interval rules `[[start, end, qpu], ...]` into a 1,355-wire table."""
    owner: List[Optional[int]] = [None] * DATA_QUBITS
    for idx, rule in enumerate(intervals):
        if len(rule) != 3:
            raise ValueError(f"Interval rule #{idx} must have 3 integers [start, end, qpu], got {rule!r}")
        start, end, qpu = rule
        if not (isinstance(start, int) and isinstance(end, int) and isinstance(qpu, int)):
            raise ValueError(f"Interval rule #{idx} must contain ints, got {rule!r}")
        if isinstance(start, bool) or isinstance(end, bool) or isinstance(qpu, bool):
            raise ValueError(f"Interval rule #{idx} must contain ints (not bool), got {rule!r}")
        if start < 0 or end > DATA_QUBITS or start > end:
            raise ValueError(f"Interval rule #{idx} has invalid bounds [{start}, {end}) for 0..{DATA_QUBITS - 1}")
        if qpu < 0:
            raise ValueError(f"Interval rule #{idx} has negative QPU id {qpu}")
        for w in range(start, end):
            owner[w] = qpu

    missing = [w for w, q in enumerate(owner) if q is None]
    if missing:
        preview = missing[:10]
        suffix = "..." if len(missing) > 10 else ""
        raise ValueError(f"Interval rules left {len(missing)} wires unassigned (e.g. {preview}{suffix})")
    return [int(q) for q in owner]  # type: ignore[arg-type]


def preset_owner8() -> List[int]:
    """Return the exact 1,355-element QPU assignment for `Schedule27Distributed.owner8`."""
    return build_owner_from_intervals(OWNER8_INTERVALS)


def validate_owner(owner: Sequence[int]) -> List[int]:
    """Validate a 1,355-element QPU assignment table."""
    if len(owner) != DATA_QUBITS:
        raise ValueError(f"Partition must have length {DATA_QUBITS}, got {len(owner)}")
    result: List[int] = []
    for w, q in enumerate(owner):
        if not isinstance(q, int) or isinstance(q, bool) or q < 0:
            raise ValueError(f"Wire {w} has invalid QPU id {q!r} (expected non-negative int)")
        result.append(q)
    return result


def load_partition_json(path: str) -> List[int]:
    """Load a custom partition from a JSON file (1355-element list or interval rules)."""
    with open(path, "r", encoding="utf-8") as fh:
        raw: Any = json.load(fh)

    if isinstance(raw, dict):
        if "owner" in raw:
            raw = raw["owner"]
        elif "intervals" in raw:
            return build_owner_from_intervals(raw["intervals"])
        else:
            raise ValueError("JSON object partition must contain an 'owner' or 'intervals' key")

    if not isinstance(raw, list) or len(raw) == 0:
        raise ValueError("JSON partition must be a non-empty list of 1355 ints or interval rules")

    if isinstance(raw[0], list):
        return build_owner_from_intervals(raw)
    return validate_owner(raw)


# ---------------------------------------------------------------------------
# Exact Lean `ArithmeticEpr` Evaluators
# ---------------------------------------------------------------------------


def cx_epr(own: Sequence[int], a: int, b: int) -> int:
    return 0 if own[a] == own[b] else 1


def ccx_epr(own: Sequence[int], q_own: int, a: int, b: int, t: int) -> int:
    if a == b:
        return 0 if own[a] == own[t] else 1
    oa = own[a]
    ob = own[b]
    return (
        (0 if oa == q_own else 4)
        + (0 if ob == q_own else 4)
        + (0 if q_own == own[t] else 1)
        + (0 if oa == ob else 1)
    )


def ccx_unknown_ctrl_epr(own: Sequence[int], q_own: int, a: int, b: int) -> int:
    return 5 + (0 if own[a] == q_own else 4) + (0 if q_own == own[b] else 1)


def list_zip_epr(own: Sequence[int], xs: Sequence[int], ys: Sequence[int]) -> int:
    total = 0
    for a, b in zip(xs, ys):
        if own[a] != own[b]:
            total += 1
    return total


def ccx_unknown_ctrl_zip_epr(own: Sequence[int], q_own: int, xs: Sequence[int], ys: Sequence[int]) -> int:
    total = 0
    for a, b in zip(xs, ys):
        total += 5 + (0 if own[a] == q_own else 4) + (0 if q_own == own[b] else 1)
    return total


def rotate_epr(own: Sequence[int], r: Sequence[int]) -> int:
    total = 0
    for i in range(len(r) - 1):
        if own[r[i]] != own[r[i + 1]]:
            total += 3
    return total


def majority_epr(own: Sequence[int], q_own: int, a: int, b: int, cin: int, carry: int) -> int:
    oa = own[a]
    ob = own[b]
    oc = own[cin]
    return (
        (0 if oa == ob else 2)
        + (0 if oa == oc else 2)
        + (0 if oa == own[carry] else 1)
        + ccx_epr(own, q_own, b, cin, carry)
    )


def erase_carry_epr(own: Sequence[int], a: int, b: int, cin: int) -> int:
    oa = own[a]
    ob = own[b]
    oc = own[cin]
    return (0 if oa == ob else 1) + (0 if oa == oc else 1) + (0 if ob == oc else 1)


def add_in_place_epr(
    own: Sequence[int],
    q_own: int,
    xs: Sequence[int],
    ys: Sequence[int],
    carry: Sequence[int],
    cin: int,
) -> int:
    total = 0
    nx = len(xs)
    ny = len(ys)
    nc = len(carry)
    i = 0
    cur_cin = cin
    while True:
        rx = nx - i
        ry = ny - i
        if rx >= 2 and ry >= 2 and i < nc:
            a = xs[i]
            b = ys[i]
            c = carry[i]
            total += (
                majority_epr(own, q_own, a, b, cur_cin, c)
                + erase_carry_epr(own, a, b, cur_cin)
                + (0 if own[a] == own[b] else 1)
                + (0 if own[cur_cin] == own[b] else 1)
            )
            cur_cin = c
            i += 1
        elif rx == 1 and ry == 1:
            a = xs[i]
            b = ys[i]
            total += (0 if own[a] == own[b] else 1) + (0 if own[cur_cin] == own[b] else 1)
            break
        else:
            break
    return total


def compare_lt_epr(
    own: Sequence[int],
    q_own: int,
    control: Optional[int],
    x: Sequence[int],
    y: Sequence[int],
    carry: Sequence[int],
    cin: int,
    target: int,
) -> int:
    total = 0
    nx = len(x)
    ny = len(y)
    nc = len(carry)
    i = 0
    cur_cin = cin
    while i < nx and i < ny and i < nc:
        a = x[i]
        b = y[i]
        c = carry[i]
        total += majority_epr(own, q_own, a, b, cur_cin, c) + erase_carry_epr(own, a, b, cur_cin)
        cur_cin = c
        i += 1
    if i == nx and i == ny and i == nc:
        if control is None:
            total += 0 if own[cur_cin] == own[target] else 1
        else:
            total += (0 if own[control] == own[target] else 1) + ccx_epr(own, q_own, control, cur_cin, target)
    return total


def w_chunked_add3_epr(
    own: Sequence[int],
    q_own: int,
    src: Sequence[int],
    tgt: Sequence[int],
    carry: Sequence[int],
    zpad: int,
    cin0: int,
    bc0: int,
    bc1: int,
    ov: int,
    ck: int,
) -> int:
    s0 = list(src[:86])
    s1 = list(src[86:171])
    s2 = list(src[171:])
    t0 = list(tgt[:86])
    t1 = list(tgt[86:171])
    t2 = list(tgt[171:])
    return (
        add_in_place_epr(own, q_own, s0 + [zpad], t0 + [bc0], carry, cin0)
        + add_in_place_epr(own, q_own, s1 + [zpad], t1 + [bc1], carry[:85], bc0)
        + compare_lt_epr(own, q_own, None, t0[86 - ck :], s0[86 - ck :], carry[:ck], cin0, bc0)
        + add_in_place_epr(own, q_own, s2 + [zpad], t2 + [ov], carry[:85], bc1)
        + compare_lt_epr(own, q_own, None, t1[85 - ck :], s1[85 - ck :], carry[:ck], cin0, bc1)
    )


def _xor_opt_epr(own: Sequence[int], extra: Optional[int], op: int) -> int:
    if extra is None:
        return 0
    return 0 if own[extra] == own[op] else 1


def pm_fold_selected_epr(
    own: Sequence[int],
    q_own: int,
    acc: Sequence[int],
    carry: Sequence[int],
    plus_f: int,
    plus2_f: int,
    minus_f: int,
    first_carry: int,
) -> int:
    if not acc:
        return 0
    b0 = acc[0]
    bs = acc[1:]
    total = (0 if own[plus_f] == own[b0] else 1) + (0 if own[minus_f] == own[b0] else 1)

    nb = len(bs)
    nc = len(carry)
    idx = 0
    cur_cin = first_carry
    bit_i = 1
    while True:
        rem = nb - idx
        if rem == 1:
            b = bs[idx]
            op = plus_f if ((C_NAT >> bit_i) & 1) else minus_f
            extra = plus2_f if ((C_NAT >> (bit_i - 1)) & 1) else None
            total += (
                (0 if own[op] == own[b] else 1)
                + (0 if own[cur_cin] == own[b] else 1)
                + _xor_opt_epr(own, extra, b)
            )
            break
        elif rem >= 2 and idx < nc:
            b = bs[idx]
            c = carry[idx]
            op = plus_f if ((C_NAT >> bit_i) & 1) else minus_f
            extra = plus2_f if ((C_NAT >> (bit_i - 1)) & 1) else None
            x_op = _xor_opt_epr(own, extra, op)
            # pmFoldStepEpr + pmFoldEraseEpr + pmFoldSumEpr
            total += (
                2 * x_op
                + majority_epr(own, q_own, op, b, cur_cin, c)
                + 2 * x_op
                + erase_carry_epr(own, op, b, cur_cin)
                + (0 if own[op] == own[b] else 1)
                + (0 if own[cur_cin] == own[b] else 1)
                + _xor_opt_epr(own, extra, b)
            )
            cur_cin = c
            idx += 1
            bit_i += 1
        else:
            break
    return total


def pm_div_fixed_tick_epr(own: Sequence[int], q_own: int) -> int:
    """Exact mirror of `ArithmeticEpr.pmDivFixedTickEpr (own ∘ pmToPhys) qOwn`."""
    return (
        w_chunked_add3_epr(
            own, q_own, PM_Y_REG_PHYS, PM_R_REG_PHYS, PM_CARRY_PHYS,
            PM_SC1_PHYS, PM_SC2_PHYS, PM_SC3_PHYS, PM_SC4_PHYS, PM_SC0_PHYS, 35
        )
        + pm_fold_selected_epr(
            own, q_own, PM_R_REG_PHYS[:69], PM_CARRY_PHYS[:67],
            PM_SC1_PHYS, PM_SC5_PHYS, PM_SC4_PHYS, PM_SC2_PHYS
        )
        + compare_lt_epr(
            own, q_own, None, PM_R_REG_PHYS[221:], PM_Y_REG_PHYS[221:],
            PM_CARRY_PHYS[:35], PM_SC2_PHYS, PM_SC0_PHYS
        )
        + rotate_epr(own, list(PM_R_REG_PHYS) + [PM_SC1_PHYS])
        + 2 * list_zip_epr(own, PM_Y_REG_PHYS, PM_R_REG_PHYS)
        + ccx_unknown_ctrl_zip_epr(own, q_own, PM_R_REG_PHYS, PM_Y_REG_PHYS)
        + 560
    )


def pm_mul_fixed_tick_epr(own: Sequence[int], q_own: int) -> int:
    """Exact mirror of `ArithmeticEpr.pmMulFixedTickEpr (own ∘ pmToPhys) qOwn`."""
    return (
        w_chunked_add3_epr(
            own, q_own, PM_Y_REG_PHYS, PM_R_REG_PHYS, PM_CARRY_PHYS,
            PM_SC2_PHYS, PM_SC3_PHYS, PM_SC4_PHYS, PM_SC5_PHYS, PM_SC0_PHYS, 35
        )
        + pm_fold_selected_epr(
            own, q_own, PM_R_REG_PHYS[:69], PM_CARRY_PHYS[:67],
            PM_SC0_PHYS, PM_SC4_PHYS, PM_SC3_PHYS, PM_SC5_PHYS
        )
        + compare_lt_epr(
            own, q_own, None, PM_R_REG_PHYS[221:], PM_Y_REG_PHYS[221:],
            PM_CARRY_PHYS[:35], PM_SC2_PHYS, PM_SC0_PHYS
        )
        + rotate_epr(own, list(PM_R_REG_PHYS) + [PM_SC1_PHYS])
        + 2 * list_zip_epr(own, PM_Y_REG_PHYS, PM_R_REG_PHYS)
        + ccx_unknown_ctrl_zip_epr(own, q_own, PM_R_REG_PHYS, PM_Y_REG_PHYS)
        + 575
    )


def pm_replay_fixed_tick_epr(own: Sequence[int], q_own: int) -> Tuple[int, int, int]:
    """Return `(pmDivFixedTickEpr, pmMulFixedTickEpr, pmReplayFixedTickEpr)`."""
    div_epr = pm_div_fixed_tick_epr(own, q_own)
    mul_epr = pm_mul_fixed_tick_epr(own, q_own)
    return div_epr, mul_epr, max(div_epr, mul_epr)


# ---------------------------------------------------------------------------
# HubQpuAssumptions, Track Classification, and Full Cost Model Evaluation
# ---------------------------------------------------------------------------


def check_hub_qpu_assumptions(own: Sequence[int], num_qpus: int) -> Tuple[int, bool, List[str]]:
    """Check `CbitsBounds.HubQpuAssumptions` with hub QPU `q0 = own[0]`."""
    q0 = own[0]
    violations: List[str] = []

    if num_qpus > HUB_MAX_QPUS:
        violations.append(f"numQpus={num_qpus} > {HUB_MAX_QPUS} (HubQpuAssumptions requires numQpus <= 8)")

    lo_bad = [w for w in range(*HUB_LO_RANGE) if own[w] != q0]
    if lo_bad:
        preview = lo_bad[:8]
        suffix = "..." if len(lo_bad) > 8 else ""
        violations.append(
            f"wires 0..130 not on hub q{q0}: {len(lo_bad)} violations (e.g. {preview}{suffix})"
        )

    ctrl_bad = [w for w in range(*HUB_CTRL_RANGE) if own[w] != q0]
    if ctrl_bad:
        preview = ctrl_bad[:8]
        suffix = "..." if len(ctrl_bad) > 8 else ""
        violations.append(
            f"wires 836..872 not on hub q{q0}: {len(ctrl_bad)} violations (e.g. {preview}{suffix})"
        )

    yb_bad = [w for w in (YB_CL0, YB_CL1) if own[w] != q0]
    if yb_bad:
        violations.append(f"wires 1044..1045 (ybCl0/ybCl1) not on hub q{q0}: {yb_bad}")

    return q0, (len(violations) == 0), violations


def classify_track(max_qubits_per_qpu: int, max_comm_qubits_per_qpu: int) -> str:
    """Classify partition into official Distributed Challenge tracks (matches judge.lean)."""
    if max_qubits_per_qpu <= 100 and max_comm_qubits_per_qpu <= 8:
        return "Track-S"
    if max_qubits_per_qpu <= 200 and max_comm_qubits_per_qpu <= 8:
        return "Track-M"
    if max_qubits_per_qpu <= 500 and max_comm_qubits_per_qpu <= 16:
        return "Track-L"
    return "Open"


def evaluate_partition(own: Sequence[int]) -> Dict[str, Any]:
    """Evaluate a 1,355-wire partition under the exact Schedule27 Lean cost model."""
    t0 = time.perf_counter()
    owner = validate_owner(own)
    num_qpus = max(owner) + 1

    # Per-QPU qubit histogram (data + 2 comm ports)
    data_counts = [0] * num_qpus
    for q in owner:
        data_counts[q] += 1
    total_counts = [c + COMM_QUBITS_PER_QPU for c in data_counts]

    total_qubits = DATA_QUBITS + COMM_QUBITS_PER_QPU * num_qpus
    max_qubits_per_qpu = max(total_counts)
    max_comm_qubits_per_qpu = COMM_QUBITS_PER_QPU
    qualified_track = classify_track(max_qubits_per_qpu, max_comm_qubits_per_qpu)

    # HubQpuAssumptions check
    hub_qpu, hub_ok, hub_violations = check_hub_qpu_assumptions(owner, num_qpus)

    # Exact ArithmeticEpr tick evaluation
    pm_div_tick, pm_mul_tick, pm_replay_tick = pm_replay_fixed_tick_epr(owner, hub_qpu)

    # Certified Schedule27BatchedEpr bound formula
    pm_div_phys_bound = 4_840_000 + 453 * pm_replay_tick
    pm_mul_phys_bound = 4_840_000 + 453 * pm_replay_tick
    per_window_k16 = (
        10_800
        + 1_000_000
        + 25_000
        + 840_000
        + 25_800
        + 1_950_000
        + pm_div_phys_bound
        + pm_mul_phys_bound
    )
    per_window_k17 = per_window_k16 + 865_000
    entanglement_exact = 24 * per_window_k16 + 3 * per_window_k17 + 1924

    # BatchedCompiler + CbitsBounds lifted resource bounds
    cross_qpu_cbits_bound = 2 * entanglement_exact + INTRINSIC_CROSS_QPU_CBITS
    measurements_bound = BASE_MEASUREMENTS + 2 * entanglement_exact
    all_gates_bound = BASE_GATE_SLOTS + 6 * entanglement_exact

    # HardwareProfile metrics (matches ShorECDLP/Challenge/Distributed.lean & judge.lean)
    ion_optical_weighted_work = (
        all_gates_bound
        + 10 * REALISTIC_T_MODEL
        + 100 * entanglement_exact
        + 5 * cross_qpu_cbits_bound
    )
    ion_optical_spacetime_volume = total_qubits * ion_optical_weighted_work

    superconducting_weighted_work = (
        all_gates_bound
        + 15 * REALISTIC_T_MODEL
        + 15 * entanglement_exact
        + 2 * cross_qpu_cbits_bound
    )
    superconducting_spacetime_volume = total_qubits * superconducting_weighted_work

    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    return {
        "numQpus": num_qpus,
        "totalQubits": total_qubits,
        "maxQubitsPerQpu": max_qubits_per_qpu,
        "maxCommQubitsPerQpu": max_comm_qubits_per_qpu,
        "qualified_track": qualified_track,
        "qpuDataQubits": data_counts,
        "qpuTotalQubits": total_counts,
        "hubQpu": hub_qpu,
        "hubAssumptionsOk": hub_ok,
        "hubViolations": hub_violations,
        "tModel": T_MODEL,
        "realisticTModel": REALISTIC_T_MODEL,
        "pmDivFixedTickEpr": pm_div_tick,
        "pmMulFixedTickEpr": pm_mul_tick,
        "pmReplayFixedTickEpr": pm_replay_tick,
        "pmDivPhys_bound": pm_div_phys_bound,
        "pmMulPhys_bound": pm_mul_phys_bound,
        "per_window_k16": per_window_k16,
        "per_window_k17": per_window_k17,
        "entanglement_exact": entanglement_exact,
        "crossQpuCbits_bound": cross_qpu_cbits_bound,
        "measurements_bound": measurements_bound,
        "allGates_bound": all_gates_bound,
        "ionOptical_weightedWork": ion_optical_weighted_work,
        "ionOptical_spacetimeVolume": ion_optical_spacetime_volume,
        "superconducting_weightedWork": superconducting_weighted_work,
        "superconducting_spacetimeVolume": superconducting_spacetime_volume,
        "eval_ms": round(elapsed_ms, 3),
    }


def run_verify_owner8() -> None:
    """Self-test asserting exact integer agreement with Lean's `owner8` verification."""
    res = evaluate_partition(preset_owner8())
    checks = [
        ("numQpus == 8", res["numQpus"] == 8, res["numQpus"]),
        ("totalQubits == 1371", res["totalQubits"] == 1371, res["totalQubits"]),
        ("maxQubitsPerQpu == 172", res["maxQubitsPerQpu"] == 172, res["maxQubitsPerQpu"]),
        ("qpuTotalQubits == [172,172,172,171,171,171,171,171]",
         res["qpuTotalQubits"] == [172, 172, 172, 171, 171, 171, 171, 171], res["qpuTotalQubits"]),
        ("qualified_track == 'Track-M'", res["qualified_track"] == "Track-M", res["qualified_track"]),
        ("hubAssumptionsOk == True", res["hubAssumptionsOk"] is True, res["hubViolations"]),
        ("pmDivFixedTickEpr == 10783", res["pmDivFixedTickEpr"] == 10783, res["pmDivFixedTickEpr"]),
        ("pmMulFixedTickEpr == 10798", res["pmMulFixedTickEpr"] == 10798, res["pmMulFixedTickEpr"]),
        ("pmReplayFixedTickEpr == 10798", res["pmReplayFixedTickEpr"] == 10798, res["pmReplayFixedTickEpr"]),
        ("entanglement_exact <= 635000000", res["entanglement_exact"] <= 635_000_000, res["entanglement_exact"]),
        ("crossQpuCbits_bound <= 1570000000", res["crossQpuCbits_bound"] <= 1_570_000_000, res["crossQpuCbits_bound"]),
        ("measurements_bound <= 9170000000", res["measurements_bound"] <= 9_170_000_000, res["measurements_bound"]),
        ("allGates_bound <= 1004000000000", res["allGates_bound"] <= 1_004_000_000_000, res["allGates_bound"]),
    ]
    failed = [(desc, got) for desc, ok, got in checks if not ok]
    if failed:
        for desc, got in failed:
            print(f"[FAIL] {desc} (got {got!r})", file=sys.stderr)
        sys.exit(1)


def format_report(res: Dict[str, Any], label: str) -> str:
    hist = ", ".join(
        f"q{i}:{tot} ({dat}+{COMM_QUBITS_PER_QPU})"
        for i, (dat, tot) in enumerate(zip(res["qpuDataQubits"], res["qpuTotalQubits"]))
    )
    hub_status = f"PASS (hub=q{res['hubQpu']})" if res["hubAssumptionsOk"] else f"FAIL (hub=q{res['hubQpu']})"
    lines = [
        f"=== Schedule27 Distributed Proxy Evaluation ({label}) ===",
        f"Topology         : {res['numQpus']} QPUs | totalQubits={res['totalQubits']:,} | "
        f"maxQubitsPerQpu={res['maxQubitsPerQpu']} | maxCommQubitsPerQpu={res['maxCommQubitsPerQpu']} | "
        f"track={res['qualified_track']}",
        f"Per-QPU qubits   : {hist}",
        f"HubQpuAssumptions: {hub_status}",
    ]
    for v in res["hubViolations"]:
        lines.append(f"  [violation] {v}")
    lines.extend([
        f"ArithmeticEpr    : pmDivFixedTickEpr={res['pmDivFixedTickEpr']:,} | "
        f"pmMulFixedTickEpr={res['pmMulFixedTickEpr']:,} | "
        f"pmReplayFixedTickEpr={res['pmReplayFixedTickEpr']:,}",
        f"PM Replay Bounds : pmDivPhys={res['pmDivPhys_bound']:,} | pmMulPhys={res['pmMulPhys_bound']:,}",
        f"Per-Window EPR   : k16={res['per_window_k16']:,} | k17={res['per_window_k17']:,}",
        f"Certified Bounds :",
        f"  tModel                      = {res['tModel']:,}",
        f"  realisticTModel             = {res['realisticTModel']:,}",
        f"  entanglement_exact          = {res['entanglement_exact']:,}",
        f"  crossQpuCbits_bound         = {res['crossQpuCbits_bound']:,}",
        f"  measurements_bound          = {res['measurements_bound']:,}",
        f"  allGates_bound              = {res['allGates_bound']:,}",
        f"Hardware Profiles:",
        f"  ionOptical_weightedWork     = {res['ionOptical_weightedWork']:,}",
        f"  ionOptical_spacetimeVolume  = {res['ionOptical_spacetimeVolume']:,}",
        f"  superconducting_weightedWork    = {res['superconducting_weightedWork']:,}",
        f"  superconducting_spacetimeVolume = {res['superconducting_spacetimeVolume']:,}",
        f"Eval Time        : {res['eval_ms']:.3f} ms",
    ])
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Fast zero-dependency proxy evaluator for multi-QPU Schedule27 wire partitions.",
    )
    src = parser.add_mutually_exclusive_group()
    src.add_argument(
        "--preset",
        choices=["owner8"],
        help="Use a built-in partition preset (currently: owner8).",
    )
    src.add_argument(
        "--partition",
        metavar="JSON_FILE",
        help="Path to JSON partition file (1355-int list or [[start, end, qpu], ...] half-open intervals).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output.",
    )
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Run built-in self-test asserting exact integer match against Lean's owner8 certificate.",
    )
    args = parser.parse_args(argv)

    if args.verify:
        run_verify_owner8()

    if args.partition is not None:
        owner = load_partition_json(args.partition)
        label = args.partition
    else:
        owner = preset_owner8()
        label = args.preset or "owner8"

    res = evaluate_partition(owner)
    if args.verify:
        res["verify_passed"] = True

    if args.json:
        print(json.dumps(res, indent=2))
    else:
        print(format_report(res, label))
        if args.verify:
            print("Self-test --verify: PASS (exact match with Lean owner8)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
