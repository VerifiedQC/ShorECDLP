#!/usr/bin/env python3
"""Check fleet and delay reports against fixed microsecond fixtures."""
import csv
import subprocess
from pathlib import Path
from decimal import Decimal, InvalidOperation


ROOT = Path(__file__).resolve().parents[1]
PROFILES = {
    "single": (1, 272_338_560),
    "shared": (13, 20_949_120),
    "independent": (37, 20_949_120),
}
QUBITS = 1457


def seconds(microseconds):
    return Decimal(microseconds) / 1_000_000


def check(filename, expected, *args):
    path = ROOT / "docs" / filename
    actual = subprocess.check_output(["bash", "scripts/fleet-report.sh", *args], cwd=ROOT)
    if actual != path.read_bytes():
        raise SystemExit(f"{path}: checked-in CSV differs from the Lean report")
    header = ["profile", *next(iter(expected.values()))]
    remaining = set(expected)
    with open(path, newline="", encoding="utf-8") as stream:
        rows = csv.DictReader(stream)
        if rows.fieldnames != header:
            raise SystemExit(f"{path}: expected header {header}, got {rows.fieldnames}")
        for row in rows:
            profile = row["profile"]
            if profile not in remaining:
                raise SystemExit(f"{path}: unexpected or duplicate profile {profile!r}")
            remaining.remove(profile)
            if None in row or None in row.values():
                raise SystemExit(f"{path}: wrong number of fields for {profile}")
            for field, want in expected[profile].items():
                raw = row[field]
                try:
                    matches = raw == want if isinstance(want, str) else Decimal(raw) == want
                except InvalidOperation:
                    matches = False
                if not matches:
                    raise SystemExit(f"{path}: {profile}.{field} expected {want}, got {raw!r}")
    if remaining:
        raise SystemExit(f"{path}: missing profiles {sorted(remaining)}")


def main():
    base, delayed = {}, {}
    for profile, (nodes, window) in PROFILES.items():
        base[profile] = dict(
            nodes=nodes,
            logical_qubits_per_node=QUBITS,
            fleet_logical_qubits=nodes * QUBITS,
            cross_node_bell_pairs="unknown" if profile == "shared" else 0,
            total_t_gates="unknown",
            window_seconds=seconds(window),
            machine_seconds=seconds(nodes * window),
            logical_qubit_seconds=seconds(nodes * QUBITS * window),
        )
        held_min, held_max = window + 250_000, window + 750_000
        delayed[profile] = dict(
            elapsed_min_s=seconds(held_min + 100_000),
            elapsed_max_s=seconds(held_max + 300_000),
            machine_min_s=seconds(nodes * held_min),
            machine_max_s=seconds(nodes * held_max),
            logical_qubit_min_s=seconds(nodes * QUBITS * held_min),
            logical_qubit_max_s=seconds(nodes * QUBITS * held_max),
        )
    check("fleet-window.csv", base)
    check("fleet-delay-example.csv", delayed, "--extra-us", "250000", "750000", "100000", "300000")
    print("Fleet report tables match Lean output and the independent resource calculation.")


if __name__ == "__main__":
    main()
