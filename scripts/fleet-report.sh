#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake --wfail build ShorECDLP.Challenge.FleetReport >&2
lake env lean --run /dev/stdin "$@" <<'LEAN'
import ShorECDLP.Challenge.FleetReport
def main (args : List String) : IO UInt32 := do
  match ShorECDLP.Distributed.FleetReport.report args with
  | .ok csv => IO.println csv; return 0
  | .error message => IO.eprintln message; return 2
LEAN
