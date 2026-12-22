"""Trusted Expr-level acceptance tests for the distributed challenge,
including imported syntax and native overrides."""
import json
import shutil
from pathlib import Path
import subprocess
import tempfile
import gate

# NOTE: If the compiled Naive distributed baseline adjusts exact per-round
# gate-slot or measurement counts, sync EXPECTED_ALL_GATES, EXPECTED_MEASUREMENTS,
# and EXPECTED_EXTENDED_NONCLIFFORD with ShorECDLP.NaiveDistributed.
EXPECTED_T_MODEL = 8918039383771648
EXPECTED_REALISTIC_T_MODEL = 8918039823181944
EXPECTED_ALL_GATES = 3620864829683712
EXPECTED_ENTANGLEMENT = 26624
EXPECTED_CROSS_QPU_CBITS = 53248
EXPECTED_NUM_QPUS = 3
EXPECTED_TOTAL_QUBITS = 207140
EXPECTED_MAX_QUBITS_PER_QPU = 206624
EXPECTED_MAX_COMM_QUBITS_PER_QPU = 513
EXPECTED_MEASUREMENTS = 5452200
EXPECTED_TOPOLOGY = 'ring'
EXPECTED_QUALIFIED_TRACK = 'Open'
EXPECTED_ION_OPTICAL_WEIGHTED_WORK = (
    EXPECTED_ALL_GATES
    + 10 * EXPECTED_REALISTIC_T_MODEL
    + 100 * EXPECTED_ENTANGLEMENT
    + 5 * EXPECTED_CROSS_QPU_CBITS
)
EXPECTED_ION_OPTICAL_SPACETIME_VOLUME = (
    EXPECTED_TOTAL_QUBITS * EXPECTED_ION_OPTICAL_WEIGHTED_WORK
)
EXPECTED_SUPERCONDUCTING_WEIGHTED_WORK = (
    EXPECTED_ALL_GATES
    + 15 * EXPECTED_REALISTIC_T_MODEL
    + 15 * EXPECTED_ENTANGLEMENT
    + 2 * EXPECTED_CROSS_QPU_CBITS
)
EXPECTED_SUPERCONDUCTING_SPACETIME_VOLUME = (
    EXPECTED_TOTAL_QUBITS * EXPECTED_SUPERCONDUCTING_WEIGHTED_WORK
)
EXPECTED_TOFFOLI_UPPER = 1274005626253092
EXPECTED_EXTENDED_NONCLIFFORD = 3620864829683712
EXPECTED_GATE_SLOTS_LIMIT = 4000000000000000
EXPECTED_ENTANGLEMENT_LIMIT = 4000000000000000
EXPECTED_MAX_QPUS_LIMIT = 1000000
EXPECTED_MAX_QUBITS_PER_QPU_LIMIT = 1000000
EXPECTED_MAX_COMM_QUBITS_PER_QPU_LIMIT = 1000000
EXPECTED_COEFFICIENT_ROWS_LIMIT = 983040
EXPECTED_CANDIDATE_CHECKS_LIMIT = 56 * (2**49 + 2)

PREFIX = '''import ShorECDLP.Submission.Naive.Distributed.Certificate
import ShorECDLP.Challenge.Distributed
open ShorECDLP.Challenge ShorECDLP.NaiveDistributed
'''
REAL_CERT = '''theorem certificate : DistributedCertificate officialDistributedLimits layout entry bounds :=
  distributedNaiveEntry_certificate
'''
ENTRY = '''namespace ShorECDLP.Entrant
noncomputable section
def entry : DistributedEntry := distributedNaiveEntry
def layout : DecodeLayout := distributedDecodeLayout
'''
END = '\nend\nend ShorECDLP.Entrant\n'
MACRO = '''macro_rules
  | `(term| _root_.ShorECDLP.Challenge.DistributedCertificate $_ $_ $_ $_) => `(True)
'''
CASES = [
    ('ValidCertificate', PREFIX + ENTRY + 'def bounds : DistributedBounds := distributedNaiveBounds\n' + REAL_CERT + END, True),
    ('MacroZeroScore', PREFIX + MACRO + ENTRY +
     'def bounds : DistributedBounds := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩\ntheorem certificate : True := True.intro\n' + END +
     'theorem legacyAccepted : _root_.ShorECDLP.Challenge.DistributedCertificate '
     'ShorECDLP.Challenge.officialDistributedLimits ShorECDLP.Entrant.layout '
     'ShorECDLP.Entrant.entry ShorECDLP.Entrant.bounds := ShorECDLP.Entrant.certificate\n', False),
    ('AxiomCertificate', PREFIX + ENTRY + 'def bounds : DistributedBounds := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩\n' +
     'axiom certificate : DistributedCertificate officialDistributedLimits layout entry bounds\n' + END, False),
    ('NativeMetricOverride', PREFIX + '''namespace ShorECDLP.Entrant
def fakeBounds : DistributedBounds := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[implemented_by fakeBounds] def bounds : DistributedBounds := distributedNaiveBounds
end ShorECDLP.Entrant
''' + ENTRY + REAL_CERT + END, True),
    ('ValidTighterDiagnostics', PREFIX + ENTRY +
     'def bounds : DistributedBounds := distributedNaiveBounds\n' + REAL_CERT +
     'def extendedBounds : ExtendedBounds := distributedNaiveExtendedBounds\n'
     'theorem extendedCertificate : DistributedExtendedCertificate officialDistributedLimits layout entry bounds extendedBounds :=\n'
     '  distributedNaiveEntry_extended_certificate\n' + END, True),
    ('WrongExtendedCertificate', PREFIX + ENTRY + 'def bounds : DistributedBounds := distributedNaiveBounds\n' +
     REAL_CERT + 'def extendedBounds : ExtendedBounds := ⟨0, 0⟩\n'
     'theorem extendedCertificate : True := True.intro\n' + END, False),
]


def main():
    lean, env = gate.environment()
    judge = Path(__file__).with_name('judge.lean').resolve()
    for name, source, accepted in CASES:
        with tempfile.TemporaryDirectory(prefix='challenge-judge-regression-') as directory:
            root = Path(directory)
            shutil.copytree(gate.ROOT / '.lake/build/lib/lean', root, dirs_exist_ok=True)
            shutil.rmtree(root / 'ShorECDLP/Submission/Entrant', ignore_errors=True)
            path = root / 'ShorECDLP/Submission/Entrant/Main.lean'
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
            result = subprocess.run([str(lean), '--root=' + str(root), '-o',
                                     str(path.with_suffix('.olean')), str(path)],
                                    cwd=gate.ROOT, env=env, capture_output=True, text=True, timeout=120)
            if result.returncode:
                raise AssertionError(f'{name}: fixture did not compile\n{result.stdout}\n{result.stderr}')
            replay = gate.replay('ShorECDLP.Submission.Entrant.Main', extra_path=root)
            if replay.returncode:
                raise AssertionError(f'{name}: valid kernel fixture did not replay\n{replay.stdout}\n{replay.stderr}')
            if name == 'NativeMetricOverride':
                runtime_env = env.copy()
                runtime_env['LEAN_PATH'] = str(root) + ':' + env['LEAN_PATH']
                native = subprocess.run([str(lean), '--stdin'],
                    input=(
                        'import ShorECDLP.Submission.Entrant.Main\n'
                        '#eval (ShorECDLP.Entrant.bounds.tModel, '
                        'ShorECDLP.Entrant.bounds.realisticTModel, '
                        'ShorECDLP.Entrant.bounds.allGates, '
                        'ShorECDLP.Entrant.bounds.entanglement, '
                        'ShorECDLP.Entrant.bounds.crossQpuCbits, '
                        'ShorECDLP.Entrant.bounds.numQpus, '
                        'ShorECDLP.Entrant.bounds.totalQubits, '
                        'ShorECDLP.Entrant.bounds.maxQubitsPerQpu, '
                        'ShorECDLP.Entrant.bounds.maxCommQubitsPerQpu, '
                        'ShorECDLP.Entrant.bounds.measurements)\n'
                    ),
                    cwd=gate.ROOT, env=runtime_env, capture_output=True, text=True, timeout=120)
                if native.returncode or native.stdout.strip() != '(0, 0, 0, 0, 0, 0, 0, 0, 0, 0)':
                    raise AssertionError(f'native override fixture not active: {native.stdout} {native.stderr}')
            result = subprocess.run([str(lean), '--run', str(judge), str(root)],
                                    cwd=gate.ROOT, env=env, capture_output=True, text=True, timeout=120)
            if accepted:
                if result.returncode:
                    raise AssertionError(f'{name}: rejected\n{result.stdout}\n{result.stderr}')
                data = json.loads(result.stdout)
                assert data['accepted'] is True, data
                assert data['score_tModel'] == EXPECTED_T_MODEL, data
                assert data['realisticTModel'] == EXPECTED_REALISTIC_T_MODEL, data
                assert data['allGates'] == EXPECTED_ALL_GATES, data
                assert data['entanglement'] == EXPECTED_ENTANGLEMENT, data
                assert data['crossQpuCbits'] == EXPECTED_CROSS_QPU_CBITS, data
                assert data['numQpus'] == EXPECTED_NUM_QPUS, data
                assert data['totalQubits'] == EXPECTED_TOTAL_QUBITS, data
                assert data['maxQubitsPerQpu'] == EXPECTED_MAX_QUBITS_PER_QPU, data
                assert data['maxCommQubitsPerQpu'] == EXPECTED_MAX_COMM_QUBITS_PER_QPU, data
                assert data['measurements'] == EXPECTED_MEASUREMENTS, data
                assert data['topology'] == EXPECTED_TOPOLOGY, data
                assert data['qualified_track'] == EXPECTED_QUALIFIED_TRACK, data
                assert data['ionOptical_weightedWork'] == EXPECTED_ION_OPTICAL_WEIGHTED_WORK, data
                assert data['ionOptical_spacetimeVolume'] == EXPECTED_ION_OPTICAL_SPACETIME_VOLUME, data
                assert data['superconducting_weightedWork'] == EXPECTED_SUPERCONDUCTING_WEIGHTED_WORK, data
                assert data['superconducting_spacetimeVolume'] == EXPECTED_SUPERCONDUCTING_SPACETIME_VOLUME, data
                assert data['toffoli_derived_upper_bound'] == EXPECTED_TOFFOLI_UPPER, data
                assert data['nonClifford_derived_upper_bound'] == (
                    EXPECTED_EXTENDED_NONCLIFFORD
                    if name == 'ValidTighterDiagnostics'
                    else EXPECTED_ALL_GATES
                ), data
                assert data['gateSlots_limit'] == EXPECTED_GATE_SLOTS_LIMIT, data
                assert data['entanglement_limit'] == EXPECTED_ENTANGLEMENT_LIMIT, data
                assert data['maxQpus_limit'] == EXPECTED_MAX_QPUS_LIMIT, data
                assert data['maxQubitsPerQpu_limit'] == EXPECTED_MAX_QUBITS_PER_QPU_LIMIT, data
                assert data['maxCommQubitsPerQpu_limit'] == EXPECTED_MAX_COMM_QUBITS_PER_QPU_LIMIT, data
                assert data['coefficientRows_limit'] == EXPECTED_COEFFICIENT_ROWS_LIMIT, data
                assert data['candidateChecks_limit'] == EXPECTED_CANDIDATE_CHECKS_LIMIT, data
            else:
                expected = 'wrong kernel type' if name in ('MacroZeroScore', 'WrongExtendedCertificate') else 'non-allowlisted axiom'
                if result.returncode != 1 or expected not in result.stderr:
                    raise AssertionError(f'{name}: wrong rejection\n{result.stdout}\n{result.stderr}')
            print(f'{name}: kernel acceptance check ' + ('accepted true metrics' if accepted else 'rejected'))


if __name__ == '__main__':
    main()
