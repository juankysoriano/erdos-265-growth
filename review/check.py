"""Replay the audit and test the statement against Formal Conjectures.

Run after 'lake build'. This script uses no network access.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = "98b5c58d0366b61349befcf10932a46de497fdaee1a5990bef6b1ea13f2a912a"
NAMES = {
    "Shifted.root_exists",
    "Shifted.root_unique",
    "Shifted.pair_bounds",
    "Shifted.ceiling",
    "Shifted.shifted_denominator_ceiling",
    "Shifted.frequently_ceiling",
    "Erdos265.envelope_bound",
    "Spikes.prescribed_spikes",
    "Erdos265.subcritical_spikes",
}
SAMPLE = """import SpikeBridge

example : Shifted.cubic (1677/1000) < 0 := by norm_num [Shifted.cubic]
example : Shifted.cubic (1678/1000) > 0 := by norm_num [Shifted.cubic]
example : 1 / ((1000001:ℝ) * 1000000) < Spikes.Y := by norm_num [Spikes.Y]
example : Spikes.Y < 1 / ((1000000:ℝ) * 999999) := by norm_num [Spikes.Y]
"""


def need(success, message):
    if not success:
        raise ValueError(message)


def compare(path):
    need(hashlib.sha256(path.read_bytes()).hexdigest() == UPSTREAM, "upstream digest")
    ref = path.read_text(encoding="utf-8")
    local = (ROOT / "lean/Envelope.lean").read_text(encoding="utf-8")
    start = "/-- A strictly increasing sequence of positive integers for which"
    segment = ref[ref.index(start):ref.index("def erdos_265.answer")]
    need(segment in local and "def IsRationalPairSequence " in segment, "definition differs")
    print("PASS  upstream definition and docstring agree byte for byte")


def check():
    for path in sorted((ROOT / "lean").glob("*.lean")):
        need(not re.search(r"\b(sorry|admit|axiom|run_tac|native_decide|unsafe|implemented_by)\b",
                           path.read_text(encoding="utf-8")), f"inspect {path.name}")
    result = subprocess.run(["lake", "env", "lean", "lean/GrowthAudit.lean"], cwd=ROOT,
                            check=True, stdout=subprocess.PIPE, text=True)
    lines = [line for line in result.stdout.splitlines() if "depends on axioms" in line]
    expected = {f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in NAMES}
    need(set(lines) == expected and len(lines) == len(expected), result.stdout)
    print(result.stdout.strip())

    # Confirm the sample compiles, then make one false assertion per run.
    with tempfile.TemporaryDirectory() as temp:
        probe = Path(temp) / "Probe.lean"
        for label, src in [
            ("valid bounds and first step", SAMPLE),
            ("wrong cubic sign", SAMPLE.replace("1677/1000", "1679/1000")),
            ("wrong first denominator", SAMPLE.replace("1000001:ℝ) * 1000000",
                                                        "1000000:ℝ) * 999999")),
        ]:
            probe.write_text(src, encoding="utf-8")
            check = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if src == SAMPLE:
                need(check.returncode == 0, check.stdout)
                print("PASS  Lean accepted", label)
            else:
                need(check.returncode != 0 and "⊢ False" in check.stdout and
                     check.stdout.count("error:") == 1, check.stdout)
                print("PASS  Lean rejected", label)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path)
    args = parser.parse_args()
    if args.upstream:
        compare(args.upstream)
    check()
