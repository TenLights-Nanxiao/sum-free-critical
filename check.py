"""Run 'lake env python check.py' from the repository root (Python 3.9+).

Recheck both mathematical files, including the companion, in a clean directory.
No local olean of either file is required.
"""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def check_source(src, count):
    code = src.read_text(encoding="utf-8")
    forbidden = r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|run_tac)\b"
    if re.search(forbidden, code):
        raise SystemExit(f"{src.name} contains a forbidden token.")
    names = re.findall(r"^#print axioms (\S+)$", code, flags=re.M)
    if len(set(names)) != count or len(names) != count:
        raise SystemExit(f"Unexpected number of audit commands in {src.name}.")
    return [f"'{x}' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in names]


def main():
    base = Path(__file__).resolve().parent
    modules = {"Growth": 47, "Intervals": 57}
    expected = {m: check_source(base / (m + ".lean"), n) for m, n in modules.items()}
    all_lines = [line for m in modules for line in expected[m]]
    if (base / "audit.txt").read_text(encoding="utf-8").splitlines() != all_lines:
        raise SystemExit("Audit file and source declarations differ.")
    digest = hashlib.sha256((base / "Growth.lean").read_bytes().replace(b"\r\n", b"\n"))
    if digest.hexdigest() != "0608d1c639ccba4de307195883c697e34f196c9b87427d5e6ce95fe758d93940":
        raise SystemExit("Growth.lean differs from the companion version.")
    version = subprocess.check_output(["lean", "--version"], text=True)
    print(version.strip(), flush=True)
    if "version 4.31.0," not in version:
        raise SystemExit("This project uses Lean 4.31.0.")
    paths = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="intervals-") as work:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([work] + paths))
        shutil.copyfile(base / "lean-toolchain", Path(work) / "lean-toolchain")
        for m in modules:
            src = base / (m + ".lean")
            shutil.copyfile(src, Path(work) / src.name)
            print(f"Elaborating {src.name} from source ...", flush=True)
            run = subprocess.run(["lean", "--trust=0", "-DwarningAsError=true", "-j", "5",
                                  "-s", "65536", "-o", m + ".olean", src.name],
                                 cwd=work, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True, encoding="utf-8")
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            if sorted(run.stdout.splitlines()) != sorted(expected[m]):
                raise SystemExit(f"Unexpected axiom report for {m}.")
            print(f"Replaying the declarations of {m} ...", flush=True)
            subprocess.run(["leanchecker", "--verbose", m], cwd=work, env=env, check=True)
    print(f"PASS. Both source checks, {len(all_lines)} reports and both module replays.")


if __name__ == "__main__":
    main()

