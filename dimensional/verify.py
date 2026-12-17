"""Integrity, exact tables and optional Lean reproduction. See README.md."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
four = here.parent / "lean-star"
high = here / "lean"
axioms = {"propext", "Classical.choice", "Quot.sound"}

def check(value, message):
    if not value:
        raise SystemExit(message)

def hashes(folder):
    entries = (folder / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    for line in entries:
        digest, filename = line.split("  ", 1)
        data = (folder / filename).read_bytes()
        check(hashlib.sha256(data).hexdigest() == digest, "Changed file " + filename)
    print(folder.name, len(entries), "hashes OK")

def reports(text, required):
    found = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text))
    for name in required:
        check(name in found, "Missing report for " + name)
        check(set(found[name].split(", ")) == axioms, "Check axiom list for " + name)
    print(len(required), "public axiom reports OK")

def tables():
    for rel, filename in [("papers/four", "exact_checks.py"), ("checks/five", "verify_vertex.py"),
                          ("checks/five", "table_certificate.py"), ("checks/nine", "verify_nine.py")]:
        source = here / rel
        with tempfile.TemporaryDirectory() as tmp:
            for item in source.iterdir():
                if item.suffix == ".py" or (filename == "table_certificate.py" and item.suffix == ".json"):
                    shutil.copyfile(item, Path(tmp) / item.name)
            args = [sys.executable, "-B", "-X", "utf8", filename]
            if filename == "verify_vertex.py":
                args.append("--emit")
            subprocess.run(args, cwd=tmp, check=True)
            for file in source.glob("*.json"):
                check(file.read_bytes() == (Path(tmp) / file.name).read_bytes(), "JSON mismatch")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tables", action="store_true", help="Run the exact checks using SymPy")
    ap.add_argument("--lean", action="store_true", help="Run Lean via Lake with dependencies installed")
    args = ap.parse_args()
    hashes(here)
    hashes(four)
    names = "failure_ge_five high_family order_five example5 nineFamily circular_multiples example9 unique_center no_center_ge_five product_ge_five"
    for folder, src, required in [
        (four, "standalone/FourStateStar.lean", ["star_matrix_four", "four_by_four_star", "Star4.feasible_star"]),
        (high, "AllDimensions.lean", ["Gap." + k for k in names.split()])
    ]:
        if args.lean:
            print("Rechecking", src, flush=True)
            proc = subprocess.run(["lake", "env", "lean", "-j3", "--trust=0", src], cwd=folder,
                                  stdout=subprocess.PIPE, encoding="utf8")
            if proc.returncode:
                print(proc.stdout)
                proc.check_returncode()
            reports(proc.stdout, required)
        else:
            print("Reading stored log for", src)
            reports((folder / "verification.txt").read_text(encoding="utf8"), required)
    if args.tables:
        tables()
    print("Finished. Lean rerun =", args.lean, "| Table checks rerun =", args.tables)

if __name__ == "__main__":
    main()
