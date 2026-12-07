"""Translate the saved rational vectors into the Lean certificate's input lists."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

folder = Path(__file__).resolve().parent

def rational(value):
    q = Fraction(value)
    if q.denominator == 1:
        return str(q.numerator)
    return f"({q.numerator} / {q.denominator})"

def write_data():
    certificate = json.loads((folder / "parity_lp_results.json").read_text(encoding="utf-8"))
    gaps = {8: "3 / 10^15", 12: "8 / 10^15", 16: "3 / 10^14", 20: "3 / 10^10"}
    for run in certificate["runs"]:
        if "witness" not in run:
            continue
        n = run["T"]
        yield f"\ndef witness{n} : List (Shape × ℚ) := ["
        yield ",\n".join(f"  ({entry['state']}, {rational(entry['ratio'])})"
                          for entry in run["witness"])
        yield "]"
        yield f"\ndef dual{n} : List ℚ := ["
        dual = run["rational_interval_certificate"]["dual_y"]
        yield ",\n".join(f"  {rational(x)}" for x in dual)
        yield "]"
        yield "\nrun_cmd"
        yield f'  unless verify {n} witness{n} dual{n} ({gaps[n]}) do'
        yield f'    throwError "Exact rational certificate T={n} failed"'
        yield f'  Lean.logInfo "Exact rational certificate T={n} verified"'

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", type=Path, metavar="LEAN_FILE",
                        help="Compare the generated lists and checks with a Lean source file")
    args = parser.parse_args()
    generated = "\n".join(write_data()).strip()
    if args.check is None:
        print(generated)
    else:
        source = args.check.read_text(encoding="utf-8")
        start = source.index("def witness8")
        end = source.index("end ShapeCertificates", start)
        if source[start:end].strip() != generated:
            parser.error("Lean vectors or checks differ from the rational certificate JSON")
        print("Lean certificate vectors and checks match the JSON.")

