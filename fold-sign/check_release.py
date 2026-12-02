"""Replay the exact Python checks for the critical-fold supplement from any directory."""
from pathlib import Path
import subprocess
import sys


PROGRAMS = (
    "verify", "zero_contact", "verify_tangent_weights", "six_tangencies",
    "matched_chords", "effective_double", "regular_loss", "pair_factors",
    "hplus_band", "direction_count", "general_direction", "hard_sector_sos",
    "closed_fold", "fibre_decision", "edge_fibres", "edge_discriminant",
)


if __name__ == "__main__":
    directory = Path(__file__).resolve().parent
    for name in PROGRAMS:
        print(name,flush=True)
        subprocess.run([sys.executable,"-B",str(directory/(name+".py"))],check=True)
    print(f"All {len(PROGRAMS)} exact programs passed.")
