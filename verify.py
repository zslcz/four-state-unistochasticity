"""Run the numerical, symbolic and exact checks using the current Python interpreter."""
from pathlib import Path
import subprocess
import sys


SCRIPTS = (
    ("verify_cycle_roots.py",),
    ("verify_reflection_segment.py",),
    ("scan_reflection_directions.py", "22"),
    ("check_unistochastic_rays.py",),
    ("verify_four_state_section.py",),
    ("verify_transposition_star.py",),
    ("audit_special_cases.py",),
    ("certify_open_set.py",),
    ("verify_normal_test.py",),
    ("search_full_dimension.py", "--endpoints", "8192"),
    ("verify_plucker_walsh.py",),
    ("verify_radial_sections.py",),
    ("verify_block_gap.py",),
    ("verify_phase_count.py",),
)


if __name__ == "__main__":
    scripts = Path(__file__).resolve().parent / "python"
    for name, *args in SCRIPTS:
        print(f"\n{name} {' '.join(args)}", flush=True)
        subprocess.run([sys.executable, "-B", str(scripts / name), *args], check=True)
    print(f"\nAll {len(SCRIPTS)} programs exited successfully.")
