"""Location of the repository, from the variable QED_ROOT or from the place of this file."""
import os
import pathlib

ROOT = pathlib.Path(os.environ.get("QED_ROOT") or pathlib.Path(__file__).resolve().parents[4])
NUM = ROOT / "QED/FourLoop/SetFourA/Num"
