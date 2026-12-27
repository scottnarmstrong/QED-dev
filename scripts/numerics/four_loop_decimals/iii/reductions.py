"""FinStep/Red{A0,A1,C0,C1}/: calls ../../four_loop/set_three_reductions.py in a tree of links to the repository.

That script finds the sizes for the checks which connect the rows with the closed system. It reads the coefficients of
FinStep/Red.lean, Slopes.lean and Lev.lean, the certificates in Rows*/ and set_three_denominators.json."""
import os
import shutil
import subprocess
import sys
import paths

LARGE = paths.REPO / 'scripts/numerics/four_loop'
GROUPS = {'a0': range(2, 7), 'a1': range(1, 5), 'c0': range(1, 9), 'c1': range(1, 6)}
root = paths.WORK / 'reductions'
num = root / 'QED/FourLoop/SetThree/Num'
shutil.rmtree(root, ignore_errors=True)
(num / 'FinStep').mkdir(parents=True)
for folder in ('', 'FinStep'):
    for p in (paths.SRC / folder).iterdir():
        if p.name != 'FinStep' and not (folder and p.is_dir()):
            (num / folder / p.name).symlink_to(p)
env = {**os.environ, 'DQ': str(LARGE / 'set_three_denominators.json')}
for tag, groups in GROUPS.items():
    subprocess.run([sys.executable, str(LARGE / 'set_three_reductions.py'), str(root), 'write', tag, *map(str, groups)], env=env, check=True)
    shutil.copytree(num / f'FinStep/Red{tag.upper()}', paths.OUT / f'FinStep/Red{tag.upper()}', dirs_exist_ok=True)
