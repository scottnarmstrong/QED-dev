"""Places for the generators of the assembly."""
import sys, pathlib
sys.path.append(str(pathlib.Path(__file__).resolve().parents[1]))
import paths
W = str(paths.SRC) + '/'          # the files of the repository, read only
OUT = str(paths.OUT) + '/'
STORE = paths.WORK / 'assembly'
for _d in (STORE, paths.OUT / 'FinStep'):
    _d.mkdir(parents=True, exist_ok=True)
