"""CentreKernelData.lean and CentreNumbers.lean: calls ../../start_four.py with the closed system, columns.pkl and
weights.pkl (columns.py)."""
import pickle
import subprocess
import sys
from pathlib import Path
from place import STORE, closed_system, output

pickle.dump(closed_system(), open(STORE + 'system.pkl', 'wb'))
D, W = pickle.load(open(STORE + 'columns.pkl', 'rb')), pickle.load(open(STORE + 'weights.pkl', 'rb'))
pickle.dump({'discs': {4: {'sol': D['discs'][4]['sol'], 'W': W['up']}, '4down': {'W': W['down']}}}, open(STORE + 'start.pkl', 'wb'))
for part, name in (('kernel', 'CentreKernelData.lean'), ('numbers', 'CentreNumbers.lean')):
    with open(output(name), 'w') as f:
        subprocess.run([sys.executable, str(Path(__file__).resolve().parents[2] / 'start_four.py'), STORE + 'system.pkl',
                        STORE + 'start.pkl', part], stdout=f, check=True)
