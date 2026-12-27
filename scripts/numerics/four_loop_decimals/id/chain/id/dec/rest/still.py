"""Runs emitrest.py for the certificates of the masters at rest which need one (Num/Rel/Still*)."""
import subprocess, sys
from mdata import OUT

certs = [str(o['cert']) for o in OUT if o['rel']]
sys.exit(subprocess.run([sys.executable, 'emitrest.py', 'restall.json', 'Still', *certs]).returncode)
