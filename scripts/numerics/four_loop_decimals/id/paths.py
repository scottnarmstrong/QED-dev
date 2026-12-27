"""The repository (read only) and the output directory of the generators, from the environment
variables QED_REPO and QED_OUT, which regenerate.py sets. SRC is QED/FourLoop/SetOneD and OUT the
directory into which the generators write the files with the same relative names."""
import os, pathlib

REPO = pathlib.Path(os.environ['QED_REPO'])
SRC = str(REPO / 'QED/FourLoop/SetOneD') + '/'
OUT = os.path.join(os.environ['QED_OUT'], '')
