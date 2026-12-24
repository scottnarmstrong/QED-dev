"""Run inside a copy of the laptop's folder sharp/ (branch set-e-study-scripts, 422fb2d): dump C2 of f3h (mode F,F), raw, mod p. usage: c2_dump.py d outfile"""
import sys,json; sys.path.insert(0,'.'); d,out=sys.argv[1:3]; sys.argv=['x',d,'2','all']
from hs import C2
json.dump({'d':int(d),'K':[[list(k),v.v] for k,v in sorted(C2[('F','F')].items())]},open(out,'w'))
