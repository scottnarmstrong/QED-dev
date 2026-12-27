"""The trace tables at d = 4 of the words, read from the Lean files `InnerWords.lean` (plainData) and
`TraceMassTable.lean` (massData) of QED/FourLoop/SetOneD."""
import re
from paths import SRC
from traces import below

def _list(file, name):
    s=open(SRC+file).read(); s=s[s.index(f'def {name} '):]; s=s[s.index(':= [')+3:]; d=0
    for i,c in enumerate(s):
        d+=(c=='[')-(c==']')
        if d==0: return eval(s[:i+1])

WT={}
for file,name in (('InnerWords.lean','plainData'),('TraceMassTable.lean','massData')):
    for w,c in _list(file,name):
        B=below(len(w)+1); assert len(B)==len(c); WT[tuple(w)]=[(x,list(P)) for x,P in zip(c,B) if x]
