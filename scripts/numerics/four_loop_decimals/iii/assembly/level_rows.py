"""The rows of the families a and c with their masters, from Rows*/."""
from level import *
import glob,os
def packlab(k,n): return k*16**9+sum((x+6)<<4*i for i,x in enumerate(n))
rows={}
for f in glob.glob(W+'Rows[AC][01]/G*/L[0-9]*.lean')+glob.glob(W+'Rows[AC][01]/L[0-9]*.lean'):
    t=open(f).read(); m=re.search(r'packLab\s+(\d+)\s+\[([^\]]*)\]',t); k=int(m[1]); n=tuple(map(int,m[2].split(',')))
    b=t.split('def masters',1)[1].split('\n\n')[0]; ms=[tuple(map(int,x.split(','))) for x in re.findall(r'\(\[([-\d,\s]+)\],\s*coeff',b)]
    rows[k,n]=(f,ms)
L={k:(w,c) for k,w,c in lev}
