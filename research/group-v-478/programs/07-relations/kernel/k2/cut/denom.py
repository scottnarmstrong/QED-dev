"""denom.py DIR NAMESPACE OUT : the common denominator of all multipliers in the texts of DIR/Rows*.lean, as a module with the constant `commonDenominator`; prints its size and the largest numerator over it, in bits"""
import sys,os,math
sys.path.insert(0,((os.getenv('QED_WORK') or os.getcwd()) + '/plans/v/kernel/k2/cut')); os.environ.setdefault('WEL','2816 22 17')
from readback import num
S=set(); B={}
for f in sorted(os.listdir(sys.argv[1])):
    if not f.startswith('Rows'): continue
    for l in open(sys.argv[1]+'/'+f):
        if l[:2] in ('R ','M '):
            w=l.split(' ')
            if len(w)<11: continue
            wd=max(map(int,w[8].split(',')))-1
            for d in set(w[9].split(',')): S.add(d); B[d]=max(B.get(d,0),wd)
L=1
for d in S: L=math.lcm(L,num(d))
big=max((L//num(d)).bit_length()+b for d,b in B.items())
open(sys.argv[3],'w').write(f"""module

public import QED.FourLoop.GroupV.Relations.NextUnpacking

@[expose] public section

namespace {sys.argv[2]}

set_option linter.style.longLine false in
/-- The common denominator of the multipliers in all files of relations. -/
def commonDenominator : Nat := (nat_lit
  0x{L:x})

end {sys.argv[2]}
""")
print('denominators',len(S),'common denominator',L.bit_length(),'bits, largest numerator at most',big,'bits')
