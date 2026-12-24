# Parser of the Lean data; copy of scripts/numerics/set_e_completions/common.py (branch he6). QED_ROOT = checkout that holds the set (e) files (read only).
import re, os, ast, glob
HERE=os.path.dirname(os.path.abspath(__file__))+'/'
ROOT=os.environ['QED_ROOT']
os.chdir(ROOT)
D='QED/ThreeLoopE/'
def lit(s):
    s=re.sub(r'\.negSucc (\d+)',lambda m:str(-int(m[1])-1),s).replace('.ofNat ','')
    return ast.literal_eval(' '.join(s.split()))
defs={}
for fn in glob.glob(D+'SetECertF*.lean')+glob.glob(D+'SetETraceRemainder*.lean'):
    t=open(fn).read()
    for m in re.finditer(r'^(?:@\[expose\] )?(?:noncomputable )?def (\w+(?:Target|Masters|Ms|Syms|Rels|ScalelessRemainder|Den)(?:_\d+)?)\b[^\n]*?(?::=)?',t,re.M):
        name=m[1]
        start=t.index(':=',m.start())+2
        end=re.search(r'\n\n|\n/--|\nend ',t[start:]); 
        body=t[start:start+end.start()] if end else t[start:]
        defs[name]=(body.strip(),fn)
def ev(name,seen=()):
    body,fn=defs[name]
    try: return lit(body)
    except Exception:
        parts=re.findall(r'\b(\w+_\d+)\b',body)
        if parts and all(p in defs for p in parts):
            out=[]
            for p in parts: out+=ev(p)
            return out
        return None
txt=open('QED/ThreeLoopE/SetETraceKinematics.lean').read()
def nums(name):
    s=txt[txt.index('def '+name):]; s=s[s.index(':=\n  ![')+3:s.index('] fam')+1]
    return [int(x) for x in re.findall(r'-?\d+',s)]
P_=nums('seTracePhotonOrder'); S_=nums('seTraceSegmentOrder'); C_=nums('seTraceMomentumCoeffs'); M_=nums('seTraceMassSq')
def kin(f):
    return P_[6*f:6*f+6],S_[5*f:5*f+5],[C_[36*f+4*i:36*f+4*i+4] for i in range(9)],M_[9*f:9*f+9]
SIG={'e':[1,2,0,5,6,4,3,8,7],'f':[1,2,0,7,6,5,4,3,8]}
def mirror(L,l): return [([t[0][a] for a in SIG[l]],t[1]) for t in L]
def target(l):
    if l in SIG: return mirror(ev(f"f3{ {'e':'b','f':'d'}[l]}Target"),l)
    return ev(f'f3{l}Target')
def rem4(l): return ev(f'f3{l}ScalelessRemainder') or []
def zeros(l):
    t=open(f'QED/ThreeLoopE/SetECertF3{l}Family.lean').read()
    s=t[t.index('zeroSectors := ')+15:]; return ast.literal_eval(' '.join(s[:s.index(']]')+2].split()))
def zpred(l,Z=None):
    Z=Z or zeros(l); return lambda n: any(all(n[a]<=0 for a in s) for s in Z)
def D2(L):
    o={}
    for n,c in L:
        n=tuple(n); q=o.setdefault(n,[]); 
        while len(q)<len(c): q.append(0)
        for i,x in enumerate(c): q[i]+=x
    return {n:c for n,c in o.items() if any(c)}
def peval(c,d): return sum(x*d**i for i,x in enumerate(c))
