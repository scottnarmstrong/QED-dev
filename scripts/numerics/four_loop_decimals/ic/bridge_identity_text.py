"""The text of the polynomial identity of the certificate; writes bridge_identity.txt."""
from bridge_identity import *
from bridge_text import *
def dic(P): return {k[:5]:v for k,v in P.to_dict().items()}
def poly(comp,dn):
    P=0*a
    for key,c in cert.items():
        if isinstance(key,str): continue
        cc,(i,j,k,den)=key
        if cc==comp and dn==den: P+=3*co(c)*a**i*d**j*q**k
    return P
def wrap(s,ind,width=99):
    toks=s.split(' '); lines=[]; cur=ind
    for t in toks:
        if len(cur)+len(t)+1>width: lines.append(cur.rstrip()); cur=ind
        cur+=t+' '
    lines.append(cur.rstrip()); return '\n'.join(lines)
def gtext(P,comp):  # grouped by (x,q) powers
    D=dic(P); idx=(0,2) if comp==0 else (1,2); names=[v for i,v in enumerate(V) if i not in idx]
    x='a' if comp==0 else 'd'
    out=[]
    for k,g in sorted(group(D,idx,V).items()):
        ms=mono(k,[x,'q']); out.append('('+lin(g,names)+')'+''.join(' * '+u for u in ms))
    return ' + '.join(out)
def deriv(P,i):
    D={}
    for k,v in dic(P).items():
        if k[i]: e=list(k); e[i]-=1; D[tuple(e)]=v*k[i]
    R=0*a; g=[a,d,q,K,L]
    for k,v in D.items():
        u=0*a+v
        for x,n in zip(g,k): u=u*x**n
        R+=u
    return R
defs=[]
for nm,comp,dn in (('P0',0,0),('P1',0,1),('Q0',1,0),('Q1',1,1)):
    P=poly(comp,dn); defs.append((nm,P,comp)); defs.append((nm+'x',deriv(P,comp),comp)); defs.append((nm+'q',deriv(P,2),comp))
if __name__=='__main__':
    o="import Mathlib\n"
    for nm,P,comp in defs: o+=f"def {nm} (K L a d q : ℝ) : ℝ :=\n"+wrap(gtext(P,comp),'  ')+"\n"
    qd=dic(quo*3); cn=[]
    for k,g in sorted(group(qd,(3,4),V).items()):
        n='c%d%d'%k; cn.append((n,k)); o+=f"def {n} (a d q : ℝ) : ℝ :=\n"+wrap(lin(g,V[:3]),'  ')+"\n"
    qs=' + '.join(f'{n} a d q'+''.join(' * '+u for u in mono(k,['K','L'])) for n,k in cn)
    o+='''
def V (K L a d t : ℝ) : ℝ :=
  -6 * (1 - 2 * (d * (1 - d))) * t + 3 * (1 - 2 * d) * (2 * a - 1) * t ^ 2 +
    2 * (1 + 2 * (a * (1 - a))) * t ^ 3 - (d * (1 - d) - a * (1 - a)) * (3 * L * t - K * t ^ 3)
set_option profiler true
set_option maxHeartbeats 0
theorem cert (K L a d q m p : ℝ) (hm : m = L - K * (a * d * q) ^ 2) (hp : p = L + K * (a * d * q) ^ 2)
    (h : K * (a * d * q) ^ 2 - (1 + d * (1 - d) * K + a * (1 - a) * L) * q + L = 0) :
    (18 * K ^ 2 * ((1 - a - d) * (16 * d * (1 - d * (1 + a ^ 2 * q)) * (4 * a * q +
      (1 - a * (1 - a) * q) * (3 + (d * (1 + a ^ 2 * q)) ^ 2 * K))) * q ^ 2) +
      48 * K * (2 - K) * (2 - L) * (1 - a - d) * q ^ 2 -
      P0q K L a d q * (q ^ 2 * (2 * K * a * d ^ 2 * q - (1 - 2 * a) * L)) -
      Q0q K L a d q * (q ^ 2 * (2 * K * a ^ 2 * d * q - (1 - 2 * d) * K))) * p ^ 2 +
    (-48 * K ^ 2 * (1 - a - d) * d * (6 * (4 * d - 3) * q +
      3 * ((8 * d - 3) * a ^ 2 - (4 * d - 3) * (a * (1 - a))) * q ^ 2 +
      2 * (4 * d * a ^ 4 - (8 * d - 3) * a ^ 2 * (a * (1 - a))) * q ^ 3 -
      6 * d * a ^ 4 * (a * (1 - a)) * q ^ 4) +
      48 * K * q * (2 * (K + L - 2) - K * (a * d * q)) -
      P0x K L a d q - Q0x K L a d q) * (m * p ^ 2) +
    (96 * K ^ 2 * V K L a d (a * d * q) * q +
      192 * K ^ 2 * (1 - a - d) * ((a * d * q) ^ 2 - 3) *
        (m * (d * q) + a * d * (q ^ 2 * (2 * K * a * d ^ 2 * q - (1 - 2 * a) * L))) +
      96 * K * q * (4 - (K + L) ^ 2) * (a * d * q) - P1x K L a d q - Q1x K L a d q) * (m * p) -
    (P1q K L a d q * (q ^ 2 * (2 * K * a * d ^ 2 * q - (1 - 2 * a) * L)) +
      Q1q K L a d q * (q ^ 2 * (2 * K * a ^ 2 * d * q - (1 - 2 * d) * K))) * p +
    2 * K * (a * d * q) * (P1 K L a d q * (d * q) + Q1 K L a d q * (a * q)) * m +
    2 * K * (a * d * q) * (a * d) *
      (P1 K L a d q * (q ^ 2 * (2 * K * a * d ^ 2 * q - (1 - 2 * a) * L)) +
      Q1 K L a d q * (q ^ 2 * (2 * K * a ^ 2 * d * q - (1 - 2 * d) * K))) = 0 := by
  subst hm hp
  refine Eq.trans ?_ (mul_eq_zero_of_right (%s) h)
  simp only [V, %s]
  ring1
'''%(qs,', '.join([n for n,_,_ in defs]+[n for n,_ in cn]))
    open('bridge_identity.txt','w').write(o)
