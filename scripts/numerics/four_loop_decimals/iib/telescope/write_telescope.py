"""Writes TwinSpaceTeleSystem, TeleRows, TeleCertA, TeleCertB and TeleTotal.lean.  usage: write_telescope.py OUTDIR"""
import sys; sys.dont_write_bytecode=True
import pickle, re
import exact_forms as X
from flint import fmpz_poly
OUT=sys.argv[1]+'/'
u,t=X.u_,X.t_
FAC=[u,1-u,1+u,1+u**2,1-u+u**2,1+14*u+u**2,t,t+4,u*t-(1-u)**2,u*t+(1+u)**2,u**4+u**3*(4-2*t)+u**2*(6+12*t+t**2)+u*(4-2*t)+1]
def split(d,F):
    p=[]
    for f in F:
        e=0
        while True:
            q,r=divmod(d,f)
            if r:break
            d=q;e+=1
        p.append(e)
    return p,d
def poly2(n):
    D={(int(a),int(b)):int(c) for (a,b),c in n.to_dict().items()}
    if not D:return '[]'
    return '['+', '.join('['+', '.join(str(D.get((i,j),0)) for j in range(1+max([b for a,b in D if a==i],default=-1)))+']' for i in range(1+max(a for a,b in D)))+']'
def frac(r):
    p,d=split(r.d,FAC);c=int(d.leading_coefficient());assert d==X.cx.constant(c)
    n=r.n*(1 if c>0 else -1)
    while p and p[-1]==0:p.pop()
    return '⟨[%s], %d, %s⟩'%(poly2(n),abs(c),p)
def up(s):
    P=fmpz_poly([0]);x=fmpz_poly([0,1]);return eval(re.sub(r'(?<![\w^])(\d+)',r'fmpz_poly([\1])',s.replace('^','**').replace('u','x')) if 0 else s.replace('^','**').replace('u','x'),{'x':x})+fmpz_poly([0])
x=fmpz_poly([0,1]);UF=[x,1-x,1+x,1+x**2,1-x+x**2,1+14*x+x**2]
def coef(nd):
    n,d=map(up,nd);p,d=split(d,UF);assert d.degree()==0;c=int(d[0]);n=n*(1 if c>0 else -1)
    return '⟨%s, %d, ![%s]⟩'%([int(a) for a in n.coeffs()],abs(c),', '.join(map(str,p)))
def wrap(items,ind='  '):
    """list items to lines of at most 100 characters"""
    out=[]
    for it in items:
        line=ind
        for k,w in enumerate(it.split(' ')):
            if len(line)+len(w)+1>100:out.append(line.rstrip());line=ind+'  '
            line+=w+' '
        out.append(line.rstrip())
    return '\n'.join(out)
def lst(xs):
    if not xs:return '[]'
    return '[\n'+wrap([x_+(',' if i<len(xs)-1 else ']') for i,x_ in enumerate(xs)])
MONO=[('oo',0,0),('oo',1,0),('oo',2,0),('oo',3,0),('0',1,0),('0',2,0),('0',3,0),('4',1,0),('4',2,0),('q',1,0),('s',1,0),('s',2,0)]
HEAD='''/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.%s

/-!
# %s
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Tele

'''
END='\nend QED.ChainPilot.Twin.Space.Tele\nend\n'
NUM='One Two Three Four Five Six Seven Eight Nine Ten Eleven Twelve'.split()
def table(name,doc,rows):
    s=''
    names=[]
    for i,r in enumerate(rows):
        nm='%s%d'%(name,i);names.append(nm)
        s+='/-- %s %d. -/\ndef %s : %s := %s\n\n'%(doc[0],i,nm,doc[1],lst(r))
    s+='/-- %s -/\ndef %s : Fin %d → %s :=\n%s\n'%(doc[2],name,len(rows),doc[1],wrap(['!['+', '.join(names)+']']))
    return s
if __name__=='__main__':
    c=pickle.load(open('cert40.pkl','rb'));keys=[k for k in c if k!='I'];ix={k:i for i,k in enumerate(keys)}
    s=HEAD%('TwinSpaceTeleBase','The first order systems of the sixteen functions')
    s+=table('second',('The derivative in the second square, row','Comb','The system in the second square.'),[['(%d, %s)'%(j,frac(r)) for j,r in sorted(R.items())] for R in X.A])+'\n'
    s+=table('first',('The derivative in the first square, row','Comb','The system in the first square.'),[['(%d, %s)'%(j,frac(r)) for j,r in sorted(R.items())] for R in X.B])
    open(OUT+'TwinSpaceTeleSystem.lean','w').write(s+END)
    m=[X.mon(k) for k in MONO]
    s=HEAD%('TwinSpaceTeleBase','The coefficients and the certificates of the forty relations')
    s+='''/-- A rational function of one variable `x`: an integer polynomial, lowest coefficient first, over
an integer and powers of `x, 1-x, 1+x, 1+x², 1-x+x², 1+14x+x²`. -/
structure Coef where
  /-- The numerator. -/
  top : List ℤ
  /-- The integer denominator. -/
  den : ℕ
  /-- The powers in the denominator. -/
  pows : Fin 6 → ℕ

/-- The twelve powers `1, t, t², t³, 1/t, 1/t², 1/t³, 1/(t+4), 1/(t+4)², 1/(s+t+4),
1/(t-s), 1/(t-s)²` as fractions. -/
def powers₂ : Fin 12 → Frac := ![
'''+wrap([frac(r)+(',' if i<11 else ']') for i,r in enumerate(m)])+'\n\n'
    s+='/-- The derivatives of the twelve powers in `t`. -/\ndef powersSecond : Fin 12 → Frac := ![\n'+wrap([frac(r.diff('t'))+(',' if i<11 else ']') for i,r in enumerate(m)])+'\n\n'
    s+='/-- The derivatives of the twelve powers in `s`. -/\ndef powersFirst : Fin 12 → Frac := ![\n'+wrap([frac(X.ds(r))+(',' if i<11 else ']') for i,r in enumerate(m)])+'\n\n'
    s+='/-- The forty forms: the number of the function and the number of the power. -/\ndef shape : Fin 40 → Fin 16 × Fin 12 := ![\n'+wrap([', '.join('(%d, %d)'%(k[0],MONO.index(k[1])) for k in keys)+']'])+'\n\n'
    s+=table('row',('The coefficients of relation','List (Fin 40 × Coef)','The coefficients of the forty relations.'),[['(%d, %s)'%(ix[l],coef(v)) for l,v in sorted(c[k][0].items(),key=lambda z:ix[z[0]])] for k in keys])
    open(OUT+'TwinSpaceTeleRows.lean','w').write(s+END)
    cert=lambda k:['(%d, %d, %s)'%(j,MONO.index(mm),coef(v)) for (j,mm),v in sorted(c[k][1].items(),key=lambda z:(z[0][0],MONO.index(z[0][1])))]
    P=32
    for fn,imp,lo,hi in (('TwinSpaceTeleCertA','TwinSpaceTeleRows',0,P),('TwinSpaceTeleCertB','TwinSpaceTeleCertA',P,40)):
        s=HEAD%(imp,'The certificates of the relations %d to %d'%(lo,hi-1))
        for i in range(lo,hi):s+='/-- The certificate of relation %d. -/\ndef cert%d : List (Fin 16 × Fin 12 × Coef) := %s\n\n'%(i,i,lst(cert(keys[i])))
        if hi==40:s+='/-- The certificates of the forty relations. -/\ndef certs : Fin 40 → List (Fin 16 × Fin 12 × Coef) :=\n'+wrap(['!['+', '.join('cert%d'%i for i in range(40))+']'])+'\n'
        open(OUT+fn+'.lean','w').write(s.rstrip('\n')+'\n'+END)
    s=HEAD%('TwinSpaceTeleCertB','The coefficients and the certificate of the integrand')
    s+='/-- The coefficients of the integrand. -/\ndef rowTotal : List (Fin 40 × Coef) := '+lst(['(%d, %s)'%(ix[l],coef(v)) for l,v in sorted(c['I'][0].items(),key=lambda z:ix[z[0]])])
    s+='\n\n/-- The certificate of the integrand. -/\ndef certTotal : List (Fin 16 × Fin 12 × Coef) := '+lst(cert('I'))+'\n'
    open(OUT+'TwinSpaceTeleTotal.lean','w').write(s+END)
