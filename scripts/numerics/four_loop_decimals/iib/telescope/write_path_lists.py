"""The 54-component system as integer lists over one denominator: writes TwinSpacePathData.lean and PathRowsA, B, C, and lists.pkl for panels/.  usage: write_path_lists.py OUTDIR/TwinSpacePathData.lean"""
import pickle, sys, math, textwrap
from flint import fmpq_poly,fmpq
keys,M,G=pickle.load(open('sys54.pkl','rb'))
def pq(x):
    c={}
    for t in x.replace('-','+-').replace(' ','').replace('*','').split('+'):
        if not t:continue
        a,b=(t.split('u') if 'u' in t else (t,None));e=0 if b is None else (int(b[1:]) if b else 1);a={'':'1','-':'-1'}.get(a,a);c[e]=c.get(e,0)+int(a)
    return [c.get(i,0) for i in range(max(c)+1)]
P=lambda l:fmpq_poly(l); X=P([0,1]); pl=lambda x:P(pq(x))
order=[40,47]+[i for i in range(54) if i not in (40,47)]; ix={o:i for i,o in enumerate(order)}
F=[X,1-X,1+X,1+X*X,1-X+X*X,1+14*X+X*X]
def lcm(a,b):return a*b//a.gcd(b)
def common(fr):
    """fr: key -> (num,den) reduced; returns integer lists D, N with one common factor removed"""
    D=P([1])
    for n,d in fr.values():
        g=n.gcd(d); D=lcm(D,d//g)
    N={k:n*D//d for k,(n,d) in fr.items()}
    for k,(n,d) in fr.items(): assert N[k]*d==n*D
    m=1
    for f in [D]+list(N.values()):m=math.lcm(m,int(f.denom()))
    g=0
    for f in [D]+list(N.values()):
        for i in range(f.degree()+1):g=math.gcd(g,int((f[i]*m).p))
    low=[D[i] for i in range(D.degree()+1) if D[i]!=0][0]; c=fmpq(m,g)*(1 if low>0 else -1)
    return D*c,{k:f*c for k,f in N.items()}
L=lambda f:[int(f[i].p) for i in range(f.degree()+1)] if f!=0 else []
jn,jd=X*X-1,X*X
D,N=common({(ix[i],ix[j]):(pl(a)*jn,pl(b)*jd) for (i,j),(a,b) in M.items()})
sx=(X-1)*(X-1)
R=[(X*(-5*sx+12*X)*fmpq(1,9),sx*sx),((sx-2*X)*(1-X*X)*X*fmpq(1,3),sx*sx*sx)]          # al, be of gen54.py
E,C=common({(ix[j],m):(x*pl(u)*jn,y*pl(v)*jd) for j,(u,v) in G.items() for m,(x,y) in enumerate(R)})
def fac(D):
    e=[]
    for f in F:
        k=0
        while D%f==0:D//=f;k+=1
        e.append(k)
    assert D.degree()==0;return int(D[0].p),e
def bounds(dens):
    """common n, m of the denominators in the Lean lists"""
    fs=[fac(d) for d in dens];n=1
    for c,_ in fs:n=math.lcm(n,abs(c))
    return n,[max(f[1][i] for f in fs) for i in range(6)]
def prod(e):
    r=P([1])
    for f,k in zip(F,e):r*=f**k
    return r
def coefden(a,b):  # denominators as in gen_tele.coef: factors with positive constant
    return pl(b)
nS,mS=bounds([coefden(a,b) for a,b in M.values()]); nR,mR=bounds([coefden(a,b) for a,b in G.values()])
def quo(D,n,m,cd,cp):
    k=1;T=prod(m)*prod(cp)*n*cd
    Q=T//D;assert Q*D==T;d=int(Q.denom());return n*d,Q*d
nS,QS=quo(D,nS,mS,1,[2,0,0,0,0,0])
nR,QR=quo(E,nR,mR,9,[1,4,0,0,0,0])
print('system: degree of D',D.degree(),'factors',fac(D),'max degree N',max(f.degree() for f in N.values()),'bits',max(abs(c) for f in N.values() for c in L(f)).bit_length(),'n,m',nS,mS,'Q',L(QS),'entries',len(N))
print('read-out: degree',E.degree(),fac(E),'max degree',max(f.degree() for f in C.values()),'bits',max(abs(c) for f in C.values() for c in L(f)).bit_length(),'n,m',nR,mR,'Q',L(QR),'entries',len(C))
pickle.dump(dict(order=order,D=L(D),N={k:L(f) for k,f in N.items()},E=L(E),C={k:L(f) for k,f in C.items()}),open('lists.pkl','wb'))
def fill(s,ind):return '\n'.join(textwrap.wrap(s,98,initial_indent=' '*ind,subsequent_indent=' '*ind,break_long_words=False,break_on_hyphens=False))
pad=lambda l,T:l+[0]*(max(len(L(f)) for f in T.values())-len(l))
l1=lambda l:'['+', '.join(map(str,l))+']'
l2=lambda r:'['+', '.join(map(l1,r))+']'
s='''/-
Released under Apache 2.0.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Notation

/-!
# The system of fifty-four functions in the variable `u`: the data

The square is `s = (1-u)²/u` with `0 < u < 1`. `pathDen` and `pathNum` are the coefficients of the
linear system for the derivatives in `u`, as integer polynomials over one common denominator. The
functions are taken in the order `order`, in which the function `1` and the function `-log u` come
first. `readDen` and `readNum` are the coefficients of the integrand as a linear form in the
functions, whose coefficients are linear in `L = -log u`. The entry of index `k` of a polynomial is
the coefficient of `u ^ k`.
The lists are written by a script and are checked in `TwinSpacePathCheck`.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Path

noncomputable section

/-- The order of the functions: the number in `Sys.outer` of the function `i`. -/
def order : Fin 54 → Fin 54 :=
'''+fill('!['+', '.join(map(str,order))+']',2)+'''

/-- The common denominator of the system, with zeros up to the length of the numerators. -/
def pathDen : List ℤ :=
'''+fill(l1(pad(L(D),N)),2)+'\n'
LEAF=350;blocks=[]
for i in range(54):
    main=s;s=''
    row=[L(N[i,j]) if (i,j) in N else [] for j in range(54)]
    if sum(map(len,row))<=LEAF: body=l2(row)
    else:
        for j,r in enumerate(row):
            if r: s+=f'\n/-- The numerator of the coefficient of the function {j} in the equation of the function {i}. -/\ndef path{i}_{j} : List ℤ :=\n'+fill(l1(r),2)+'\n'
        body='['+', '.join(f'path{i}_{j}' if r else '[]' for j,r in enumerate(row))+']'
    s+=f'\n/-- The numerators of the equation of the function {i}. -/\ndef pathRow{i} : List (List ℤ) :=\n'+fill(body,2)+'\n'
    blocks.append(s);s=main
s+='\n/-- The numerators of the system. -/\ndef pathNum : List (List (List ℤ)) :=\n'+fill('['+', '.join(f'pathRow{i}' for i in range(54))+']',2)+'\n'
s+='\n/-- The common denominator of the integrand, with zeros up to the length of the numerators. -/\ndef readDen : List ℤ :=\n'+fill(l1(pad(L(E),C)),2)+'\n'
for i in range(54):
    s+=f'\n/-- The numerators of the integrand for the function {i}: the coefficients of `1` and of `L`. -/\ndef readRow{i} : List (List ℤ) :=\n'+fill(l2([L(C[i,m]) if (i,m) in C else [] for m in range(2)]),2)+'\n'
s+='\n/-- The numerators of the integrand: for each function those of `1` and of `L = -log u`. -/\ndef readNum : List (List (List ℤ)) :=\n'+fill('['+', '.join(f'readRow{i}' for i in range(54))+']',2)+'\n'
s+='''
/-! ### The factors between the two forms of the denominators -/

/-- The quotient of the common denominator of the lists in `s` and of `pathDen`. -/
def pathQuot : List ℤ :=
'''+fill(l1(L(QS)),2)+'''

/-- The same for the integrand. -/
def readQuot : List ℤ :=
'''+fill(l1(L(QR)),2)+f'''

/-- The integer factor of the common denominator of the system. -/
def pathInt : ℕ := {nS}
/-- The powers in the common denominator of the system. -/
def pathPows : Fin 6 → ℕ := !{mS}
/-- The integer factor of the common denominator of the integrand. -/
def readInt : ℕ := {nR}
/-- The powers in the common denominator of the integrand. -/
def readPows : Fin 6 → ℕ := !{mR}

end

end QED.ChainPilot.Twin.Space.Path
end
'''
# the rows go to files of fewer than 1500 lines
parts=[[]]
for b in blocks:
    if sum(x.count('\n') for x in parts[-1])+b.count('\n')>1350:parts.append([])
    parts[-1].append(b)
names=[]
for k,p in enumerate(parts):
    nm='TwinSpacePathRows'+'ABCDEF'[k];names.append(nm);a=blocks.index(p[0])
    open(sys.argv[1].replace('TwinSpacePathData',nm),'w').write('''/-
Released under Apache 2.0.
-/
module

public import Mathlib.Data.Int.Notation

/-!
# The system of fifty-four functions in the variable `u`: the equations %d to %d

The numerators of the coefficients as integer polynomials in `u`, lowest coefficient first, over the
common denominator `pathDen` of `TwinSpacePathData`. The lists are written by a script and are
checked in `TwinSpacePathCheck`.
-/

@[expose] public section
namespace QED.ChainPilot.Twin.Space.Path

noncomputable section
'''%(a,a+len(p)-1)+''.join(p)+'\nend\n\nend QED.ChainPilot.Twin.Space.Path\nend\n')
s=s.replace('public import Mathlib.Data.Int.Notation\n','public import Mathlib.Data.Int.Notation\n'+''.join('public import QED.FourLoop.SetTwoB.%s\n'%n for n in names),1)
open(sys.argv[1],'w').write(s)
