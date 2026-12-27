"""Tables of the end terms over the boundary functions. Writes tabs.txt."""
import sympy as sp, end_forms as E
from sympy import Poly
u=E.x; fs=[u,1-u,1+u,1+u**2,1-u+u**2,1+14*u+u**2]
def coef(e):
    n,d=sp.fraction(sp.cancel(sp.together(e))); n,d=Poly(n,u),Poly(d,u)
    m1,n=n.clear_denoms(convert=True); m2,d=d.clear_denoms(convert=True)  # n/m1 / (d/m2)
    n=n*int(m2); d=d*int(m1); p=[]
    for f in fs:
        f=Poly(f,u);k=0
        while True:
            q,r=sp.div(d,f,domain='QQ')
            if not r.is_zero: break
            d=q;k+=1
        p.append(k)
    assert d.degree()==0,(e,d); c=sp.Rational(d.LC()); 
    n=n*c.q; c=c.p
    if c<0:n=-n;c=-c
    g=sp.gcd(sp.Integer(c),sp.Integer(sp.gcd_list([sp.Integer(v) for v in n.all_coeffs()]))) if not n.is_zero else c
    return [int(v)//int(g) for v in reversed(n.all_coeffs())],int(c)//int(g),p
C=lambda e:"⟨[%s], %d, ![%s]⟩"%((lambda t:(', '.join(map(str,t[0])),t[1],', '.join(map(str,t[2]))))(coef(e)))
def lst(v): v=v.fin(); return '['+', '.join(f"({j}, {C(v[j])})" for j in sorted(v))+']'
def wrap(t,ind='    ',w=98):
    L=[];cur=''
    for tok in t.split(' '):
        if len(cur)+len(tok)+1>w: L.append(cur.rstrip());cur=ind
        cur+=tok+' '
    L.append(cur.rstrip());return '\n'.join(L)
T='List (Fin 14 × Tele.Coef)'; out=''
names={0:'Unit',3:'Arc',4:'One',5:'Two',6:'Right',10:'OneArc',11:'TwoArc',12:'RightArc'}
for c,n in names.items():
    out+=f"/-- The expansion of function {c} at `t = s`. -/\ndef tab{n} : Fin 4 → {T} :=\n  !["+',\n    '.join(wrap(lst(v),'      ') for v in E.jet[c])+"]\n\n"
out+=f"/-- The expansions of the functions which occur with a pole. -/\ndef jetTab : Fin 16 → Fin 4 → {T} :=\n"+wrap('  !['+', '.join('tab'+names[c] if c in names else 'fun _ => []' for c in range(16))+']')+'\n\n'
out+=f"/-- The values of the functions at `t = s`. -/\ndef wholeTab : Fin 16 → {T} :=\n  !["+',\n    '.join(wrap(lst(v),'      ') for v in E.whole)+"]\n\n"
out+=f"/-- The derivatives of the values, for the functions which occur with a pole. -/\ndef wholeTabD : Fin 16 → {T} :=\n  !["+',\n    '.join(wrap(lst(E.wholeD[c]),'      ') if c in E.wholeD else '[]' for c in range(16))+"]\n\n"
out+="/-- The first ten powers at `t = s`. -/\ndef powTab : Fin 12 → Tele.Coef :=\n  !["+',\n    '.join(C(v) for v in E.pw+[0,0])+"]\n\n"
c5=lambda v:'!['+', '.join({'0':'c₀','1':'c₁'}.get(str(w)) or C(w) for w in v)+']'
def vec(f): return '\n'+wrap('  !['+', '.join('fun _ => c₀' if tuple(f(i))==(0,)*5 else c5(f(i)) for i in R)+']')
out+="/-- Zero and one. -/\ndef c₀ : Tele.Coef := ⟨[], 1, ![0, 0, 0, 0, 0, 0]⟩\n@[inherit_doc c₀]\ndef c₁ : Tele.Coef := ⟨[1], 1, ![0, 0, 0, 0, 0, 0]⟩\n\n"
R=range(16)
for n,m,d in (('endPoleTab',4,'The table for `endPole`.'),('endOneTab',0,'The table for `endOne`.'),('endTimesTab',1,'The table for `endTimes`.')):
    out+=f"/-- {d} -/\ndef {n} : Fin 16 → Fin 5 → Tele.Coef :="+vec(lambda i:tuple(map(sp.sympify,E.en(m,i))))+"\n\n"
R=range(40); h=sp.Rational(1,2)
def cv(k): H=E.head(k); return tuple(sp.sympify(a) for a in (H[0]-H[2],H[2],h*H[3],H[1],0))
def cd(k):
    H=E.head(k);d=E.headD.get(k,(0,)*4); return tuple(sp.sympify(a) for a in (d[0]-d[2],d[2],h*d[3],d[1]+H[2],H[0]))
norm=lambda f:(lambda k:tuple(sp.cancel(a) for a in f(k)))
out+="/-- The table for `countVal`. -/\ndef countTab : Fin 40 → Fin 5 → Tele.Coef :="+vec(norm(cv))+"\n\n"
out+="/-- The table for `countDs`. -/\ndef countTabD : Fin 40 → Fin 5 → Tele.Coef :="+vec(norm(cd))+"\n\n"
open('tabs.txt','w').write(out)
