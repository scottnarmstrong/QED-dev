"""Writes NumPathData.lean (the systems in x as integer lists).  Usage: write_path_data.py OUTDIR."""
import sys
from gauged_system import *
import math,re,textwrap
out=sys.argv[1]; A,A1=pickle.load(open('gauged.pkl','rb')); B_,S_,A0=pickle.load(open('origin.pkl','rb')); q=sp.Rational
CO=FF+CF
def ints(Am,rows,cols):
    Am={k:c for k,c in Am.items() if k[0] in rows and sp.cancel(c)!=0}; D=sp.Poly(sp.expand(lcmden(Am)),x); N={k:sp.Poly(sp.cancel(c*D.as_expr()),x) for k,c in Am.items()}
    den=1
    for p in [D]+list(N.values()):
        for c in p.all_coeffs(): den=math.lcm(den,int(c.q))
    g=0
    for p in [D]+list(N.values()):
        for c in p.all_coeffs(): g=math.gcd(g,int(c*den))
    low=[c for c in D.all_coeffs() if c!=0][-1]; s=sp.Rational(den,g)*(1 if low>0 else -1)
    L=lambda p:[int(c*s) for c in reversed(p.all_coeffs())]
    assert all(k[1] in cols for k in N); return L(D),[[L(N[a,b]) if (a,b) in N else [] for b in cols] for a in rows],sp.factor(D.as_expr()*s)
D0,N0,d0=ints(A0,Fn,Fn+CF); E0,U0,e0=ints(A0,['V','W'],Fn+CF); D1,N1,d1=ints(A1,FF,CO)
print(d0,'|',e0,'|',d1); print('sizes',[len(D0),len(E0),len(D1)],'bits',max(abs(c) for r in N1 for p in r for c in p).bit_length())
def tx(e):
    s=str(e).replace('**','^'); return re.sub(r'(?<=[\w)])([*/])(?=[\w(-])',r' \1 ',s).replace('^',' ^ ')
def fill(s,ind=4): return '\n'.join(textwrap.wrap(s,98,initial_indent=' '*ind,subsequent_indent=' '*ind,break_long_words=False,break_on_hyphens=False)).replace('~',' ')
def lst(l): return '['+', '.join(str(c) for c in l)+']'
def lsts(M): return '['+', '.join(lst(c) for c in M)+']'
def ev(p): return sum(c*x**i for i,c in enumerate(p))
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
data=HEAD+'''public import QED.FourLoop.SetOneC.NumSystem
public import QED.TwoLoop.UnitVPLink
public import QED.Quadrature.ListPoly

/-!
# Group I(c), decimals: the systems in the variable of integration

With `K = x ^ 2 / (1 - x)` the coefficients of the first-order system are rational functions of
`x`. This file contains two forms of it, `Y' = N Y / D` with integer polynomials, given by the
lists of their coefficients. The form `first` belongs to the functions divided by their order at
`x = 0`, the form `second` to combinations with a simple pole at `x = 1`. The constants `1`,
`2 log 2` and `7 ζ(3)` are counted as functions. The lists are written by a script.
-/

@[expose] public section

open Real QED.Polylog QED.TwoLoop.UnitVPLink

namespace QED.FourLoop.DressedLoop.Num.Path

noncomputable section

'''
def dfn(name,ty,doc,body): return f'/-- {doc} -/\ndef {name} : {ty} :=\n{body}\n\n'
rowsT=lambda M:'  ['+',\n    '.join(fill(lsts(r),4).lstrip() for r in M)+']'
data+=dfn('firstDen','List ℤ','The common denominator of the first form.',fill(lst(D0),2))
data+=dfn('firstNum','List (List (List ℤ))','The numerators of the first form.',rowsT(N0+[[],[],[]]))
data+=dfn('startDen','List ℤ','The common denominator of the two integrands in the functions of the first form.',fill(lst(E0),2)).replace('The common denominator of the two integrands in the functions of the first form.','The denominator of the two integrands, written in the functions of the first form.')
data+=dfn('startNum','List (List (List ℤ))','The numerators of the two integrands.',rowsT(U0))
data+=dfn('secondDen','List ℤ','The common denominator of the second form.',fill(lst(D1),2))
data+=dfn('secondNum','List (List (List ℤ))','The numerators of the second form.',rowsT(N1+[[],[],[]]))
G0={k:(1 if k in('n2','n1','nl','v0','v1','f','s','b0','e') else 0) for k in Fn}
I={f:i for i,f in enumerate(Fn)}
def first_fun(f): return f'(y {I[f]} - log 2) / k' if f=='e' else f'y {I[f]} / k' if G0[f] else f'y {I[f]}'
sec={'n2':'y 2 - 2 * y 1','f':'(1 - x) * y 9 + y 8','q0':'y 12 / (1 - x)'}
def second_fun(f): return sec.get(f,f'(1 - x) * y {I[f]}' if f in('n1','nl','v0','b0','s') else f'y {I[f]}')
data+='/-- The functions of the first form, from the values `y` of the functions at `k`. -/\ndef firstVals (k : ℝ) (y : Fin 15 → ℝ) : List ℝ :=\n'+fill('['+', '.join(first_fun(f) for f in Fn)+', 1, 2 * log 2, 7 * zeta3]',2)+'\n\n'
data+='/-- The functions of the second form; `v` and `w` are the two integrals. -/\ndef secondVals (x : ℝ) (y : Fin 15 → ℝ) (v w : ℝ) : List ℝ :=\n'+fill('['+', '.join(second_fun(f) for f in Fn)+', v, w, 1, 2 * log 2, 7 * zeta3]',2)+'\n\n'
data+='end\n\nend QED.FourLoop.DressedLoop.Num.Path\n\nend\n'
open(out+'/NumPathData.lean','w').write(data)
# ---- proofs: identities, coefficient of each y_j and of 1, j, z
KK=sp.Symbol('k')
def ktext(e): return '(1 / 9 - 2 / 3 / k)' if e==G['1'] else tx(sp.factor(e)).replace('K','k')
def horner(p):
    s=''
    for c in reversed(p): s=f'({c} + x * {s})' if s else f'({c} + x * 0)'
    return s
dkx='(x * (2 - x) / (1 - x) ^ 2)'
names=['y~%d'%i for i in range(15)]
cs={'1':'1','j':'(2 * log 2)','z':'(7 * zeta3)'}
def mk(tag,rows,Num,cols,Dfac,T,dT,shift,dshift,RK):
    """Z_i = sum T_ij y_j + sum_c shift_ic c.  T, dT entries: (sympy in x,K ; lean text). identity: dT_ij + sum_k T_ik RK_kj K' = sum_l N_il/D T_lj"""
    th=[]
    for i,a in enumerate(rows):
        lem=[]; comb=[]
        src=set()
        for b in Fn+CF:
            L=[];Ls=0
            if (a,b) in dT: L.append(dT[a,b][1]); Ls+=dT[a,b][0]
            for g in Fn+(['V','W'] if tag=='second' else []):
                if (a,g) in T and b in RK.get(g,{}): L.append(f'{T[a,g][1]} * ({ktext(RK[g][b])}{" * "+dkx if g in Fn else " * (1 - x)"})'); Ls+=T[a,g][0]*sp.sympify(RK[g][b])*(x*(2-x)/(1-x)**2 if g in Fn else 1-x)
            if b in CF and (a,b) in dshift: L.append(dshift[a,b][1]); Ls+=dshift[a,b][0]
            Rr=[];Rs=0
            for l,g in enumerate(cols):
                if not Num[i][l]: continue
                t_=T.get((g,b)) if b in Fn else shift.get((g,b))
                if g==b and b in CF: t_=(1,'1')
                if t_: Rr.append(f'{horner(Num[i][l])} / d * {t_[1]}'); Rs+=ev(Num[i][l])/Dfac*t_[0]
            if not L and not Rr: continue
            assert sp.cancel((Ls-Rs).subs(K,Kx) if hasattr(Ls-Rs,'subs') else Ls-Rs)==0,(tag,a,b)
            nm=f'{tag}_{i}_{I[b] if b in I else {"1":"one","j":"log","z":"zeta"}[b]}'
            lem.append((nm,' + '.join(L) or '0',' + '.join(Rr) or '0')); comb.append((cs[b] if b in CF else f'y {I[b]}')+f' * {nm} h')
        th.append((lem,comb))
    return th
one=(sp.Integer(1),'1')
ik=(1/K,'(1 / k)'); T0={(f,f):(ik if G0[f] else one) for f in Fn}; dK=x*(2-x)/(1-x)**2
dT0={(f,f):(-dK/K**2,f'(-({dkx} / k ^ 2))') for f in Fn if G0[f]}
sh0={('e','j'):(-q(1,2)/K,'(-(1 / (2 * k)))')}; dsh0={('e','j'):(q(1,2)*dK/K**2,f'({dkx} / (2 * k ^ 2))')}
RK={f:R[f] for f in Fn}
t1=(1-x,'(1 - x)'); T1l={(f,f):one for f in Fn+['V','W']}; dT1={}
for f in ('n1','nl','v0','f','b0','s'): T1l[f,f]=t1; dT1[f,f]=(sp.Integer(-1),'(-1)')
T1l['q0','q0']=(1/(1-x),'(1 / (1 - x))'); dT1['q0','q0']=(1/(1-x)**2,'(1 / (1 - x) ^ 2)'); T1l['f','v1']=one; T1l['n2','e']=(sp.Integer(-2),'(-2)')
RK2=dict(RK); RK2['V']=P; RK2['W']=G
S0=mk('first',Fn,N0,Fn+CF,d0,T0,dT0,sh0,dsh0,RK); S2=mk('second',FF,N1,CO,d1,T1l,dT1,{},{},RK2)
# integrands in the functions of the first form
def mkU():
    th=[]
    for i,(a,RR) in enumerate((('V',P),('W',G))):
        lem=[];comb=[]
        for b in Fn+CF:
            L=f'{ktext(RR[b])} * (1 - x)' if b in RR else '0'; Ls=sp.sympify(RR.get(b,0))*(1-x); Rr=[];Rs=0
            for l,g in enumerate(Fn+CF):
                if not U0[i][l]: continue
                t_=T0.get((g,b)) if b in Fn else sh0.get((g,b))
                if g==b and b in CF: t_=(1,'1')
                if t_: Rr.append(f'{horner(U0[i][l])} / d * {t_[1]}'); Rs+=ev(U0[i][l])/e0*t_[0]
            if b not in RR and not Rr: continue
            assert sp.cancel(sp.sympify(Ls-Rs).subs(K,Kx))==0,(a,b)
            nm=f'start_{i}_{I[b] if b in I else {"1":"one","j":"log","z":"zeta"}[b]}'; lem.append((nm,L,' + '.join(Rr) or '0')); comb.append((cs[b] if b in CF else f'y {I[b]}')+f' * {nm} h')
        th.append((lem,comb))
    return th
SU=mkU(); print('identities',sum(len(l) for l,_ in S0),sum(len(l) for l,_ in S2),sum(len(l) for l,_ in SU),'all exact')
