"""Writes the Lean data of QED/Quadrature/EndRowCheck.lean from cert_<end>.pkl (end_cert.py). usage: end_lean.py end"""
import sys; 
from end_cert import *
from place import output
import os,textwrap
end=sys.argv[1]; B=pickle.load(open(SP+f'cert_{end}.pkl','rb')); n,h,kk=B['n'],B['h'],B['kk']; S=B['S']; Nm='AtInfinity' if end=='inf' else 'AtZero'; out=output('EndRows/'+Nm+'/Data.lean')[:-10]; mod='QED.FourLoop.SetThree.Num.EndRows.'+Nm
def trim(l):
    l=list(l)
    while l and l[-1]==0: l.pop()
    return l
J=max(max(c['q']) for c in B['chains'])+1; col=[[] for _ in range(n)]
for i,(d,e) in enumerate(B['rows']):
    for l,x in sorted(e.items()): col[l].append((i,x))
for c in col: c.sort()
nrm=lambda l: sum(map(abs,l)); E=B['E']
qs=[[[stair(c['q'].get(j,{}).get(i,[])) for i in range(n)] for j in range(max(c['q'])+1)] for c in B['chains']]
a=max(x[0] for q in qs for y in q for s in y for x in s); L=max(sum(x[1] for x in s) for q in qs for y in q for s in y)
csz=[sum(nrm(B['cof'][i])*nrm(x) for i,x in col[l]) for l in range(n)]
M=[(nrm(E)*(L+h+J)+csz[l])*2**a for l in range(n)]
cols=[{i:lmul(B['cof'][i],x) for i,x in col[l]} for l in range(n)]
ch=[]
for c in B['chains']:
    e=[0]*n; mu=c['mu']; top=0
    for j in range(J):
        for l in range(n):
            q=c['q'].get(j,{}).get(l,[]); q1=c['q'].get(j+1,{}).get(l,[]); r=[0]*(L+len(E)+max(len(y) for x in cols for y in x.values())); u=[0]*L
            for ix,x in enumerate(q): u[ix]+=(ix-h)*x
            for ix,x in enumerate(q1): u[ix]+=(j+1)*x
            for i_,x in enumerate(E):
                for j_,y in enumerate(u):
                    if y: r[i_+j_]+=x*y
            for i,p in cols[l].items():
                for i_,x in enumerate(p):
                    if x:
                        for j_,y in enumerate(c['q'].get(j,{}).get(i,[])): r[i_+j_]+=x*y
            assert not any(r[:mu]); r=trim(r); top=max(top,len(r))
            if r: e[l]=max(e[l],max(map(abs,r)).bit_length())
    ch.append((c['k']+kk,c['D'],mu,max(top-mu,0),e))
f=[1 if i==B['which'] else 0 for i in range(n)]; Lam=B['lcm']; mE=0; tE=0
for i in range(n):
    r=[0]*(L+60); r[kk]+=f[i]*Lam
    for c in B['chains']:
        for ix,x in enumerate(c['q'].get(0,{}).get(i,[])): r[ix+c['k']+kk]-=Lam//c['D']*x
    r=trim(r); tE=max(tE,len(r)); mE=max([mE]+[abs(x) for x in r])
eE=mE.bit_length(); szE=Lam+sum(Lam//c['D']*2**a for c in B['chains'])
wd=max([(M[l]+2**(c[4][l]+1)).bit_length() for c in ch for l in range(n)]+[(szE+2**(eE+1)).bit_length()])+1
G=2**(J+1)*math.factorial(J-1); beta=[]; gam=[]
for c,q in zip(ch,qs):
    x=G*c[3]*sum(2**y*w for y,w in zip(c[4],B['w'])); b=0
    beta.append(math.floor(math.log2(Fraction(c[1]*B['v']*2**WS,x))-.001)); s=sum(sum(sum(y[1]*2**y[0] for y in q[j][i]) for j in range(len(q)))*B['w'][i] for i in range(n)); gam.append(math.ceil(math.log2(Fraction(G*s,c[1]*2**WS))+.001))
print(end,'J',J,'a',a,'L',L,'wd',wd,'eE',eE,'muE',B['muE'],'numE',tE-B['muE'],'beta',beta,'gamma',gam)
def fmt(x):
    if isinstance(x,tuple): return '('+', '.join(map(fmt,x))+')'
    if isinstance(x,list): return '['+', '.join(map(fmt,x))+']'
    return str(x)
def fst(s): return '['+', '.join(f'({x[0]}, ⟨{x[1]}, {x[2]}⟩)' for x in s)+']'
def wrap(s): return '\n'.join(textwrap.wrap(s,96,initial_indent='  ',subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
HD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
# %s
%s-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.%s
open QED.Quadrature.EndRow

'''
os.makedirs(out,exist_ok=True); tot=0
def write(fn,s):
    global tot
    open(os.path.join(out,fn),'w').write(s); tot+=len(s)
where='infinity' if end=='inf' else 'zero'
def split(d,x):
    """definition with a long literal cut into pieces"""
    return d+' :=\n'+wrap(x)+'\n\n'
# digits longer than a line: numbers are cut by join of pieces
def big(v):
    return str(v)
for t,(c,q) in enumerate(zip(ch,qs)):
    s=HD%('public import QED.Quadrature.EndRowCheck',f'The rows at {where}: the chain {t}','',Nm); 
    names=[]
    for j,y in enumerate(q):
        s+=f'/-- The coefficients of the power {j} of the logarithm. -/\n'+split(f'def row{t}_{j} : List QED.Quadrature.ComplexPanel.Stair','['+', '.join(map(fst,y))+']'); names.append(f'row{t}_{j}')
    s+=f'/-- The chain {t}. -/\n'+split(f'def chain{t} : Chain',f'⟨{c[0]}, {c[1]}, {c[2]}, {c[3]}, {fmt(c[4])}, [{", ".join(names)}]⟩')+f'end QED.FourLoop.SetThree.Num.{Nm}\nend\n'
    write(f'Chain{t}.lean',s)
s=HD%('\n'.join(f'public import {mod}.Chain{t}' for t in range(len(ch))),f'The data for the rows at {where}','',Nm)
def parts(name,ty,items,doc):
    """a long list as an append of parts of about 6000 characters"""
    ps=[]; cur=[]; sz=0
    for x in items:
        t=fmt(x)
        if cur and sz+len(t)>6000: ps.append(cur); cur=[]; sz=0
        cur.append(t); sz+=len(t)
    ps.append(cur)
    if len(ps)==1: return f'/-- {doc} -/\n'+split(f'def {name} : {ty}','['+', '.join(ps[0])+']')
    r=''.join(f'/-- {doc[:-1]}, part {i}. -/\n'+split(f'def {name}{i} : {ty}','['+', '.join(q)+']') for i,q in enumerate(ps))
    return r+f'/-- {doc} -/\n'+split(f'def {name} : {ty}',' ++ '.join(f'{name}{i}' for i in range(len(ps))))
s+=parts('den','List (List ℤ)',[d for d,_ in B['rows']],'The denominators of the rows of the matrix.')
s+=parts('cof','List (List ℤ)',B['cof'],'The factors for the common denominator.')
s+=parts('col','List (List (ℕ × List ℤ))',col,'The columns of the matrix.')
s+='/-- The weights. -/\n'+split('def wt : List ℕ',fmt(B['w']))
s+=f'/-- The data for the rows at {where}. -/\ndef cert : Cert where\n  n := {n}\n  J := {J}\n  h := {h}\n  kk := {kk}\n  κ := {int(B["kappa"])}\n  den := den\n  cof := cof\n  E := {fmt(E)}\n  v := {B["v"]}\n  col := col\n  wt := wt\n  σ := {WS}\n  f := {fmt(trim(f))}\n  a := {a}\n  L := {L}\n  wd := {wd}\n  Λ := {Lam}\n  μE := {B["muE"]}\n  numE := {tE-B["muE"]}\n  eE := {eE}\n  chains := [{", ".join(f"chain{t}" for t in range(len(ch)))}]\n\nend QED.FourLoop.SetThree.Num.{Nm}\nend\n'
write('Data.lean',s); print('MB',tot/1e6)
if True:
    N_=len(ch); low=[t for t,c in enumerate(ch) if c[0]<=kk]; b0=min(beta[t] for t in low); g0=max(gam[t] for t in low)
    b0=max(b0,0)
    s=HD%('public import QED.Quadrature.EndRowSound\n'+f'public import {mod}.Data',f'The tests for the rows at {where}','\nAll tests are proved by evaluation in the kernel.\n',Nm)
    s+=f'theorem side : cert.sideTest {S} = true := by decide +kernel\n\ntheorem rows : ∀ i < cert.n, cert.rowTest {S} i = true := by decide +kernel\n\ntheorem expand : cert.expandTest = true := by decide +kernel\n\ntheorem pow : cert.powTest = true := by decide +kernel\n\n'
    for t in range(N_): s+=f'theorem test{t} : cert.chainTest {t} = true := by decide +kernel\n\n'
    s+=f'/-- All tests hold. -/\ntheorem passed : cert.Passed {S} where\n  side := side\n  rows := rows\n  chain c hc := by\n    have hc : c < {N_} := hc\n    interval_cases c\n'+''.join(f'    · exact test{t}\n' for t in range(N_))+'  expand := expand\n  pow := pow\n\n'
    s+=f'/-- The errors of the rows that are conditions. -/\ntheorem errors : ∀ c < {len(low)}, cert.errorTest {b0} {g0} c = true := by decide +kernel\n\nend QED.FourLoop.SetThree.Num.{Nm}\nend\n'
    s=s.replace(f'public import {mod}.Data\n',f'public import {mod}.Data\nimport Mathlib.Tactic.IntervalCases\n')
    write('Tests.lean',s); print('theorem errors with',b0,g0)
