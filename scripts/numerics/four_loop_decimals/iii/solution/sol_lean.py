"""Lean data and tests of the approximate solution at an end (QED/Quadrature/EndSolCheck.lean). usage: sol_lean.py end p M
Delta = 3072 * 2^p; the integers are those of sol.py for 2^p, divided by 3072."""
import sys; ARG_=sys.argv; sys.argv=['x']; 
from sol import *
from place import output
import os,textwrap
CH=8; PIECE=297; MAXL=1250
def stair(c):
    """digits x + 2^(a-1) with the width a for each chunk (as in ends/emit.py)"""
    c=list(c); out=[]
    while c and c[-1]==0: c.pop()
    for i in range(0,len(c),CH):
        q=c[i:i+CH]; a=max(max(abs(x) for x in q).bit_length()+1,1); out.append((a,len(q),sum((x+(1<<(a-1)))<<(a*k) for k,x in enumerate(q))))
    return out
def num(v):
    if v<10**70: return str(v)
    l=[]
    while v: l.append(str(v&((1<<PIECE)-1))); v>>=PIECE
    return f'join {PIECE} [\n    '+',\n    '.join(l)+']'
def lst(st): return '['+',\n  '.join(f'({a}, ⟨{n}, {num(v)}⟩)' for a,n,v in st)+']'
def wrap(s,ind='  '): return '\n'.join(textwrap.wrap(s,98,initial_indent=ind,subsequent_indent=ind,break_long_words=False,break_on_hyphens=False))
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
%s
'''
def data(end,p,M):
    C=pickle.load(open(SP+f'cert_{end}.pkl','rb')); S=solution(end,p,M); R=residual(S,C); e,num_,rho=bounds(S,C,R); n=S['nr']; J=S['J']
    st=[[stair(S['V'][j][i]) for i in range(n)] for j in range(J)]; a=max(x[0] for r in st for s in r for x in s); L=max(sum(x[1] for x in s) for r in st for s in r)
    nrm=lambda l: sum(map(abs,l)); nE=nrm(C['E']); m=max((nE*(L+J)+nrm(C['cof'][i])*sum(nrm(x) for x in C['rows'][i][1].values()))*2**a+2**(e[i]+1) for i in range(n))
    z=S['V'][0][S['f']][S['h']]; m=max(m,2**a+abs(z)+2**(a+1)); wd=m.bit_length()+1; Delta=3072*2**p; LF=2**J*math.factorial(J-1)
    # largest beta with LF num 2^(sigma+beta) 2^e <= v Delta wt
    beta=min(((C['v']*Delta*C['w'][i])//(LF*num_*2**(WS+e[i]))).bit_length()-1 for i in range(n) if LF*num_)
    ones=[sum(v) for v in S['V'][0]]
    return dict(S=S,C=C,e=e,num=num_,st=st,a=a,L=L,wd=wd,Delta=Delta,beta=beta,z=z,ones=ones,n=n,J=J,mu=S['mu'],p=p,f=S['f'],end=end)
WS=40
def write(D):
    end=D['end']; Nm='AtInfinity' if end=='inf' else 'AtZero'; where='infinity' if end=='inf' else 'zero'; dr=output('EndRows/'+Nm+'/Sol')[:-4]; mod='QED.FourLoop.SetThree.Num.EndRows.'+Nm; tot=0
    def out(fn,s):
        nonlocal tot
        b=max(len(l) for l in s.split('\n')); assert b<=100,(fn,b); assert s.count('\n')<1500,(fn,s.count('\n')); open(os.path.join(dr,fn),'w').write(s); tot+=len(s.encode())
    for fn in os.listdir(dr):
        if fn.startswith('Sol'): os.remove(os.path.join(dr,fn))
    OP='open QED.Quadrature.ComplexPanel (Stair)\nopen QED.Quadrature.Residual (join)\n'
    files=[]; cur=''; names=[]; defs=[[] for _ in range(D['J'])]
    for j in range(D['J']):
        part=[]; sz=0; k=0; items=[lst(x) for x in D['st'][j]]
        groups=[]; g=[]; ln=0
        for it in items:
            c=it.count('\n')+1
            if g and ln+c>400: groups.append(g); g=[]; ln=0
            g.append(it); ln+=c
        groups.append(g)
        for k,g in enumerate(groups):
            nm=f'sol{j}_{k}'; defs[j].append(nm); s=f'/-- The coefficients of the power {j} of the logarithm, part {k}. -/\nnoncomputable def {nm} : List Stair := [\n  '; ln=''
            # short entries on common lines
            line=''; body=[]
            for q,it in enumerate(g):
                t=it+(',' if q<len(g)-1 else ']')
                if '\n' in t or len(line)+len(t)+1>94:
                    if line: body.append(line); line=''
                if '\n' in t: body.append(t)
                else: line=(line+' '+t).strip()
            if line: body.append(line)
            s+='\n  '.join(body)+'\n\n'
            if cur and cur.count('\n')+s.count('\n')>MAXL: files.append(cur); cur=''
            cur+=s
    files.append(cur)
    tail=f'end QED.FourLoop.SetThree.Num.{Nm}\nend\n'
    for k,c in enumerate(files): out(f'Sol{k}.lean',HD%('public import QED.Quadrature.EndSolCheck\npublic import QED.Quadrature.ResidualCheck',f'The approximate solution at {where}, coefficients, part {k}','',Nm,OP)+c+tail)
    s=HD%('\n'.join(f'public import {mod}.Sol{k}' for k in range(len(files))),f'The approximate solution at {where}',f'''
The denominator is `3072 * 2 ^ {D['p']}`. The functions are the ones of `cert`, for a solution in the
sense of `Admissible`.
''',Nm,'')
    s+='/-- The sizes of the residuals. -/\ndef solSize : List ℕ :=\n'+wrap('['+', '.join(map(str,D['e']))+']')+'\n\n'
    s+=f'''/-- **The approximate solution at {where}.** -/
noncomputable def sol : Sol where
  J := {D['J']}
  Δ := 3072 * 2 ^ {D['p']}
  μ := {D['mu']}
  num := {D['num']}
  e := solSize
  a := {D['a']}
  L := {D['L']}
  wd := {D['wd']}
  V := [
{(','+chr(10)).join(wrap(' ++ '.join(x),'    ') for x in defs)}]

/-- The limit of the function number `{D['f']}`, times the denominator. -/
def solLimit : ℤ :=
  {D['z']}

/-- The values at `x = 1`, times the denominator. -/
def solOnes : List ℤ := [
'''+wrap(', '.join(map(str,D['ones']))+']')+'\n\n'+tail
    out('SolData.lean',s)
    s=HD%(f'public import QED.Quadrature.EndSolSound\npublic import {mod}.SolData\npublic import {mod}.Tests\nimport Mathlib.Tactic.IntervalCases',f'The tests for the approximate solution at {where}','\nAll tests are proved by evaluation in the kernel, from the integers of the data.\n',Nm,'')
    s+='theorem sol_width : sol.widthTest = true := by decide +kernel\n\n'+''.join(f'theorem sol_test{j} : sol.solTest cert {j} = true := by decide +kernel\n\n' for j in range(D['J']))
    s+=f'''theorem sol_size : sol.sizeTest cert {D['beta']} = true := by decide +kernel

theorem sol_limit : sol.limitTest cert {D['f']} solLimit = true := by decide +kernel

/-- The values at `x = 1`. -/
theorem sol_ones : sol.ones = solOnes := by decide +kernel

/-- **All tests hold.** -/
theorem solPassed : sol.Passed cert {D['beta']} {D['f']} solLimit where
  width := sol_width
  sol j hj := by
    have hj : j < {D['J']} := hj
    interval_cases j
'''+''.join(f'    · exact sol_test{j}\n' for j in range(D['J']))+'''  size := sol_size
  limit := sol_limit
  order := by decide +kernel

'''+tail
    out('SolTests.lean',s); print(end,'files',len(files),'text MB %.3f'%(tot/1e6),'a',D['a'],'L',D['L'],'wd',D['wd'],'num',D['num'],'beta',D['beta'],'limit/Delta',float(fmpq(D['z'],1)/fmpq(D['Delta'])))
if __name__=='__main__':
    end,p,M=ARG_[1],int(ARG_[2]),int(ARG_[3]); D=data(end,p,M); write(D); pickle.dump(D,open(H+f'data_{end}.pkl','wb'))
