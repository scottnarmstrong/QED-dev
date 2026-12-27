"""Writes Num/RedData, RedSlope*, RedSums*, RedSystem."""
from data import *
import textwrap,sys
OUT='@W@/repo/QED/FourLoop/SetOneD/Num/'
HEAD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import %s

/-!
%s
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.Red

"""
def L(p): return str(p if isinstance(p,list) else dense(p)).replace("'","")
def wrap(sig,body):
    o=[]
    for l in textwrap.wrap(sig+' '+body,98,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False): o.append(l)
    return '\n'.join(o)+'\n\n'
def polydef(nm,doc,p):
    d_=dense(p); ch=[[]]; n=0
    for r_ in d_:
        if n+len(r_)>150 and ch[-1]: ch.append([]); n=0
        ch[-1].append(r_); n+=len(r_)
    if len(ch)==1: return wrap('def %s : List (List ℤ) :='%nm,L(d_))
    o=''
    for i,c in enumerate(ch): o+=wrap('def %s%s : List (List ℤ) :='%(nm,chr(97+i)),L(c))
    return o+wrap('def %s : List (List ℤ) :='%nm,' ++ '.join(nm+chr(97+i) for i in range(len(ch))))
def big(p): return sum(len(r_) for r_ in dense(p))>6
def E(x):
    if x is None: return '.o'
    n,c,e=x; return '⟨%s, %d, %s⟩'%(L(n),c,e)
N='QED.FourLoop.SetOneD.Num.'
def files(base,imp,title,items,cap=1380):
    """splits the definitions into files"""
    parts=[[]]; n=0
    for t_ in items:
        k=t_.count('\n')
        if n+k>cap: parts.append([]); n=0
        parts[-1].append(t_); n+=k
    names=[]
    for i,p in enumerate(parts):
        nm=base+(chr(65+i) if len(parts)>1 else ''); names.append(nm)
        open(OUT+nm+'.lean','w').write(HEAD%(imp if i==0 else N+names[-2],title)+''.join(p)+'end QED.FourLoop.QuenchedLoop.Num.Red\n')
    return names
N='QED.FourLoop.SetOneD.Num.'
def ref(nm,x):
    if x is None: return '.o'
    n,c,e=x; return '⟨%s, %d, %s⟩'%(nm if big(n) else L(n),c,e)
def block(pre,doc,row,rng):
    o=''.join(polydef('%s_%d'%(pre,b),'',row[b][0]) for b in rng if b in row and big(row[b][0]))
    return [o]
items=[]
for i in range(38):
    items+=[polydef('slope%d_%d'%(i,b),'',dE[i][b][0]) for b in range(38) if b in dE[i] and big(dE[i][b][0])]
    items.append('/-- The derivative of the master %d. -/\n'%i+wrap('def slope%d : List Ent :='%i,'['+', '.join(ref('slope%d_%d'%(i,b),dE[i].get(b)) for b in range(38))+']' if dE[i] else '[]'))
a=files('RedSlope',N+'RedCheck',"""# The reduction: the derivatives of the masters

The coefficients of the derivatives of the 38 masters: rational functions of `t = d - 4` and `s`.
The definitions with two numbers `i_a` are the
numerators for the row `i` and the master `a`. The lists are written by a script.""",items)
nm=['photon loops without a mass insertion','photon and one insertion','two insertions','one insertion']
it=[]
for w in range(4):
    it+=[polydef('sums%d_%d'%(w,b),'',pE[w][b][0]) for b in range(38) if b in pE[w] and big(pE[w][b][0])]
    it.append('/-- The sum %d of `bareLoop`. -/\n'%w+wrap('def sums%d : List Ent :='%w,'['+', '.join(ref('sums%d_%d'%(w,b),pE[w].get(b)) for b in range(38))+']'))
b=files('RedSums',N+'RedCheck',"""# The reduction: the four sums in terms of the masters

The coefficients of the 38 masters in the four sums `bareLoop`, as rational functions of
`t = d - 4` and `s`. The definitions with two numbers `i_a` are the
numerators for the row `i` and the master `a`. The lists are written by a script.""",it)
def nl(x): return x.replace('-/ def','-/\ndef')
o=[]
o.append(nl(wrap('/-- The factors of the denominators. The first is `t`. -/ def fac : List (List (List ℤ)) :=','['+', '.join(L(f) for f in FAC)+']')))
o.append(nl(wrap('/-- The integers of the denominators of the matrix of the system, one for each row. -/ def aCon : List ℕ :=',str([x[0] for x in aE]))))
o.append(nl(wrap('/-- The powers of `s`, `s + 1`, `s + 2`, `s + 4`, `s + 16` in the denominators, for each row. -/ def aExp : List (List ℕ) :=',str([x[1][1:] for x in aE]))))
sl=lambda p:(dense(p) or [[]])[0] if p else []
for i in range(29):
    o.append(nl(wrap('/-- The numerators of the row %d of the matrix of the system. -/ def aRow%d : List (List ℤ) :='%(i,i),'['+', '.join(str(sl(aE[i][2][j])) if j in aE[i][2] else '[]' for j in range(29))+']')))
o.append(nl(wrap('/-- The numerators of the matrix of the system. -/ def aNum : List (List (List ℤ)) :=','['+', '.join('aRow%d'%i for i in range(29))+']')))
o.append(nl(wrap('/-- The numerators of the terms of the matrix with the factor `t`, in the column 2. -/ def aLam : List (List ℤ) :=',str([sl(aE[i][3]) for i in range(29)]))))
o.append(nl(wrap('/-- The denominator of the combinations without `t ^ 4`, written out. -/ def qOut : List (List ℤ) :=',L(q))))
o.append(nl(wrap('/-- The denominator of the combinations. -/ def one4 : List (List ℤ) :=',L(T4q))))
for i in range(29):
    o+=[polydef('comb%d_%d'%(i,b),'',U[i][b]) for b in range(38) if b in U[i] and U[i][b]!=T4q]
    o.append('/-- The numerators of the combination %d. -/\n'%i+wrap('def comb%d : List (List (List ℤ)) :='%i,'['+', '.join(('one4' if U[i][a_]==T4q else 'comb%d_%d'%(i,a_)) if a_ in U[i] else '[]' for a_ in range(38))+']'))
o.append(nl(wrap('/-- The numerators of the combinations. -/ def combNum : List (List (List (List ℤ))) :=','['+', '.join('comb%d'%i for i in range(29))+']')))
o.append(nl(wrap('/-- The powers of `d - 4` which belong to the masters. -/ def scale : List ℕ :=',str(KM))))
c=files('RedSystem',N+'RedCheck',"""# The reduction: the system of the combinations

The matrix of the closed system at `d = 4` and the combinations of the masters. The definitions with two
numbers `i_a` are the numerators for the row `i` and the master `a`. The lists are written by a
script.""",o)
imps='\npublic import '.join(N+x for x in a+b+c)
t1=t+1; chi=[32*t**2*t1**2,16*t*t1*(t+3),8*(t+3)**2,(36-45*t)*t1**2]
from emu import dcon,dexp,pcon,pexp
g=HEAD%(imps,"""# The reduction: the data together

The matrices of the reduction, put together from the lists of the data files.""")
g+=nl(wrap('/-- The derivatives of the masters. -/ def slopes : List (List Ent) :=','['+', '.join('slope%d'%i for i in range(38))+']'))
g+=nl(wrap('/-- The four sums of `bareLoop` in terms of the masters. -/ def sums : List (List Ent) :=','['+', '.join('sums%d'%w for w in range(4))+']'))
g+=nl(wrap('/-- The factors of the four sums without the last limit, times `32 t ^ 2 (t + 1) ^ 2`. -/ def chi : List (List (List ℤ)) :=','['+', '.join(L(x) for x in chi)+']'))
g+="""/-- A row of the matrix with the term proportional to `t` in the column 2. -/
def withT (l : List ℤ) : List (List ℤ) → List (List (List ℤ))
  | a :: b :: c :: r => [a] :: [b] :: [c, l] :: r.map fun x => [x]
  | _ => []

/-- The data of the closed system for the kernel. -/
def system : Sys where
  F := fac
  dk := %d
  de := %s
  dm := slopes
  qk := %d
  qe := %s
  q := qOut
  U := combNum
  bk := aCon
  be := aExp.map (0 :: ·)
  bm := List.zipWith withT aLam aNum

end QED.FourLoop.QuenchedLoop.Num.Red
"""%(dcon,dexp,qE[1],[0]+qE[2][1:])
open(OUT+'RedData.lean','w').write(g)
print(a,b,c); print('pcon',pcon,'pexp',pexp)
