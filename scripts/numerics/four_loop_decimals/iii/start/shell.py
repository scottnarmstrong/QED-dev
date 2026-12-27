"""Sectors on the mass shell (group III, integrals without a massive photon) and their tables.
usage: shell.py     writes StartSectors.lean, StartTables.lean and StartTablesLow.lean"""
import sys; sys.dont_write_bytecode=True
import pathlib; sys.path.append(str(pathlib.Path(__file__).resolve().parents[1]))
import paths
from exist import data,li,wrap
C=[(0,0,[1,0,0,0]),(0,0,[0,1,0,0]),(0,0,[0,0,1,0]),(1,0,[1,0,0,1]),(1,0,[1,1,0,1]),(1,0,[1,1,1,1]),(1,0,[0,1,1,1]),(1,0,[0,0,1,1]),(0,0,[1,1,0,0])]
EMB=[(18,[3,6,7]),(14,[5,7,0,1]),(13,[3,4,6,7]),(15,[4,6,5,7]),(16,[5,6,1,2]),(12,[3,5,1,7]),(9,[0,1,4,5,7]),(5,[1,2,6,7,3,5]),(2,[1,2,6,5,3,4]),(3,[0,2,3,7,4,6]),(8,[3,4,5,6,7])]
SECS=[(8,1,[(a,b,u,u) for a,b,u in C])]+[(len(e),0,[(C[i][0],C[i][1],C[i][2],C[i][2]) for i in e]) for _,e in EMB]
K=lambda t,*u:[(0,t,list(x)) for x in u]
def E(*u): return [(1,0,list(x)) for x in u]
ONE=[K(1,(1,0))+E((1,1)),K(1,(1,0)),E((1,1))]
TWO=[K(0,(1,0,0),(0,1,0))+E((1,1,1)),E((1,0,1),(1,1,1),(0,1,1)),E((1,0,1),(0,1,1))]
for x in ONE:
    for y in TWO:
        v=[(a,b,[u[0],0,0,u[1]]) for a,b,u in x]+[(a,b,[0]+list(u)) for a,b,u in y]
        SECS.append((len(v),0,[(a,b,u,u) for a,b,u in v]))
low=lambda v:(len(v),0,[(a,b,u,u) for a,b,u in v])
TWO3=TWO[1]+K(0,(1,0,0),(0,1,0))
PROBS=[('shell',SECS),('oneLoop',[low(v) for v in ONE]),('twoLoop',[low(v) for v in TWO]+[(3,2,[(a,b,u,u) for a,b,u in TWO3])])]
H='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
SECTORS='''public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The sectors on the mass shell

The integrals of group III without a massive photon do not depend on the squared photon mass. They
are labels of the first sector of `shell`: the family `f3c` with three photons without mass. The
sectors 1 to 11 of `shell` contain only the lines of one master integral each, in the order in which
the master is identified: `I₁₈`, `I₁₄`, `I₁₃`, `I₁₅`, `I₁₆`, `I₁₂`, `I₉`, `I₅`, `I₂`, `I₃`, `I₈`.

The sectors 12 to 20 are products: one loop momentum with the lines of a sector of `oneLoop`, and
two loop momenta with the lines of a sector of `twoLoop`. The one-loop lines are a massive photon
and an electron, a massive photon, an electron. The two-loop lines are two photons without mass and
an electron, three electrons, and two electrons with independent momenta. The last sector of
`twoLoop` has the three electrons again, and two numerators.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

/-- **The sectors on the mass shell**, and the products of one loop and two loops. -/
def shell : Prob := ⟨3, -1, 0, [
%s]⟩

/-- The one-loop sectors. -/
def oneLoop : Prob := ⟨1, -1, 0, [
%s]⟩

/-- The two-loop sectors. -/
def twoLoop : Prob := ⟨2, -1, 0, [
%s]⟩

theorem shell_sq (t : ℝ) : shell.sq t = -1 := by simp [Prob.sq, shell]

theorem oneLoop_sq (t : ℝ) : oneLoop.sq t = -1 := by simp [Prob.sq, oneLoop]

theorem twoLoop_sq (t : ℝ) : twoLoop.sq t = -1 := by simp [Prob.sq, twoLoop]

end QED.FourLoop.SetThree.Num

end
'''
TABLES='''public import QED.FourLoop.SetThree.Num.StartChecked

/-!
# The sectors %s: every label has a value

For each sector the file contains the two polynomials of the lines, the rows of the cone of their
exponents, a direction in which the integrals converge, and a certificate that the rows are
complete.
-/

@[expose] public section

open QED.DimReg.GaussCert

namespace QED.FourLoop.SetThree.Num

'''
PRE={'shell':'shell','oneLoop':'one','twoLoop':'two'}
v=lambda x:f'⟨{x[0]}, {x[1]}, {li(x[2])}, {li(x[3])}⟩'
def secs(S): return ',\n'.join(wrap(f'⟨{N}, {M}, '+li(map(v,vs))+'⟩') for N,M,vs in S)
NAME=[f'the master `I{m}`' for m,_ in EMB]
def tables(name,S,doc):
    o=[]; p=PRE[name]
    for k,X in enumerate(S):
        U,Ph,UU,st,w,D,A=data(X); print(name,k,len(U),len(Ph),len(UU),len(st),w,D)
        o.append(f'/-- The polynomials of the sector {k} of `{name}`. -/\n'+wrap(f'def {p}Tab{k} : Tab := ⟨'+li(f'({li(e)}, {U[e]})' for e in sorted(U))+', '+li(f'({li(e)}, {a}, {b})' for e,(a,b) in Ph.items())+'⟩'))
        o.append(f'/-- The rows of the sector {k} of `{name}`. -/\n'+wrap(f'def {p}Rows{k} : List (List ℤ) := {li(map(li,UU))}'))
        o.append(f'theorem {p}Ok{k} : CheckedOn {name} {k} {p}Tab{k} {p}Rows{k} :=\n  '+wrap(f'⟨{li(w[:-1])}, {w[-1]}, '+li(f'({li(q)}, {li(map(li,Z))})' for q,Z in st)+f', {D}, {li(map(li,A))}, '+', '.join(['by~decide~+kernel']*4)+'⟩').replace('\n','\n  ').replace('~',' '))
    return o
if __name__=='__main__':
    W=str(paths.OUT)+'/'; paths.OUT.mkdir(parents=True,exist_ok=True)
    open(W+'StartSectors.lean','w').write(H+SECTORS%tuple(secs(S) for _,S in PROBS))
    for f,ps in (('StartTables',['shell']),('StartTablesLow',['oneLoop','twoLoop'])):
        o=sum((tables(n,dict(PROBS)[n],'') for n in ps),[])
        open(W+f+'.lean','w').write(H+TABLES%{'shell':'on the mass shell'}.get(ps[0],'with one and two loop momenta')+'\n\n'.join(o)+'\n\nend QED.FourLoop.SetThree.Num\n\nend\n')
