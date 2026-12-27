"""StartProducts.lean: labels of the sector 25 as products."""
import sys
from perm import *
from exist import wrap
assert len(JO)==OFF+24 or len(JO)==OFF+31, len(JO)
S25=[(0,1,(1,0,0,0)),(0,0,(0,1,0,0)),(0,0,(0,0,1,0)),(1,0,(1,0,0,1)),(1,0,(0,1,0,1)),(1,0,(0,1,1,1)),(1,0,(0,0,1,1))]
if len(JO)==OFF+24: JO+=[None,S25]
assert JO[OFF+25][:7]==S25,JO[OFF+25]
X={'one':(0,3),'l':(3,0),'b':(1,2)}; Y={'o':(1,1,0,1,0),'s':(0,0,2,2,1),'u':(0,0,3,0,3)}
SX={'b':0,'l':1,'one':2}; SY={'o':0,'s':1,'u':2}
PX={'b':(1,2),'l':(3,),'one':(3,)}; PY={'o':(1,1,1),'s':(2,2,1),'u':(3,3)}
NX={'one':'the tadpole of the electron','l':'the tadpole of the massive photon','b':'the massive photon and the electron'}
NY={'o':'two photons without mass and an electron','s':'three electrons','u':'two independent electrons'}
o=[]
def thm(name,doc,prob,k,n,k2,m,x,y):
    kk=key(k-OFF,n) if prob=='prob' else key0(k,n)
    lem='value_split' if prob=='prob' else 'value_split_shell'
    o.append(f"/-- {doc} -/\ntheorem {name} (hd : Irr d) (h0 : 0 < d) (ht : 0 < t) :\n    {prob}.value d t {kk} = oneLoop.value d t {x} * twoLoop.value d t {y} :=\n  {lem} (r := "+wrap(perm(k,n,k2,m)).replace('\n','\n    ')+f")\n    (κ' := {key0(k2,m)}) hd h0 ht (by decide +kernel) (by decide +kernel)\n    (by decide +kernel) (by decide +kernel) (by decide +kernel)")
for x in ('one','l','b'):
    for y in 'osu':
        n=(X[x][0],)+Y[y][:2]+(X[x][1],)+Y[y][2:]
        thm(f"value25_{x}_{y}",f"Label `{list(n)}` of the sector 25: {NX[x]},\nand {NY[y]}.",'prob',OFF+25,n,12+3*SX[x]+SY[y],PX[x]+PY[y],key0(SX[x],PX[x]),key0(SY[y],PY[y]))
thm('value_s3','The integral with three electrons to the powers 2, 2, 1, as a label of the sector 0 of `shell`.','shell',0,(0,0,0,2,3,2,1,0,0),19,(3,2,2,1),key0(2,(3,)),key0(1,(2,2,1)))
for a,b in ((3,3),(1,1)):
    o.append(f"/-- Two independent electrons. -/\ntheorem value_u{a} (hd : Irr d) (ht : 0 < t) : twoLoop.value d t {key0(2,(a,b))} =\n    oneLoop.value d t {key0(2,(a,))} * oneLoop.value d t {key0(2,(b,))} :=\n  Prob.value_prod (by decide +kernel) (oneLoop_fine hd ht (by norm_num)) (oneLoop_fine hd ht (by norm_num))\n    (by rw [oneLoop_sq, twoLoop_sq]) (by rw [oneLoop_sq, twoLoop_sq])")
print({(x,y):key0(SX[x],PX[x]) for x in X for y in 'o'},{y:key0(SY[y],PY[y]) for y in Y}, key0(2,(1,)),key0(2,(1,1)))
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.StartLabels

/-!
# Labels of the sector 25 as products

The labels of the combinations `System.special` are products of a one-loop value and a two-loop
value.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

variable {d t : ℝ}

'''
t=HEAD+'\n\n'.join(o)+'\n\nend QED.FourLoop.SetThree.Num\n\nend\n'
t='\n'.join(l if len(l)<=100 else wrap(l) for l in t.split('\n'))
(paths.OUT/'StartProducts.lean').write_text(t)
