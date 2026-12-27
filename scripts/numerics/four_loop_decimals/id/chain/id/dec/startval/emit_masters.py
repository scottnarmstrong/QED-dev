"""Writes Num/StartMasters{Data*,Rows,Check,Exist}."""
from masters import *
import sys
OUT='@W@/repo/QED/FourLoop/SetOneD/Num/'
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

%s

/-!
# %s
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num

'''
END='\n\nend QED.FourLoop.QuenchedLoop.Num\n\nend\n'
def wrap(t,w=98,ind='  '):
    o=[];cur='';first=True
    for tok in t.split(' '):
        l=(cur+' '+tok) if cur else tok
        if len(l)>w and cur: o.append(cur); cur=ind+tok
        else: cur=l
    o.append(cur); return '\n'.join(o)
cs=lambda x:'['+', '.join(str(int(c)) for c in x.coeffs())+']'
def pl(c):
    c={j:x for j,x in c.items() if x!=0}
    return '['+', '.join(cs(c.get(j,P([0]))) for j in range(max(c)+1))+']' if c else '[]'
steps=steps[:TOP+1]
tabs=[]
for a_ in range(36):
    for v_ in range(3):
        tabs.append((a_,v_,'['+', '.join(cs(nn[a_,v_,k]) for k in range(nd[a_]+1))+']' if any(nn[a_,v_,k]!=0 for k in range(nd[a_]+1)) else '[]'))
Vn=['0','2','7']
def main():
    chunks=[];cur=[];n=0
    for a_,v_,t in tabs:
        d=f'/-- The function {a_}, component {v_}. -/\n'+wrap(f'def mT{a_}v{v_} : List (List ℤ) := {t}')
        l=d.count('\n')+2
        if n+l>1380: chunks.append(cur);cur=[];n=0
        cur.append(d);n+=l
    chunks.append(cur)
    names=[]
    for i,c in enumerate(chunks):
        nm='StartMastersData'+'ABCDEFGHIJKLMNOP'[i]; names.append(nm)
        open(OUT+nm+'.lean','w').write(HEAD%('public import Mathlib.Data.Int.Notation','Expansions of the masters with three loops: data, part %d\n\nThe entry of index `n` is the numerator of the coefficient of `s ^ n`, a polynomial in\n`ε = (4 - d) / 2`. The common denominators are in `StartMastersRows`.'%(i+1))+'\n\n'.join(c)+END)
    o=['/-- The factors of the common denominators: the coefficient of `s ^ n` has the denominator\n`r_0 ⋯ r_n`. -/\n'+wrap('def masterDen : List (List ℤ) := ['+', '.join(cs(r) for r in steps)+']')]
    o.append('/-- The table: component `v`, function `a`. -/\n'+'def masterTab (v : Fin 3) (a : ℕ) : List (List ℤ) :=\n  (match v with\n'+'\n'.join(wrap(f'    | {v_} => ['+', '.join(f'mT{a_}v{v_}' for a_ in range(36))+']',ind='      ') for v_ in range(3))+').getD a []')
    T1='List (ℕ × List (List ℤ))'; T2='List (ℕ × ℕ × List (List ℤ))'
    for a_,r in enumerate(rowsE):
        own='['+', '.join(f'({j}, {pl(y)})' for j,y in r['own'])+']'; low='['+', '.join(f'({j}, {k}, {pl(y)})' for j,k,y in r['low'])+']'
        if len(own)+len(low)>2500:
            o.append(f'/-- The terms of the block in the equation {a_}. -/\n'+wrap(f'def mO{a_} : {T1} := {own}')); own=f'mO{a_}'
            n=(len(r['low'])+1)//2; L=[r['low'][:n],r['low'][n:]]
            for z,l in zip('AB',L): o.append(f'/-- Terms of earlier blocks in the equation {a_}. -/\n'+wrap(f'def mL{a_}{z} : {T2} := '+'['+', '.join(f'({j}, {k}, {pl(y)})' for j,k,y in l)+']'))
            low=f'mL{a_}A ++ mL{a_}B'
        o.append(f'/-- The differential equation of the function {a_}. -/\n'+wrap(f'def mR{a_} : MRow := ⟨{r["w"]}, {r["M"]}, {pl(r["q"])}, {own}, {low}⟩'))
    o.append('/-- The differential equations. -/\n'+wrap('def masterRow (a : ℕ) : MRow := ['+', '.join(f'mR{a_}' for a_ in range(36))+'].getD a ⟨0, 0, [], [], []⟩'))
    o.append('/-- The blocks: start, size and order. -/\n'+wrap('def masterBlocks : List (ℕ × ℕ × ℕ) := ['+', '.join(f'({b[0]}, {len(b)}, {nd[b[0]]})' for b in blk)+']'))
    open(OUT+'StartMastersRows.lean','w').write(HEAD%('public import QED.FourLoop.SetOneD.Num.StartRowCheck\n'+'\n'.join(f'public import QED.FourLoop.SetOneD.Num.{n}' for n in names),'The masters with three loops: denominators and differential equations\n\nThe functions are the 36 masters of the reduction of the words with three loops, sorted by blocks.\nThe variable `ε` is `(4 - d) / 2`.')+'\n\n'.join(o)+END)
    import math
    W=0;Dg=0
    ns=lambda p:sum(abs(int(c)) for c in p.coeffs()); tot=1
    dn=1
    for r in steps: dn*=ns(r)
    def serN(a_,v_,b):
        g=0;p=1
        for n in range(TOP,-1,-1):
            p2=p*ns(steps[n]); x=ns(nn.get((a_,v_,n),P([0]))); g=x*p*((n) if b else 1)+g; p=p2
        return g
    degS=lambda a_,v_:max(len(nn.get((a_,v_,n),P([0])).coeffs())+sum(len(r.coeffs()) for r in steps[n+1:]) for n in range(TOP+1))
    for a_,r in enumerate(rowsE):
        for v_ in range(3):
            N=sum(map(ns,r['q'].values()))*serN(a_,v_,True)+sum(sum(map(ns,y.values()))*serN(j,v_,False) for j,y in r['own'])+sum(sum(map(ns,y.values()))*serN(j,v_,False) for j,_,y in r['low'])
            W=max(W,(2*N).bit_length())
            Dg=max([Dg]+[max(len(x.coeffs()) for x in y.values())+degS(j,v_) for j,y in [(a_,r['q'])]+r['own']+[(j,y) for j,_,y in r['low']]])
    print('W',W,'D',Dg+1,'files',names)
if __name__=='__main__': main()
