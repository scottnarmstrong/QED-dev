"""Writes QED/FourLoop/SetOneD/InnerTerms<word>.lean for the eight words with two photons: the data
of each subtraction term of the table of the word and the proof that the term has this form."""
import sys,textwrap,re
from data_d4 import *
from paths import OUT
def lit(d): return '['+', '.join(f'({c}, [{", ".join(map(str,m))}])' for m,c in sorted(d.items()))+']'
def pl9(p): return '['+', '.join(f'({int(c)}, [{", ".join(str(v) for v,e in enumerate(m) for _ in range(e))}])' for m,c in p.to_dict().items())+']'
def wrap(s,ind,first=0):
    return ('\n'+' '*ind).join(textwrap.wrap(s,98-ind,break_long_words=False,break_on_hyphens=False,initial_indent=' '*first))[first:]
def field(n,s): return f'  {n} := '+wrap(s,4,len(n)+6)
HEAD='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerCheckProof
public import QED.FourLoop.SetOneD.InnerWeights

/-!
# The subtraction terms of the table `%s`

The data of the check of `QED.FourLoop.SetOneD.InnerCheck` for each term, and the proof that the
terms are those of `sub%s`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine

namespace QED.FourLoop.QuenchedLoop.Electron.W%s

'''
def wtac(d,k,j):
    if not d['two']: return f'fits_weight hp loop{k}_{j+1} check{k}'
    fn,x,yv,args=d['two']; sub=lambda s:re.sub(r'α (\d)',r'p.2 \1',s); P={'a':'p.1.1','b':'p.1.2'}
    if fn in('outerVertex','innerVertex'): w_,y_=[sub(q) for q in args]; y_=y_.strip('()') ; u=f'(({P[x]} + {w_} + {y_})\n        * ({P[yv]} + {y_}) - {y_} ^ 2)' if '+' not in y_ else f'(({P[x]} + {w_} + ({y_}))\n        * ({P[yv]} + ({y_})) - ({y_}) ^ 2)'
    else: u=f"({'nestedDet' if fn[:6]=='nested' else 'crossedDet'} {P[x]} {P[yv]} {sub(args[0])})"
    return f'fits_pair {u} p y hp hy\n        loop{k}_{j+1} check{k}'
def emit(w):
    out=[HEAD%(w,w,w)]
    for i in range(len(T[w])):
        d=term(w,i); k=i+1; L=d['letters']; n=max(d['atoms'])+1; en=d['E'].replace(' ','')
        for j,l in enumerate(d['loops']):
            nn=0 if l['ph'] is None else 1; word='['+', '.join({0:'.leg',1:'.light 0',3:'.mass'}[c] for c in l['W'])+']'
            word2=word if nn==0 else '['+', '.join({0:'.leg',1:'.light 0',3:'.mass'}[c] for c in l['W'])+']'
            m=re.match(r'^(.*?)(massTable|plainTable) \[.*?\](\)*)$',l['tb']); tb=f'{m[1]}{m[2]} (n := {nn}) {word}{m[3]}'
            out.append(f'/-- Loop {j+1} of term {k}. -/\ndef loop{k}_{j+1} : LoopData where\n'+'\n'.join([field('word',word2),field('table',tb),
              field('lines','['+', '.join('['+', '.join(str(c+2) for c in q)+']' for q in l['ln'])+']'),field('light','[]' if nn==0 else f"[{dict(a=0,b=1)[l['ph']]}]"),
              field('cov','['+', '.join('['+', '.join(map(lit,r))+']' for r in l['cov'])+']'),field('mean','['+', '.join(map(lit,l['mean']))+']'),field('weight',lit(l['om'])),field('deg',str(l['deg'])),field('full',pl9(l['full']))])+'\n')
        ls='['+', '.join(f'⟨{pl9(p)}, {ii}, {oo}⟩' for p,ii,oo in L)+']'
        out.append(f'/-- The data of term {k}. -/\ndef check{k} : TermData where\n'+'\n'.join([field('inn',pl9(d['D'])),field('out',pl9(d['U'])),field('letters',ls),
          field('atoms','['+', '.join('some '+lit(d['atoms'][x]) if x in d['atoms'] else 'none' for x in range(n))+']'),field('y',str(d['y'])),
          field('energy',{'a':'[(1, [0])]','b':'[(1, [1])]','a+b':'[(1, [0]), (1, [1])]'}[en]),field('loops','['+', '.join(f'loop{k}_{j+1}' for j in range(len(d['loops'])))+']')])+'\n')
        out.append(f'''/-- **Term {k} is a sum of weights times loops.** -/
theorem term{k} : TermForm data {k} (sub{w}[{i}]'(by decide)) := by
  refine TermData.termForm_of_check (C := check{k}) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) fun p hp y hy => ⟨by fits_energy check{k}, ?_⟩
  refine {''.join(f'.cons ?_ (' if j+1<len(d['loops']) else '.cons ?_ .nil' for j in range(len(d['loops'])))+')'*(len(d['loops'])-1)}
'''+'\n'.join(f'  · exact ⟨rfl, rfl, by fits_var loop{k}_{j+1}, by fits_line loop{k}_{j+1},\n      by {wtac(d,k,j)}⟩' for j in range(len(d['loops'])))+'\n')
    out.append(f'end QED.FourLoop.QuenchedLoop.Electron.W{w}\nend\n')
    s='\n'.join(out); s=s.replace(HEAD%(w,w,w)+'\n',HEAD%(w,w,w)); s=s.replace("public import QED.FourLoop.SetOneD.InnerWeights\n",f"public import QED.FourLoop.SetOneD.InnerWeights\n")
    open(OUT+f'InnerTerms{w}.lean','w').write(s); print(w,len(s.splitlines()),max(map(len,s.splitlines())))
for w in CL: emit(w)
