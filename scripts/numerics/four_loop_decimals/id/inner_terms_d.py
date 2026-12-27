"""Writes QED/FourLoop/SetOneD/Num/InnerTerms<word>.lean for the words 001122, 010122 and 011022, and
Num/InnerOneLeg.lean and Num/InnerOneMass.lean for the words with one photon."""
import sys,textwrap,re
from data_d import *
from data_d import ONE_
from paths import SRC,OUT
from wrap import wrap_file
DN=lambda w:f'Electron.W{w}.data' if w not in ONE_ else f'(lift Electron.InD.D{w}.data)'
SB=lambda w:f'sub{w}' if w not in ONE_ else f'one{w}'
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

public import QED.FourLoop.SetOneD.Num.InnerTactics

/-!
# The subtraction terms of the table `%s` in the dimension `d`

The data of the check of `QED.FourLoop.SetOneD.Num.InnerCheck` for each term, and the proof that the
terms are those of `sub%s`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.FourLoop.QuenchedLoop.Electron (LoopData TermData crossedDet nestedDet
  allParams)

namespace QED.FourLoop.QuenchedLoop.Num.Inner.W%s

variable {d : ℝ}

'''
def pt(p):
    """a polynomial in the nine variables as a Lean expression"""
    v=['p.1.1','p.1.2']+[f'p.2 {k}' for k in range(6)]+['y','d']
    return ' + '.join(' * '.join(v[k] for k,e in enumerate(m) for _ in range(e)) for m,c in p.to_dict().items() if c==1)
def wtac(d,k,j):
    sub=lambda s:re.sub(r'α (\d)',r'p.2 \1',s); P={'a':'p.1.1','b':'p.1.2'}
    if d['ws'][j]=='1': return f'fits_one loop{k}_{j+1} check{k}'
    if not d['two']:
        w=d['ws'][j]; m=re.match(r'(?:inner\w+|selfVertex) a b (\([^)]*\)|α \d) (\([^)]*\)|α \d)$',w)
        g_=lambda x:(lambda z:f'({z})' if '+' in z else z)(sub(x.strip('()')))
        if m: return f'fits_weight (({P["a"]} + {g_(m[1])})\n        * ({P["b"]} + {g_(m[2])})) p y d hp\n        loop{k}_{j+1} check{k}'
        f_=lambda x:(lambda z:f'({z})' if '+' in z else z)(sub(x.strip('()')))
        f=[f'({P[t]} + {f_(x)})' for t,x in re.findall(r'Weight ([ab]) (\([^)]*\))',w)]
        if w.startswith('inside'): return f"fits_inside {f[0]} p y d hp\n        loop{k}_{j+1} check{k}"
        return f"fits_{'product' if len(f)==2 else 'weight'} {' '.join(f)} p y d hp\n        loop{k}_{j+1} check{k}"
    fn,x,yv,args=d['two']; 
    if fn in('outerVertex','innerVertex'): u=f"(ringDet {P[x]} {P[yv]} {sub(args[0])}\n        {sub(args[1])})"
    else: u=f"({'nestedDet' if fn[:6]=='nested' else 'crossedDet'} {P[x]} {P[yv]}\n        {sub(args[0])})"
    return f'fits_pair {u} p y d hp hy hd\n        loop{k}_{j+1} check{k}'
def source(w,i):
    '''the loops of term i of the list of w, from the Lean source, at the parameters p'''
    t=open(SRC+'Num/'+('InnerOne' if w in ONE_ else 'InnerTerms')+'.lean').read()
    t=t[t.index(f'def {SB(w)} '):]; t=t[t.index(':= ['):]
    for _ in range(i+1): t=t[t.index('α => [')+6:]
    r=[]; dep=0; cur=''
    for c in t:
        if dep==0 and c in ',]':
            r.append(' '.join(cur.split())); cur=''
            if c==']': break
            continue
        dep+=(c in '([{')-(c in ')]}'); cur+=c
    sub=lambda z:re.sub(r'\bb\b(?!\')','p.1.2',re.sub(r"\ba\b(?!')",'p.1.1',re.sub(r'α (\d)',r'p.2 \1',z)))
    word=lambda z:re.sub(r'\be\b','.leg',re.sub(r'\bx\b','.mass',z.replace("a'",'.light 0')))
    return [sub(word(z)) for z in r]
def emit(w):
    out=[HEAD%(w,w,w)]
    for i in range(len(T[w])):
        d=term(w,i); d['ws']=[q[0] for q in T[w][i][1]]; tabs=[]; k=i+1; L=d['letters']; n=max(d['atoms'])+1; en=d['E'].replace(' ','')
        for j,l in enumerate(d['loops']):
            nn=0 if l['ph'] is None else 1; word='['+', '.join({0:'.leg',1:'.light 0',3:'.mass'}[c] for c in l['W'])+']'
            word2=word if nn==0 else '['+', '.join({0:'.leg',1:'.light 0',3:'.mass'}[c] for c in l['W'])+']'
            m=re.match(r'^(.*?)(massTable|plainTable|traceTable) \[.*?\](\)*)$',l['tb']); tb=f'{m[1]}traceTable (n := {nn}) {word}{m[3]}'; tabs.append(tb)
            out.append(f'/-- Loop {j+1} of term {k}. -/\ndef loop{k}_{j+1} : LoopData where\n'+'\n'.join([field('word',word2),field('table','[]'),
              field('lines','['+', '.join('['+', '.join(str(c+2) for c in q)+']' for q in l['ln'])+']'),field('light','[]' if nn==0 else f"[{dict(a=0,b=1)[l['ph']]}]"),
              field('cov','['+', '.join('['+', '.join(map(lit,r))+']' for r in l['cov'])+']'),field('mean','['+', '.join(map(lit,l['mean']))+']'),field('weight',lit(l['om'])),field('deg',str(l['deg'])),field('full',pl9(l['full']))])+'\n')
        ls='['+', '.join(f'⟨{pl9(p)}, {ii}, {oo}⟩' for p,ii,oo in L)+']'
        out.append(f'/-- The data of term {k}. -/\ndef check{k} : TermData where\n'+'\n'.join([field('inn',pl9(d['D'])),field('out',pl9(d['U'])),field('letters',ls),
          field('atoms','['+', '.join('some '+lit(d['atoms'][x]) if x in d['atoms'] else 'none' for x in range(n))+']'),field('y',str(d['y'])),
          field('energy',{'a':'[(1, [0])]','b':'[(1, [1])]','a+b':'[(1, [0]), (1, [1])]','0':'[]'}[en]),field('loops','['+', '.join(f'loop{k}_{j+1}' for j in range(len(d['loops'])))+']')])+'\n')
        out.append(f'/-- The tables of the loops of term {k}. -/\ndef tabs{k} : List Pairs := '+wrap('['+', '.join(tabs)+']',2,33)+'\n')
        Dt=DN(w); of=1 if w not in ONE_ else 0; sb=SB(w)
        out.append(f'''theorem loops{k} : check{k}.loopsOK = true := by
  decide +kernel

theorem num{k} : numOK {Dt} {k-1+of} check{k} tabs{k} = true := by
  decide +kernel
''')
        src=source(w,i); nl=len(d['loops']); assert len(src)==nl,(w,i,src)
        pr=lambda j:'fits_pair' in wtac(d,k,j); one=lambda j:d['ws'][j]=='1'
        for j in range(nl): out.append(f'''theorem fits{k}_{j+1}{' (hd : 0 < d)' if pr(j) else ''} {{p : (ℝ × ℝ) × (Fin 6 → ℝ)}}{'' if one(j) else ' (hp : p ∈ allParams 6)'} {{y : ℝ}}{'''
    (hy : 0 < y)''' if pr(j) else ''} :
    Fits d check{k} (pointD p y d) (loop{k}_{j+1}, {tabs[j]})
    {src[j]} :=
  ⟨rfl, rfl, by fits_var loop{k}_{j+1}, by fits_line loop{k}_{j+1},
    by {wtac(d,k,j)}⟩
''')
        con='.nil'
        for j in reversed(range(nl)): con=f'.cons {'(' if not one(j) else ''}fits{k}_{j+1}{' hd hp hy)' if pr(j) else '' if one(j) else ' hp)'} '+(con if con=='.nil' else f'({con})')
        out.append(f'''/-- **Term {k-1+of} is a sum of weights times loops.** -/
theorem term{k} (hd : 0 < d) :
    TermForm d {Dt} {k-1+of} (({sb} d)[{i}]'(by simp [{sb}])) :=
  termForm_of_check (C := check{k}) (Q := tabs{k}) hd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) loops{k} (by decide +kernel) num{k}
    fun p {'_' if all(one(j) for j in range(nl)) else 'hp'} y {'hy' if any(pr(j) for j in range(nl)) else '_'} => ⟨by
      fits_energy {dict([('a','p.1.1'),('b','p.1.2'),('a+b','(p.1.1 + p.1.2)'),('0','0')])[en]} p y d check{k},
      {con}⟩
''')
    if w in ONE_: return '\n'.join(out[1:])
    out.append(f'end QED.FourLoop.QuenchedLoop.Num.Inner.W{w}\nend\n')
    s='\n'.join(out); s=s.replace(HEAD%(w,w,w)+'\n',HEAD%(w,w,w))
    open(OUT+f'Num/InnerTerms{w}.lean','w').write(s); wrap_file(OUT+f'Num/InnerTerms{w}.lean'); print(w,len(s.splitlines()),max(map(len,s.splitlines())))
def emit_one(name,ws,first):
    head=HEAD%('00000','00000','00000'); a=head.index('/-!'); b=head.index('@[expose]')
    head=head[:a].replace('InnerTactics','InnerOne')+f"""/-!
# The tables with one photon whose word begins with {first}

The data of the check of `QED.FourLoop.SetOneD.Num.InnerCheck` for the two terms of each table, and
the proof that the terms are those of `QED.FourLoop.SetOneD.Num.InnerOne`. In each namespace
`term1` is term 0 of the table, the loop of the word, and `term2` is term 1, the subtraction term.
-/

"""+head[b:]
    head=head[:head.index('\nnamespace')+1]
    s=head+'\n'.join(f'namespace QED.FourLoop.QuenchedLoop.Num.Inner.W{w}\n\nvariable {{d : ℝ}}\n\n'+emit(w)+f'\nend QED.FourLoop.QuenchedLoop.Num.Inner.W{w}\n' for w in ws)+'\nend\n'
    open(OUT+'Num/'+name+'.lean','w').write(s); wrap_file(OUT+'Num/'+name+'.lean'); print(name,len(s.splitlines()),max(map(len,s.splitlines())))
for w in ('001122','010122','011022'): emit(w)
import data_one
emit_one('InnerOneLeg',['00113','00131','00311','01013','01031','01103'],'an external vertex')
emit_one('InnerOneMass',['01130','01301','01310','03011','03101','03110'],'the mass insertion')
