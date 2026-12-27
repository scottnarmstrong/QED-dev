"""Lean files of the discs for QED/Quadrature/ColumnTest.lean from columns.pkl.
usage: gen_discs.py DISC...      DISC = 4 59 16 63 (upwards, 51 functions), 4down 31 1 (downwards, 50 functions)
Writes QED/FourLoop/SetThree/Num/Disc/D<disc>/: Data<k> (columns, no theorems), Data (the list), Path (panel, segments, errors),
Grow<k> (growth of one segment), Pass<k> (tests of the columns), Step; and disc<disc>.pkl with the numbers for the joins."""
import sys,os,pickle,math,time; WANT=sys.argv[1:]; t0=time.time()
from place import OUT as LEAN,STORE,closed_system
from cpan import *
MOD='QED.FourLoop.SetThree.Num.Disc.'; DIR=str(LEAN/'Disc')+'/'; OUT=STORE+'disc'
say=lambda *a: print('%4.0fs'%(time.time()-t0),*a,flush=True)
# --- the rows exactly as Final.sysRows
def sysrows():
    F=closed_system()
    fac=[[0,1],[-1,1],[-2,1],[-4,1],[-16,1]]; R=[]
    for i in range(50):
        am=F['am'][i]; fs=[f for f,k in zip(fac,F['ae'][i]) for _ in range(k)]; x=max(max(len(l) for l in am)-1-sum(len(f)-1 for f in fs),0)
        R.append(([[int(F['ak'][i])],[1]+[0]*x]+fs,[(j,[int(y) for y in l]) for j,l in enumerate(am) if len(l)]))
    return R+[([[3],[0,1],[0,1],[-4,1]],[(0,[-8,-2,1]),(50,[0,-6])])]
HEAD="""/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

"""
def lean(name,imports,doc,body,public=True):
    p=DIR+name+'.lean'; os.makedirs(os.path.dirname(p),exist_ok=True)
    o=HEAD+''.join(('public ' if public else '')+f"import {x}\n" for x in imports)+f"\n/-!\n{doc}\n-/\n\n@[expose] public section\n\nopen QED.Quadrature QED.Quadrature.ComplexPanel\n\nnamespace QED.FourLoop.SetThree.Num.Final\n\n{body}\nend QED.FourLoop.SetThree.Num.Final\n"
    assert o.count('\n')<=1500,(name,o.count('\n')); assert name.split('/')[-1].startswith('Data') or max(map(len,o.split('\n')))<=100,name
    if not os.path.exists(p) or open(p).read()!=o: open(p,'w').write(o)
    return len(o)
g2=lambda x: f"⟨{x[0]}, {x[1]}⟩"
tag=lambda d: d.replace('4down','4Down')
UP=[('4',4),('59',59),('16',16),('63',63)]; CEN={4:(4,'4'),59:('59/8','59/8'),16:(16,'16'),63:('63/2','63/2'),31:('31/16','31/16'),1:(1,'1')}
def key(d):
    from fractions import Fraction as Fr
    if d=='4down': return '4down'
    c={'4':Fr(4),'59':Fr(59,8),'16':Fr(16),'63':Fr(63,2),'31':Fr(31,16),'1':Fr(1)}[d]; return next(k for k in D['discs'] if k!='4down' and Fr(k)==c)
Y=1000
def ends(path):
    a,b,q=path[0]; f=lambda x,y,q: (lambda g: ((x//g,y//g),q//g))(math.gcd(math.gcd(x,y),q)); s=f(a[0]-b[0],a[1]-b[1],q); a,b,q=path[-1]; return s,f(a[0]+b[0],a[1]+b[1],q)
def growth(G):
    fd=2**20; fn=int(math.exp(2*G/Y*1.00027)*(1+1e-9)*fd)+1
    while 2719**(2*G)*fd**Y>fn**Y*1000**(2*G): fn+=fn//10**6+1
    return fn,fd
def build(d):
    v=D['discs'][key(d)]; down=v['name']=='down'; N=50 if down else 51; sys_=SYS[:N]; al,et,m=v['al'],v['et'],v['m']; W=[int(x) for x in v['W']][:N]; assert len(W)==N
    n4='4' if d=='4down' else d; nf=51 if n4=='4' else N; sfx='Down' if d=='4down' else ''; T='D'+n4+sfx; tot={}
    sol=[[[int(x) for x in f] for f in c[:N]] for c in v['sol']]
    P=[disc(sys_,al,et,m,c,0,v['path'],[v['s']]*len(v['path']),W,Y) for c in sol]; legs=P[0]['legs']; dn=[max(l['dn'] for l in p['legs']) for p in P]; say(d,'computed')
    if d!='4down':   # data
        files=[]; cur=[]; size=lines=0; dep=[]
        def flush():
            nonlocal cur,size,lines,dep
            if cur: k=len(files)+1; tot[f'Data{k}']=lean(f'D{n4}/Data{k}',(dep or ['QED.Quadrature.ColumnTest']),f"# Columns on the disc around `T = {CEN[int(n4)][1]}`, part {k}\n\nGenerated file: the integer coefficients of the approximate functions.",'\n'.join(cur)); files.append(k); cur=[]; size=lines=0; dep=[]
        for c in list(range(26)):
            p=P[c]; nm=f'disc{n4}c{c}'; o=''
            for i,(x,y) in enumerate(p['sol']):
                assert not y
                if o.count('\n')>1200: flush(); cur=[o.rstrip('\n')+'\n']; flush(); dep=[MOD+f'D{n4}.Data{len(files)}']; o=''   # a long column goes on in the next file
                if x: o+=f"def {nm}s{i} : Stair :=\n"+wrap([f"({a}, ⟨{b}, {num(z)}⟩)" for a,b,z in x])+"\n"
            what='The approximate solution' if c==25 else f'Column {c}'
            o+=f"\n/-- {what}. -/\ndef {nm} : ComplexPanel.Column where\n  a := {p['a']}\n  sol :=\n"+wrap([f"({nm}s{i}, [])" if x else "([], [])" for i,(x,_) in enumerate(p['sol'])],"    ")
            o+=f"\n  w := {p['w']}\n  n := {p['n']}\n  k := {p['k']}\n  E :=\n"+wrap([str(x) for x in p['E']],"    ")+f"\n  dn := {num(dn[c])}\n"
            if not dep and cur and (size+len(o)>260000 or lines+o.count('\n')>1380 or c==25): flush()
            cur.append(o); size+=len(o); lines+=o.count('\n')+1
        flush()
        tot['Data']=lean(f'D{n4}/Data',[MOD+f'D{n4}.Data{k}' for k in files],f"# The columns on the disc around `T = {CEN[int(n4)][1]}`",f"/-- The columns. The last one is the approximate solution. -/\ndef disc{n4} : List ComplexPanel.Column :=\n"+wrap([f"disc{n4}c{c}" for c in range(26)])+"\n")
    B=f'base{n4}{sfx}'; L=f'path{n4}{sfx}'; (c0,q0),(c1,q1)=ends(v['path']); G=sum(sum(l['G']) for l in legs); fn,fd=growth(G)
    wt='wtDown' if down else 'wtUp'
    pan=(f"/-- The disc and the weights. -/\ndef {B} : Panel := centre {wt}\n" if n4=='4' else f"/-- The disc and the weights. -/\ndef {B} : Panel :=\n  ⟨⟨{al[0]}, {al[1]}⟩, ⟨{et[0]}, {et[1]}⟩, {m}, 0, 0, [], {wt}⟩\n")
    segs=''.join(f"\n/-- Segment {k+1} of the path. -/\ndef {L}s{k+1} : Leg :=\n  ⟨{g2(l['a'])}, {g2(l['b'])}, {l['q']}, {l['s']},\n    [{', '.join(map(str,l['G']))}]⟩\n" for k,l in enumerate(legs))
    tot['Path']=lean(f'{T}/Path',[MOD+'Weights']+(['QED.FourLoop.SetThree.Num.CentreColumns'] if n4=='4' else []),f"# The path in the disc around `T = {CEN[int(n4)][1]}`\n\nGenerated file: the panel, the segments and the growth on their pieces.",pan+segs+f"\n/-- The path. -/\ndef {L} : List Leg := [{', '.join(f'{L}s{k+1}' for k in range(len(legs)))}]\n")
    for k in range(len(legs)):
        tot[f'Grow{k+1}']=lean(f'{T}/Grow{k+1}',[MOD+f'{T}.Path','QED.FourLoop.SetThree.Num.CentreRows'],f"# The growth on the segment {k+1} of the path around `T = {CEN[int(n4)][1]}`",f"theorem grow{n4}{sfx}s{k+1} : ({L}s{k+1}.side &&\n    growTest {B} sysRows {N} {Y} {L}s{k+1}) = true := by decide +kernel\n")
    pickle.dump(dict(d=d,N=N,W=W,al=al,et=et,m=m,sol=sol,dn=dn,fn=fn,fd=fd,G=G,c0=c0,q0=q0,c1=c1,q1=q1,len=len(legs),ps=ps),open(OUT+f'{d}.pkl','wb'))
    grp=[list(range(a,min(a+5,25))) for a in range(0,25,5)]+[[25]]
    if d!='4down':
        for k,g in enumerate(grp):
            dat=sorted({f for f in range(1,40) for c in g if os.path.exists(DIR+f'D{n4}/Data{f}.lean') and f"def disc{n4}c{c} :" in open(DIR+f'D{n4}/Data{f}.lean').read()})
            tot[f'Pass{k+1}']=lean(f'{T}/Pass{k+1}',[MOD+f'D{n4}.Data{f}' for f in dat]+[MOD+f'{T}.Path','QED.FourLoop.SetThree.Num.CentreRows'],f"# Tests of the columns on the disc around `T = {CEN[int(n4)][1]}`, part {k+1}",'\n'.join(f"theorem passed{n4}c{c} : disc{n4}c{c}.Passed {B} sysRows {N} {L} :=\n  ComplexPanel.Column.passed (by decide +kernel)\n" for c in g))
    else:
        for k,g in enumerate(grp):
            dat=sorted({f for f in range(1,40) for c in g if os.path.exists(DIR+f'D4/Data{f}.lean') and f"def disc4c{c} :" in open(DIR+f'D4/Data{f}.lean').read()})
            tot[f'Pass{k+1}']=lean(f'{T}/Pass{k+1}',[MOD+f'D4.Data{f}' for f in dat]+[MOD+f'D4.Pass{k+1}',MOD+f'{T}.Side','QED.Quadrature.ColumnEnd'],f"# Residuals of the columns around `T = 4` on the way down, part {k+1}",'\n'.join(f"theorem solves4Downc{c} : Solves' {B} sysRows 50 {L} ({B}.col disc4c{c}).fnC\n    ({B}.col disc4c{c}).derC ({num(dn[c])} : ℕ) :=\n  passed4c{c}.solves_of_rest wtDown (by decide) (by decide +kernel) (by decide) side4Down\n" for c in g))
    if d=='4down': tot['Side']=lean(f'{T}/Side',[MOD+f'{T}.Path'],"# The segments of the path from `4` down",f"theorem side4Down : ∀ l ∈ {L}, l.side = true := by decide +kernel\n")
    # the step, for any errors at the start that pass the test
    lg='rfl | '*(len(legs)-1)+'rfl'
    st=f"/-- The growth on the path. -/\ntheorem grow{n4}{sfx} : ∀ l ∈ {L},\n    l.side = true ∧ growTest {B} sysRows {N} {Y} l = true := by\n  intro l hl\n  simp only [{L}, List.mem_cons, List.not_mem_nil, or_false] at hl\n  rcases hl with {lg}\n"+''.join(f"  · simpa only [Bool.and_eq_true] using grow{n4}{sfx}s{k+1}\n" for k in range(len(legs))) if len(legs)>1 else f"/-- The growth on the path. -/\ntheorem grow{n4}{sfx} : ∀ l ∈ {L},\n    l.side = true ∧ growTest {B} sysRows {N} {Y} l = true := by\n  intro l hl\n  simp only [{L}, List.mem_cons, List.not_mem_nil, or_false] at hl\n  subst hl\n  simpa only [Bool.and_eq_true] using grow{n4}{sfx}s1\n"
    if d!='4down':
        st+=f"\n/-- All columns pass the tests. -/\ntheorem passed{n4} : ∀ c ∈ disc{n4}, c.Passed {B} sysRows {N} {L} := by\n  simp only [disc{n4}, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n  exact ⟨"+wrap([f"passed{n4}c{c}" for c in range(26)],"    ",op='',cl='⟩').lstrip()+"\n"
        st+=f"\n/-- **The step over the disc**, from the errors `E` to the errors `E'`. -/\ntheorem discStep{n4} {{Z : ℕ → ℂ → ℂ}} {{x : ℕ → ℝ}} {{E : List ℕ}} (E' : List ℕ)\n    (h : NearCols {B} {N} disc{n4} Z x (pnt {g2(c0)} {q0}) E)\n    (hZ : SolvesOn {B} sysRows {N} {L} Z)\n    (hE : stepErrs {len(legs)} {fn} {fd} 26\n      (disc{n4}.map ComplexPanel.Column.dn) E E' = true) :\n    NearCols {B} {N} disc{n4} Z x (pnt {g2(c1)} {q1}) E' :=\n  h.step (fn := {fn}) (fd := {fd}) (Y := {Y}) E' hZ\n    (by decide +kernel) grow{n4} passed{n4} hE\n"
        tot['Step']=lean(f'{T}/Step',[MOD+f'D{n4}.Data',MOD+f'{T}.Path']+[MOD+f'{T}.Grow{k+1}' for k in range(len(legs))]+[MOD+f'{T}.Pass{k+1}' for k in range(len(grp))],f"# The step over the disc around `T = {CEN[int(n4)][1]}`",st)
    else:
        st+=f"\n/-- The residuals of the columns on the path. -/\ndef dn4Down : List ℕ :=\n"+wrap([num(x) for x in dn],"  ")+"\n"
        st+=f"\ntheorem solves4Down : List.Forall₂ (fun c (d : ℕ) => Solves' {B} sysRows 50 {L}\n    ({B}.col c).fnC ({B}.col c).derC d) disc4 dn4Down :=\n"+"\n".join("  "+' '.join(f".cons solves4Downc{c} <|" for c in range(k,min(k+3,26))) for k in range(0,26,3))+" .nil\n"
        st+=f"\n/-- **The step from `4` down**, from the errors `E` to the errors `E'`. -/\ntheorem discStep4Down {{Z : ℕ → ℂ → ℂ}} {{x : ℕ → ℝ}} {{E : List ℕ}} (E' : List ℕ)\n    (h : NearCols {B} 50 disc4 Z x (pnt {g2(c0)} {q0}) E)\n    (hZ : SolvesOn {B} sysRows 50 {L} Z)\n    (hE : stepErrs {len(legs)} {fn} {fd} 26 dn4Down E E' = true) :\n    NearCols {B} 50 disc4 Z x (pnt {g2(c1)} {q1}) E' :=\n  h.step_of_solves (fn := {fn}) (fd := {fd}) (Y := {Y}) dn4Down E' hZ\n    (by decide +kernel) grow4Down (solves_of_forall₂ solves4Down) hE\n"
        tot['Step']=lean(f'{T}/Step',[MOD+f'D{n4}.Data',MOD+f'{T}.Path']+[MOD+f'{T}.Grow{k+1}' for k in range(len(legs))]+[MOD+f'{T}.Pass{k+1}' for k in range(len(grp))],f"# The step over the disc around `T = {CEN[int(n4)][1]}`",st)
    say(d,'growth 2^%.1f'%(math.log2(fn/fd)),'files',len(tot),'MB %.2f'%(sum(tot.values())/1e6),{k:round(v/1000) for k,v in tot.items()}); return tot
if __name__=='__main__':
    D=pickle.load(open(STORE+'columns.pkl','rb')); ps=D['ps']; SYS=sysrows()
    wu=D['discs'][key('4')]['W']; wd=D['discs']['4down']['W']
    lean('Weights',['QED.Quadrature.ColumnTest'],"# The weights on the two paths\n\nGenerated file.","/-- The weights of the `51` functions on the path from `4` to infinity. -/\ndef wtUp : List ℕ :=\n"+wrap([num(int(x)) for x in wu[:51]],"  ")+"\n\n/-- The weights of the `50` functions on the path from `4` to zero. -/\ndef wtDown : List ℕ :=\n"+wrap([num(int(x)) for x in wd[:50]],"  ")+"\n")
    s=0
    for d in WANT: s+=sum(build(d).values())
    say('text together %.2f MB'%(s/1e6))
