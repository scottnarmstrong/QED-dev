"""Writes Num/Table<word>.lean; arguments: words."""
import json,re,sys,textwrap
WS=sys.argv[1:]; G='@W@/id/dec/gate/'; L='@W@/repo/QED/FourLoop/SetOneD/'
src=open(G+'gend3.py').read().split('LOOPS=')[0]; sys.argv=['x','4']; exec(src)
def pm(a,b):
    r={}
    for k,c in a:
        for l,e in b: t=tuple(x+y for x,y in zip(k,l)); r[t]=r.get(t,0)+c*e
    return [(k,c) for k,c in r.items() if c]
fr=lambda p:frozenset((tuple(m),c) for m,c in p)
ev=lambda c:sum(a*4**k for k,a in enumerate(c))
Wr=lambda s:'\n'.join(textwrap.wrap(s,98,initial_indent='  ',subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
f=lambda x:'['+', '.join(map(f,x))+']' if isinstance(x,list) else '('+', '.join(map(f,x))+')' if isinstance(x,tuple) else str(x)
for w in WS:
    J=json.load(open(G+f'md/q_{w}.json')); LP,LA,Lnu,LT=load(L+f'ElectronMassTable{w}.lean')
    P=[[(tuple(m),c) for m,c in p] for p in J['P']]; lat=[(fr(N),fr(LP[b])) for N,b in LA]; assert len(set(lat))==len(lat)
    ix={a:lat.index((fr(N),fr(P[b]))) for a,(N,b) in enumerate(J['atoms'])}; assert len(J['terms'])==len(LT)==2 and J['nu']==Lnu
    nums=[]; ex=[]; extra=[]
    for t,(u,e,num) in zip(J['terms'],LT):
        q=P[t['us'][0]]
        for x in t['us'][1:]: q=pm(q,P[x])
        assert fr(q)==fr(LP[u]) and [(fr(P[a]),fr(P[b])) for a,b in t['ex']]==[(fr(LP[a]),fr(LP[b])) for a,b in e]
        d={}
        for c,m in t['num']:
            k=tuple(sorted((ix[a],p) for a,p in m)); assert k not in d; d[k]=[t['sign']*z for z in c]
        old=[tuple(sorted(map(tuple,m))) for c,m in num]; r=[]
        for (c,m),k in zip(num,old): assert ev(c)==ev(d[k]) and c; r.append((d.pop(k),[tuple(z) for z in m]))
        for k,c in d.items(): assert ev(c)==0; r.append((c,list(k)))
        extra.append(len(d)); nums.append(r); ex.append((u,[tuple(z) for z in e]))
    M=f'M{w}'; NS=f'QED.FourLoop.QuenchedLoop.Electron.InD.D{w}'; K=' := by\n  decide +kernel\n'
    ck=open(L+f'ElectronMassTable{w}Check.lean').read(); g=re.search(r'grp 6 data (\d+)\s+(\[\[.*?\]\])',ck); assert ck.count('theorem ray')==1
    o=[f'''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMassTable{w}Check
public import QED.FourLoop.SetOneD.Num.TableFour
import Mathlib.Tactic.IntervalCases

/-!
# The table of the word `{w}` with traces in `d` dimensions

`data` has the polynomials, the atoms and the exponents of the table `{M}.data`. Its numerators
are those of the word and of its subtraction term with the traces of the Dirac matrices and the
contractions in `d` dimensions; the numerators of `{M}.data` have the traces of `d = 4`. The
table is data: this file does not prove where the numerators come from.

* `four`: the two tables have the same density at `d = 4`.
* `setsOK`: the conditions `Fan.SetsOK` hold, with the radius `1 / 6` in `d` and the margin
  `1 / 34`. In particular the leading terms cancel on the one ray that needs it, for all `d`.
-/

@[expose] public section

open QED.ThreeLoopE.ThmR QED.ThreeLoopE.ThmR.Fast
open QED.FourLoop.QuenchedLoop.Electron.Fan QED.FourLoop.QuenchedLoop.Electron.Fan.Check
open QED.FourLoop.QuenchedLoop.Electron.Check (used)

namespace {NS}
''']
    for i,r in enumerate(nums):
        ps=[r[k:k+20] for k in range(0,len(r),20)]
        if len(ps)==1: o.append(f'/-- The numerator of term {i}. -/\ndef num{i} : List (List ℤ × List (ℕ × ℕ)) :=\n'+Wr(f(ps[0]))+'\n'); continue
        for k,q in enumerate(ps): o.append(f'/-- The numerator of term {i}, part {k+1} of {len(ps)}. -/\ndef num{i}_{k} : List (List ℤ × List (ℕ × ℕ)) :=\n'+Wr(f(q))+'\n')
        o.append(f'/-- The numerator of term {i}. -/\ndef num{i} : List (List ℤ × List (ℕ × ℕ)) := '+' ++ '.join(f'num{i}_{k}' for k in range(len(ps)))+'\n')
    o.append(f'/-- **The table of the word `{w}` with traces in `d` dimensions.** -/\ndef data : Data := ⟨{M}.polys, {M}.ats, {f(Lnu)}, [\n'+',\n'.join(f'  ⟨{u}, {f(e)}, num{i}⟩' for i,(u,e) in enumerate(ex))+']⟩\n')
    o.append(f'theorem frame_eq : data.terms.map frame = {M}.data.terms.map frame'+K)
    o.append(f'''/-- **The density at `d = 4`** is the one of the table with traces at `d = 4`. -/
theorem four {{n : ℕ}} (α : Fin n → ℝ) : data.dens 4 α = {M}.data.dens 4 α :=
  dens_four (S := data) (T := {M}.data) rfl rfl rfl frame_eq α

theorem four_only (i : ℕ) {{n : ℕ}} (α : Fin n → ℝ) :
    (only data i).dens 4 α = (only {M}.data i).dens 4 α :=
  dens_four_only (S := data) (T := {M}.data) rfl rfl rfl frame_eq i α
''')
    o.append('theorem wf : data.wfOK 7 = true'+K); o.append('theorem exch_used : ((used data).dedup.all fun k => Fan.exch 6 (data.p k)) = true'+K)
    o.append(f'theorem side_ok : side 6 data {M}.rays {M}.crit = true'+K)
    o.append(f'theorem ray0 :\n    (data.rayF {M}.r0 && rayVF data {M}.r0 && data.margOK 1 6 1 34 {M}.r0) = true'+K)
    for i in range(4): o.append(f'theorem free{i} : ((List.range 64).all fun k => ({M}.crit.any fun c => c.1 == 64 * {i} + k) ||\n    64 * {i} + k == 0 || 64 * {i} + k + 1 == 2 ^ 8 || triv 6 1 6 1 34 data (64 * {i} + k)) = true'+K)
    o.append(f'theorem group0 : ((List.range (2 ^ 8)).all (grp 6 data {g[1]} {" ".join(g[2].split())})) = true'+K)
    o.append(f'theorem sgn_eq : sgnT 6 data = sgnT 6 {M}.data := rfl\n')
    o.append(f'''/-- **The conditions on the table hold on all rays.** -/
theorem setsOK : SetsOK 6 1 6 1 34 data (rayOf 6 data {M}.rays {M}.crit) := by
  refine setsOK_of_checks 64 4 rfl wf exch_used side_ok ?_ (fun i hi => ?_) ?_
    (sign_of_rows (w := 64) (n := 4) rfl {M}.signs rfl (fun i hi => ?_) {M}.nest_signs)
  · simp only [{M}.rays, List.all_cons, List.all_nil, Bool.and_true, ray0]
  · interval_cases i
    exacts [free0, free1, free2, free3]
  · simp only [{M}.crit, List.all_cons, List.all_nil, Bool.and_true]
    exact group0
  · rw [sgn_eq]
    interval_cases i
    exacts [{M}.sign0, {M}.sign1, {M}.sign2, {M}.sign3]

end {NS}
end''')
    s='\n'.join(o)+'\n'; bad=[l for l in s.split('\n') if len(l)>99]; assert not bad,bad[:2]
    open(L+f'Num/Table{w}.lean','w').write(s); print(w,'new monomials with value 0 at d = 4',extra,'lines',s.count('\n'))
