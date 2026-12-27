"""From the exact solution: the files Tree1, Tree, Labels, Target and Value of a large pair.

usage: value_large.py TAG
The labels of the bare density give the left side of the certificate.
"""
import sys,os,pickle,re
from math import comb
import paths
import target as G,link as K
from exist import li
from emit import templates
# powers of the density
NUL=dict(a=(1,1,1,2,2,2,2,2,0),b=(1,1,1,2,2,3,2,0,0),c=(1,1,1,2,2,2,2,2,0),d=(1,1,1,2,2,2,2,2,0),g=(1,1,1,2,3,2,2,0,0),i=(1,1,1,3,2,2,2,0,0),j=(1,1,1,3,3,2,0,0,0))
def trees(ks,m=128):
    """the tree in pieces of at most m labels, one definition for each piece"""
    o=[]
    def go(ks):
        if len(ks)<=m:
            o.append(f'/-- Part {len(o)+1} of the tree of the labels. -/\nnoncomputable def tree{len(o)+1} : T := {G.tree(ks)}\n');return f'tree{len(o)}'
        h=len(ks)//2;a=go(ks[:h]);b=go(ks[h:]);return f'.nd {ks[h-1]} ({a}) ({b})'
    s=re.sub(r'\((tree\d+)\)',r'\1',go(ks));return o+[f'/-- The tree of the labels of the density. -/\nnoncomputable def labelTree : T := {s}\n']
import textwrap
def wrap(t):
    o=[]
    for l in t.split('\n'):
        if len(l)<=100 or l.lstrip().startswith(('/--','theorem')):o.append(l);continue
        ind=len(l)-len(l.lstrip())
        o+=textwrap.wrap(l.strip(),98,initial_indent=' '*ind,subsequent_indent=' '*(ind+2),break_long_words=False,break_on_hyphens=False)
    return '\n'.join(o)
tag=sys.argv[1];f,p=tag[0],int(tag[1]);k=3*'abcdghij'.index(f)+p;F=f.upper();name='Cut'+tag.upper()
out=str(paths.OUT/name);ns='QED.FourLoop.SetThree.Num.'+name
D=pickle.load(open(paths.SOL/(tag+'.sol'),'rb'))
class C:pass
C.zs=templates(paths.IBP/(tag+'.in'),9,False)[1];C.tg=[]
for r,t in zip(D['meta'],D['tg']):
    o={}                                                  # T^i (d-4)^j -> d^m T^i
    for (i,j),c in t.items():
        for m in range(j+1):o[m,i]=o.get((m,i),0)+c*comb(j,m)*(-4)**(j-m)
    C.tg.append(([(r[1]>>4*i&15)-6 for i in range(9)],[(a,b,0,c) for (a,b),c in o.items() if c]))
G.NU=dict(NUL,**G.NU)
ks,zs,deg,nrm=G.data(f,p,k,C)
abs_=sum(abs(c)*comb(j,m)*4**(j-m) for t in D['tg'] for (i,j),c in t.items() for m in range(j+1))
Dg=deg+3;W=max(max(nrm,abs_).bit_length()+6,48)
E=min(m[1] for m in D['q'])+4
HEAD=open(out+'/Link.lean').read().split('public import')[0];pre='\n\n@[expose] public section\n\n'
sc=',\n  '.join(f"(.zer ⟨⟨{k}, {i}, {li(J)}, {li(rest)}, {li(w)}, {D_}, {K.ll(C_)}⟩, by decide +kernel⟩ {li(l)})" for (i,J,rest,w,D_,C_),l in zs)
for x in os.listdir(out):
    if re.fullmatch(r'Tree\d*\.lean',x):os.remove(out+'/'+x)
gs=[[]]
for x in map(wrap,trees(ks)):
    if sum(y.count('\n')+1 for y in gs[-1])+x.count('\n')>1300:gs.append([])
    gs[-1].append(x)
for i,g in enumerate(gs):
    last=i==len(gs)-1;imp=f'{ns}.Tree{i}' if i else 'QED.DimReg.GaussCert.Target'
    open(out+('/Tree.lean' if last else f'/Tree{i+1}.lean'),'w').write(HEAD+f'''public import {imp}

/-!
# The family `f3{f}` with the massive photon {p}: the labels of the left side{'' if len(gs)==1 else f', part {i+1}'}

Generated file: the tree of the labels of the bare density, for the check `checkT`.
-/{pre}open QED.DimReg.GaussCert

namespace {ns}

'''+'\n'.join(g)+f'\nend {ns}\n')
open(out+'/Labels.lean','w').write(HEAD+wrap(f'''public import {ns}.Data
public import {ns}.Tree
public import QED.DimReg.GaussCert.CutSide
public import QED.FourLoop.SetThree.Num.Sectors

/-!
# The family `f3{f}` with the massive photon {p}: vanishing labels of the left side

The labels of the bare density which vanish, and a check of the left side of the certificate.
-/{pre}open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace {ns}

/-- The labels which vanish. -/
noncomputable def scaleless : List (Stp prob) := [
  {sc}]

/-- The left side of the certificate has labels in range. -/
theorem target_ok : tgOk (prob.sec {k}).N (cutSide target) = true :=
  tgOk_cutSide (by decide +kernel)

end {ns}
'''))
open(out+'/Target.lean','w').write(HEAD+wrap(f'''public import {ns}.Labels
public import QED.FourLoop.SetThree.Num.Family{F}

/-!
# The family `f3{f}` with the massive photon {p}: the left side

The labels of the bare density are the combination `target` of the certificate, up to labels which
vanish.
-/{pre}open QED.Algebra.CompactCert QED.DimReg.GaussCert

namespace {ns}

/-- The labels of the density give the left side of the certificate. -/
theorem density_ok : checkT {W} {Dg} 1 labelTree (top{F} {p}) [(0, 0, 1)] (tgt{F} {p})
    (tgLabels {k} (cutSide target)) scaleless = true := by
  rw [← sideK_eq (b := {k*16**9}) (by norm_num)]
  decide +kernel

end {ns}
'''))
open(out+'/Value.lean','w').write(HEAD+f'''public import {ns}.Reduction
public import {ns}.Target

/-!
# The bare density of `f3{f}` with the massive photon {p}, modulo `(d - 4) ^ {E}`

The bare density of the family times `exp (-(T * a {p}))` has a value for all irrational `d > 0` and
all `T > 0`. This value, times the polynomial `q`, is a combination of the values of the masters, up
to `(d - 4) ^ {E}` times an explicit combination of values. The variables of all polynomials are `T`
and `d - 4`. The values of the labels carry the sign `(-1) ^ (sum of the powers)` (`secVal`).
-/{pre}open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ChainProof.SetECrossDom (bareRho)

namespace {ns}

/-- **The bare density in master integrals, modulo `(d - 4) ^ {E}`.** The multipliers `v` do not
depend on `d` and `T`. -/
theorem hasVal_masters : ∃ v : ℕ → ℕ, ∀ d T : ℝ, 0 < d → Irr d → 0 < T →
    ∃ w : ℂ, HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a {p})) : ℂ) * bareRho d {'abcdefghij'.index(f)} a) w ∧
      q.eval (T : ℂ) (d - 4) 1 * w -
        (masters.map fun u => box.val u.2 (T : ℂ) (d - 4) 1 *
          secVal prob d T {k} (vec 9 u.1)).sum =
        ((d : ℂ) - 4) ^ {E} * cutRem box 9 codes (colsOf layers rest).toList q target v
          (secVal prob d T {k}) (T : ℂ) (d - 4) 1 := by
  obtain ⟨v, hv⟩ := reduction
  refine ⟨v, fun d T hd hd' hT => ⟨_, hasVal_bare{F} hd {p} ((fams {k} (by norm_num)).fine hd' hT), ?_⟩⟩
  have h := checkT_sound (good hd hd' hT) density_ok
  rw [evL_cons, evL_nil, tgLabels_cut rfl target_ok 1] at h
  rw [← hv d T hd hd' hT, ← h]
  simp

end {ns}
''')
for x in sorted(y[:-5] for y in os.listdir(out) if re.fullmatch(r'(Tree\d*|Labels|Target|Value)\.lean',y)):print(x,os.path.getsize(out+f'/{x}.lean'),[i+1 for i,l in enumerate(open(out+f'/{x}.lean')) if len(l)>101][:5])
