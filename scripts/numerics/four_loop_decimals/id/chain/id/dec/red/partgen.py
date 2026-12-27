"""Writes Num/RedRows.lean and Num/TwoRows.lean."""
import re,json
from link import *
OFF=2**45; rest=[lab(r['sector'],r['exponents']) for r in J['rest']]
def strip(x):
    x=list(x)
    while x and x[-1]==0: x.pop()
    return x
def row(w,rows):
    """rows: [(int,(c,x),[(key,poly)])]"""
    add=lambda *l:(math.prod(z[0] for z in l),[sum(z) for z in zip(*[z[1] for z in l])])
    its=[x if len(x)==6 else (x[0],x[1],one,one,0,x[2]) for x in rows]
    for b,n,m in J['P'][w]:
        c,x=fz(pol(m)); n=pol(n)
        if b>=36: its.append((-1,(c,x),one,n,0,[(OFF+key(rest[b-36]),one)])); continue
        its.append((-1,(c,x),one,n,kk[b],[(key(new[b]),one)]))
        if new[b] in NEW: its.append((1,add((c,x),NEW[new[b]]),one,n,kk[b],[(key(l),p) for l,p in NEW[new[b]][2]]))
    K=1; e=[0]*len(FAC)
    for _,(c,x),*_ in its: K=lcmm(K,abs(c)); e=[max(u,v) for u,v in zip(e,x)]
    T={};NN={};D=0
    for sg,(c,x),p,u,k,R in its:
        z=[v-w_ for v,w_ in zip(e,x)]; z[0]+=k; m=p*u*(sg*(K//c)); n=abs(sg*(K//c))*nrm(p)*nrmt(u); g=dt(p)+dt(u)
        for h,j,nn,dd in zip(FAC,z,FN,FD): m*=h**j; n*=nn**j; g+=dd*j
        for l,q in R: T[l]=T.get(l,0*one)+m*q; NN[l]=NN.get(l,0)+n*nrm(q); D=max(D,g+dt(q)+1)
    bad=[(l,len(v)) for l,v in T.items() if len(v)]
    return (K,strip(e)),max(NN.values()).bit_length()+1,D,sorted(T),bad
def leanrows(f):
    s=open(f).read(); g=lambda t:eval(re.sub(r'\s+',' ',t))
    P={m[1]:pol(g(m[2])) for m in re.finditer(r'def (row[PQ]\w+) : List \(ℕ × ℕ × ℤ\) := (\[.*?\])\n\n',s,re.S)}
    E={m[1]:[(int(a),P[b]) for a,b in re.findall(r'\((\d+), (rowP\w+)\)',m[2])] for m in re.finditer(r'def (rowE\d) .*?:=(.*?)\n\n',s,re.S)}
    return P,E
def tree(ks):
    if len(ks)==1: return f'.lf {ks[0]} 0 0'
    m=len(ks)//2; return f'.nd {ks[m-1]} ({tree(ks[:m])}) ({tree(ks[m:])})'
if __name__=='__main__':
    P,E=leanrows('@W@/repo/QED/FourLoop/SetOneD/Num/TwoRows.lean')
    for w in (1,2,3):
        c,x=fz(P[f'rowQ{w}']); r=row(w,[(1,(c,x),E[f'rowE{w}'])]); print(w,(c,strip(x)),r[0],'W',r[1],'D',r[2],'bad',r[4]); print(tree(r[3]))
    from textwrap import wrap as tw
    wrap=lambda s,n=98:'\n'.join(tw(s,n,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False)); li=lambda l:'['+', '.join(map(str,l))+']'
    hd='''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

'''
    R={w:(fz(P[f'rowQ{w}']),)+row(w,[(1,fz(P[f'rowQ{w}']),E[f'rowE{w}'])]) for w in (1,2,3)}
    ks=sorted(set().union(*[r[4] for r in R.values()])); W=max(r[2] for r in R.values()); D=max(r[3] for r in R.values())
    o=[]
    for w,nm in ((1,'the words with one photon and one mass insertion'),(2,'two mass insertions'),(3,'one mass insertion')):
        (c,x),q,*_=R[w]
        o.append(f'/-- The row of {nm} with its denominator. -/\n'+wrap(f'def lowRow{w} : List (ℤ × Rcomb) := [(1, ⟨0, {c}, {li(strip(x))}, TwoLoop.rowE{w}⟩)]'))
        o.append(f'/-- The common denominator for {nm}. -/\n'+wrap(f'def lowDen{w} : Fc := ({q[0]}, {li(q[1])})'))
    o.append('/-- The tree of the labels. -/\n'+wrap('def lowTree : T := '+tree(ks)))
    for w in (1,2,3):
        o.append(f'theorem lowRow{w}_check : linK {W} {D} lowTree fac₂ (partItems lowDen{w} {w} lowRow{w}) = true := by\n  decide +kernel')
        o.append(f'theorem lowRow{w}_ok : (partOk lowDen{w} {w} lowRow{w} && Row.low TwoLoop.rowE{w} &&\n    facK TwoLoop.rowQ{w} {R[w][0][0]} {li(strip(R[w][0][1]))}) = true := by decide +kernel')
    s=hd+'''public import QED.FourLoop.SetOneD.Num.RedParts
public import QED.FourLoop.SetOneD.Num.TwoRows

/-!
# The rows of the loops with at most one photon

`parts_low`: near `d = 4` the sums `1`, `2` and `3` are the combinations of the masters with the
coefficients `P` of `reduction ρ z`.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.Algebra.CompactCert

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-- The indices of a combination are indices for values at `s`. -/
def Row.low (E : Row) : Bool := E.all fun p => decide (p.1 < restOff)

theorem comb_low {E : Row} (h : E.low = true) (d s : ℝ) :
    (Rel.combOf Rel.sectors false E).val d s = E.val d s (allVal d s) := by
  rw [Comb.val, Rel.combOf, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  rw [allVal, ite_eq_left (of_decide_eq_true (List.all_eq_true.1 h p hp))]
  change _ * _ * Point.val _ d s = _ * (_ * Point.val _ d s)
  ring

'''+'\n\n'.join(o)+'''

/-- One row, given as a combination of the old labels with a denominator. -/
theorem low_row (ρ : ℝ → ℝ) (z : ℝ) {W D : ℕ} {T : T} {q : Fc} {c : ℤ} {x : List ℕ} {E : Row}
    {Q : List (ℕ × ℕ × ℤ)} (w : Fin 4)
    (hc : linK W D T fac₂ (partItems q w [(1, ⟨0, c, x, E⟩)]) = true)
    (hk : (partOk q w [(1, ⟨0, c, x, E⟩)] && E.low && facK Q c x) = true) (hq : q.1 ≠ 0) {F : ℝ}
    {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) (h1 : ∀ f ∈ fac₂, pv f (d - 4) s ≠ 0)
    (h : evL Q d s * F = (Rel.combOf Rel.sectors false E).val d s) :
    F = ∑ a, (reduction ρ z).P d s w a * ((reduction ρ z).point a).val d s := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hk
  have hq' : q.val d s ≠ 0 := mul_ne_zero (by exact_mod_cast hq) (mon_ne h1 _)
  rw [← part_row ρ z w hc hk.1.1 hd hs hq']
  have h2 : Fc.val (c, x) d s = evL Q d s := (facK_ok hk.2 d s).symm
  have h3 := Fc.cut_mul (List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ hk.1.1).1 _
    (List.mem_singleton.2 rfl)) d s
  have h4 : Fc.val (c, x) d s ≠ 0 := fun h => hq' (by rw [← h3]; exact mul_eq_zero_of_right _ h)
  have h5 : rowsVal [(1, ⟨0, c, x, E⟩)] d s = E.val d s (allVal d s) / Fc.val (c, x) d s := by
    simp [rowsVal, Rcomb.den]
  rw [h5, eq_div_iff h4, h2, mul_comm, h, comb_low hk.1.2]

/-- **The rows `1`, `2` and `3`** of the four sums. -/
theorem parts_low (ρ : ℝ → ℝ) (z : ℝ) : Near fun d s => ∀ w : Fin 4, w ≠ 0 →
    bareLoop oneTableD d s w =
      ∑ a, (reduction ρ z).P d s w a * ((reduction ρ z).point a).val d s := by
  refine (near_dims.and near_fac₂).mono fun d s ⟨⟨hd, hs⟩, h1⟩ => ?_
  intro w hw
  have h := TwoLoop.row_eq w hw d hd s hs
  fin_cases w
  · exact absurd rfl hw
  · exact low_row ρ z 1 lowRow1_check lowRow1_ok (by decide) hd hs h1 h
  · exact low_row ρ z 2 lowRow2_check lowRow2_ok (by decide) hd hs h1 h
  · exact low_row ρ z 3 lowRow3_check lowRow3_ok (by decide) hd hs h1 h

end QED.FourLoop.QuenchedLoop.Num.Red
'''
    open('@W@/repo/QED/FourLoop/SetOneD/Num/RedRows.lean','w').write(s)
