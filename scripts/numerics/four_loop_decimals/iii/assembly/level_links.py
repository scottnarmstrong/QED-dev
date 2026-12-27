"""FinStep/LevLink.lean: the classes reduced by a row; with scripts/numerics/four_loop/set_three_reductions.py."""
import glob
from level import *
from level_rows import rows,packlab,L
sys.argv=['x',str(paths.REPO),'none','zz']
G={}; src=open(paths.REPO/'scripts/numerics/four_loop/set_three_reductions.py').read()
src=src[:src.rindex('main()')]; exec(src,G)
LK=[(4,(1,(0,0,1,2,1,0,1,0,0))),(70,(0,(1,0,0,0,2,0,1,1,0))),(75,(0,(2,0,0,0,2,0,1,1,0))),(80,(0,(1,0,-1,0,1,0,1,1,0))),(81,(1,(0,1,2,1,1,0,1,0,0))),(93,(1,(2,1,1,1,1,0,1,1,0))),(94,(0,(1,1,1,0,1,0,1,2,0))),(95,(0,(1,0,2,0,1,0,1,0,0))),(96,(0,(1,1,2,0,1,0,1,0,0))),(97,(7,(1,1,0,1,1,1,0,1,0))),(98,(7,(2,1,0,1,1,1,0,1,0)))]
wl={c:w for q,(w,c) in L.items()}; rep={c:eq.get(q,q) for q,(w,c) in L.items()}
import json; DQ=json.load(open(paths.REPO/'scripts/numerics/four_loop/set_three_denominators.json'))
body=''; wrap=G['wrap']; mods=[]
for c,(k,n) in LK:
    q=packlab(k,n); C=G['CERT'][q]; w=wl[c]; assert w<=C.w0; dq=DQ.get('cls%d'%c) or (); WW,D,J,K,E,need=G['sizes'](1,C,w,G['CLS']['cls%d'%c],dq); mods.append(C.mod)
    Q=C.ns+'.q'
    if dq: Q=f'({C.ns}.q ++ denLink{c})'; body+=wrap(f'/-- Terms of higher order in `d - 4` of the denominator for the class {c}. -/','')+'\n'+wrap(f'def denLink{c} : QED.Algebra.CompactCert.Poly3 := ['+', '.join('(%d, %d, 0, %d)'%tuple(u) for u in dq)+']','  ')+'\n\n'
    body+=wrap('theorem certLink%d : certOk linkLab %d %d %d %d %s %s.box %s %d (1 * powSign %s) %d %s.masters %d cls%d = true := by'%(c,WW,D,J,K,E,C.ns,Q,C.v,C.n,C.k,C.ns,w,c))+'\n  decide +kernel\n\n'
    body+='/-- The class %d of labels, from the row `%s` of the sector `%d`. -/\n'%(c,C.n,k)
    sub='(Finset.empty_subset _)' if C.S=='∅' else '(by simp [badSet])' if ',' not in C.S else '(by simp [badSet, Finset.insert_subset_iff])'
    pf=f'(LabHolds.of_label{"_den (p := 3)" if dq else ""} (w := {w}) certLink{c} {C.ns}.row {sub} (by norm_num) linkLab_holds {C.ns}.q_low {C.ns}.q_ne'+(' (by decide +kernel) (PoleAll.poles_of_bound (by decide +kernel)) (by norm_num)' if dq else '')+')'
    if rep[c]!=q:
        e='(labelVal_i0_a0 hd hT)' if c==80 else f'(labelVal_equal (κ := {q}) (κ\' := {rep[c]}) (by decide +kernel) hd hT).symm'
        pf='LabHolds.of_eq '+f'(κ\' := {q}) '+pf+f' fun hd hT => {e}'
    else: pf=pf[1:-1]
    body+=wrap(f'theorem link{c} : LabHolds {rep[c]} {w} cls{c} :=')+'\n'+wrap('  '+pf)+'\n\n'
HEAD=G['HEAD']; HEAD=HEAD[:HEAD.index('public import')]
txt=HEAD+'\n'.join('public import '+m for m in ['QED.FourLoop.SetThree.Num.FinStep.CertDen','QED.FourLoop.SetThree.Num.FinStep.LevHolds','QED.FourLoop.SetThree.Num.LinkI0']+sorted(mods))+'''

/-!
# The classes of labels which are reduced by a row

Partly generated. Eleven classes of labels in the table `lev` are neither one of the integrals
`cols` nor a product. Each one contains the label of a row. The masters of these rows are integrals
or products (`linkLab`), so that the kernel can check the reduction of the class. `levHolds` is the
theorem that all reductions in `lev` hold.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- The reduction of a label from its row. -/
theorem LabHolds.of_label {tab : List (ℕ × ℕ × PRow)} {W D J K : ℕ} {E : List ℕ}
    {B : QED.Algebra.CompactCert.Box} {q : QED.Algebra.CompactCert.Poly3} {v : ℕ} {s : ℤ}
    {k κ : ℕ} {ms : List (List ℤ × ℕ)} {w : ℕ} {r : PRow}
    (H : certOk tab W D J K E B q v (1 * s) k ms w r = true) {S : Finset ℝ} {w₀ : ℤ}
    (hf : BigO S w₀ fun d T => labelVal prob d T κ - (rightComb B q s k ms).val prob d T)
    (hS : S ⊆ badSet) (hw : (w : ℤ) ≤ w₀) (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2)
    (hq : q.low v = []) (h0 : ∀ T : ℝ, 0 < T → T ∉ S → (q.high v).eval T 0 1 ≠ 0) :
    LabHolds κ w r :=
  (bigO_label H hf hS hw hL hq h0).congr
    (Near.of_forall fun d _ T _ => by rw [Int.cast_one, one_mul])

/-- The same with terms `q'` of higher order in the denominator. -/
theorem LabHolds.of_label_den {tab : List (ℕ × ℕ × PRow)} {W D J K : ℕ} {E : List ℕ}
    {B : QED.Algebra.CompactCert.Box} {q q' : QED.Algebra.CompactCert.Poly3} {v p : ℕ} {s : ℤ}
    {k κ : ℕ} {ms : List (List ℤ × ℕ)} {w : ℕ} {r : PRow}
    (H : certOk tab W D J K E B (q ++ q') v (1 * s) k ms w r = true) {S : Finset ℝ} {w₀ : ℤ}
    (hf : BigO S w₀ fun d T => labelVal prob d T κ - (rightComb B q s k ms).val prob d T)
    (hS : S ⊆ badSet) (hw : (w : ℤ) ≤ w₀) (hL : ∀ u ∈ tab, LabHolds u.1 u.2.1 u.2.2)
    (hq : q.low v = []) (h0 : ∀ T : ℝ, 0 < T → T ∉ S → (q.high v).eval T 0 1 ≠ 0)
    (hq' : q'.low (w + v + p) = []) (hp : Poles prob [(κ, p)]) (hwp : 0 < w + p) :
    LabHolds κ w r :=
  (bigO_label_den H hf hS hw hL hq h0 hq' hp hwp).congr
    (Near.of_forall fun d _ T _ => by rw [Int.cast_one, one_mul])

'''+body+'''theorem linkTab_holds : ∀ u ∈ linkTab, LabHolds u.1 u.2.1 u.2.2 :=
'''+wrap('  '+''.join(f'List.forall_mem_cons.2 ⟨link{c}, ' for c,_ in LK)+'List.forall_mem_nil _'+'⟩'*11)+'''

/-- **The reductions of the 537 labels of the certificates.** -/
theorem levHolds : LevHolds := levHolds_of linkTab_holds

end QED.FourLoop.SetThree.Num.FinStep

end
'''
for l in txt.split('\n'): assert len(l)<=100,l
open(OUT+'FinStep/LevLink.lean','w').write(txt); print('ok')
