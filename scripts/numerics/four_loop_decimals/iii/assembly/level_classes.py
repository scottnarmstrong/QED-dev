"""FinStep/LevHolds.lean: the 537 labels of the certificates by their classes."""
from level_products import *
P=products(); kd=kind; reps={c:eq.get(k,k) for k,w,c in lev}; ww={c:w for k,w,c in lev}
unit=[c for c in sorted(cls) if kd[c][:3]=='one']; prod={k:s for s,k,q,R in P}; pr=[c for c in sorted(cls) if reps[c] in prod]; link=[c for c in sorted(cls) if c not in unit and c not in pr]
tab=unit+pr+link; print(len(unit),len(pr),len(link),[(c,reps[c],ww[c]) for c in link])
idx=[tab.index(c) for k,w,c in lev]
from level_rows import rows,packlab
tab0=unit+pr; LW={k:(w,c) for k,w,c in lev}
LK=[(0,(1,0,-1,0,1,0,1,1,0)),(1,(0,0,1,2,1,0,1,0,0)),(0,(1,0,0,0,2,0,1,1,0)),(0,(2,0,0,0,2,0,1,1,0)),(1,(0,1,2,1,1,0,1,0,0)),(1,(2,1,1,1,1,0,1,1,0)),(0,(1,1,1,0,1,0,1,2,0)),(0,(1,0,2,0,1,0,1,0,0)),(0,(1,1,2,0,1,0,1,0,0)),(7,(1,1,0,1,1,1,0,1,0)),(7,(2,1,0,1,1,1,0,1,0))]
ll=sorted({packlab(k,m) for k,n in LK for m in rows[k,n][1]}); print('labels of the links',len(ll)); assert all(LW[q][1] in tab0 for q in ll)
ent=lambda c:f'({reps[c]}, {ww[c]}, cls{c})'
txt=HEAD+'''public import QED.FourLoop.SetThree.Num.FinStep.LevProd
public import QED.FourLoop.SetThree.Num.AssemblyEqual

/-!
# The labels of the certificates by the integrals `cols`

Partly generated. The 537 labels of `lev` belong to 99 classes of equal labels (`equalData`):
73 are one of the integrals (`unitTab`), 15 are products of integrals (`prodTab`) and 11 are
reduced by the row of a certificate (`linkTab`). `levHolds_of` is `LevHolds` from the reductions of
the 11 classes in `linkTab`.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Num.FinStep

/-- The classes which are one of the integrals: label, order and reduction. -/
'''+wrap('def unitTab : List (ℕ × ℕ × PRow) := ['+', '.join(map(ent,unit))+']')+'''

/-- The numbers of these integrals. -/
'''+wrap('def unitNum : List ℕ := '+str([cols.index(reps[c]) for c in unit]))+'''

/-- The classes which are products of integrals. -/
'''+wrap('def prodTab : List (ℕ × ℕ × PRow) := ['+', '.join(map(ent,pr))+']')+'''

/-- The classes which are reduced by a row. -/
'''+wrap('def linkTab : List (ℕ × ℕ × PRow) := ['+', '.join(map(ent,link))+']')+'''

/-- The class of each label of `lev`, as a position in the three tables. -/
'''+wrap('def levNum : List ℕ := '+str(idx))+'''

/-- The rows are equal. -/
def rowEq (r r' : PRow) : Bool := r.con == r'.con && (r.exp == r'.exp && r.num == r'.num)

theorem eq_of_rowEq {r r' : PRow} (h : rowEq r r' = true) : r = r' := by
  cases r; cases r'
  simpa [rowEq] using h

/-- The check for the integrals. -/
theorem unitTab_ok : ((unitTab.zip unitNum).all fun u =>
    unitOk u.2 u.1.2.2 && decide (u.1.1 = cols.getD u.2 0)) = true := by decide +kernel

/-- A check of the pairs of two lists. -/
theorem exists_of_all_zip {α β : Type*} {f : α × β → Bool} : ∀ {l : List α} {n : List β},
    l.length ≤ n.length → (l.zip n).all f = true → ∀ u ∈ l, ∃ i, f (u, i) = true
  | [], _, _, _, _, hu => absurd hu List.not_mem_nil
  | _ :: _, [], h, _, _, _ => absurd h (by simp)
  | a :: l, i :: n, h, H, u, hu => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at H
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨i, H.1⟩
    · exact exists_of_all_zip (Nat.le_of_succ_le_succ h) H.2 u hu

theorem unitTab_holds : ∀ u ∈ unitTab, LabHolds u.1 u.2.1 u.2.2 := fun u hu => by
  obtain ⟨m, hm⟩ := exists_of_all_zip (by decide +kernel) unitTab_ok u hu
  exact LabHolds.of_unit hm

theorem prodTab_holds : ∀ u ∈ prodTab, LabHolds u.1 u.2.1 u.2.2 :=
'''+(lambda s:s)(wrap('  '+''.join(f'List.forall_mem_cons.2 ⟨red{prod[reps[c]]}, ' for c in pr)+'List.forall_mem_nil _'+'⟩'*len(pr)))+'''

/-- The check that a label belongs to its class. -/
def levOk (u : ℕ × ℕ × PRow) (c : ℕ × ℕ × PRow) : Bool :=
  (u.2.1 == c.2.1 && rowEq u.2.2 c.2.2) &&
    (u.1 == c.1 || (equalData.flatMap Prod.snd).contains (u.1, c.1))

theorem LabHolds.of_class {u c : ℕ × ℕ × PRow} (h : LabHolds c.1 c.2.1 c.2.2)
    (H : levOk u c = true) : LabHolds u.1 u.2.1 u.2.2 := by
  rw [levOk, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
    List.contains_iff_mem] at H
  obtain ⟨⟨hw, hr⟩, hk⟩ := H
  rw [hw, eq_of_rowEq hr]
  rcases hk with hk | hk
  · rw [hk]; exact h
  · exact h.of_eq fun hd hT => labelVal_equal hk hd hT

/-- **The labels of a table from their classes.** -/
theorem holds_of_tab {l cl : List (ℕ × ℕ × PRow)} {n : List ℕ}
    (hcl : ∀ c ∈ cl, LabHolds c.1 c.2.1 c.2.2) (hn : l.length ≤ n.length)
    (H : ((l.zip n).all fun u => (cl[u.2]?).any (levOk u.1)) = true) :
    ∀ u ∈ l, LabHolds u.1 u.2.1 u.2.2 := fun u hu => by
  obtain ⟨i, hi⟩ := exists_of_all_zip hn H u hu
  obtain ⟨c, h1, h2⟩ := (Option.any_eq_true _ _).1 hi
  exact (hcl c (List.mem_of_getElem? h1)).of_class h2

theorem tab_holds : ∀ u ∈ unitTab ++ prodTab, LabHolds u.1 u.2.1 u.2.2 := fun u hu =>
  (List.mem_append.1 hu).elim (unitTab_holds u) (prodTab_holds u)

/-- The labels in the certificates for the classes in `linkTab`. None of them is in such a
class. -/
'''+wrap('def linkLab : List (ℕ × ℕ × PRow) := ['+', '.join(f'({q}, {LW[q][0]}, cls{LW[q][1]})' for q in ll)+']')+'''

/-- The classes of these labels. -/
'''+wrap('def linkNum : List ℕ := '+str([tab0.index(LW[q][1]) for q in ll]))+'''

theorem linkLab_holds : ∀ u ∈ linkLab, LabHolds u.1 u.2.1 u.2.2 :=
  holds_of_tab (n := linkNum) tab_holds (by decide +kernel) (by decide +kernel)

/-- **The reductions of the labels of the certificates**, from those of the classes which are
reduced by a row. -/
theorem levHolds_of (H : ∀ u ∈ linkTab, LabHolds u.1 u.2.1 u.2.2) : LevHolds :=
  holds_of_tab (n := levNum) (cl := (unitTab ++ prodTab) ++ linkTab)
    (fun u hu => (List.mem_append.1 hu).elim (tab_holds u) (H u)) (by decide +kernel)
    (by decide +kernel)

end QED.FourLoop.SetThree.Num.FinStep

end
'''
for l in txt.split('\n'): assert len(l)<=100,l
open(OUT+'FinStep/LevHolds.lean','w').write(txt)
