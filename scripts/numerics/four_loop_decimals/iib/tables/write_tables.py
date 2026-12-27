"""Writes TwinSpaceTables.lean from tabs.txt.  usage: write_tables.py OUTDIR"""
import sys
D=sys.argv[1]+'/'
t=open('tabs.txt').read()
H=lambda imps,title,doc:f'''/-
Released under Apache 2.0.
-/
module

{imps}

/-!
# {title}

{doc}
-/

@[expose] public section

open Real Set
namespace QED.ChainPilot.Twin.Space
noncomputable section
namespace Ends
open Forms
'''
F='''
end Ends
end
end QED.ChainPilot.Twin.Space
end
'''
defs='''  simp [jetTab, tabUnit, tabArc, tabOne, tabTwo, tabRight, tabOneArc, tabTwoArc, tabRightArc,
    wholeTab, wholeTabD, boundVal, edges, jet, jetArc, jetOne, jetTwo, jetRight, withArc, whole,
    wholeD, glide, arcD, arcDD, Tele.Coef.val, Rows.val₁, Tele.arc, Tele.slope, Edge.bendTwo,
    Edge.bendRight, Edge.gamma, Edge.tiltOne, Edge.tiltTwo, Edge.tiltRight, Edge.twoAt,
    Edge.rightAt, o, p, q, e₁, e₂, e₃, e₄] <;>
    generalize Diag.joined 1 s s = a at * <;> generalize Diag.joined 3 s s = b at * <;>
    generalize Diag.joined 4 s s = c at * <;> generalize Diag.joined 5 s s = d at * <;>
    generalize Diag.joined 6 s s = e at * <;> generalize Edge.bend s = f at * <;>
    generalize Tele.angle s = l at * <;> generalize Tele.root s = x at * <;>
    (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)
'''
pre='''  have o := one_edge hs
  simp only [Edge.twoAt, Edge.rightAt] at o
  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
'''
body='set_option linter.unusedSimpArgs false\n\nvariable {s : ℝ}\n\n'+t
names={0:'unit',3:'arc',4:'one',5:'two',6:'right',10:'oneArc',11:'twoArc',12:'rightArc'}
for c,n in names.items():
    body+=f"theorem jets_{n} (hs : 0 < s) (i : Fin 4) : boundVal s (jetTab {c} i) = jet {c} s i := by\n"+pre+"  fin_cases i <;>\n"+defs+"\n"
body+='''theorem jet_tab (hs : 0 < s) (c : Fin 16) (hc : poled c = true) (i : Fin 4) :
    boundVal s (jetTab c i) = jet c s i := by
  have hc' : c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 10 ∨ c = 11 ∨ c = 12 := by
    revert c; decide
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
'''+''.join(f"  · exact jets_{n} hs i\n" for n in names.values())
body+='''
theorem whole_tab (hs : 0 < s) (c : Fin 16) : boundVal s (wholeTab c) = whole c s s := by
'''+pre+"  fin_cases c <;>\n"+defs
body+='''
theorem whole_tabD (hs : 0 < s) (c : Fin 16) (hc : poled c = true) :
    boundVal s (wholeTabD c) = wholeD c s s := by
  have hc' : c = 0 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 10 ∨ c = 11 ∨ c = 12 := by
    revert c; decide
'''+pre+"  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>\n"+defs
simp2='''  obtain ⟨hx, hm, hl, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, p, q⟩ := point hs
'''
def small(names): return f'''simp [{names}, c₀, c₁, Tele.Coef.val, Rows.val₁, p, q, e₁, e₂, e₃] <;>
    generalize Tele.root s = x at * <;> (try rw [e₀]) <;> (try field_simp) <;> first | ring1 | exact .inl (by ring1)
'''
body+='''
theorem pow_tab (hs : 0 < s) (m : Fin 12) (hm : m < 10) :
    (powTab m).val (Tele.root s) = Tele.power m s s := by
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by
    revert m; decide
'''+simp2+"  rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>\n  "+small('powTab, Tele.power')
for n,f,d,e in (('end_pole_tab','endPoleTab','endPole','endPole c i'),('end_one_tab','endOneTab','endOne','endOne c s i'),('end_times_tab','endTimesTab','endTimes','endTimes c s i')):
    body+=f'''
theorem {n} (hs : 0 < s) (c : Fin 16) (i : Fin 5) :
    ({f} c i).val (Tele.root s) = {e} := by
'''+simp2+"  fin_cases c <;> fin_cases i <;>\n  "+small(f'{f}, {d}')
for n,f,d in (('count_tab','countTab','countVal, head'),('count_tabD','countTabD','countDs, head, headD, phiD, Tele.slope')):
    for i in range(5): body+=f'''
theorem {n}{'₀₁₂₃₄'[i]} (hs : 0 < s) (k : Fin 40) :
    ({f} k {i}).val (Tele.root s) = {d.split(',')[0]} k s {i} := by
'''+simp2+"  fin_cases k <;>\n  "+small(f'{f}, {d}')
    body+=f'''
theorem {n} (hs : 0 < s) (k : Fin 40) (i : Fin 5) :
    ({f} k i).val (Tele.root s) = {d.split(',')[0]} k s i := by
  fin_cases i
'''+''.join(f"  · exact {n}{'₀₁₂₃₄'[i]} hs k\n" for i in range(5))
open(D+'TwinSpaceTables.lean','w').write(H('''public import QED.FourLoop.SetTwoB.TwinSpaceBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity''','Tables for the boundary terms','''The expansions of the functions at `t = s` and at infinity as lists of rational functions of
`root s`, for the check of the forty relations by integer arithmetic.''')+body+F)
