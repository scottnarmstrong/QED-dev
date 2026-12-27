"""Prints Num/TwoProd.lean from two/prod.json."""
import json
P='@W@/id/dec/'; LN=json.load(open(P+'two/prod.json'))['lines']
A=json.load(open(P+'pilot/all.json'))['sectors']; S3={s['k']:s for s in A}; S2={s['k']:s for s in json.load(open(P+'two/two.json'))['sectors']}
still=lambda S:all(v[-1]==0 for _,v in S['lines'])
def lab(p):
    L,k,e=p
    if L==1: return ('⟨bubble, [%s], []⟩' if k==0 else '⟨tadpole, [%s], []⟩')%', '.join(map(str,e)),k==1,None
    S=(S2 if L==2 else S3)[k]; n=len(S['lines']); assert all(x<=0 for x in e[n:])
    return '⟨%s.sectors.getD %d ⟨0, [], []⟩, [%s], [%s]⟩'%('RelTwo' if L==2 else 'Rel',k,', '.join(map(str,e[:n])),', '.join(str(-x) for x in e[n:])),still(S),k
v=lambda x:'!['+', '.join(map(str,x))+']'
out=[]
for i,(U,k0,j0,V,e,f,g) in enumerate(LN):
    u,su,_=lab(U); l,sl,k=lab(V); assert su==sl
    nm='prod%d'%i; val=('bubble_values' if V[1]==0 else 'tadpole_sound r') if V[0]==1 else 'two_sound %d %s'%(k,'r' if sl else 'false')
    val={1:val}.get(V[0]) or ('values_two (k := %d) (by decide) (by decide +kernel) %s fun %s => by decide +kernel'%(k,'r' if sl else 'false','_' if sl else 'h'))
    r='r' if sl else 'false'; n=len(S3[U[1]]['lines'] if U[0]==3 else S2[U[1]]['lines']); a=len(S3[U[1]]['aux'] if U[0]==3 else S2[U[1]]['aux']); n1=len(f)
    if V[0]==2 and not sl: val='values_two (k := %d) (by decide) (by decide +kernel) false (by simp)'%k
    out.append(f'''/-- The upper label of the product {i}. -/
def up{i} : Label :=
  {u}

/-- The label without the tadpole. -/
def low{i} : Label :=
  {l}

theorem prod{i}{" (r : Bool)" if sl else ""} : Expands (fun _ _ => 0)
    [(fun _ _ => 1, ⟨up{i}, {r}⟩), (fun d _ => -tadFactor (up{i}.den.getD {k0} 0) d, ⟨low{i}, {r}⟩)] :=
  expands_of_tad (l := up{i}) (l₁ := low{i}) (j := {j0}) (k := {k0}) (e := {e}) (f := {f})
    (g := {g}) (by decide +kernel)
    ({val})
''')
print('''/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.LabelProd
public import QED.FourLoop.SetOneD.Num.Rel.Sectors
public import QED.FourLoop.SetOneD.Num.SectorValues

/-!
# Products with a tadpole for one, two and three loop momenta

The labels in which a tadpole splits off: `prod0` to `prod3` lead from one loop momentum to two,
`prod4` to `prod8` from two to three.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Num.TwoLoop

open QED.FourLoop.QuenchedLoop.Num.OneLoop

noncomputable section

/-- **The finite check of a product**: the tadpole is the line `k` with the loop momentum `j`; the
loop momenta, lines and scalar products of the other factor are `e`, `f`, `g`. -/
def TadOK (l l₁ : Label) (j k : ℕ) (e f g : List ℕ) : Prop :=
  (l.Proper ∧ l₁.Proper) ∧ ∃ (hj : j < l.sector.loops) (hk : k < l.sector.lines.length)
    (he : ∀ i < l₁.sector.loops, e.getD i 0 < l.sector.loops)
    (hf : ∀ i < l₁.sector.lines.length, f.getD i 0 < l.sector.lines.length)
    (hg : ∀ i < l₁.sector.dots.length, g.getD i 0 < l.sector.dots.length),
    TadSplit l.sector l₁.sector ⟨j, hj⟩ ⟨k, hk⟩ (fun i => ⟨e.getD i 0, he i i.2⟩)
      (fun i => ⟨f.getD i 0, hf i i.2⟩) (fun i => ⟨g.getD i 0, hg i i.2⟩) ∧
    TadPow l l₁ (fun i => ⟨f.getD i 0, hf i i.2⟩) fun i => ⟨g.getD i 0, hg i i.2⟩

instance (l l₁ : Label) (j k : ℕ) (e f g : List ℕ) : Decidable (TadOK l l₁ j k e f g) := by
  unfold TadOK
  infer_instance

/-- **A tadpole splits off**, from the finite check. -/
theorem expands_of_tad {l l₁ : Label} {j k : ℕ} {e f g : List ℕ} {r : Bool}
    (h : TadOK l l₁ j k e f g) (v : Sound l₁.sector r) : Expands (fun _ _ => 0)
      [(fun _ _ => 1, ⟨l, r⟩), (fun d _ => -tadFactor (l.den.getD k 0) d, ⟨l₁, r⟩)] := by
  obtain ⟨⟨h1, h2⟩, hj, hk, he, hf, hg, h3, h4⟩ := h
  exact expands_tadpole (l := l) (l₁ := l₁) (j₀ := ⟨j, hj⟩) (k₀ := ⟨k, hk⟩)
    (e := fun i => ⟨e.getD i 0, he i i.2⟩) (f := fun i => ⟨f.getD i 0, hf i i.2⟩)
    (g := fun i => ⟨g.getD i 0, hg i i.2⟩) r h1 h2 h3 h4 v.1 v.2

/-- The single line, at rest or with any external momentum. -/
theorem tadpole_sound (r : Bool) : Sound tadpole r :=
  values_one (k := 1) (by decide) (by decide +kernel) r fun _ => by decide +kernel

'''+'\n'.join(out)+'''
end

end QED.FourLoop.QuenchedLoop.Num.TwoLoop
end''')
