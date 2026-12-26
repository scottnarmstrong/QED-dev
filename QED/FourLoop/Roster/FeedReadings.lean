/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedAnalytic
public import QED.FourLoop.Roster.FeedElectron
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The original counterterm test is equivalent to limits on the 224 remaining rows
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


section
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def Read (P : Params) (D : Ct) (m : ℕ) (t : X → Y → Prop) (f : Ct → X) (y : Y) :=
  ∃ a b c, t (f off) a ∧ t (f (ordinary P.e (cleared D 2))) b ∧
    t (f (shifted m P.e (cleared D 2))) c ∧
    let q := x P (OrderNine.flavors P) (cleared D 2)
    y = (2*q-1) • a + ((m:ℝ)*q) • b + c

omit [AddCommGroup X] [Module ℝ X] in
theorem read {P : Params} {D : Ct} {m : ℕ} {t : X → Y → Prop} {f : Ct → X}
    (hd : lower P D) (h : ∀ E, Allowed E → ∃ a, t (f E) a) : ∃ y, Read P D m t f y := by
  obtain ⟨a,ha⟩ := h _ off_ok
  obtain ⟨b,hb⟩ := h _ (ordinary_ok hd)
  obtain ⟨c,hc⟩ := h _ (shifted_ok m hd)
  exact ⟨_,a,b,c,ha,hb,hc,rfl⟩

theorem Test.move (t : Test X Y) {P : Params} {D : Ct} {m : ℕ} {f : Ct → X} {y : Y}
    (h : Read P D m t.holds f y) {v : X} {z : Y} :
    t.holds (v + blend P D m f) z ↔ t.holds v (z-y) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := h
  rw [he]
  exact t.shift (t.add (t.add (t.scale _ ha) (t.scale _ hb)) hc)
end

def Known (P : Params) (D : Ct) (d : ℝ × ℝ) (v b : ℝ) :=
  Read P D 2 (S P.m) (sigma2 P) d ∧ Read P D 3 (V P.m) (gamma2 P) v ∧
    Read P D 2 B (pi2 P) b

def New (P : Params) (D : Ct) (d : ℝ × ℝ) (v b : ℝ) :=
  S P.m (sigma46 P D) d ∧ V P.m (gamma139 P D) v ∧ B (pi39 P D) b

variable {P : Params} {D : Ct} {d : ℝ × ℝ} {v w : ℝ}

theorem known (hp : Regulated P) (hd : lower P D) : ∃ d v b, Known P D d v b := by
  obtain ⟨d,hs⟩ := read (m:=2) (t:=S P.m) (f:=sigma2 P) hd (fun E _ => two_self hp E)
  obtain ⟨v,hv⟩ := read (m:=3) (t:=V P.m) (f:=gamma2 P) hd (fun E _ => two_charge hp E)
  obtain ⟨b,hb⟩ := read (m:=2) (t:=B) (f:=pi2 P) hd (two_light hp)
  exact ⟨d,v,b,hs,hv,hb⟩

theorem limits_iff (hp : Regulated P) (hd : lower P D) (h : Known P D d v w)
    {s a c b : ℝ} :
    Limits P D s a c b ↔ New P D ((s,a)-d) (c-v) (b-w) := by
  change S P.m (sigma3 P D) (s,a) ∧ V P.m (gamma3 P D) c ∧ B (pi3 P D) b ↔ _
  rw [sigma_eq hd,pi_eq hd,gamma_eq hd]
  exact and_congr ((self hp.hm).move h.1)
    (and_congr ((charge P.m).move h.2.1) (photon.move h.2.2))

theorem restore (hp : Regulated P) (hd : lower P D) (h : Known P D d v w)
    {u : ℝ × ℝ} {c b : ℝ} (hh : New P D u c b) :
    Limits P D (u.1+d.1) (u.2+d.2) (c+v) (b+w) := by
  rw [limits_iff hp hd h,show (u.1 + d.1,u.2 + d.2) = u + d by rfl,
    add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right]
  exact hh

theorem extension_iff (hp : Regulated P) (hd : lower P D) :
    (∃ E, through P E) ↔ ∃ d v b, New P D d v b := by
  obtain ⟨d,v,w,h⟩ := known hp hd
  rw [through_iff_lists hp hd]
  constructor
  · rintro ⟨s,a,c,b,hl⟩
    exact ⟨_,_,_,(limits_iff hp hd h).mp hl⟩
  · rintro ⟨u,c,b,hh⟩
    exact ⟨_,_,_,_,restore hp hd h hh⟩

end
end QED.OrderNine.Campaign.Source.Reduction
end
