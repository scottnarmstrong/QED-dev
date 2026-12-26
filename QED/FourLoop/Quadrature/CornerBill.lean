/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerCost
public import QED.FourLoop.Quadrature.CornerChange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral error certificates closed under addition and subtraction
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def area (f : Plane) := ∫ z, f z ∂square

structure Bill (f g : Plane) (x e : ℝ) : Prop where
  exactValue : Has square f x
  budget : ∃ w : Plane, Has square w e ∧ ∀ᵐ z ∂square, |f z - g z| ≤ w z

namespace Bill

variable {f g a b : Plane} {x y e d : ℝ}

theorem add (h : Bill f g x e) (t : Bill a b y d) :
    Bill (fun z => f z+a z) (fun z => g z+b z) (x+y) (e+d) := by
  obtain ⟨w,hw,hc⟩ := h.budget
  obtain ⟨v,hv,hd⟩ := t.budget
  refine ⟨h.exactValue.add t.exactValue,_,hw.add hv,?_⟩
  filter_upwards [hc,hd] with z hp hq
  rw [show f z+a z-(g z+b z) = (f z-g z)+(a z-b z) by ring]
  exact (abs_add_le _ _).trans (add_le_add hp hq)

theorem sub (h : Bill f g x e) (t : Bill a b y d) :
    Bill (fun z => f z-a z) (fun z => g z-b z) (x-y) (e+d) := by
  obtain ⟨w,hw,hc⟩ := h.budget
  obtain ⟨v,hv,hd⟩ := t.budget
  refine ⟨h.exactValue.sub t.exactValue,_,hw.add hv,?_⟩
  filter_upwards [hc,hd] with z hp hq
  rw [show f z-a z-(g z-b z) = (f z-g z)-(a z-b z) by ring]
  exact (abs_sub _ _).trans (add_le_add hp hq)

theorem bound (h : Bill f g x e) (hg : Has square g y) : |x-y| ≤ e := by
  obtain ⟨w,hw,hc⟩ := h.budget
  rw [← (h.exactValue.sub hg).2,← hw.2,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hw.1 (hc.mono fun z hh => by rwa [Real.norm_eq_abs])

theorem make {w : Plane} {c r : ℝ} (hm : Measurable f) (hw : Has square w r)
    (hs : ∀ z : ℝ × ℝ, z.1 ∈ J → z.2 ∈ J →
        |f z| ≤ 289/2*w z ∧ |f z - g z| ≤ c*w z) :
    Bill f g (area f) (c*r) := by
  have h := both.mono fun z hz => hs z hz.1 hz.2
  have hi := (hw.mul (289/2)).1.mono' hm.aestronglyMeasurable
    (h.mono fun z hh => by rw [Real.norm_eq_abs];exact hh.1)
  exact ⟨⟨hi,rfl⟩,_,hw.mul c,h.mono fun _ hh => hh.2⟩

end Bill

end
end QFT.Corner
end
