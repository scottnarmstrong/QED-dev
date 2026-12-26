/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerAtoms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common estimate for the three elementary logarithms
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

theorem log_fit (a b : ℤ) (p : List ℤ)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, 1 ≤ (a:ℝ) + b*x)
    (h : lower (defect p [a,b] [-b*D]) 2 ticks = true)
    {r : ℝ} (h0 : |log ((a:ℝ)/2) - val p 0| ≤ r)
    {x : ℝ} (hx : x ∈ J) :
    |log (((a:ℝ) + b*x)/2)-val p x| ≤ r+tol*x^3 := by
  let f (t : ℝ) := log (((a:ℝ)+b*t)/2)
  let g (t : ℝ) := (b:ℝ)/((a:ℝ)+b*t)
  have hf : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.log (by fun_prop)
    intro t ht
    exact ne_of_gt (by linarith [ha _ ht])
  have hg : ∀ s ∈ J, HasDerivAt f (g s) s := by
    intro s hs
    have hp : 0 < (a:ℝ)+b*s := one_pos.trans_le (ha _ (Ioo_subset_Icc_self hs))
    have hd := ((((hasDerivAt_id' s).const_mul (b:ℝ)).const_add (a:ℝ)).div_const 2).log
      (by dsimp; positivity)
    convert hd using 1
    unfold g
    field_simp
  apply compare (m:=2) hf hg tol_pos.le (by simpa [f] using h0) _ hx
  intro s hs
  have h1 := ha _ (Ioo_subset_Icc_self hs)
  have hp : 0 < (a:ℝ)+b*s := one_pos.trans_le h1
  have hu := correct h hs
  rw [show ev [a,b] s = (a:ℝ)+b*s by simp [ev,mul_comm],
    show val [-b * D] s = -(b:ℝ) by
      simp only [val,ev,Int.cast_mul,Int.cast_neg,mul_zero,add_zero]
      have := Dpos
      field_simp] at hu
  calc
    _ ≤ ((a:ℝ)+b*s)*|g s-val (dX p) s| := le_mul_of_one_le_left (abs_nonneg _) h1
    _ = |((a:ℝ)+b*s)*val (dX p) s + -(b:ℝ)| := by
      rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,←abs_neg (((a:ℝ)+b*s)*_ + _)]
      congr 1
      unfold g
      field_simp
      ring
    _ ≤ _ := hu

end
end QFT.Corner
end
