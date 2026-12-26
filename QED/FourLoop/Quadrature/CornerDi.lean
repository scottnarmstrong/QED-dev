/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerLog
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dilogarithms controlled through their actual derivatives
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Polylog

theorem li_fit {p q : List ℤ} {b : ℝ} (h : lower (defect p [0,1] q) 3 ticks = true)
    (hb : |b| = 1/2) (h0 : val p 0 = 0)
    (hq : ∀ t ∈ J, |log (1-b*t) - val q t| ≤ tol*t^3)
    {x : ℝ} (hx : x ∈ J) :
    |Li₂ (b*x) - val p x| ≤ 2*tol*x^3 := by
  let f (s : ℝ) := Li₂ (b*s)
  let g (s : ℝ) := -log (1-b*s)/s
  have hp (s) (hs : s ∈ Icc (0:ℝ) 1) : |b*s| < 1 := by
    rw [abs_mul,hb,abs_of_nonneg hs.1]; linarith [hs.2]
  have hf : ContinuousOn f (Icc 0 1) := by
    apply continuousOn_Li₂.comp (f:=fun s => b*s) (by fun_prop)
    exact fun s hs => abs_le.mp (hp s hs).le
  have hg : ∀ s ∈ J, HasDerivAt f (g s) s := by
    intro s hs
    have hb' : b ≠ 0 := abs_pos.mp (by linarith)
    have hs0 := hs.1
    have hd := (hasDerivAt_Li₂ (hp s (Ioo_subset_Icc_self hs))
      (mul_ne_zero hb' hs0.ne')).comp s ((hasDerivAt_id' s).const_mul b)
    convert hd using 1
    · rfl
    unfold g
    field_simp
  have H (s : ℝ) (hs : s ∈ J) : |g s-val (dX p) s| ≤ 2*tol*s^2 := by
    have ha := correct h hs
    rw [show ev [0,1] s = s by simp [ev]] at ha
    have hh := abs_add_le (log (1-b*s) - val q s) (s*val (dX p) s + val q s)
    apply le_of_mul_le_mul_left _ hs.1
    rw [← abs_of_pos hs.1,← abs_mul,abs_of_pos hs.1]
    have hr : s*(g s-val (dX p) s) =
        -((log (1-b*s) - val q s) + (s*val (dX p) s + val q s)) := by
      unfold g
      have := hs.1
      field_simp
      ring
    rw [hr,abs_neg]
    linarith only [hh,ha,hq s hs]
  have hz : |f 0-val p 0| ≤ 0 := by simp [f,Li₂_zero,h0]
  simpa only [zero_add] using compare hf hg (by have := tol_pos; positivity) hz H hx

end
end QFT.Corner
end
