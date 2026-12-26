/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerDi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous attachment at the negative dilogarithm endpoint
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open QED.Polylog

theorem high_fit {p q : List ℤ} (h : lower (defect p [2,-1] (q.map (-1 * ·))) 0 ticks = true)
    (h0 : val p 0 = 0)
    (hq : ∀ t ∈ J, |log (2-t/2) - val q t| ≤ 2*tol)
    {x : ℝ} (hx : x ∈ J) :
    |Li₂ (x/2-1) + π^2/12 - val p x| ≤ 3*tol := by
  let f (t : ℝ) := Li₂ (t/2-1) + π^2/12
  let g (t : ℝ) := log (2-t/2)/(2-t)
  have hf : ContinuousOn f (Icc 0 1) := by
    apply ContinuousOn.add _ continuousOn_const
    apply continuousOn_Li₂.comp (f:=fun t => t/2-1) (by fun_prop)
    intro t ht
    constructor <;> dsimp <;> linarith [ht.1,ht.2]
  have hg : ∀ s ∈ J, HasDerivAt f (g s) s := by
    intro s hs
    have hs' : s/2-1 < 0 := by linarith [hs.2]
    have hv : |s/2-1| < 1 := by rw [abs_of_neg hs']; linarith [hs.1]
    have hd := ((hasDerivAt_Li₂ hv hs'.ne).comp s
      (((hasDerivAt_id' s).div_const 2).sub_const 1)).add_const (π^2/12)
    convert hd using 1
    · rfl
    unfold g
    rw [show 1-(s/2-1)=2-s/2 by ring]
    have hp : 0 < 2-s := by linarith [hs.2]
    rw [div_mul_eq_mul_div,div_eq_div_iff hp.ne' hs'.ne]
    ring
  have H (s : ℝ) (hs : s ∈ J) : |g s-val (dX p) s| ≤ 3*tol*s^0 := by
    have ha := correct h hs
    rw [show ev [2,-1] s = 2-s by simp [ev];ring,
      show val (q.map (-1 * ·)) s = -val q s by rw [val,val,ev_scale];push_cast;ring] at ha
    have hh := abs_sub_le (log (2-s/2)) (val q s) ((2-s)*val (dX p) s)
    have hp : 1 ≤ 2-s := by linarith [hs.2]
    have hp' := one_pos.trans_le hp
    calc
      _ ≤ (2-s)*|g s-val (dX p) s| := le_mul_of_one_le_left (abs_nonneg _) hp
      _ = |log (2-s/2) - (2-s)*val (dX p) s| := by
        unfold g
        rw [← abs_of_pos hp',←abs_mul,abs_of_pos hp',mul_sub,mul_div_cancel₀ _ hp'.ne']
      _ ≤ _ := by
        rw [abs_sub_comm (val q s)] at hh
        rw [←sub_eq_add_neg,pow_zero,mul_one] at ha
        rw [pow_zero,mul_one]
        linarith [hq s hs]
  have hz : |f 0-val p 0| ≤ 0 := by norm_num [f,Li₂_neg_one,h0];ring
  have ht := compare hf hg (by have := tol_pos; positivity) hz H hx
  exact ht.trans
    (show 0 + 3*tol*x^(0+1) ≤ 3*tol by
      rw [zero_add,zero_add,pow_one]
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) tol_pos.le) hx.2.le)

end
end QFT.Corner
end
