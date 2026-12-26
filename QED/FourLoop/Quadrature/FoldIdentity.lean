/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.FoldFlux
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The folded weight is an exact representation of the square of the original integral
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
open QFT.Corner
namespace QFT.Fold
noncomputable section

variable {f g : ℝ → ℝ} {A B q x t y : ℝ}
def resolvent (q x : ℝ) := x^2 * q / (q*x^4 + 4)
def integrand (f : ℝ → ℝ) (q x : ℝ) := 4*x^3*f x * (q / (q*x^4 + 4))
def transform (f : ℝ → ℝ) (q : ℝ) := ∫ x, integrand f q x ∂μ
def triangle (f : ℝ → ℝ) (q : ℝ) (u : ℝ × ℝ) :=
  u.1 * (integrand f q u.1 * integrand f q (u.1*u.2))

theorem small (hq : 0 ≤ q) (hx : x ∈ J) : |resolvent q x| ≤ q := by
  have hp := hx.1
  rw [resolvent,abs_of_nonneg (by positivity)]
  refine (div_le_self (by positivity : 0 ≤ x^2*q)
    (show 1 ≤ q*x^4+4 by linarith [mul_nonneg hq (pow_nonneg hp.le 4)])).trans ?_
  exact mul_le_of_le_one_left hq (pow_le_one₀ hp.le hx.2.le)

theorem bound (h : Suitable f A) (hq : 0 ≤ q) (hx : x ∈ J) :
    |integrand f q x| ≤ 4*A*q := by
  have hp := hx.1
  have hc : q/(q*x^4+4) ≤ q :=
    div_le_self hq (by linarith [mul_nonneg hq (pow_nonneg hp.le 4)])
  have hh := h.positive
  rw [integrand,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*x^3),
    abs_of_nonneg (by positivity : 0 ≤ q / (q*x^4+4))]
  exact mul_le_mul (mul_le_mul
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hp.le hx.2.le))
    (h.bound x hp) (abs_nonneg _) (by norm_num)) hc (by positivity) (by positivity)

theorem measurable (h : Suitable f A) (q : ℝ) : Measurable (integrand f q) := by
  have := h.measurable
  unfold integrand; fun_prop

theorem exists_integral (h : Suitable f A) (hq : 0 ≤ q) :
    Integrable (integrand f q) μ := by
  refine (integrable_const (4*A*q)).mono' (measurable h _).aestronglyMeasurable
    (inside.mono fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact bound h hq hx

theorem triangle_int (h : Suitable f A) (hq : 0 ≤ q) :
    Integrable (triangle f q) square := by
  have hm : Measurable (triangle f q) :=
    measurable_fst.mul (((measurable h _).comp measurable_fst).mul
      ((measurable h _).comp (measurable_fst.mul measurable_snd)))
  refine (integrable_const ((4*A*q)*(4*A*q))).mono' hm.aestronglyMeasurable
    (both.mono fun z hz => ?_)
  have hh := h.positive
  rw [Real.norm_eq_abs,triangle,abs_mul,abs_of_pos hz.1.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hz.1.2.le).trans ?_
  rw [abs_mul]
  exact mul_le_mul (bound h hq hz.1) (bound h hq (prod_mem hz.1 hz.2)) (abs_nonneg _)
    (by positivity)

theorem split (h : Suitable f A) (hq : 0 ≤ q) :
    transform f q ^ 2 = 2 * ∫ u, triangle f q u ∂square := by
  have ht : Has square (triangle f q) (∫ u, triangle f q u ∂square) :=
    ⟨triangle_int h hq,rfl⟩
  have hv := both_triangles (f:=fun z => integrand f q z.1 * integrand f q z.2)
    (((measurable h _).comp measurable_fst).mul ((measurable h _).comp measurable_snd))
    ht ht (fun _ _ _ _ => rfl) (fun r _ t _ => by rw [mul_comm (integrand f q (r*t))]; rfl)
  have hv' := hv.2
  rw [square,integral_prod_mul] at hv'
  rw [transform,sq,two_mul]
  exact hv'

theorem rational (hq : 0 ≤ q) (ht : t ∈ J) :
    t * incoming f (resolvent q) t (x*t) - outgoing f (resolvent q) t x =
      2 * triangle f q (x,t) := by
  have hp := ht.1
  have hy := gaps ht
  have hk := hy.1.trans_le hy.2.1
  have hc : 0 < q*x^4+4 := by positivity
  have hd : 0 < q*(x*t)^4+4 := by positivity
  dsimp only [incoming,outgoing,resolvent,triangle,integrand]
  rw [mul_div_cancel_right₀ _ hp.ne']
  field_simp
  ring

/-- The identity needs no derivative in the spectral mass. -/
theorem square_formula (h : Suitable f A) (hq : 0 ≤ q) :
    Integrable (applyTo f (resolvent q)) square ∧
    fold f (resolvent q) = transform f q ^ 2 := by
  have hm : Measurable (resolvent q) := by unfold resolvent; fun_prop
  have hi := (bounded h hm.aestronglyMeasurable (inside.mono fun _ hx => small hq hx)).1
  refine ⟨hi,?_⟩
  rw [fold,split h hq,← integral_const_mul,integral_prod_symm _ hi,
    integral_prod_symm _ ((triangle_int h hq).const_mul 2)]
  refine integral_congr_ae (inside.mono fun t ht => ?_)
  dsimp only
  rw [reindex h hm (fun _ hx => small hq hx) ht]
  exact integral_congr_ae (ae_of_all _ fun _ => rational hq ht)

end
end QFT.Fold
end
