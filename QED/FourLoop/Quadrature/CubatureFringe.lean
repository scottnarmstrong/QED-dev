/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CubatureJacobian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single error bound covers both relative error and omitted faces
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MeasureTheory QFT.Slopes
namespace QFT.Cubature
noncomputable section

variable {n k r d e : ℕ} {x y : Point n} {g : Point n → ℝ} {f : Point n → ℂ}
variable {B a C : ℝ} {p q : Terms n}

def core (n k : ℕ) (a : ℝ) : Set (Point n) :=
  {y | ∀ i, a^k < y i ∧ y i ≤ (a⁻¹)^k}

def Fits (k : ℕ) (a : ℝ) (f A : Point n → ℂ) :=
  ∀ y ∈ orthant n, ‖project f y - A y‖ ≤ a * ‖project f y‖ ∨ (y ∉ core n k a ∧ A y = 0)

variable {A : Point n → ℂ}

theorem ratio_positive (hx : x ∈ inside n) : ratio x ∈ orthant n :=
  fun i => div_pos ((shape x).mp hx |>.1 i) (hx _)

theorem powered (k : ℕ) (hx : x ∈ inside n) (i : Fin n) :
    ratio (move k x) i = ratio x i ^ k := by
  have hc := scale_pos (k:ℝ) hx
  have hh : move k x i = x i ^ k / scale k x := by
    rw [move,liftP,Real.rpow_natCast]
  rw [ratio,hh,move,bary _ hx,Real.rpow_natCast,ratio,div_pow,div_div_div_cancel_right₀ hc.ne']

theorem at_most_one (hx : x ∈ inside n) (i : Fin (n+1)) : simplexPoint x i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => (hx j).le) (Finset.mem_univ i)).trans_eq (sum_simplexPoint x)

theorem enough (hk : 0 < k) (ha : 0 < a) (hx : x ∈ inside n)
    (h : ∀ i, a < simplexPoint x i) : ratio (move k x) ∈ core n k a := by
  intro i
  rw [powered k hx,ratio]
  have hj := h i.castSucc
  rw [simplexPoint_castSucc] at hj
  have hv := h (Fin.last n)
  have hu := at_most_one hx i.castSucc
  rw [simplexPoint_castSucc] at hu
  have hl : a < x i / simplexPoint x (Fin.last n) :=
    (lt_div_iff₀ (hx _)).mpr ((mul_le_of_le_one_right ha.le (at_most_one hx _)).trans_lt hj)
  have hh : x i / simplexPoint x (Fin.last n) ≤ a⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (hx _) ha,one_mul]
    exact (mul_le_of_le_one_left ha.le hu).trans hv.le
  exact ⟨pow_lt_pow_left₀ hl ha.le hk.ne',pow_le_pow_left₀ (ha.le.trans hl.le) hh _⟩

def back (A : Point n → ℂ) (x : Point n) := scaleP (ratio x) ^ (n+1) • A (ratio x)

theorem project_back (A : Point n → ℂ) (hx : x ∈ orthant n) :
    project (back A) x = A x := by
  rw [project,back,ratio_chart hx,inv_smul_smul₀ (pow_ne_zero _ (positive hx).ne')]

theorem back_project (f : Point n → ℂ) (hx : x ∈ inside n) :
    back (project f) x = f x := by
  rw [back,project,chart_ratio hx,smul_inv_smul₀ (pow_ne_zero _ (positive (ratio_positive hx)).ne')]

theorem near {s : ℝ} (h : ‖project f (ratio x) - A (ratio x)‖ ≤ s * ‖project f (ratio x)‖)
    (hx : x ∈ inside n) :
    ‖f x - back A x‖ ≤ s * ‖f x‖ := by
  have hv := mul_le_mul_of_nonneg_left h (norm_nonneg (scaleP (ratio x) ^ (n+1)))
  rw [← norm_smul,smul_sub,← back,← back,back_project f hx,mul_left_comm,
    ← norm_smul,← back,back_project f hx] at hv
  exact hv

theorem face (hk : 0 < k) (ha : 0 < a) (he : Edge (pull k f) B)
    (h : Fits k a f A) (x : Point n) :
    ‖pull k (f - back A) x‖ ≤ a * B := by
  by_cases hx : x ∈ inside n
  · have hv : move k x ∈ inside n := maps k hx
    rw [pull_inside _ _ hx,Pi.sub_apply]
    rcases h _ (ratio_positive hv) with h|⟨h,hA⟩
    · have hh := mul_le_mul_of_nonneg_left (near h hv) (norm_nonneg (jac k x))
      rw [← norm_smul,mul_left_comm,← norm_smul,← pull_inside _ _ hx] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left ((he.bound _ hx (Fin.last n)).trans
        (mul_le_of_le_one_right he.nn (at_most_one hx _))) ha.le)
    · have h₀ := mt (enough hk ha hx) h
      push Not at h₀
      obtain ⟨i,hi⟩ := h₀
      rw [back,hA,smul_zero,sub_zero,← pull_inside _ _ hx,mul_comm]
      exact (he.bound _ hx i).trans (mul_le_mul_of_nonneg_left hi he.nn)
  · rw [pull_outside _ _ hx,norm_zero]
    exact mul_nonneg ha.le he.nn

theorem discrepancy (hk : 0 < k) (ha : 0 < a) (he : Edge (pull k f) B)
    (hf : IntegrableOn f (simplexSet n)) (hA : IntegrableOn A (orthant n))
    (h : Fits k a f A) :
    ‖(∫ x in simplexSet n, f x) - ∫ y in orthant n, A y‖ ≤ a * B := by
  have ht : ∀ y ∈ orthant n, project f y - A y = project (f-back A) y := by
    intro y hy
    rw [← project_back A hy]
    simp only [project,Pi.sub_apply,smul_sub]
  rw [integrate,← integral_sub (integrable hf) hA,
    setIntegral_congr_fun orthant_open.measurableSet ht,← integrate,PowerSimplex.integral hk]
  have hu : IsFiniteMeasure (volume.restrict (cube n)) :=
    isFiniteMeasure_restrict.mpr Adaptive.compact.measure_lt_top.ne
  have hh := norm_integral_le_of_norm_le_const (f:=pull k (f-back A)) (C:=a*B)
    (μ:=volume.restrict (cube n)) (.of_forall (face hk ha he h))
  rwa [Measure.real,Measure.restrict_apply_univ,← Measure.real,Adaptive.square_volume,mul_one] at hh

end
end QFT.Cubature
end
