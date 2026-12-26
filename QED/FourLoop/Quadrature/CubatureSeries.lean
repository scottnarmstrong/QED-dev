/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CubatureBox
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An algebraic geometric-series certificate for the projective integrand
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

variable {c : ℝ} {m : ℕ}

def DenIdentity (d : ℕ) (g : Point n → ℝ) (q : Terms n) : Prop :=
  ∀ w, Pos w → MvPolynomial.eval (castW w) q = (raw d g w : ℂ)

theorem denominator_exists (hg : Denominator d g) :
    ∃ q : Terms n, q.totalDegree ≤ d ∧ DenIdentity d g q := by
  obtain ⟨q,hq,h⟩ := hg.poly
  exact ⟨q,hq,fun w hw => by rw [h w hw,raw,Complex.ofReal_mul,Complex.ofReal_pow]⟩

theorem project_times (hx : x ∈ orthant n) (hp : Identity e g f p)
    (hd : d = e + (n+1)) :
    read p x = project f x * (raw d g (aug x) : ℂ) := by
  rw [read,hp _ (aug_pos hx),project,Complex.real_smul,scaleP,chart,raw,hd,
    pow_add _ e (n+1)]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow]
  have hne := Complex.ofReal_ne_zero.mpr (aug_pos hx).total.ne'
  field_simp

def errorPoly (c : ℝ) (q : Terms n) :=
  1 - MvPolynomial.C (c:ℂ)⁻¹ * q

def partialSum (m : ℕ) (c : ℝ) (p q : Terms n) :=
  MvPolynomial.C (c:ℂ)⁻¹ * p * ∑ j ∈ Finset.range m, (errorPoly c q)^j

theorem degree (m : ℕ) (c : ℝ) (hp : p.totalDegree ≤ e) (hq : q.totalDegree ≤ d) :
    (partialSum m c p q).totalDegree ≤ e + (m-1)*d := by
  have herr : (errorPoly c q).totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_sub ..).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul ..).trans (by simpa)
  refine (MvPolynomial.totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · exact (MvPolynomial.totalDegree_mul ..).trans (by simpa)
  · refine MvPolynomial.totalDegree_finsetSum_le ?_
    intro j hj
    have hh := Finset.mem_range.mp hj
    exact (MvPolynomial.totalDegree_pow ..).trans (Nat.mul_le_mul (by omega) herr)

theorem remainder (m : ℕ) (c : ℝ) (hx : x ∈ orthant n) (hp : Identity e g f p)
    (hq : DenIdentity d g q) (hd : d = e+(n+1)) :
    project f x - read (partialSum m c p q) x =
      (1 - (c:ℂ)⁻¹ * (raw d g (aug x) : ℂ))^m * project f x := by
  have hv := project_times hx hp hd
  simp only [read] at hv
  have hh := mul_neg_geom_sum (1 - (c:ℂ)⁻¹ * (raw d g (aug x) : ℂ)) m
  rw [sub_sub_cancel] at hh
  simp only [read,partialSum,errorPoly,map_mul,map_sub,map_sum,map_one,map_pow,
    MvPolynomial.eval_C,hv,hq _ (aug_pos hx)]
  linear_combination -project f x * hh

theorem relative (m : ℕ) (hx : x ∈ orthant n) (hp : Identity e g f p)
    (hq : DenIdentity d g q) (hd : d = e+(n+1)) (hc : 0 < c)
    (hl : raw d g (aug x) ≤ c) (hu : c ≤ 2 * raw d g (aug x)) :
    ‖project f x - read (partialSum m c p q) x‖ ≤ (1/2:ℝ)^m * ‖project f x‖ := by
  rw [remainder m c hx hp hq hd,norm_mul,norm_pow,← Complex.ofReal_inv,
    ← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,inv_mul_eq_div]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (norm_nonneg _)
  have h₁ := (div_le_one hc).mpr hl
  have h₂ : (1:ℝ)/2 ≤ raw d g (aug x)/c := by rw [le_div_iff₀ hc]; linarith
  rw [abs_le]
  constructor <;> linarith

end
end QFT.Cubature
end
