/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.EllipseRule
public import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ellipses given by their foci, and exact rules

* `foci α β ρ`: the closed ellipse with the foci `α`, `β`, given by the sum of the two distances.
* `holomorphic_of_foci`: a function which is holomorphic inside of this ellipse and continuous up to
  the boundary has the hypothesis of `rule_error_interval`.
* `Rule.of_exact`: a rule with nonnegative weights which is exact for all polynomials of degree less
  than `N`, as the Gauss rule with `N = 2 n`, has no defects.
* `foci_rule_error`: the error of a rule with defects, in these terms.
* `ruleError_le`: the closed form of the factor for equal defects.
-/

@[expose] public section

open MeasureTheory Set Topology
namespace QED.Quadrature.Ellipse
noncomputable section
open Polynomial (Chebyshev.T)

/-- The closed ellipse with the foci `α`, `β` and the parameter `ρ`. -/
def foci (α β ρ : ℝ) : Set ℂ := {z | ‖z - α‖ + ‖z - β‖ ≤ (β - α) * (ρ + ρ⁻¹) / 2}

/-- The sum of the distances of a point of the ellipse from the foci. -/
theorem foci_sum {α β : ℝ} (h : α ≤ β) {w : ℂ} (hw : w ≠ 0) :
    ‖affine α β (joukowski w) - α‖ + ‖affine α β (joukowski w) - β‖ =
      (β - α) * (‖w‖ + ‖w‖⁻¹) / 2 := by
  have hl : 0 ≤ β - α := by linarith
  have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
  have e₁ : affine α β (joukowski w) - α = ((β - α : ℝ) : ℂ) * (w + 1) ^ 2 / (4 * w) := by
    rw [affine, joukowski]; push_cast; field_simp; ring
  have e₂ : affine α β (joukowski w) - β = ((β - α : ℝ) : ℂ) * (w - 1) ^ 2 / (4 * w) := by
    rw [affine, joukowski]; push_cast; field_simp; ring
  have p := parallelogram_law_with_norm ℝ w 1
  rw [norm_one] at p
  rw [e₁, e₂, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hl, Complex.norm_ofNat]
  field_simp
  linear_combination 2 * (β - α) * p

theorem add_inv_le {t ρ : ℝ} (hρ : 1 < ρ) (h₁ : ρ⁻¹ ≤ t) (h₂ : t ≤ ρ) : t + t⁻¹ ≤ ρ + ρ⁻¹ := by
  have hρ₀ : 0 < ρ := by linarith
  have ht : 0 < t := (inv_pos.mpr hρ₀).trans_le h₁
  have h : 0 ≤ (ρ - t) * (t - ρ⁻¹) := mul_nonneg (by linarith) (by linarith)
  have e : ρ + ρ⁻¹ - (t + t⁻¹) = (ρ - t) * (t - ρ⁻¹) / t := by field_simp; ring
  have := div_nonneg h ht.le
  linarith

theorem add_inv_lt {t ρ : ℝ} (hρ : 1 < ρ) (h₁ : ρ⁻¹ < t) (h₂ : t < ρ) : t + t⁻¹ < ρ + ρ⁻¹ := by
  have hρ₀ : 0 < ρ := by linarith
  have ht : 0 < t := (inv_pos.mpr hρ₀).trans h₁
  have h : 0 < (ρ - t) * (t - ρ⁻¹) := mul_pos (by linarith) (by linarith)
  have e : ρ + ρ⁻¹ - (t + t⁻¹) = (ρ - t) * (t - ρ⁻¹) / t := by field_simp; ring
  have := div_pos h ht
  linarith

theorem affine_mem_foci {α β ρ : ℝ} (h : α ≤ β) (hρ : 1 < ρ) {z : ℂ} (hz : z ∈ ellipse ρ) :
    affine α β z ∈ foci α β ρ := by
  obtain ⟨w, ⟨h₁, h₂⟩, rfl⟩ := hz
  have hw : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr (by linarith)).trans_le h₁)
  have h₃ := mul_le_mul_of_nonneg_left (add_inv_le hρ h₁ h₂) (sub_nonneg.mpr h)
  rw [foci, mem_ofPred_eq, foci_sum h hw]
  linarith

theorem affine_mem_interior {α β ρ : ℝ} (h : α < β) (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∈ openEllipse ρ) : affine α β z ∈ interior (foci α β ρ) := by
  obtain ⟨w, ⟨h₁, h₂⟩, rfl⟩ := hz
  have hw : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr (by linarith)).trans h₁)
  have h₃ := mul_lt_mul_of_pos_left (add_inv_lt hρ h₁ h₂) (sub_pos.mpr h)
  have o : IsOpen {z : ℂ | ‖z - α‖ + ‖z - β‖ < (β - α) * (ρ + ρ⁻¹) / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have sub : {z : ℂ | ‖z - α‖ + ‖z - β‖ < (β - α) * (ρ + ρ⁻¹) / 2} ⊆ foci α β ρ :=
    fun z hz => le_of_lt (mem_ofPred_eq ▸ hz)
  refine interior_maximal sub o ?_
  rw [mem_ofPred_eq, foci_sum h.le hw]
  linarith

theorem convex_foci (α β ρ : ℝ) : Convex ℝ (foci α β ρ) := by
  have h : ConvexOn ℝ univ fun z : ℂ => ‖z - α‖ + ‖z - β‖ := by
    have c (γ : ℂ) : ConvexOn ℝ univ fun z : ℂ => ‖z - γ‖ := by
      simpa [sub_eq_add_neg, Function.comp_def] using
        (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℂ))).translate_left (-γ)
    exact (c α).add (c β)
  simpa [foci] using h.convex_le ((β - α) * (ρ + ρ⁻¹) / 2)

/-- **The hypothesis of the rule from an ellipse given by its foci.** -/
theorem holomorphic_of_foci {f : ℂ → ℂ} {α β ρ : ℝ} (h : α < β) (hρ : 1 < ρ)
    (hf : DiffContOnCl ℂ f (interior (foci α β ρ))) :
    Holomorphic (fun z => f (affine α β z)) ρ := by
  have hc : Continuous (affine α β) := by unfold affine; fun_prop
  have hd : Differentiable ℂ (affine α β) := by unfold affine; fun_prop
  have ne : (interior (foci α β ρ)).Nonempty :=
    ⟨_, affine_mem_interior h hρ ⟨1, by simpa using ⟨inv_lt_one_of_one_lt₀ hρ, hρ⟩, rfl⟩⟩
  constructor
  · refine hf.continuousOn.comp hc.continuousOn fun z hz => ?_
    rw [(convex_foci α β ρ).closure_interior_eq_closure_of_nonempty_interior ne]
    exact subset_closure (affine_mem_foci h.le hρ hz)
  · exact hf.differentiableOn.comp hd.differentiableOn fun z hz => affine_mem_interior h hρ hz

/-- A rule which is exact for the polynomials of degree less than `N` has no defects. -/
theorem Rule.of_exact {ι : Type*} {S : Finset ι} {x w : ι → ℝ} {N : ℕ}
    (mem : ∀ i ∈ S, x i ∈ Icc (-1 : ℝ) 1) (pos : ∀ i ∈ S, 0 ≤ w i) (hN : 0 < N)
    (exact : ∀ p : Polynomial ℝ, p.natDegree < N →
      ∑ i ∈ S, w i * p.eval (x i) = ∫ t in (-1 : ℝ)..1, p.eval t) :
    Rule S x w N (fun _ => 0) 2 where
  mem := mem
  weight := by
    have h := exact 1 (by simpa using hN)
    simp only [Polynomial.eval_one, mul_one, intervalIntegral.integral_const, smul_eq_mul] at h
    rw [Finset.sum_congr rfl fun i hi => abs_of_nonneg (pos i hi), h]
    norm_num
  defect n hn := by
    rw [exact _ (by simpa using hn), integral_chebyshev, sub_self, abs_zero]

/-- **The error of a rule on `[α, β]`** for a function which is holomorphic inside of the ellipse
with the foci `α`, `β`, continuous up to the boundary, and at most `B` there. -/
theorem foci_rule_error {ι : Type*} {S : Finset ι} {x w : ι → ℝ} {N : ℕ} {η : ℕ → ℝ} {W : ℝ}
    (hr : Rule S x w N η W) {f : ℂ → ℂ} {α β ρ B : ℝ} (h : α < β) (hρ : 1 < ρ)
    (hf : DiffContOnCl ℂ f (interior (foci α β ρ))) (hB : ∀ z ∈ foci α β ρ, ‖f z‖ ≤ B) :
    ‖∑ i ∈ S, (((β - α) / 2 * w i : ℝ) : ℂ) *
        f (((α + β) / 2 + (β - α) / 2 * x i : ℝ) : ℂ) - ∫ t in α..β, f t‖ ≤
      (β - α) / 2 * (B * ruleError ρ N η W) :=
  rule_error_interval hr hρ h.le (holomorphic_of_foci h hρ hf) fun z hz =>
    hB _ (affine_mem_foci h.le hρ ⟨z, by
      rw [mem_ofPred_eq, hz]; exact ⟨(inv_lt_one_of_one_lt₀ hρ).le.trans hρ.le, le_rfl⟩, rfl⟩)

/-- The factor of the error for a rule whose defects are all at most `η`. -/
theorem ruleError_le {ρ η W : ℝ} (hρ : 1 < ρ) (hη : 0 ≤ η) (N : ℕ) :
    ruleError ρ N (fun _ => η) W ≤ 2 * (η + (W + 2) * ρ⁻¹ ^ N) / (1 - ρ⁻¹) := by
  have h₀ : 0 ≤ ρ⁻¹ := by positivity
  have h₁ : 0 < 1 - ρ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ)
  have h : ∑ n ∈ Finset.range N, ρ⁻¹ ^ n ≤ 1 / (1 - ρ⁻¹) := by
    rw [le_div_iff₀ h₁, geom_sum_mul_neg]
    linarith [pow_nonneg h₀ N]
  rw [ruleError, ← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right h hη
  calc _ ≤ 2 * (1 / (1 - ρ⁻¹) * η + (W + 2) * (ρ⁻¹ ^ N / (1 - ρ⁻¹))) := by linarith
    _ = _ := by ring

end
end QED.Quadrature.Ellipse
end
