/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PowerContinuous

/-!
# Weighted bounds pass to arbitrary finite linear combinations
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}

variable {r : ℕ} {f : Point n → ℂ}

theorem Controlled.mul_left (hf : Controlled r f) (c : ℂ) :
    Controlled r (fun x => c * f x) := by
  obtain ⟨hf,B,hB,h⟩ := hf
  refine ⟨continuousOn_const.mul hf, ‖c‖ * B, by positivity, fun x hx => ?_⟩
  rw [norm_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _)

theorem Controlled.mul_right (hf : Controlled r f) (c : ℂ) :
    Controlled r (fun x => f x * c) := by
  simpa only [mul_comm c] using hf.mul_left c

theorem Controlled.div (hf : Controlled r f) (c : ℂ) :
    Controlled r (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_right c⁻¹

theorem Controlled.sum {ι : Type} (s : Finset ι) {F : ι → Point n → ℂ}
    (h : ∀ i ∈ s, Controlled r (F i)) : Controlled r (fun x => ∑ i ∈ s, F i x) := by
  choose! C hc he using fun i hi => (h i hi).2
  refine ⟨continuousOn_finsetSum _ (fun i hi => (h i hi).1), ∑ i ∈ s, C i,
    Finset.sum_nonneg hc, fun x hx => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (product_pos hx).le).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => he i hi x hx

theorem regularized (hr : 0 < r) (h : Controlled r f) :
    Continuous (pull (2*r) f) ∧
    (∀ x ∉ inside n, pull (2*r) f x = 0) ∧
    (∫ x in simplexSet n, f x) = ∫ x in cube n, pull (2*r) f x :=
  ⟨continuous_pull hr h, fun _ hx => pull_outside _ _ hx, integral (by omega) f⟩

end
end QFT.PowerSimplex
end
