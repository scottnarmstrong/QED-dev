/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetALinkIntVRot
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Fractional radial decay for derivatives of the set (d) word -/

public section

open MeasureTheory Filter
open QED.ChainProof.SetALinkV
open QED.TwoLoop.JointIntegralInvariance

namespace QED.ChainProof.SetDWard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sd_majF_cube {m : ℕ} (a : Fin m → Fin 3 → ℤ) (e : Fin m → ℕ)
    (ℓ : Fin 3 → E) : majF a e ℓ ^ 3 = majF a (fun x => e x * 3) ℓ := by
  simp only [majF, ← Finset.prod_pow, pow_mul, inv_pow]

omit [NormedSpace ℝ E] in
private theorem sd_basis_radial_cube (y : E) (R : ℕ) :
    ((nu y) ^ (-(R : ℝ) / 3)) ^ (3 : ℕ) = (nu y ^ R)⁻¹ := by
  rw [← Real.rpow_mul_natCast (nu_pos y).le]
  have h : (-(R : ℝ) / 3) * ((3 : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
  rw [h, Real.rpow_neg (nu_pos y).le, Real.rpow_natCast]

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable [(volume : Measure E).IsAddHaarMeasure]

/-- A scaled integer allocation yields a fractional decay exponent on each basis direction. -/
theorem sd_integrable_majF_of_triple_allocation {m : ℕ} (a : Fin m → Fin 3 → ℤ)
    (e : Fin m → ℕ) (R : ℕ) (hc : BasisCrit a (fun x => e x * 3) R)
    (hE : ∀ M : Matrix (Fin 3) (Fin 3) ℤ, |M.det| = 1 →
      |LinearMap.det (matrixAct E M)| = 1) (hR : (Module.finrank ℝ E : ℝ) < (R : ℝ) / 3) :
    Integrable (majF (E := E) a e) := by
  classical
  let bs := (Finset.univ : Finset (Tri m)).filter fun t => Sorted3 t ∧ triDet a t ≠ 0
  let g (y : E) := (nu y) ^ (-(R : ℝ) / 3)
  have hg : Integrable g := by
    simpa only [g, nu, neg_div] using integrable_one_add_norm (μ := volume) hR
  have hI : Integrable (fun ℓ : Fin 3 → E => ∑ t ∈ bs, ∏ p, g (linF (a (triRow t p)) ℓ)) :=
    integrable_finsetSum _ fun t ht =>
      integrable_basis a t
        (hc.2 t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2).1 hE hg
  refine hI.mono' (continuous_majF a e).aestronglyMeasurable (Eventually.of_forall fun ℓ => ?_)
  obtain ⟨t, hs, ht, hmin⟩ := exists_min_basis a hc.1 ℓ
  obtain ⟨c, hcg⟩ := (hc.2 t hs ht).2
  have h0 : 0 ≤ majF a e ℓ :=
    Finset.prod_nonneg fun x _ => inv_nonneg.mpr (pow_nonneg (nu_pos _).le _)
  have hp0 (u : Tri m) : 0 ≤ ∏ p, g (linF (a (triRow u p)) ℓ) :=
    Finset.prod_nonneg fun p _ => Real.rpow_nonneg (nu_pos _).le _
  rw [Real.norm_of_nonneg h0]
  have hcube := majF_le a (fun x => e x * 3) R t c hcg ℓ hmin
  rw [← sd_majF_cube] at hcube
  have heq : (∏ p, g (linF (a (triRow t p)) ℓ)) ^ 3 =
      ∏ p, (nu (linF (a (triRow t p)) ℓ) ^ R)⁻¹ := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ => sd_basis_radial_cube _ _
  rw [← heq] at hcube
  have hle : majF a e ℓ ≤ ∏ p, g (linF (a (triRow t p)) ℓ) := by
    by_contra! hlt
    exact (not_lt_of_ge hcube) (pow_lt_pow_left₀ hlt (hp0 t) (by decide))
  exact hle.trans (Finset.single_le_sum (fun u _ => hp0 u)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, ht⟩))

end QED.ChainProof.SetDWard

end
