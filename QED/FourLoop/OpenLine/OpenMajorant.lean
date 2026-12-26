/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetEThreeLim and SetDWardParamPositiveProducts, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenGrowth
public import QED.ChainProof.SetEThreeLim
public import QED.ChainProof.SetDWardParamEuclidean
public import QED.ChainProof.SetDWardParamTransfer

/-!
# From the contour power count to the two integrable Feynman majorants
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell

open SetEThree (Grows)
variable {ι E : Type} [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

theorem positive_lines (S : ProjLines L ι) {d : ι → ℕ}
    (D : ι → (Fin L → E) → ℝ)
    (hD : ∀ i, Measurable (D i)) (hp : ∀ i ℓ, 0 < D i ℓ)
    (C : ι → ℝ) (hbound : ∀ i ℓ, nu (rowv (S.row i) ℓ) ^ 2 ≤ C i * D i ℓ)
    (h : Integrable (S.maj d (E:=E))) :
    Integrable fun ℓ => (∏ i, nu (rowv (S.row i) ℓ) ^ d i) * ∏ i, (D i ℓ)⁻¹ := by
  refine (h.const_mul (∏ i, C i)).mono' ?_ (.of_forall fun ℓ => ?_)
  · exact ((Finset.measurable_prod _ fun i _ =>
      ((continuous_const.add (continuous_rowv (E := E) (S.row i)).norm).pow _).measurable).mul
      (Finset.measurable_prod _ fun i _ => (hD i).inv)).aestronglyMeasurable
  · have hn : 0 ≤ (∏ i, nu (rowv (S.row i) ℓ) ^ d i) * ∏ i, (D i ℓ)⁻¹ :=
      mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (nu_pos _).le _)
        (Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hp i ℓ).le)
    rw [Real.norm_of_nonneg hn,← Finset.prod_mul_distrib,ProjLines.maj,← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg (nu_pos _).le _)
      (inv_nonneg.mpr (hp i ℓ).le)) (fun i _ => ?_)
    let x := nu (rowv (S.row i) ℓ)
    have hx : 0 < x := nu_pos _
    change x ^ d i * (D i ℓ)⁻¹ ≤ C i * (x ^ d i * (x^2)⁻¹)
    rw [mul_left_comm (C i)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx.le _)
    have := hp i ℓ
    field_simp
    rw [mul_comm]
    exact hbound i ℓ

theorem eucl_majorant (S : ProjLines L (Fin (n+1)))
    {P : MvPolynomial (Fin L × Fin 4) ℂ} {d : Fin (n+1) → ℕ}
    (hP : Grows S.α S.q d P) (hd : S.PowerCount d)
    (hs : ∀ y : Fin L → ℝ, (∀ i, ∑ s, S.α i s * y s = 0) → y = 0) {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : (Fin n → ℝ) × (Fin L → Fin 4 → ℝ) =>
      euclNumeratorMajorantLoopParam S.α S.q P c z.1 z.2)
      ((volume.restrict (simplexSet n)).prod volume) := by
  obtain ⟨-,K,hK,hB⟩ := hP
  obtain ⟨C,hC,hG⟩ := eucl_growth S.row S.q
  refine sd_integrable_euclMajorant_of_positive_product _ S.q P hc
    (fun ℓ => K * ∏ i, (C * nu (rowv (S.row i) ℓ)) ^ d i)
    (by unfold nu rowv; fun_prop) (fun ℓ => by have := zero_le_one.trans hC; unfold nu; positivity)
    (fun x hx hU ℓ => hB _ _ (fun i => one_le_mul_of_one_le_of_one_le hC (one_le_nu _))
      (hG x (simplexPoint_mem_stdSimplex hx).1 hU ℓ)) hs ?_
  have h := positive_lines S
    (fun i (ℓ : Fin L → Vec) => c + ∑ μ, rowv (S.row i) ℓ μ ^ 2)
    (fun _ => by unfold rowv; fun_prop)
    (fun _ _ => add_pos_of_pos_of_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun _ => 2 * (1+c⁻¹)) (fun _ _ => sd_radial_square_le_euclidean _ hc) hd.2
  refine (h.const_mul (K * ∏ i, C ^ d i)).congr (.of_forall fun ℓ => ?_)
  simp only [rowv,ProjLines.α,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_pow,
    Finset.prod_mul_distrib,mul_assoc]

end Shell

end
end QED.OpenCatalogue.Routing
end
