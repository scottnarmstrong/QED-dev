/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenMeasurable
public import QED.FourLoop.SetFour.OpenPhotonSize
public import QED.FourLoop.SetFour.OuterBound

/-!
# Group IV(c): power counting for the two photon momenta

After the integral over the parameter of the inner photon the open line is bounded by the line
without radiative correction times a small power of the momenta. The loop is soft in each photon and
falls with the largest momentum.

* `lineLoss θ`: the loss of the power `θ` at large and at small momenta;
* `tensorSize α β`: the size of the loop, with the exponent `α` for soft photons and `β` for the
  decay;
* `majorantAt θ α β`: the bound of the integrand;
* `integrable_majorantAt`: it is integrable for `4 θ < α` and `2 θ < β`.

A part of the factor `tensorSize` absorbs the loss, and the rest is the factor `softSize` of the
power counting of group IV(b), with the same photons and the same electron denominators.
-/

@[expose] public section

open MeasureTheory
open QED.TotalProof.Lbl (sqE electronDen sqE_nonneg)
open QED.FourLoop.LoopB (cutLength cutLength_pos softSize softSize_nonneg restWeight
  restWeight_nonneg outerSum)

namespace QED.FourLoop.OpenPhoton

/-- The price of the bound of the radiative correction: a small power, at large and at small
momenta. -/
noncomputable def lineLoss (θ : ℝ) (k₁ k₃ : E4) : ℝ := ((1 + ‖k₁‖) * (1 + ‖k₃‖)) ^ θ *
  (min 1 ‖electronDen 1 k₁‖ * min 1 ‖electronDen 1 k₃‖) ^ (-θ)

/-- The size of the loop: soft in each photon with the exponent `α`, with the decay `β`. -/
noncomputable def tensorSize (α β : ℝ) (k : E4 × E4) : ℝ :=
  min 1 (min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)) ^ α * (1 + ‖k.1‖ + ‖k.2‖) ^ (-β)

/-- The bound of the integrand after the integral over the photon parameter. -/
noncomputable def majorantAt (θ α β : ℝ) (k : E4 × E4) : ℝ :=
  (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹ * lineSize k.1 k.2 * lineLoss θ k.1 k.2 *
    tensorSize α β k

theorem lineSize_nonneg (k₁ k₃ : E4) : 0 ≤ lineSize k₁ k₃ := by unfold lineSize; positivity

theorem lineLoss_nonneg (θ : ℝ) (k₁ k₃ : E4) : 0 ≤ lineLoss θ k₁ k₃ := by
  unfold lineLoss; positivity

theorem tensorSize_nonneg (α β : ℝ) (k : E4 × E4) : 0 ≤ tensorSize α β k := by
  unfold tensorSize; positivity

theorem majorantAt_nonneg (θ α β : ℝ) (k : E4 × E4) : 0 ≤ majorantAt θ α β k := by
  have h1 := sqE_nonneg k.1
  have h2 := sqE_nonneg (k.2 - k.1)
  have h3 := sqE_nonneg k.2
  have h4 := lineSize_nonneg k.1 k.2
  have h5 := lineLoss_nonneg θ k.1 k.2
  have h6 := tensorSize_nonneg α β k
  unfold majorantAt; positivity

/-! ### Measurability -/

theorem measurable_tensorSize (α β : ℝ) : Measurable (tensorSize α β) := by
  unfold tensorSize; fun_prop

theorem measurable_majorantAt (θ α β : ℝ) : Measurable (majorantAt θ α β) := by
  have h := sqE_measurable
  have hD := electronDen_measurable 1
  have hT := measurable_tensorSize α β
  unfold majorantAt lineSize lineLoss
  fun_prop

/-! ### The loss and the loop -/

theorem cutLength_sq_le (k : E4) : cutLength ‖k‖ ^ 2 ≤ min 1 ‖electronDen 1 k‖ := by
  have h0 : 0 ≤ cutLength ‖k‖ := le_min zero_le_one (norm_nonneg k)
  refine le_min (pow_le_one₀ h0 (min_le_left _ _)) ?_
  exact (pow_le_pow_left₀ h0 (min_le_right _ _) 2).trans (LoopB.sq_le_electronDen 1 k)

/-- **The loop absorbs the loss of the open line.** -/
theorem loss_tensor_le {θ δ α β : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ) (hα : δ + 4 * θ ≤ α)
    (hβ : δ + 2 * θ ≤ β) {k : E4 × E4} (h1 : 0 < ‖k.1‖) (h2 : 0 < ‖k.2 - k.1‖)
    (h3 : 0 < ‖k.2‖) : lineLoss θ k.1 k.2 * tensorSize α β k ≤ softSize δ k := by
  have hm0 : 0 < min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖) := lt_min h1 (lt_min h2 h3)
  have hm1 : min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖) ≤ ‖k.1‖ := min_le_left _ _
  have hm3 : min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖) ≤ ‖k.2‖ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have c1 := cutLength_pos h1
  have c3 := cutLength_pos h3
  have d1 := cutLength_sq_le k.1
  have d3 := cutLength_sq_le k.2
  rw [tensorSize, softSize]
  set m := min ‖k.1‖ (min ‖k.2 - k.1‖ ‖k.2‖)
  have hc : 0 < min 1 m := lt_min one_pos hm0
  have hS : 1 ≤ 1 + ‖k.1‖ + ‖k.2‖ := by linarith
  have hS0 : 0 < 1 + ‖k.1‖ + ‖k.2‖ := by linarith
  have a1 : (min 1 ‖electronDen 1 k.1‖ * min 1 ‖electronDen 1 k.2‖) ^ (-θ) * min 1 m ^ α ≤
      min 1 (‖k.1‖ + ‖k.2‖) ^ δ := by
    have hq : (min 1 m ^ 4) ≤ min 1 ‖electronDen 1 k.1‖ * min 1 ‖electronDen 1 k.2‖ := by
      calc min 1 m ^ 4 = min 1 m ^ 2 * min 1 m ^ 2 := by ring
        _ ≤ cutLength ‖k.1‖ ^ 2 * cutLength ‖k.2‖ ^ 2 := by unfold cutLength; gcongr
        _ ≤ _ := mul_le_mul d1 d3 (by positivity) (le_trans (by positivity) d1)
    calc _ ≤ (min 1 m ^ 4) ^ (-θ) * min 1 m ^ (δ + 4 * θ) :=
          mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
            (Real.rpow_le_rpow_of_exponent_ge hc (min_le_left _ _) hα) (by positivity)
            (by positivity)
      _ = min 1 m ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
          congr 1; push_cast; ring
      _ ≤ _ := by gcongr; linarith
  have a2 : ((1 + ‖k.1‖) * (1 + ‖k.2‖)) ^ θ * (1 + ‖k.1‖ + ‖k.2‖) ^ (-β) ≤ (1 + m) ^ (-δ) := by
    calc _ ≤ ((1 + ‖k.1‖ + ‖k.2‖) ^ 2) ^ θ * (1 + ‖k.1‖ + ‖k.2‖) ^ (-(δ + 2 * θ)) :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) (by nlinarith) hθ)
            (Real.rpow_le_rpow_of_exponent_le hS (by linarith)) (by positivity) (by positivity)
      _ = (1 + ‖k.1‖ + ‖k.2‖) ^ (-δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le, ← Real.rpow_add hS0]
          congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  calc _ = ((min 1 ‖electronDen 1 k.1‖ * min 1 ‖electronDen 1 k.2‖) ^ (-θ) * min 1 m ^ α) *
        (((1 + ‖k.1‖) * (1 + ‖k.2‖)) ^ θ * (1 + ‖k.1‖ + ‖k.2‖) ^ (-β)) := by
        rw [lineLoss]; ring
    _ ≤ _ := mul_le_mul a1 a2 (by positivity) (by positivity)

/-! ### Convergence -/

/-- **The integral over the two photon momenta converges.** -/
theorem integrable_majorantAt {θ α β : ℝ} (hθ : 0 ≤ θ) (hα : 4 * θ < α) (hβ : 2 * θ < β) :
    Integrable (majorantAt θ α β) := by
  set p := min (min (α - 4 * θ) (β - 2 * θ)) 1 with hpd
  have hp : 0 < p := lt_min (lt_min (by linarith) (by linarith)) one_pos
  have hp1 : p ≤ 1 := min_le_right _ _
  have hpα : p + 4 * θ ≤ α := by
    linarith [min_le_left (min (α - 4 * θ) (β - 2 * θ)) 1, min_le_left (α - 4 * θ) (β - 2 * θ)]
  have hpβ : p + 2 * θ ≤ β := by
    linarith [min_le_left (min (α - 4 * θ) (β - 2 * θ)) 1, min_le_right (α - 4 * θ) (β - 2 * θ)]
  have hε : 0 < p / 16 := by positivity
  have hε' : p / 16 ≤ 1 / 16 := by linarith
  refine ((LoopB.integrable_outerSum hε (by linarith)).const_mul (4 * 96)).mono'
    (measurable_majorantAt θ α β).aestronglyMeasurable ?_
  filter_upwards [LoopB.ae_axes] with k ⟨h1, h3, h2⟩
  have p1 := LoopB.norm_pos_of_axes h1
  have p2 := LoopB.norm_pos_of_axes h2
  have p3 := LoopB.norm_pos_of_axes h3
  have hP : 0 ≤ (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹ :=
    inv_nonneg.2 (mul_nonneg (mul_nonneg (sqE_nonneg _) (sqE_nonneg _)) (sqE_nonneg _))
  rw [Real.norm_of_nonneg (majorantAt_nonneg _ _ _ _)]
  have w1 := restWeight_nonneg (p / 16) k.1
  have w3 := restWeight_nonneg (p / 16) k.2
  have hS := softSize_nonneg p k
  have s1 : lineSize k.1 k.2 ≤ 2 * restWeight (p / 16) k.1 * (2 * restWeight (p / 16) k.2) := by
    rw [lineSize, mul_div_mul_comm]
    exact mul_le_mul (LoopB.div_electronDen_le hε hε' one_pos le_rfl (h1 0))
      (LoopB.div_electronDen_le hε hε' one_pos le_rfl (h3 0)) (by positivity) (by positivity)
  have s3 := loss_tensor_le hθ hp hpα hpβ p1 p2 p3
  have hq := LoopB.photons_le (P := (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹) hε hε' h1 h3 h2
    (abs_of_nonneg hP).le
  rw [abs_of_nonneg hP, show 16 * (p / 16) = p by ring] at hq
  calc majorantAt θ α β k = (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹ * lineSize k.1 k.2 *
        (lineLoss θ k.1 k.2 * tensorSize α β k) := by rw [majorantAt]; ring
    _ ≤ (sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹ *
        (2 * restWeight (p / 16) k.1 * (2 * restWeight (p / 16) k.2)) * softSize p k :=
        mul_le_mul (mul_le_mul_of_nonneg_left s1 hP) s3
          (mul_nonneg (lineLoss_nonneg θ _ _) (tensorSize_nonneg _ _ _)) (by positivity)
    _ = 4 * ((sqE k.1 * sqE (k.2 - k.1) * sqE k.2)⁻¹ *
        (restWeight (p / 16) k.1 * restWeight (p / 16) k.2) * softSize p k) := by ring
    _ ≤ 4 * (96 * outerSum (p / 16) k) := by gcongr
    _ = _ := by ring

end QED.FourLoop.OpenPhoton

end
