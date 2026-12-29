/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Definitions

/-!
# Photon momenta, their weights, and lines in a strip

* `height_add_scaledMomentum`: heights add along a word, and `aspect` is at most multiplicative.
* `integrable_photonDensity_mul_aspect_pow`: the weight of a photon has all moments.
* `LineAlgebra.line_bounds`: a line has one pole in the height. Next to `1 + external` it has none,
  and between two lines only the part between two projectors keeps both poles.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

section

section Momentum

variable {D : ℕ} [NeZero D]

/-- The height is the imaginary part of the zeroth coordinate. -/
private theorem height_add (K L : Momentum D) : height (K + L) = height K + height L := by
  simp [height, Pi.add_apply, Complex.add_im]

/-- The shift of the photon momentum is supported at the zeroth coordinate. -/
private theorem photon_height (u : ℝ) (x : Fin D → ℝ) :
    height (scaledMomentum u x) = u / 16 := by
  norm_num [height, scaledMomentum, Complex.mul_im, Complex.div_im, Complex.normSq_apply]
  ring

/-- A photon momentum depends continuously on its real integration variable. -/
private theorem continuous_mom (u : ℝ) :
    Continuous (scaledMomentum (D := D) u) := by
  apply continuous_pi
  intro μ
  exact continuous_const.mul
    ((Complex.continuous_ofReal.comp (continuous_apply μ)).add continuous_const)

/-- Positive rescaling changes the norm and height by the same factor. -/
private theorem photon_aspect (u : ℝ) (hu : 0 < u) (x : Fin D → ℝ) :
    aspect (scaledMomentum u x) = aspect (scaledMomentum 1 x) := by
  have hsmul : scaledMomentum u x = (u : ℂ) • scaledMomentum 1 x := by
    funext μ
    simp [scaledMomentum, Pi.smul_apply, smul_eq_mul]
  have hnorm : ‖scaledMomentum u x‖ = u * ‖scaledMomentum 1 x‖ := by
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hu.le]
  simp only [aspect, photon_height, hnorm]
  congr 1
  field_simp [hu.ne']

/-- With positive heights the two norm ratios are subadditive. -/
private theorem aspect_add_le (K L : Momentum D) (hK : 0 < height K) (hL : 0 < height L) :
    aspect (K + L) ≤ aspect K * aspect L := by
  have hsum : 0 < height K + height L := add_pos hK hL
  have hnormK := div_le_div_of_nonneg_left (norm_nonneg K) hK
      (by linarith : height K ≤ height K + height L)
  have hnormL := div_le_div_of_nonneg_left (norm_nonneg L) hL
      (by linarith : height L ≤ height K + height L)
  have hprod : 0 ≤ (‖K‖ / height K) * (‖L‖ / height L) := by positivity
  unfold aspect
  rw [height_add]
  calc
    _ ≤ 1 + (‖K‖ + ‖L‖) / (height K + height L) := by
      gcongr
      exact norm_add_le K L
    _ ≤ (1 + ‖K‖ / height K) * (1 + ‖L‖ / height L) := by
      rw [add_div]
      nlinarith only [hnormK, hnormL, hprod]

end Momentum

section

/-- **Heights add**, and `aspect` is at most multiplicative. -/
theorem height_add_scaledMomentum (D : ℕ) [NeZero D] (u : ℝ) (x : Fin D → ℝ) (hu : 0 < u) :
    height (scaledMomentum u x) = u / 16 ∧ IsInStrip (u / 16) (scaledMomentum u x) ∧
    aspect (scaledMomentum u x) = aspect (scaledMomentum 1 x) ∧
    ∀ (h : ℝ) (K : Momentum D), 0 ≤ h → IsInStripOrZero h K →
      1 ≤ aspect K ∧ 0 ≤ height K ∧ IsInStrip (h + u / 16) (K + scaledMomentum u x) ∧
      height (K + scaledMomentum u x) = height K + u / 16 ∧
      aspect (K + scaledMomentum u x) ≤ aspect K * aspect (scaledMomentum 1 x) := by
  have hheight := photon_height u x
  have hpos : 0 < u / 16 := by positivity
  have him (μ : Fin D) (hμ : μ ≠ 0) : (scaledMomentum u x μ).im = 0 := by
    simp [scaledMomentum, hμ, Complex.mul_im]
  have hscale := photon_aspect u hu x
  refine ⟨hheight, ⟨hheight.symm ▸ hpos, hheight.le, him⟩, hscale, ?_⟩
  intro h K hh hK
  rcases hK with rfl | ⟨hKpos, hKle, hKim⟩
  · have hzero : height (0 : Momentum D) = 0 := by simp [height]
    have hazero : aspect (0 : Momentum D) = 1 := by simp [aspect]
    rw [zero_add, hzero, hazero, one_mul, hheight, hscale]
    exact ⟨le_rfl, le_rfl, ⟨hheight.symm ▸ hpos, by rw [hheight]; linarith, him⟩,
      by simp, le_rfl⟩
  · have hadd : height (K + scaledMomentum u x) = height K + u / 16 := by rw [height_add, hheight]
    refine ⟨?_, hKpos.le, ⟨?_, ?_, ?_⟩, hadd, ?_⟩
    · unfold aspect
      have : 0 ≤ ‖K‖ / height K := by positivity
      linarith
    · rw [hadd]
      positivity
    · rw [hadd]
      linarith
    · intro μ hμ
      simp [Pi.add_apply, Complex.add_im, hKim μ hμ, him μ hμ]
    · rw [← hscale]
      exact aspect_add_le K (scaledMomentum u x) hKpos (hheight.symm ▸ hpos)

end

section Gaussian

variable {D : ℕ} [NeZero D]

/-- The shifted quadratic expression is continuous in the real coordinates. -/
private theorem continuous_dens (a : ScaledPhoton) :
    Continuous (photonDensity (D := D) a) := by
  have hsq : Continuous (GammaRep.sqNorm (D := D)) := by
    unfold GammaRep.sqNorm
    exact continuous_finsetSum _ fun μ _ => (continuous_apply μ).pow 2
  unfold photonDensity
  exact continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (hsq.comp (continuous_mom 1))))

/-- The real part of the quadratic form differs from the real sum of squares by the shift squared.
-/
private theorem photon_sq_re (x : Fin D → ℝ) :
    (GammaRep.sqNorm (scaledMomentum 1 x)).re = (∑ μ, x μ ^ 2) - 1 / 256 := by
  have hterm (μ : Fin D) :
      (scaledMomentum 1 x μ ^ 2).re = x μ ^ 2 - if μ = 0 then (1 : ℝ) / 256 else 0 := by
    by_cases hμ : μ = 0 <;>
      norm_num [scaledMomentum, hμ, pow_two, Complex.mul_re, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
  simp only [GammaRep.sqNorm, Complex.re_sum, hterm, Finset.sum_sub_distrib]
  simp

/-- The photon density has a real Gaussian norm. -/
private theorem photon_density_norm (t : ℝ) (ht' : 0 < t) (x : Fin D → ℝ) :
    ‖photonDensity ⟨1, t⟩ x‖ =
      (t / Real.pi ^ ((D : ℝ) / 2) * Real.exp (t / 256)) *
        Real.exp (-(t * ∑ μ, x μ ^ 2)) := by
  have hn : 0 ≤ t / Real.pi ^ ((D : ℝ) / 2) := by positivity
  unfold photonDensity
  simp only [one_pow, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn,
    Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, photon_sq_re]
  rw [show -t * ((∑ μ, x μ ^ 2) - 1 / 256) =
    t / 256 + -(t * ∑ μ, x μ ^ 2) by ring, Real.exp_add, mul_assoc]

/-- The aspect of a unit photon is bounded by a linear function of the sum of squares. -/
private theorem photon_aspect_le (x : Fin D → ℝ) :
    aspect (scaledMomentum 1 x) ≤ 33 * (1 + ∑ μ, x μ ^ 2) := by
  let Q := ∑ μ, x μ ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hnorm : ‖scaledMomentum 1 x‖ ≤ 2 + Q := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
    have hμ : x μ ^ 2 ≤ Q :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ μ)
    have habs : |x μ| ≤ 1 + x μ ^ 2 := by
      nlinarith only [sq_abs (x μ), sq_nonneg (|x μ| - 1)]
    have hshift : ‖(if μ = 0 then Complex.I / 16 else 0)‖ ≤ 1 := by
      split_ifs <;> norm_num [norm_div, Complex.norm_I]
    calc
      ‖scaledMomentum 1 x μ‖ ≤ |x μ| + ‖(if μ = 0 then Complex.I / 16 else 0)‖ := by
        simpa only [scaledMomentum, Complex.ofReal_one, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          using norm_add_le (x μ : ℂ) (if μ = 0 then Complex.I / 16 else 0)
      _ ≤ 2 + Q := by linarith
  rw [aspect, photon_height]
  change 1 + ‖scaledMomentum 1 x‖ / (1 / 16) ≤ 33 * (1 + Q)
  linarith

/-- A fixed power of the aspect is bounded by a constant times a growing Gaussian. -/
private theorem photon_power_le (c : ℝ) (hc : 0 < c) (N : ℕ) (x : Fin D → ℝ) :
    aspect (scaledMomentum 1 x) ^ N ≤
      ((33 / c) ^ N * (N.factorial : ℝ) * Real.exp c) *
        Real.exp (c * ∑ μ, x μ ^ 2) := by
  let Q := ∑ μ, x μ ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hasn : 0 ≤ aspect (scaledMomentum 1 x) := by
    rw [aspect, photon_height]
    positivity
  have hfac : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hpow : (c * (1 + Q)) ^ N ≤ (N.factorial : ℝ) * Real.exp (c * (1 + Q)) := by
    have hb := Real.pow_div_factorial_le_exp (c * (1 + Q)) (by positivity) N
    simpa only [mul_comm (Real.exp _)] using (div_le_iff₀ hfac).mp hb
  change _ ≤ _ * Real.exp (c * Q)
  calc
    _ ≤ (33 * (1 + Q)) ^ N := pow_le_pow_left₀ hasn (photon_aspect_le x) _
    _ = (33 / c) ^ N * (c * (1 + Q)) ^ N := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ (33 / c) ^ N * ((N.factorial : ℝ) * Real.exp (c * (1 + Q))) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring

/-- Absorbing the aspect power into half the Gaussian leaves an integrable product. -/
private theorem photon_moments (t : ℝ) (ht' : 0 < t) (N : ℕ) :
    Integrable fun x : Fin D → ℝ => ‖photonDensity ⟨1, t⟩ x‖ * aspect (scaledMomentum 1 x) ^ N := by
  let c := t / 2
  let A := t / Real.pi ^ ((D : ℝ) / 2) * Real.exp (t / 256)
  let B := (33 / c) ^ N * (N.factorial : ℝ) * Real.exp c
  have hc : 0 < c := by positivity
  have hA : 0 ≤ A := by positivity
  have hG : Integrable fun x : Fin D → ℝ => Real.exp (-c * ∑ μ, x μ ^ 2) := by
    have hprod : Integrable fun x : Fin D → ℝ => ∏ μ, Real.exp (-c * x μ ^ 2) :=
      Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hc)
    simpa only [← Real.exp_sum, ← Finset.mul_sum] using hprod
  have hasp : Continuous fun x : Fin D → ℝ => aspect (scaledMomentum 1 x) := by
    simp_rw [aspect, photon_height]
    exact continuous_const.add ((continuous_mom 1).norm.div_const _)
  refine (hG.const_mul (A * B)).mono'
    (((continuous_dens ⟨1, t⟩).norm.mul (hasp.pow N)).aestronglyMeasurable) ?_
  refine ae_of_all _ fun x => ?_
  have hasn : 0 ≤ aspect (scaledMomentum 1 x) := by rw [aspect, photon_height]; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hasn _)),
      photon_density_norm _ ht']
  have hexp : -(t * ∑ μ, x μ ^ 2) + c * ∑ μ, x μ ^ 2 = -c * ∑ μ, x μ ^ 2 := by
    dsimp [c]
    ring
  change (A * Real.exp _) * aspect (scaledMomentum 1 x) ^ N ≤ (A * B) * Real.exp _
  calc
    _ ≤ (A * Real.exp _) * (B * Real.exp (c * ∑ μ, x μ ^ 2)) :=
      mul_le_mul_of_nonneg_left (photon_power_le c hc N x) (by positivity)
    _ = _ := by rw [show ∀ a b d e : ℝ, (a * b) * (d * e) = (a * d) * (b * e) by intros; ring,
      ← Real.exp_add, hexp]

end Gaussian

section

/-- The weight of a photon has all moments. -/
theorem integrable_photonDensity_mul_aspect_pow (D : ℕ) [NeZero D] (a : ScaledPhoton)
    (ha : a.IsAdmissible) : Continuous (photonDensity (D := D) a) ∧
    (∀ x : Fin D → ℝ, ‖photonDensity a x‖ = a.scale ^ 2 * ‖photonDensity ⟨1, a.time⟩ x‖) ∧
    ∀ N : ℕ, Integrable fun x : Fin D → ℝ =>
      ‖photonDensity ⟨1, a.time⟩ x‖ * aspect (scaledMomentum 1 x) ^ N := by
  refine ⟨continuous_dens a, ?_, photon_moments a.time ha.2.2⟩
  intro x
  have hscale : photonDensity a x = ((a.scale ^ 2 : ℝ) : ℂ) * photonDensity ⟨1, a.time⟩ x := by
    simp [photonDensity, Complex.ofReal_mul, mul_assoc]
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

end

/-- At nonnegative height the aspect is at least one. -/
private theorem one_le_aspect {D : ℕ} [NeZero D] (K : Momentum D) (hK : 0 ≤ height K) :
    1 ≤ aspect K := by
  unfold aspect
  have hn : 0 ≤ ‖K‖ / height K := div_nonneg (norm_nonneg _) hK
  linarith

section Lines

variable {D : ℕ}

variable {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]

variable (T : LineAlgebra D 𝔅)

/-- The sum of the end matrix norms bounds the slash map. -/
private def slashWeight : ℝ := ∑ μ, ‖T.gamma μ‖

omit [NormedAlgebra ℂ 𝔅] in
/-- The slash bound has a nonnegative coefficient. -/
private theorem slashWeight_nonneg : 0 ≤ slashWeight T :=
  Finset.sum_nonneg fun μ _ => norm_nonneg (T.gamma μ)

/-- The norm of each coordinate is bounded by the momentum norm. -/
private theorem norm_slash_le (K : Momentum D) : ‖T.slash K‖ ≤ slashWeight T * ‖K‖ := by
  calc
    _ ≤ ∑ μ, ‖K μ • T.gamma μ‖ := norm_sum_le _ _
    _ ≤ ∑ μ, ‖T.gamma μ‖ * ‖K‖ := by
      refine Finset.sum_le_sum fun μ _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm K μ) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

/-- The two inverses give the resolvent identity on the strip. -/
private theorem line_resolvent [NeZero D] (hT : T.IsRegular) (K L : Momentum D) (hK :
    IsInStrip 1 K) (hL : IsInStrip 1 L) :
    T.line K - T.line L = T.line K * T.slash (L - K) * T.line L := by
  let A (P : Momentum D) := 1 + T.external - T.slash P
  have hsl : T.slash (L - K) = T.slash L - T.slash K := by
    simp only [LineAlgebra.slash, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hA : T.slash (L - K) = A K - A L := by rw [hsl]; dsimp [A]; abel
  calc
    _ = (T.line K * A K) * T.line L - T.line K * (A L * T.line L) := by
      rw [(hT.2.2.1 K hK).1, (hT.2.2.1 L hL).2]
      simp
      abel
    _ = _ := by rw [hA]; noncomm_ring

/-- Continuity follows from the resolvent estimate and the positive height. -/
private theorem line_continuousOn [NeZero D] (hT : T.IsRegular) (C : ℝ)
    (hC : ∀ K, IsInStrip 1 K → ‖T.line K‖ * height K ≤ C * aspect K) :
    ContinuousOn T.line {K | IsInStrip 1 K} := by
  intro K hK
  have hht : Continuous (height (D := D)) := Complex.continuous_im.comp (continuous_apply 0)
  have hasp : ContinuousAt (aspect (D := D)) K :=
    continuousAt_const.add (continuous_norm.continuousAt.div hht.continuousAt hK.1.ne')
  have hD : ContinuousAt (fun L : Momentum D =>
      (C * aspect L / height L) * (slashWeight T * ‖K - L‖) * ‖T.line K‖) K :=
    (((continuousAt_const.mul hasp).div hht.continuousAt hK.1.ne').mul
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).norm))).mul
        continuousAt_const
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero'
    (g := fun L => (C * aspect L / height L) * (slashWeight T * ‖K - L‖) * ‖T.line K‖)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with L hL
    rw [line_resolvent T hT L K hL hK]
    have hs : ‖T.line L‖ ≤ C * aspect L / height L := (le_div_iff₀ hL.1).2 (hC L hL)
    calc
      _ ≤ ‖T.line L‖ * ‖T.slash (K - L)‖ * ‖T.line K‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (C * aspect L / height L) * (slashWeight T * ‖K - L‖) * ‖T.line K‖ := by
        have hsl := norm_slash_le T (K - L)
        have hs0 := (norm_nonneg _).trans hs
        gcongr
  · have hm : 𝓝[{L | IsInStrip 1 L}] K ≤ 𝓝 K := nhdsWithin_le_nhds
    simpa only [sub_self, norm_zero, mul_zero, zero_mul] using hD.tendsto.mono_left hm

/-- Half of `1 + q` is the complementary part of the decomposition of the unit. -/
private def lineComplement : 𝔅 := (1 / 2 : ℂ) • (1 + T.external)

/-- The two halves sum to one. -/
private theorem half_h_add_complement :
    (1 / 2 : ℂ) • T.shellProj + lineComplement T = 1 := by
  rw [lineComplement, ← smul_add, LineAlgebra.shellProj,
    show (1 : 𝔅) - T.external + (1 + T.external) = 1 + 1 by abel, ← two_smul ℂ (1 : 𝔅), smul_smul]
  norm_num

/-- Multiplying a vector by one half can only decrease its norm. -/
private theorem norm_half_smul_le (A : 𝔅) : ‖(1 / 2 : ℂ) • A‖ ≤ ‖A‖ := by
  have hh : ‖(1 / 2 : ℂ)‖ ≤ 1 := by
    norm_num [Complex.norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hh

/-- On either side, the inverse equations cancel the pole adjacent to the complementary part. -/
private theorem line_complement_bounds [NeZero D] (hT : T.IsRegular) (C : ℝ)
    (K : Momentum D) (hK : IsInStrip 1 K)
    (hS : ‖T.line K‖ * height K ≤ C * aspect K) :
    ‖T.line K * lineComplement T‖ ≤ (‖(1 : 𝔅)‖ + C * slashWeight T) * aspect K ^ 2 ∧
    ‖lineComplement T * T.line K‖ ≤ (‖(1 : 𝔅)‖ + C * slashWeight T) * aspect K ^ 2 := by
  let S := T.line K
  let A := aspect K
  let G := slashWeight T
  have hG : 0 ≤ G := slashWeight_nonneg T
  have hA : 1 ≤ A := one_le_aspect K hK.1.le
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hnorm : ‖K‖ ≤ A * height K := by
    dsimp [A, aspect]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hK.1.ne']
    exact le_add_of_nonneg_left hK.1.le
  have hprod : ‖S‖ * ‖T.slash K‖ ≤ C * G * A ^ 2 := calc
    _ ≤ ‖S‖ * (G * ‖K‖) := mul_le_mul_of_nonneg_left (norm_slash_le T K) (norm_nonneg _)
    _ ≤ ‖S‖ * (G * (A * height K)) := by gcongr
    _ = (‖S‖ * height K) * G * A := by ring
    _ ≤ (C * A) * G * A := by
      have hA0 := zero_le_one.trans hA
      gcongr
    _ = _ := by ring
  have hnorm_sum (X : 𝔅) (hX : ‖X‖ ≤ C * G * A ^ 2) :
      ‖(-1 : 𝔅) + X‖ ≤ (‖(1 : 𝔅)‖ + C * G) * A ^ 2 := calc
    _ ≤ ‖(-1 : 𝔅)‖ + ‖X‖ := norm_add_le _ _
    _ ≤ ‖(1 : 𝔅)‖ * A ^ 2 + C * G * A ^ 2 := by
      rw [norm_neg]
      exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) hA2) hX
    _ = _ := (add_mul ..).symm
  have hleft : S * (1 + T.external) = -1 + S * T.slash K := calc
    _ = S * (1 + T.external - T.slash K) + S * T.slash K := by rw [← mul_add, sub_add_cancel]
    _ = _ := by rw [(hT.2.2.1 K hK).1]
  have hright : (1 + T.external) * S = -1 + T.slash K * S := calc
    _ = (1 + T.external - T.slash K) * S + T.slash K * S := by rw [← add_mul, sub_add_cancel]
    _ = _ := by rw [(hT.2.2.1 K hK).2]
  change ‖S * lineComplement T‖ ≤ _ ∧ ‖lineComplement T * S‖ ≤ _
  constructor
  · rw [lineComplement, mul_smul_comm, hleft]
    exact (norm_half_smul_le _).trans (hnorm_sum _ ((norm_mul_le _ _).trans hprod))
  · rw [lineComplement, smul_mul_assoc, hright]
    exact (norm_half_smul_le _).trans
      (hnorm_sum _ ((norm_mul_le _ _).trans (by rw [mul_comm]; exact hprod)))

omit [NormedAlgebra ℂ 𝔅] in
/-- In a product of three factors, a nonnegative weight can be placed on each outer factor. -/
private theorem weighted_product_le (L V R : 𝔅) (d e A B : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hL : ‖L‖ * d ≤ A) (hR : ‖R‖ * e ≤ B) :
    ‖L * V * R‖ * (d * e) ≤ A * B * ‖V‖ := calc
  _ ≤ (‖L‖ * ‖V‖ * ‖R‖) * (d * e) :=
    mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      (mul_nonneg hd he)
  _ = (‖L‖ * d) * (‖R‖ * e) * ‖V‖ := by ring
  _ ≤ _ := by
    have hA : 0 ≤ A := (mul_nonneg (norm_nonneg _) hd).trans hL
    gcongr

/-- A square dominates its base when the base is at least one. -/
private theorem le_square_of_one_le {a : ℝ} (ha : 1 ≤ a) : a ≤ a ^ 2 := by
  rw [pow_two]
  exact le_mul_of_one_le_right (zero_le_one.trans ha) ha

/-- Inserting the two parts of the unit gives the annihilation and one-line estimates. -/
private theorem line_single_bounds (S V : 𝔅) (d A M : ℝ)
    (hd : 0 ≤ d) (hA : 1 ≤ A) (hM : 1 ≤ M) (hh : ‖T.shellProj‖ ≤ M)
    (hS : ‖S‖ * d ≤ M * A)
    (hL : ‖S * lineComplement T‖ ≤ M * A ^ 2)
    (hR : ‖lineComplement T * S‖ ≤ M * A ^ 2) :
    (T.shellProj * V = 0 → ‖S * V‖ ≤ M ^ 2 * A ^ 2 * ‖V‖) ∧
    (V * T.shellProj = 0 → ‖V * S‖ ≤ M ^ 2 * A ^ 2 * ‖V‖) ∧
    ‖S * V * T.shellProj‖ * d ≤ M ^ 2 * A ^ 2 * (‖V‖ * d + ‖T.shellProj * V * T.shellProj‖) ∧
    ‖T.shellProj * V * S‖ * d ≤ M ^ 2 * A ^ 2 * (‖V‖ * d + ‖T.shellProj * V * T.shellProj‖) := by
  let H := T.shellProj
  let Q := lineComplement T
  let P : 𝔅 := (1 / 2 : ℂ) • H
  have huv : P + Q = 1 := half_h_add_complement T
  have hVleft : V = Q * V + (1 / 2 : ℂ) • (H * V) := calc
    V = (P + Q) * V := by rw [huv, one_mul]
    _ = _ := by simp only [add_mul, P, smul_mul_assoc]; abel
  have hVright : V = V * Q + (1 / 2 : ℂ) • (V * H) := calc
    V = V * (P + Q) := by rw [huv, mul_one]
    _ = _ := by simp only [mul_add, P, mul_smul_comm]; abel
  have hM' := le_square_of_one_le hM
  have hA' := le_square_of_one_le hA
  have hMA : M * A ^ 2 ≤ M ^ 2 * A ^ 2 := by gcongr
  have hSA : ‖S‖ * d ≤ M ^ 2 * A ^ 2 := hS.trans
    ((mul_le_mul_of_nonneg_left hA' (zero_le_one.trans hM)).trans hMA)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hV
    have heq : S * V = (S * Q) * V := by
      nth_rewrite 1 [hVleft]
      simp [show H * V = 0 from hV, mul_assoc]
    rw [heq]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hL.trans hMA) (norm_nonneg _))
  · intro hV
    have heq : V * S = V * (Q * S) := by
      nth_rewrite 1 [hVright]
      simp [show V * H = 0 from hV, mul_assoc]
    rw [heq]
    exact (norm_mul_le _ _).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hR.trans hMA) (norm_nonneg V))
  · have heq : S * V * H = (S * Q) * V * H + (1 / 2 : ℂ) • (S * (H * V * H)) := by
      nth_rewrite 1 [hVleft]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    have hmixed := weighted_product_le (S * Q) V H 1 d _ _ zero_le_one hd
      (by simpa only [mul_one] using hL) (mul_le_mul_of_nonneg_right hh hd)
    have hpole : ‖S * (H * V * H)‖ * d ≤ (M ^ 2 * A ^ 2) * ‖H * V * H‖ := calc
      _ ≤ (‖S‖ * ‖H * V * H‖) * d := mul_le_mul_of_nonneg_right (norm_mul_le _ _) hd
      _ = (‖S‖ * d) * ‖H * V * H‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSA (norm_nonneg _)
    change ‖S * V * H‖ * d ≤ _
    rw [heq]
    calc
      _ ≤ (‖(S * Q) * V * H‖ + ‖(1 / 2 : ℂ) • (S * (H * V * H))‖) * d :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) hd
      _ ≤ (M * A ^ 2) * (M * d) * ‖V‖ + (M ^ 2 * A ^ 2) * ‖H * V * H‖ := by
        rw [add_mul]
        refine add_le_add (by simpa only [one_mul] using hmixed) ?_
        exact (mul_le_mul_of_nonneg_right (norm_half_smul_le _) hd).trans hpole
      _ = _ := by change _ = (M ^ 2 * A ^ 2) * (‖V‖ * d + ‖H * V * H‖); ring
  · have heq : H * V * S = H * V * (Q * S) + (1 / 2 : ℂ) • ((H * V * H) * S) := by
      nth_rewrite 1 [hVright]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    have hmixed := weighted_product_le H V (Q * S) d 1 _ _ hd zero_le_one
      (mul_le_mul_of_nonneg_right hh hd) (by simpa only [mul_one] using hR)
    have hpole : ‖(H * V * H) * S‖ * d ≤ (M ^ 2 * A ^ 2) * ‖H * V * H‖ := calc
      _ ≤ (‖H * V * H‖ * ‖S‖) * d := mul_le_mul_of_nonneg_right (norm_mul_le _ _) hd
      _ = (‖S‖ * d) * ‖H * V * H‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSA (norm_nonneg _)
    change ‖H * V * S‖ * d ≤ _
    rw [heq]
    calc
      _ ≤ (‖H * V * (Q * S)‖ + ‖(1 / 2 : ℂ) • ((H * V * H) * S)‖) * d :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) hd
      _ ≤ (M * d) * (M * A ^ 2) * ‖V‖ + (M ^ 2 * A ^ 2) * ‖H * V * H‖ := by
        rw [add_mul]
        refine add_le_add (by simpa only [mul_one] using hmixed) ?_
        exact (mul_le_mul_of_nonneg_right (norm_half_smul_le _) hd).trans hpole
      _ = _ := by change _ = (M ^ 2 * A ^ 2) * (‖V‖ * d + ‖H * V * H‖); ring

/-- The decomposition leaves two mixed terms and a term with both factors of `h`. -/
private theorem line_double_decomp (L V R : 𝔅) :
    L * V * R = (L * lineComplement T) * V * R +
      (1 / 2 : ℂ) • (L * (T.shellProj * V) * (lineComplement T * R)) +
      (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (L * (T.shellProj * V * T.shellProj) * R)) := by
  let Q := lineComplement T
  let P : 𝔅 := (1 / 2 : ℂ) • T.shellProj
  have huv : P + Q = 1 := half_h_add_complement T
  calc
    _ = (L * (P + Q)) * V * R := by rw [huv, mul_one]
    _ = (L * Q) * V * R + (L * P) * V * R := by noncomm_ring
    _ = (L * Q) * V * R + (L * P) * V * ((P + Q) * R) := by
      rw [huv, one_mul]
    _ = _ := by
      simp only [P, Q, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
      abel

/-- Between two lines, every term except the doubly projected one gains a height. -/
private theorem line_double_bound (L V R : 𝔅) (d e A B M : ℝ)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hh : ‖T.shellProj‖ ≤ M)
    (hL : ‖L‖ * d ≤ M * A) (hR : ‖R‖ * e ≤ M * B)
    (hLQ : ‖L * lineComplement T‖ ≤ M * A ^ 2)
    (hQR : ‖lineComplement T * R‖ ≤ M * B ^ 2) :
    ‖L * V * R‖ * (d * e) ≤
      M ^ 3 * (A * B) ^ 2 * (‖V‖ * (d + e) + ‖T.shellProj * V * T.shellProj‖) := by
  let H := T.shellProj
  let Q := lineComplement T
  let c := M ^ 3 * (A * B) ^ 2
  have hM0 := zero_le_one.trans hM
  have hM' : M ^ 2 ≤ M ^ 3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) hM
  have hL' := hL.trans (mul_le_mul_of_nonneg_left (le_square_of_one_le hA) hM0)
  have hR' := hR.trans (mul_le_mul_of_nonneg_left (le_square_of_one_le hB) hM0)
  have hc : (M * A ^ 2) * (M * B ^ 2) ≤ c := by
    dsimp [c]
    rw [show (M * A ^ 2) * (M * B ^ 2) = M ^ 2 * (A * B) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hM' (sq_nonneg _)
  have hleft : ‖L * Q * V * R‖ * (d * e) ≤ c * (‖V‖ * d) := calc
    _ ≤ ((M * A ^ 2) * d) * (M * B ^ 2) * ‖V‖ :=
      weighted_product_le _ _ _ _ _ _ _ hd he (mul_le_mul_of_nonneg_right hLQ hd) hR'
    _ = ((M * A ^ 2) * (M * B ^ 2)) * (‖V‖ * d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg _) hd)
  have hright : ‖L * (H * V) * (Q * R)‖ * (d * e) ≤ c * (‖V‖ * e) := calc
    _ ≤ (M * A ^ 2) * ((M * B ^ 2) * e) * ‖H * V‖ :=
      weighted_product_le _ _ _ _ _ _ _ hd he hL' (mul_le_mul_of_nonneg_right hQR he)
    _ ≤ (M * A ^ 2) * ((M * B ^ 2) * e) * (M * ‖V‖) := by
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    _ = _ := by dsimp [c]; ring
  have hboth : ‖L * (H * V * H) * R‖ * (d * e) ≤ c * ‖H * V * H‖ :=
    (weighted_product_le _ _ _ _ _ _ _ hd he hL' hR').trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hde := mul_nonneg hd he
  change _ ≤ c * (‖V‖ * (d + e) + ‖H * V * H‖)
  rw [line_double_decomp T]
  calc
    _ ≤ (‖L * Q * V * R‖ + ‖(1 / 2 : ℂ) • (L * (H * V) * (Q * R))‖ +
        ‖(1 / 2 : ℂ) • ((1 / 2 : ℂ) • (L * (H * V * H) * R))‖) * (d * e) :=
      mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) hde
    _ ≤ c * (‖V‖ * d) + c * (‖V‖ * e) + c * ‖H * V * H‖ := by
      simp only [add_mul]
      exact add_le_add
        (add_le_add hleft ((mul_le_mul_of_nonneg_right (norm_half_smul_le _) hde).trans hright))
        ((mul_le_mul_of_nonneg_right
          ((norm_half_smul_le _).trans (norm_half_smul_le _)) hde).trans hboth)
    _ = _ := by ring

end Lines

section

variable {D : ℕ} [NeZero D] {𝔅 : Type} [NormedRing 𝔅] [NormedAlgebra ℂ 𝔅]

/-- **Lines**: the resolvent identity; next to `1 + external` a line has no pole; between two lines
only the part between two projectors keeps both poles. -/
theorem LineAlgebra.line_bounds (T : LineAlgebra D 𝔅) (hT : T.IsRegular) :
    ContinuousOn T.line {K | IsInStrip 1 K} ∧
    (∀ K K', IsInStrip 1 K → IsInStrip 1 K' →
      T.line K - T.line K' = T.line K * T.slash (K' - K) * T.line K') ∧
    ∃ C : ℝ, 0 < C ∧ ∀ K, IsInStrip 1 K → ∀ V : 𝔅,
      ‖T.line K‖ * height K ≤ C * aspect K ∧
      (T.shellProj * V = 0 → ‖T.line K * V‖ ≤ C * aspect K ^ 2 * ‖V‖) ∧
      (V * T.shellProj = 0 → ‖V * T.line K‖ ≤ C * aspect K ^ 2 * ‖V‖) ∧
      ‖T.line K * V * T.shellProj‖ * height K ≤
        C * aspect K ^ 2 * (‖V‖ * height K + ‖T.shellProj * V * T.shellProj‖) ∧
      ‖T.shellProj * V * T.line K‖ * height K ≤
        C * aspect K ^ 2 * (‖V‖ * height K + ‖T.shellProj * V * T.shellProj‖) ∧
      ∀ K₁, IsInStrip 1 K₁ → ‖T.line K₁ * V * T.line K‖ * (height K₁ * height K) ≤
        C * (aspect K₁ * aspect K) ^ 2 *
          (‖V‖ * (height K₁ + height K) + ‖T.shellProj * V * T.shellProj‖) := by
  obtain ⟨C₀, hC₀⟩ := hT.2.2.2
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 := zero_le_one.trans hC
  have hbase (K : Momentum D) (hK : IsInStrip 1 K) : ‖T.line K‖ * height K ≤ C * aspect K :=
    (hC₀ K hK).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans (one_le_aspect K hK.1.le)))
  let M := 1 + C + ‖T.shellProj‖ + (‖(1 : 𝔅)‖ + C * slashWeight T)
  have hG := slashWeight_nonneg T
  have hCN : 0 ≤ ‖(1 : 𝔅)‖ + C * slashWeight T := by positivity
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hC, hCN, norm_nonneg T.shellProj]
  have hCM : C ≤ M := by dsimp [M]; linarith only [hCN, norm_nonneg T.shellProj]
  have hh : ‖T.shellProj‖ ≤ M := by dsimp [M]; linarith only [hC, hCN]
  have hsmall : ‖(1 : 𝔅)‖ + C * slashWeight T ≤ M := by
    dsimp [M]; linarith only [hC, norm_nonneg T.shellProj]
  have hline (K : Momentum D) (hK : IsInStrip 1 K) :
      ‖T.line K‖ * height K ≤ M * aspect K ∧
      ‖T.line K * lineComplement T‖ ≤ M * aspect K ^ 2 ∧
      ‖lineComplement T * T.line K‖ ≤ M * aspect K ^ 2 := by
    obtain ⟨hL, hR⟩ := line_complement_bounds T hT C K hK (hbase K hK)
    exact ⟨(hbase K hK).trans (mul_le_mul_of_nonneg_right hCM
      (zero_le_one.trans (one_le_aspect K hK.1.le))),
      hL.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)),
      hR.trans (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))⟩
  have hM2 := le_square_of_one_le hM
  have hM3 : M ^ 2 ≤ M ^ 3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) hM
  refine ⟨line_continuousOn T hT C hbase, line_resolvent T hT,
    M ^ 3, pow_pos (zero_lt_one.trans_le hM) _, ?_⟩
  intro K hK V
  obtain ⟨hS, hL, hR⟩ := hline K hK
  have hA := one_le_aspect K hK.1.le
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    line_single_bounds T (T.line K) V (height K) (aspect K) M hK.1.le hA hM hh hS hL hR
  have hC' : M ^ 2 * aspect K ^ 2 ≤ M ^ 3 * aspect K ^ 2 :=
    mul_le_mul_of_nonneg_right hM3 (sq_nonneg _)
  have ht' : 0 ≤ height K := hK.1.le
  refine ⟨hS.trans (mul_le_mul_of_nonneg_right (hM2.trans hM3) (zero_le_one.trans hA)),
    fun hV => (h₁ hV).trans (mul_le_mul_of_nonneg_right hC' (norm_nonneg _)),
    fun hV => (h₂ hV).trans (mul_le_mul_of_nonneg_right hC' (norm_nonneg _)),
    h₃.trans (mul_le_mul_of_nonneg_right hC' (by positivity)),
    h₄.trans (mul_le_mul_of_nonneg_right hC' (by positivity)), ?_⟩
  intro K₁ hK₁
  obtain ⟨hS₁, hL₁, _⟩ := hline K₁ hK₁
  exact line_double_bound T (T.line K₁) V (T.line K) (height K₁) (height K) (aspect K₁) (aspect K) M
    hK₁.1.le hK.1.le (one_le_aspect K₁ hK₁.1.le) hA hM hh hS₁ hS hL₁ hR

end

end

end

end QED.FourLoop.GroupV.SoftLimit
