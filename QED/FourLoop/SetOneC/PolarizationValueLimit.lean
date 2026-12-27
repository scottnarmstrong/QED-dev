/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueDressed

/-!
# The limit of the dressed polarization from the Ward identity

`WardStatement` enters the theorems here as a hypothesis: the part of the inner photon with both
ends contracted with its momentum has integral zero after the sum over the three positions of the
external photon. It is proved as `wardStatement` in
`QED.FourLoop.SetOneC.PolarizationValueFinal`.

With it the nine graphs of the dressed polarization converge to the functional of the two-loop
graphs, evaluated at the inner photon with one renormalized bubble (`limit_of_ward`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Complex QED.WickModel QED.OrderNine QED.Graded
open QED.ChainProof.SetALinkV QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine.Campaign.Source
open QED.PowerCounting.Polarization (photonV Env Word)
open QED.PowerCounting.Polarization.Book
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel.Photon (vp scale alpha)
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density weight_int integrate)
open QED.ChainPilot.Same.Folded (mass)
open scoped Real

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

/-- The scalar factor of the renormalized bubble. -/
local notation "bubble" => QED.ChainPilot.Marked.Coil.Panel.Photon.scalar

variable {X : Params} {D : Ct} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-! ### The Ward identity -/

/-- The main electron loop with both ends of the inner photon contracted with its momentum. -/
def longSum (X : Params) (k : Fin 4 → ℝ) (μ ν : Fin 4) (x : Loops 2) : ℂ :=
  ∑ j, ∑ α, ∑ β, lowered (bend 0 (x 1)) α * lowered (bend 0 (x 1)) β *
      mainLoop j X k ![μ, ν] α β (x 0) (x 1)

/-- **The Ward identity after integration**, for every even scalar function `h` of the photon
momentum. This is proved as `wardStatement`. -/
def WardStatement : Prop :=
  ∀ X : Params, Physical X → ∀ k : Fin 4 → ℝ, |k 0| < X.m → ∀ (μ ν : Fin 4) (h : Vec → ℂ),
    (∀ q, h (-q) = h q) → Integrable (fun x : Loops 2 => h (x 1) * longSum X k μ ν x) →
      ∫ x : Loops 2, h (x 1) * longSum X k μ ν x = 0

/-! ### The photon with one bubble -/

/-- The squared photon momentum on the contour in units of `m²`. -/
def argAt (X : Params) (q : Vec) : ℂ :=
  dotC (bend 0 q) (bend 0 q) / ((X.m ^ 2 : ℝ) : ℂ)

theorem scale_eq (X : Params) (q : Vec) : scale X (bend 0 q) = argAt X q := by
  rw [scale, argAt]
  push_cast
  rfl

theorem scale_region (hm : 0 < X.m) (q : Vec) :
    argAt X q ∈ QFT.Fold.Extension.region := by
  rw [← scale_eq, bend_eq]
  refine QED.ChainPilot.Marked.Coil.Panel.Photon.valid hm ?_ _
  change |QED.ChainPilot.Marked.Coil.Tube.transverse _| < X.m / 2
  have : QED.ChainPilot.Marked.Coil.Tube.transverse (zeta * (q 0 : ℂ) + ((0 : Vec) 0 : ℂ)) = 0 := by
    simp [QED.ChainPilot.Marked.Coil.Tube.transverse, zeta]
  rw [this, abs_zero]
  exact half_pos hm

/-- The bubble as a superposition of massive propagators. -/
theorem scalar_eq (h : Regulated X) (q : Vec) :
    Integrable (fun v => (density X v : ℂ) * (argAt X q / (argAt X q + (mass v : ℂ))))
        QFT.Corner.μ ∧
      ∫ v, (density X v : ℂ) * (argAt X q / (argAt X q + (mass v : ℂ))) ∂QFT.Corner.μ =
        bubble X (bend 0 q) := by
  obtain ⟨hi, he⟩ := integrate h (scale_region h.hm q)
  have hc : QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct.part X (argAt X q) =ᵐ[QFT.Corner.μ]
      fun v => (density X v : ℂ) * (argAt X q / (argAt X q + (mass v : ℂ))) := by
    filter_upwards [QFT.Corner.inside] with v hv
    have h1 : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv.1.ne'
    have h4 : (v : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 h1
    have hs := QFT.Fold.Extension.safe (scale_region h.hm q) hv
    have hs' : argAt X q + 4 / (v : ℂ) ^ 4 ≠ 0 := by
      intro h0
      apply hs
      have := congrArg (· * (v : ℂ) ^ 4) h0
      simpa [add_mul, div_mul_cancel₀ _ h4] using this
    rw [QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct.part, density, mass,
      QFT.Fold.Extension.frac]
    push_cast
    have e : argAt X q + 4 / (v : ℂ) ^ 4 = (argAt X q * (v : ℂ) ^ 4 + 4) / (v : ℂ) ^ 4 := by
      field_simp
    rw [e, div_div_eq_mul_div]
    field_simp
  refine ⟨hi.congr hc, (integral_congr_ae hc).symm.trans ?_⟩
  rw [he, QED.ChainPilot.Marked.Coil.Panel.Photon.scalar, scale_eq]

/-- The scalar factor of the inner photon with one bubble. -/
def dressing (X : Params) (q : Vec) : ℂ :=
  pairFactor X X.mγ X.Λ (argAt X q) ^ 2 * bubble X (bend 0 q)

theorem dressing_even (X : Params) (q : Vec) : dressing X (-q) = dressing X q := by
  have h : argAt X (-q) = argAt X q := by
    rw [argAt, bend_neg, QED.ChainPilot.Marked.Coil.Panel.Photon.dot_neg]
    rfl
  rw [dressing, dressing, h, QED.ChainPilot.Marked.Coil.Panel.Photon.scalar,
    QED.ChainPilot.Marked.Coil.Panel.Photon.scalar, scale_eq, scale_eq, h]

theorem pairPhoton_eq (h : Regulated X) (x : Loops 2) (T : ℝ) :
    pairPhoton X (photonArg X x) T = pairFactor X X.mγ X.Λ (photonArg X x) ^ 2 *
      photonArg X x * (photonArg X x / (photonArg X x + (T : ℂ))) := by
  have hm2 := pow_pos h.hm 2
  have hn (u : ℝ) (hu : 0 < u) : photonArg X x + (u : ℂ) ≠ 0 := fun h0 => by
    have := photonSize_low h.hm x u hu.le
    rw [h0, norm_zero, mul_zero] at this
    linarith [photonSize_nonneg (X := X) x]
  have ha := hn _ (div_pos (pow_pos h.hγ 2) hm2)
  have hb := hn _ (div_pos (pow_pos h.hΛ 2) hm2)
  have e : ((X.Λ ^ 2 / X.m ^ 2 : ℝ) : ℂ) / (photonArg X x + ((X.Λ ^ 2 / X.m ^ 2 : ℝ) : ℂ)) -
      ((X.mγ ^ 2 / X.m ^ 2 : ℝ) : ℂ) / (photonArg X x + ((X.mγ ^ 2 / X.m ^ 2 : ℝ) : ℂ)) =
      photonArg X x * pairFactor X X.mγ X.Λ (photonArg X x) := by
    rw [pairFactor]
    generalize ((X.Λ ^ 2 / X.m ^ 2 : ℝ) : ℂ) = b at *
    generalize ((X.mγ ^ 2 / X.m ^ 2 : ℝ) : ℂ) = a at *
    field_simp
    ring
  have e' : pairPhoton X (photonArg X x) T =
      (((X.Λ ^ 2 / X.m ^ 2 : ℝ) : ℂ) / (photonArg X x + ((X.Λ ^ 2 / X.m ^ 2 : ℝ) : ℂ)) -
      ((X.mγ ^ 2 / X.m ^ 2 : ℝ) : ℂ) / (photonArg X x + ((X.mγ ^ 2 / X.m ^ 2 : ℝ) : ℂ))) ^ 2 /
        (photonArg X x + (T : ℂ)) := rfl
  rw [e', e]
  ring

/-- The two integrations over the pair mass and over the loop momenta commute. -/
theorem main_part (h : Regulated X) (hk : |k 0| < X.m) :
    Integrable (fun x : Loops 2 =>
        loopWeight X k μ ν x * (photonArg X x * dressing X (x 1))) ∧
      ∫ v, (density X v : ℂ) *
          (∫ x, loopWeight X k μ ν x * pairPhoton X (photonArg X x) (mass v)) ∂QFT.Corner.μ =
        ∫ x : Loops 2, loopWeight X k μ ν x * (photonArg X x * dressing X (x 1)) := by
  have hw := loop_weighs (μ := μ) (ν := ν) h hk
  obtain ⟨B, hB⟩ := hw.pair_bound h
  have hmass : Measurable mass := measurable_const.div (measurable_id.pow_const 4)
  have hd := (weight_int h).aestronglyMeasurable.aemeasurable.complex_ofReal
  have hz := (photonArg_continuous X).measurable
  let F : ℝ × Loops 2 → ℂ := fun p =>
    (density X p.1 : ℂ) * (loopWeight X k μ ν p.2 * pairPhoton X (photonArg X p.2) (mass p.1))
  have hi : Integrable F (QFT.Corner.μ.prod volume) := by
    refine ((weight_int h).norm.mul_prod (hw.int.const_mul B)).mono' ?_ ?_
    · have h1 : AEMeasurable (fun p : ℝ × Loops 2 => (density X p.1 : ℂ))
          (QFT.Corner.μ.prod volume) := hd.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
      have h2 : AEMeasurable (fun p : ℝ × Loops 2 => loopWeight X k μ ν p.2)
          (QFT.Corner.μ.prod volume) := hw.weight.aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd
      have h3 : Measurable fun p : ℝ × Loops 2 => pairPhoton X (photonArg X p.2) (mass p.1) := by
        unfold pairPhoton
        have a1 : Measurable fun p : ℝ × Loops 2 => photonArg X p.2 := hz.comp measurable_snd
        have a2 : Measurable fun p : ℝ × Loops 2 => ((mass p.1 : ℝ) : ℂ) :=
          Complex.measurable_ofReal.comp (hmass.comp measurable_fst)
        exact (((measurable_const.div (a1.add_const _)).sub
          (measurable_const.div (a1.add_const _))).pow_const 2).div (a1.add a2)
      exact (h1.mul (h2.mul h3.aemeasurable)).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae QFT.Corner.inside] with p hp
      have h4 := QED.ChainPilot.Same.Folded.supported hp
      rw [norm_mul, norm_real]
      exact mul_le_mul_of_nonneg_left (hB _ (by linarith) p.2) (norm_nonneg _)
  have hx (x : Loops 2) : ∫ v, F (v, x) ∂QFT.Corner.μ =
      loopWeight X k μ ν x * (photonArg X x * dressing X (x 1)) := by
    have e : (fun v => F (v, x)) = fun v =>
        (loopWeight X k μ ν x * (pairFactor X X.mγ X.Λ (photonArg X x) ^ 2 * photonArg X x)) *
          ((density X v : ℂ) * (argAt X (x 1) / (argAt X (x 1) + (mass v : ℂ)))) := by
      funext v
      change (density X v : ℂ) * (loopWeight X k μ ν x * pairPhoton X (photonArg X x) (mass v)) = _
      rw [pairPhoton_eq h]
      change _ = (loopWeight X k μ ν x * (pairFactor X X.mγ X.Λ (photonArg X x) ^ 2 *
        photonArg X x)) * ((density X v : ℂ) * (photonArg X x / (photonArg X x + (mass v : ℂ))))
      ring
    rw [e, integral_const_mul, (scalar_eq h (x 1)).2, dressing]
    change _ = loopWeight X k μ ν x * (photonArg X x *
      (pairFactor X X.mγ X.Λ (photonArg X x) ^ 2 * bubble X (bend 0 (x 1))))
    ring
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall hx), ?_⟩
  calc _ = ∫ v, (∫ x : Loops 2, F (v, x)) ∂QFT.Corner.μ :=
        integral_congr_ae (Eventually.of_forall fun v => (integral_const_mul _ _).symm)
    _ = ∫ x : Loops 2, (∫ v, F (v, x) ∂QFT.Corner.μ) := integral_integral_swap hi
    _ = _ := integral_congr_ae (Eventually.of_forall hx)

/-! ### The contraction of the indices -/

/-- The renormalized bubble on the inner photon: a multiple of the metric and a longitudinal
part. -/
theorem joined_split (hm : 0 < X.m) (x : Loops 2) :
    ∑ j, joined X k ![μ, ν] j (fun α β => vp X (bend 0 (x 1)) (α, β)) (x 0) (x 1) =
      -((I * alpha X * ((X.m ^ 2 : ℝ) : ℂ)⁻¹) * (photonArg X x * dressing X (x 1)) *
          loopSum X k μ ν x -
        (I * alpha X * ((X.m ^ 2 : ℝ) : ℂ)⁻¹ ^ 2) * dressing X (x 1) * longSum X k μ ν x) := by
  have hm2 : ((X.m ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (pow_pos hm 2).ne'
  have hQ : dotC (bend 0 (x 1)) (bend 0 (x 1)) = ((X.m ^ 2 : ℝ) : ℂ) * photonArg X x := by
    rw [photonArg, mul_div_cancel₀ _ hm2]
  have key (c : ℝ) : (denC c 0 (bend 0 (x 1)))⁻¹ =
      (((X.m ^ 2 : ℝ) : ℂ))⁻¹ * (photonArg X x + ((c ^ 2 / X.m ^ 2 : ℝ) : ℂ))⁻¹ := by
    rw [← mul_inv, denC, hQ, mul_add, ← ofReal_mul (X.m ^ 2), mul_div_cancel₀ _ (pow_pos hm 2).ne']
    push_cast
    ring
  have hf : photonFactor X (x 1) = ((X.m ^ 2 : ℝ) : ℂ)⁻¹ ^ 2 * dressing X (x 1) := by
    change _ = _ * (pairFactor X X.mγ X.Λ (photonArg X x) ^ 2 * bubble X (bend 0 (x 1)))
    rw [photonFactor, key, key, pairFactor]
    ring
  have hc : ((X.m ^ 2 : ℝ) : ℂ)⁻¹ ^ 2 * ((X.m ^ 2 : ℝ) : ℂ) = ((X.m ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [pow_two, mul_assoc, inv_mul_cancel₀ hm2, mul_one]
  simp only [joined, photon_contract, loopSum, longSum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => ?_
  rw [hf, hQ]
  linear_combination (-(I * alpha X * dressing X (x 1) * photonArg X x *
    (Minkowski.metric α β : ℂ) * mainLoop j X k ![μ, ν] α β (x 0) (x 1))) * hc

/-! ### The limit -/

/-- **The limit of the nine dressed graphs** from the Ward identity. -/
theorem limit_of_ward (h6 : WardStatement) : DressedLimitStatement := by
  intro X D hX hD k _ hk μ ν
  have h := hX.toRegulated
  obtain ⟨ht, hl⟩ := dressed_inner hX hD hk μ ν
  obtain ⟨mi, me⟩ := main_part (μ := μ) (ν := ν) h hk
  let g : Vec → ℂ := fun q => ((1 / I) * loopConst 2 *
    (I * alpha X * ((X.m ^ 2 : ℝ) : ℂ)⁻¹ ^ 2)) * dressing X q
  have hg (q : Vec) : g (-q) = g q := by simp only [g, dressing_even]
  have e (x : Loops 2) : dressedSum X k μ ν x =
      I * alpha X * (loopWeight X k μ ν x * (photonArg X x * dressing X (x 1))) -
        g (x 1) * longSum X k μ ν x := by
    rw [dressedSum_eq, joined_split h.hm, loopWeight, loopUnit]
    change _ = _ - ((1 / I) * loopConst 2 * (I * alpha X * ((X.m ^ 2 : ℝ) : ℂ)⁻¹ ^ 2) *
      dressing X (x 1)) * _
    rw [loopConst]
    ring
  have mi' := mi.const_mul (I * alpha X)
  have hw : Integrable fun x : Loops 2 => g (x 1) * longSum X k μ ν x := by
    refine (mi'.sub ht).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, e]
    ring
  have h0 := h6 X hX k hk μ ν g hg hw
  refine hl.trans_eq (congrArg 𝓝 ?_)
  simp only [e]
  refine (integral_sub mi' hw).trans ?_
  rw [h0, sub_zero, integral_const_mul, me]
  rfl

/-- **The value of the dressed polarization** from the Ward identity. -/
theorem polarizationValue_of_ward (h6 : WardStatement) : PolarizationValueStatement :=
  polarizationValue_of_limit (limit_of_ward h6)

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
