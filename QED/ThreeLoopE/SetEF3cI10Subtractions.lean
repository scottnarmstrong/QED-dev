/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI10Def
import QED.ThreeLoopE.SetEF3cI10Analytic
import QED.ThreeLoopE.SetEMastersI10K2Factor
import QED.ThreeLoopE.SetEMastersI10KabAn
import QED.ThreeLoopD.SetDMastersI9Strip
import QED.DimReg.BetaPrimeNested

/-!
# The subtracted representation of I₁₀ equals the Feynman integral

For `0 < re ε`, `‖ε‖ < 1/40` every term of the subtraction in
`QED/ThreeLoopE/SetEMastersI10Def.lean` is absolutely integrable, and `i10T ε = i10Feyn ε`.
-/

public section

open Complex MeasureTheory Set Filter Topology QED.DimReg QED.ThreeLoopD

namespace QED.ThreeLoopE

private abbrev J : Set ℝ := Ioo 0 1
private abbrev cube : Set (ℝ × ℝ × ℝ) := J ×ˢ (J ×ˢ J)

private theorem measurableSet_cube : MeasurableSet cube :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

/-- `f` is integrable on `s` with integral `v`. -/
private def HasI {α : Type*} [MeasureSpace α] (s : Set α) (f : α → ℂ) (v : ℂ) : Prop :=
  IntegrableOn f s ∧ ∫ x in s, f x = v

namespace HasI

variable {α : Type*} [MeasureSpace α] {s : Set α} {f g : α → ℂ} {v w : ℂ}

private theorem congr (h : HasI s f v) (hs : MeasurableSet s) (e : ∀ x ∈ s, f x = g x)
    (hv : v = w) : HasI s g w :=
  ⟨h.1.congr_fun e hs, by rw [← setIntegral_congr_fun hs e, h.2, hv]⟩

private theorem add (h : HasI s f v) (h' : HasI s g w) :
    HasI s (fun x => f x + g x) (v + w) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩

private theorem sub (h : HasI s f v) (h' : HasI s g w) :
    HasI s (fun x => f x - g x) (v - w) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1, h.2, h'.2]⟩

private theorem const_mul (h : HasI s f v) (c : ℂ) : HasI s (fun x => c * f x) (c * v) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

end HasI

private theorem hasI_prod2 {f g : ℝ → ℂ} {v w : ℂ} (hf : HasI J f v) (hg : HasI J g w) :
    HasI (J ×ˢ J) (fun q : ℝ × ℝ => f q.1 * g q.2) (v * w) := by
  constructor
  · rw [IntegrableOn, volume_restrict_prod2]
    exact Integrable.mul_prod hf.1 hg.1
  · rw [volume_restrict_prod2, integral_prod_mul, hf.2, hg.2]

private theorem hasI_prod3 {f g h : ℝ → ℂ} {u v w : ℂ} (hf : HasI J f u) (hg : HasI J g v)
    (hh : HasI J h w) :
    HasI cube (fun q : ℝ × ℝ × ℝ => f q.1 * (g q.2.1 * h q.2.2)) (u * (v * w)) := by
  constructor
  · rw [IntegrableOn, volume_restrict_prod3]
    exact Integrable.mul_prod hf.1 (Integrable.mul_prod hg.1 hh.1)
  · exact (i9_integral_cube_mul f g h).trans (by rw [hf.2, hg.2, hh.2])

/-! ### One-variable integrals -/

private theorem hasI_beta {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    HasI J (fun t : ℝ => (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (b - 1)) (i9Beta a b) :=
  ⟨i9_integrableOn_beta ha hb, i9_integral_beta ha hb⟩

private theorem hasI_cpow {a : ℂ} (ha : 0 < a.re) :
    HasI J (fun t : ℝ => (t : ℂ) ^ (a - 1)) (1 / a) :=
  ⟨i9_integrableOn_cpow ha, i9_integral_cpow ha⟩

private theorem hasI_one : HasI J (fun _ => 1) 1 := by
  simpa using hasI_cpow (a := 1) (by simp)

private theorem cpow_step {t : ℝ} (ht : 0 < t) (c : ℂ) : (t : ℂ) ^ c = t * (t : ℂ) ^ (c - 1) := by
  rw [cpow_sub _ _ (ofReal_ne_zero.mpr ht.ne'), cpow_one,
    mul_div_cancel₀ _ (ofReal_ne_zero.mpr ht.ne')]

section Small

variable {ε : ℂ} (h0 : 0 < ε.re) (hε : ‖ε‖ < 1 / 40)

include hε in
private theorem small_re : ε.re < 1 / 40 :=
  (le_abs_self _).trans_lt ((abs_re_le_norm ε).trans_lt hε)

include hε in
private theorem re_one_sub : 0 < (1 - ε).re := by
  have := small_re hε
  rw [sub_re, one_re]
  linarith

include h0 in
private theorem re_one_add : 0 < (1 + ε).re := by
  rw [add_re, one_re]
  linarith

include h0 in
private theorem re_two_mul : 0 < (2 * ε).re := by
  simpa using h0

include h0 in
private theorem hasI_W0 : HasI J (fun z => i10W ε z * (1 - (z : ℂ))) (i9Beta ε (1 + ε)) := by
  refine (hasI_beta h0 (re_one_add h0)).congr measurableSet_Ioo (fun z hz => ?_) rfl
  rw [i10W, i9_cpow_c hz, add_sub_cancel_left, cpow_step (sub_pos.mpr hz.2) ε]
  push_cast
  ring

include h0 in
private theorem hasI_W1 : HasI J (fun z => i10W ε z * (z : ℂ)) (i9Beta (1 + ε) ε) := by
  refine (hasI_beta (re_one_add h0) h0).congr measurableSet_Ioo (fun z hz => ?_) rfl
  rw [i10W, i9_cpow_c hz, add_sub_cancel_left, cpow_step hz.1 ε]
  ring

include h0 in
private theorem hasI_W2 :
    HasI J (fun z => i10W ε z * (1 - (z : ℂ)) * (z : ℂ) ^ ε) (i9Beta (2 * ε) (1 + ε)) := by
  refine (hasI_beta (re_two_mul h0) (re_one_add h0)).congr measurableSet_Ioo (fun z hz => ?_) rfl
  rw [i10W, i9_cpow_c hz, add_sub_cancel_left, cpow_step (sub_pos.mpr hz.2) ε,
    show 2 * ε - 1 = (ε - 1) + ε by ring, cpow_add _ _ (ofReal_ne_zero.mpr hz.1.ne')]
  push_cast
  ring

include hε in
private theorem hasI_A : HasI J (i10A ε) (1 / (1 - ε)) := by
  have h1 := re_one_sub hε
  refine (hasI_beta (a := 1) (by simp) h1).congr measurableSet_Ioo (fun x _ => ?_) ?_
  · rw [sub_self, cpow_zero, one_mul, i10A, show 1 - ε - 1 = -ε by ring]
  · have hn : 1 - ε ≠ 0 := fun h => by simp [h] at h1
    rw [i9Beta, Gamma_one, one_mul, show 1 + (1 - ε) = (1 - ε) + 1 by ring, Gamma_add_one _ hn]
    field_simp [Gamma_ne_zero_of_re_pos h1]

include hε in
private theorem hasI_a0 : HasI J (fun x => i10A ε x - 1) (1 / (1 - ε) - 1) :=
  (hasI_A hε).sub hasI_one

include h0 hε in
private theorem hasI_a1 : HasI J (fun x => (i10A ε x - 1) * (x : ℂ) ^ ε)
    (Gamma (1 + ε) * Gamma (1 - ε) - 1 / (1 + ε)) := by
  refine ((hasI_beta (re_one_add h0) (re_one_sub hε)).sub (hasI_cpow (re_one_add h0))).congr
    measurableSet_Ioo (fun x _ => ?_) ?_
  · rw [i10A, add_sub_cancel_left, show 1 - ε - 1 = -ε by ring]
    ring
  · rw [i9Beta, show 1 + ε + (1 - ε) = 1 + 1 by ring, Gamma_add_one _ one_ne_zero, Gamma_one]
    ring

include h0 hε in
private theorem hasI_a2 : HasI J (fun x => (i10A ε x - 1) * (x : ℂ) ^ (ε - 1))
    (Gamma ε * Gamma (1 - ε) - 1 / ε) := by
  refine ((hasI_beta h0 (re_one_sub hε)).sub (hasI_cpow h0)).congr
    measurableSet_Ioo (fun x _ => ?_) ?_
  · rw [i10A, show 1 - ε - 1 = -ε by ring]
    ring
  · rw [i9Beta, add_sub_cancel, Gamma_one, div_one]

/-! ### Reassociation of iterated integrals -/

private theorem mp_assoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
    ((volume.restrict (J ×ˢ J)).prod (volume.restrict J)) (volume.restrict cube) := by
  rw [volume_restrict_prod3, volume_restrict_prod2]
  exact ⟨MeasurableEquiv.measurable _, Measure.prodAssoc_prod⟩

private theorem cube_fubini {F : ℝ × ℝ × ℝ → ℂ} (hF : IntegrableOn F cube) :
    HasI (J ×ˢ J) (fun p : ℝ × ℝ => ∫ x in J, F (p.1, p.2, x)) (∫ q in cube, F q) := by
  have h : Integrable (fun p : (ℝ × ℝ) × ℝ => F (p.1.1, p.1.2, p.2))
      ((volume.restrict (J ×ˢ J)).prod (volume.restrict J)) :=
    (mp_assoc.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  refine ⟨h.integral_prod_left, ?_⟩
  rw [← integral_prod _ h]
  exact mp_assoc.integral_comp' F

private noncomputable def assoc4 : (ℝ × ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ × ℝ :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc)

private theorem mp_assoc4 : MeasurePreserving assoc4
    ((volume.restrict cube).prod (volume.restrict J)) (volume.restrict i10FeynCube) := by
  rw [volume_restrict_i10FeynCube, volume_restrict_prod3]
  have h₁ : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × (ℝ × ℝ)) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) × ℝ)
      (((volume.restrict J).prod ((volume.restrict J).prod (volume.restrict J))).prod
        (volume.restrict J)) ((volume.restrict J).prod
          (((volume.restrict J).prod (volume.restrict J)).prod (volume.restrict J))) :=
    ⟨MeasurableEquiv.measurable _, Measure.prodAssoc_prod⟩
  have h₂ : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      (((volume.restrict J).prod (volume.restrict J)).prod (volume.restrict J))
        ((volume.restrict J).prod ((volume.restrict J).prod (volume.restrict J))) :=
    ⟨MeasurableEquiv.measurable _, Measure.prodAssoc_prod⟩
  exact ((MeasurePreserving.id (volume.restrict J)).prod h₂).comp h₁

private theorem feyn_fubini {F : ℝ × ℝ × ℝ × ℝ → ℂ} (hF : IntegrableOn F i10FeynCube) :
    HasI cube (fun q : ℝ × ℝ × ℝ => ∫ u in J, F (q.1, q.2.1, q.2.2, u))
      (∫ q in i10FeynCube, F q) := by
  have h : Integrable (fun p : (ℝ × ℝ × ℝ) × ℝ => F (p.1.1, p.1.2.1, p.1.2.2, p.2))
      ((volume.restrict cube).prod (volume.restrict J)) :=
    (mp_assoc4.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  refine ⟨h.integral_prod_left, ?_⟩
  rw [← integral_prod _ h]
  exact mp_assoc4.integral_comp' F

private noncomputable def flip3 : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.subLeft (1 : ℝ)).prodCongr MeasurableEquiv.prodComm

private theorem mp_flip3 : MeasurePreserving flip3 volume volume :=
  (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).prod Measure.measurePreserving_swap

private theorem flip3_preimage : flip3 ⁻¹' cube = cube := by
  ext ⟨z, ρ, σ⟩
  change ((0 < 1 - z ∧ 1 - z < 1) ∧ σ ∈ J ∧ ρ ∈ J) ↔ ((0 < z ∧ z < 1) ∧ ρ ∈ J ∧ σ ∈ J)
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, d, c⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, d, c⟩

private theorem flip_integral (F : ℝ × ℝ × ℝ → ℂ) :
    (∫ q in cube, F (1 - q.1, q.2.2, q.2.1)) = ∫ q in cube, F q := by
  have h := mp_flip3.setIntegral_preimage_emb flip3.measurableEmbedding F cube
  rw [flip3_preimage] at h
  exact h

/-! ### The part linear in `ψ` -/

private noncomputable def join (ε : ℂ) (f g : ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  f q.2.1 * g q.2.2 * i10W ε q.1 * ((i10Tau q.1 q.2.1 q.2.2 : ℝ) : ℂ) ^ (ε - 1)

include hε in
private theorem A_bound (h0 : 0 < ε.re) {x : ℝ} (hx : x ∈ J) :
    ‖i10A ε x‖ ≤ (1 - x) ^ (-(1 / 2) : ℝ) := by
  have h : 0 < 1 - x := sub_pos.mpr hx.2
  rw [i10A, norm_cpow_eq_rpow_re_of_pos h, neg_re]
  exact Real.rpow_le_rpow_of_exponent_ge h (by linarith [hx.1])
    (by linarith [small_re hε])

private theorem one_bound {x : ℝ} (hx : x ∈ J) : 1 ≤ (1 - x) ^ (-(1 / 2) : ℝ) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr hx.2) (by linarith [hx.1])
    (by norm_num)

include hε in
private theorem A_sub_bound (h0 : 0 < ε.re) {x : ℝ} (hx : x ∈ J) :
    ‖i10A ε x - 1‖ ≤ 2 * (1 - x) ^ (-(1 / 2) : ℝ) := by
  have h := norm_sub_le (i10A ε x) 1
  rw [norm_one] at h
  linarith [A_bound hε h0 hx, one_bound hx]

private theorem measurable_A (ε : ℂ) : Measurable (i10A ε) := by
  unfold i10A
  fun_prop

include hε in
private theorem hasI_G0 : HasI J (fun σ => i10A ε σ * i10Psi ε σ) ((1 - ε) * i10G0 ε) := by
  have hε' : ‖ε‖ < 1 / 20 := hε.trans (by norm_num)
  have h := integrableOn_i10G0F hε'
  rw [IntegrableOn, volume_restrict_prod2] at h
  have hn : 1 - ε ≠ 0 := fun e => by have := re_one_sub hε; simp [e] at this
  constructor
  · refine IntegrableOn.congr_fun h.integral_prod_left (fun σ _ => ?_) measurableSet_Ioo
    simp only [i10G0F]
    rw [integral_const_mul, i10Psi_eq]
  · rw [i10G0, mul_div_cancel₀ _ hn]

include h0 hε in
private theorem feyn_split :
    IntegrableOn (fun q : ℝ × ℝ × ℝ => i10A ε q.2.1 * i10A ε q.2.2 * i10W ε q.1 *
      i10Psi ε (i10Tau q.1 q.2.1 q.2.2)) cube ∧
    i10Feyn ε = (∫ q in cube, join ε (i10A ε) (i10A ε) q) / (1 - ε) +
      ∫ q in cube, i10A ε q.2.1 * i10A ε q.2.2 * i10W ε q.1 *
        i10Psi ε (i10Tau q.1 q.2.1 q.2.2) := by
  have hε' : ‖ε‖ < 1 / 20 := hε.trans (by norm_num)
  have hr := small_re hε
  have hF := feyn_fubini (integrableOn_i10FeynF h0 (by linarith : ε.re < 1 / 2))
  have hb {x : ℝ} (hx : x ∈ J) : ‖i10A ε x‖ ≤ 2 * (1 - x) ^ (-(1 / 2) : ℝ) := by
    linarith [A_bound hε h0 hx, one_bound hx]
  have hJ : IntegrableOn (join ε (i10A ε) (i10A ε)) cube :=
    integrableOn_i10Join h0 (by linarith) (measurable_A ε) (measurable_A ε)
      (fun _ => hb) (fun _ => hb)
  have e : ∀ q ∈ cube, (∫ u in J, i10FeynF ε (q.1, q.2.1, q.2.2, u)) -
      1 / (1 - ε) * join ε (i10A ε) (i10A ε) q = i10A ε q.2.1 * i10A ε q.2.2 * i10W ε q.1 *
        i10Psi ε (i10Tau q.1 q.2.1 q.2.2) := by
    rintro ⟨z, ρ, σ⟩ ⟨hz, hρ, hσ⟩
    change z ∈ Ioo (0 : ℝ) 1 at hz
    change ρ ∈ Ioo (0 : ℝ) 1 at hρ
    change σ ∈ Ioo (0 : ℝ) 1 at hσ
    have hτ := i10Tau_mem hz hρ hσ
    have h₁ : HasI J (fun u : ℝ => (u : ℂ) ^ (-ε)) (1 / (1 - ε)) := by
      have h := hasI_cpow (re_one_sub hε)
      rwa [show 1 - ε - 1 = -ε by ring] at h
    have h₂ : HasI J (i10PsiF ε (i10Tau z ρ σ)) (i10Psi ε (i10Tau z ρ σ)) :=
      ⟨integrableOn_i10PsiF hε' hτ, rfl⟩
    have H := (h₁.const_mul (join ε (i10A ε) (i10A ε) (z, ρ, σ))).add
      (h₂.const_mul (i10A ε ρ * i10A ε σ * i10W ε z))
    have H' := H.congr (g := fun u => i10FeynF ε (z, ρ, σ, u)) measurableSet_Ioo
      (fun u _ => by simp only [join, i10PsiF, i10FeynF]; ring) rfl
    dsimp only
    rw [H'.2]
    ring
  have H := (hF.sub (HasI.const_mul ⟨hJ, rfl⟩ (1 / (1 - ε)))).congr measurableSet_cube e rfl
  refine ⟨H.1, ?_⟩
  rw [H.2, i10Feyn_eq]
  ring

include h0 hε in
private theorem psi_part :
    (∫ q in cube, i10A ε q.2.1 * i10A ε q.2.2 * i10W ε q.1 * i10Psi ε (i10Tau q.1 q.2.1 q.2.2)) =
      2 * i9Beta ε (1 + ε) * i10G0 ε + i10K2 ε := by
  have hn : 1 - ε ≠ 0 := fun e => by have := re_one_sub hε; simp [e] at this
  have h₁ := hasI_prod3 (hasI_W0 h0) (hasI_A hε) (hasI_G0 hε)
  have h₂ := hasI_prod3 (hasI_W1 h0) (hasI_G0 hε) (hasI_A hε)
  have hX : HasI cube _ _ := ⟨(feyn_split h0 hε).1, rfl⟩
  have H := ((hX.sub h₁).sub h₂).2
  have hK : (∫ q in cube, (i10A ε q.2.1 * i10A ε q.2.2 * i10W ε q.1 *
      i10Psi ε (i10Tau q.1 q.2.1 q.2.2) - i10W ε q.1 * (1 - (q.1 : ℂ)) *
        (i10A ε q.2.1 * (i10A ε q.2.2 * i10Psi ε q.2.2)) - i10W ε q.1 * (q.1 : ℂ) *
          (i10A ε q.2.1 * i10Psi ε q.2.1 * i10A ε q.2.2))) = i10K2 ε := by
    rw [i10K2]
    congr 1
    funext q
    ring
  rw [hK] at H
  have hB : i9Beta (1 + ε) ε = i9Beta ε (1 + ε) := by
    rw [i9Beta, i9Beta, mul_comm (Gamma (1 + ε)), add_comm (1 + ε) ε]
  rw [hB] at H
  have e : 1 / (1 - ε) * ((1 - ε) * i10G0 ε) = i10G0 ε := by field_simp
  have e' : (1 - ε) * i10G0 ε * (1 / (1 - ε)) = i10G0 ε := by field_simp
  rw [e, e'] at H
  linear_combination -H

/-! ### The part without `ψ` -/

include h0 hε in
private theorem join_ab :
    (∫ q in cube, join ε (fun x => i10A ε x - 1) (fun x => i10A ε x - 1) q) =
      i10Cab ε + i10Kab ε := by
  have hJ : IntegrableOn (join ε (fun x => i10A ε x - 1) (fun x => i10A ε x - 1)) cube :=
    integrableOn_i10Join h0 (by linarith [small_re hε]) ((measurable_A ε).sub_const 1)
      ((measurable_A ε).sub_const 1) (fun _ => A_sub_bound hε h0) (fun _ => A_sub_bound hε h0)
  have h₁ := hasI_prod3 (hasI_W0 h0) (hasI_a0 hε) (hasI_a2 h0 hε)
  have h₂ := hasI_prod3 (hasI_W1 h0) (hasI_a2 h0 hε) (hasI_a0 hε)
  have H := ((HasI.sub ⟨hJ, rfl⟩ h₁).sub h₂).2
  have hK : (∫ q in cube, (join ε (fun x => i10A ε x - 1) (fun x => i10A ε x - 1) q -
      i10W ε q.1 * (1 - (q.1 : ℂ)) * ((i10A ε q.2.1 - 1) *
        ((i10A ε q.2.2 - 1) * (q.2.2 : ℂ) ^ (ε - 1))) - i10W ε q.1 * (q.1 : ℂ) *
          ((i10A ε q.2.1 - 1) * (q.2.1 : ℂ) ^ (ε - 1) * (i10A ε q.2.2 - 1)))) = i10Kab ε := by
    rw [i10Kab]
    congr 1
    funext q
    simp only [join]
    ring
  rw [hK] at H
  rw [i10Cab]
  linear_combination -H

private theorem hasDerivAt_cpow_real {t : ℝ} (ht : 0 < t) (c : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  have h := ((hasDerivAt_id (t : ℂ)).cpow_const (c := c) (Or.inl (by simpa using ht))).comp_ofReal
  simpa using h

private theorem affine_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℂ} (hs : s ≠ 0) :
    (∫ x in J, ((a + b * x : ℝ) : ℂ) ^ (s - 1)) =
      (((a + b : ℝ) : ℂ) ^ s - (a : ℂ) ^ s) / (s * b) := by
  have hp {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : 0 < a + b * x := by
    rw [uIcc_of_le zero_le_one] at hx
    linarith [mul_nonneg hb.le hx.1]
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => ((a + b * x : ℝ) : ℂ) ^ s / (s * b))
      (((a + b * x : ℝ) : ℂ) ^ (s - 1)) x := fun x hx => by
    have hl : HasDerivAt (fun x : ℝ => a + b * x) b x := by
      simpa using ((hasDerivAt_id x).const_mul b).const_add a
    refine (((hasDerivAt_cpow_real (hp hx) s).scomp x hl).div_const (s * b)).congr_deriv ?_
    rw [Complex.real_smul]
    field_simp
  have hc : ContinuousOn (fun x : ℝ => ((a + b * x : ℝ) : ℂ) ^ (s - 1)) (uIcc 0 1) := by
    refine ContinuousOn.cpow_const (by fun_prop) fun x hx => Or.inl ?_
    simpa using hp hx
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [mul_one, mul_zero, add_zero]
  ring

/-- The `σ` integral of `τ ^ (ε - 1)`. -/
private noncomputable def sInt (ε : ℂ) (z ρ : ℝ) : ℂ :=
  (((1 - z * (1 - ρ) : ℝ) : ℂ) ^ ε - ((z * ρ : ℝ) : ℂ) ^ ε) / (ε * (1 - (z : ℂ)))

private theorem sigma_integral {ε : ℂ} (hn : ε ≠ 0) {z ρ : ℝ} (hz : z ∈ J) (hρ : ρ ∈ J) :
    (∫ σ in J, ((i10Tau z ρ σ : ℝ) : ℂ) ^ (ε - 1)) = sInt ε z ρ := by
  have h := affine_integral (mul_pos hz.1 hρ.1) (sub_pos.mpr hz.2) hn
  rw [show z * ρ + (1 - z) = 1 - z * (1 - ρ) by ring] at h
  rw [sInt]
  push_cast at h ⊢
  simpa only [i10Tau, ofReal_add, ofReal_mul, ofReal_sub, ofReal_one] using h

include h0 hε in
private theorem join_fubini {f : ℝ → ℂ} (hf : Measurable f)
    (hf' : ∀ x ∈ J, ‖f x‖ ≤ 2 * (1 - x) ^ (-(1 / 2) : ℝ)) :
    HasI (J ×ˢ J) (fun p : ℝ × ℝ => f p.2 * i10W ε p.1 * sInt ε p.1 p.2)
      (∫ q in cube, join ε f (fun _ => 1) q) := by
  have hn : ε ≠ 0 := fun e => by simp [e] at h0
  have hJ : IntegrableOn (join ε f (fun _ => 1)) cube :=
    integrableOn_i10Join h0 (by linarith [small_re hε]) hf measurable_const hf'
      (fun x hx => by rw [norm_one]; linarith [one_bound hx])
  refine (cube_fubini hJ).congr (measurableSet_Ioo.prod measurableSet_Ioo) (fun p hp => ?_) rfl
  simp only [join, mul_one]
  rw [integral_const_mul, sigma_integral hn hp.1 hp.2]

include h0 hε in
private theorem join_a :
    (∫ q in cube, join ε (fun x => i10A ε x - 1) (fun _ => 1) q) = i10Ca ε + i10Ka ε / ε := by
  have hn : ε ≠ 0 := fun e => by simp [e] at h0
  have hF := join_fubini h0 hε ((measurable_A ε).sub_const 1) (fun _ => A_sub_bound hε h0)
  have h₁ := (hasI_prod2 (hasI_W0 h0) (hasI_a0 hε)).const_mul (1 / ε)
  have h₂ := (hasI_prod2 (hasI_W2 h0) (hasI_a1 h0 hε)).const_mul (1 / ε)
  have h₃ := hasI_prod2 (hasI_W1 h0) (hasI_a2 h0 hε)
  have H := (((hF.sub h₁).add h₂).sub h₃).const_mul ε
  have H' := (H.congr (g := fun q : ℝ × ℝ => (i10A ε q.2 - 1) * i10W ε q.1 *
      ((((1 - q.1 * (1 - q.2) : ℝ) : ℂ) ^ ε - ((q.1 * q.2 : ℝ) : ℂ) ^ ε) / (1 - q.1 : ℂ) -
        (1 - q.1 : ℂ) * (1 - ((q.1 * q.2 : ℝ) : ℂ) ^ ε) - ε * q.1 * (q.2 : ℂ) ^ (ε - 1)))
    (measurableSet_Ioo.prod measurableSet_Ioo) (fun q hq => by
      have hz : (1 - (q.1 : ℂ)) ≠ 0 := by
        have := (sub_pos.mpr hq.1.2).ne'
        exact_mod_cast this
      simp only [sInt]
      rw [cpow_ofReal_mul hq.1.1.le hq.2.1.le]
      field_simp
      ring) rfl).2
  have hK : i10Ka ε = _ := H'
  rw [hK, i10Ca]
  field_simp
  ring

/-! ### The elementary part -/

private noncomputable def edge (ε : ℂ) (z : ℝ) : ℂ :=
  (z : ℂ) ^ (ε - 2) * ((1 - z : ℝ) : ℂ) ^ (ε - 1) * (1 - ((1 - z : ℝ) : ℂ) ^ ε)

include h0 hε in
private theorem one_sub_cpow_bound {z : ℝ} (hz : z ∈ J) :
    ‖1 - ((1 - z : ℝ) : ℂ) ^ ε‖ ≤ 4 * z := by
  have hc : 0 < 1 - z := sub_pos.mpr hz.2
  have hz0 := hz.1
  rcases le_total z (1 / 2) with h | h
  · have e := i10A_sub_one (-ε) z
    rw [i10A, neg_neg] at e
    have hD := norm_i10D_le (ε := -ε) (by rw [norm_neg]; linarith) hz
    have hp : (1 - z) ^ (-(11 / 20) : ℝ) ≤ 2 := by
      calc _ ≤ (1 / 2 : ℝ) ^ (-(11 / 20) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by rw [Real.rpow_neg_one]; norm_num
    rw [norm_sub_rev, e, norm_mul, norm_neg]
    have hD' : ‖i10D (-ε) z‖ ≤ 4 * z :=
      hD.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hz0.le])
    calc _ ≤ 1 * (4 * z) :=
          mul_le_mul (by linarith) hD' (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have h₁ : ‖((1 - z : ℝ) : ℂ) ^ ε‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos hc]
      exact Real.rpow_le_one hc.le (by linarith) h0.le
    have h₂ := norm_sub_le (1 : ℂ) (((1 - z : ℝ) : ℂ) ^ ε)
    rw [norm_one] at h₂
    linarith

include h0 hε in
private theorem edge_integrable : IntegrableOn (edge ε) J := by
  have hB := ((i9_integrableOn_beta h0 h0).norm).const_mul 4
  refine hB.mono' (by unfold edge; fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioo
    fun z hz => ?_)
  have hb := one_sub_cpow_bound h0 hε hz
  rw [edge, norm_mul, cpow_step hz.1 (ε - 1), show ε - 1 - 1 = ε - 2 by ring, norm_mul, norm_mul,
    norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hz.1]
  calc _ ≤ ‖(z : ℂ) ^ (ε - 2)‖ * ‖((1 - z : ℝ) : ℂ) ^ (ε - 1)‖ * (4 * z) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

private noncomputable def prim (ε : ℂ) (z : ℝ) : ℂ :=
  (z : ℂ) ^ (ε - 1) * ((1 - z : ℝ) : ℂ) ^ ε * (1 - ((1 - z : ℝ) : ℂ) ^ ε)

include h0 hε in
private theorem prim_tendsto {c : ℝ} (hc : c = 0 ∨ c = 1) {l : Filter ℝ} (hl : l ≤ 𝓝 c)
    (hJ : ∀ᶠ z in l, z ∈ J) : Tendsto (prim ε) l (𝓝 0) := by
  have hcont : Continuous fun z : ℝ => 4 * (z ^ ε.re * (1 - z) ^ ε.re) := by
    have h₁ : Continuous fun z : ℝ => z ^ ε.re := Real.continuous_rpow_const h0.le
    have h₂ : Continuous fun z : ℝ => (1 - z) ^ ε.re :=
      h₁.comp (continuous_const.sub continuous_id)
    exact continuous_const.mul (h₁.mul h₂)
  have h := (hcont.tendsto c).mono_left hl
  have hv : 4 * (c ^ ε.re * (1 - c) ^ ε.re) = 0 := by
    rcases hc with rfl | rfl <;> simp [Real.zero_rpow h0.ne']
  rw [hv] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hJ] with z hz
  have hb := one_sub_cpow_bound h0 hε hz
  have hz' : 0 < 1 - z := sub_pos.mpr hz.2
  rw [prim, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hz.1,
    norm_cpow_eq_rpow_re_of_pos hz', sub_re, one_re]
  calc _ ≤ z ^ (ε.re - 1) * (1 - z) ^ ε.re * (4 * z) :=
        mul_le_mul_of_nonneg_left hb
          (mul_nonneg (Real.rpow_nonneg hz.1.le _) (Real.rpow_nonneg hz'.le _))
    _ = 4 * (z ^ (ε.re - 1) * z * (1 - z) ^ ε.re) := by ring
    _ = _ := by rw [Real.rpow_sub_one hz.1.ne', div_mul_cancel₀ _ hz.1.ne']

include h0 hε in
private theorem edge_integral :
    (ε - 1) * (∫ z in J, edge ε z) =
      (2 * ε - 1) * i9Beta ε ε - (3 * ε - 1) * i9Beta ε (2 * ε) := by
  have h₁ : HasI J (edge ε) _ := ⟨edge_integrable h0 hε, rfl⟩
  have h₂ := hasI_beta h0 h0
  have h₃ := hasI_beta h0 (re_two_mul h0)
  have H := ((h₁.const_mul (ε - 1)).sub ((h₂.sub h₃).const_mul (2 * ε - 1))).add (h₃.const_mul ε)
  have hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt (prim ε) ((ε - 1) * edge ε z - (2 * ε - 1) *
      ((z : ℂ) ^ (ε - 1) * ((1 - z : ℝ) : ℂ) ^ (ε - 1) -
        (z : ℂ) ^ (ε - 1) * ((1 - z : ℝ) : ℂ) ^ (2 * ε - 1)) +
      ε * ((z : ℂ) ^ (ε - 1) * ((1 - z : ℝ) : ℂ) ^ (2 * ε - 1))) z := fun z hz => by
    have hz' : 0 < 1 - z := sub_pos.mpr hz.2
    have d₁ := hasDerivAt_cpow_real hz.1 (ε - 1)
    have d₂ : HasDerivAt (fun y : ℝ => ((1 - y : ℝ) : ℂ) ^ ε)
        (-(ε * ((1 - z : ℝ) : ℂ) ^ (ε - 1))) z := by
      refine ((hasDerivAt_cpow_real hz' ε).scomp z ((hasDerivAt_id z).const_sub 1)).congr_deriv ?_
      rw [neg_smul, one_smul]
    refine ((d₁.mul d₂).mul (d₂.const_sub 1)).congr_deriv ?_
    rw [edge, show 2 * ε - 1 = ε + (ε - 1) by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr hz'.ne'), show ε - 1 - 1 = ε - 2 by ring]
    have e₁ := cpow_step hz' ε
    have e₂ := cpow_step hz.1 (ε - 1)
    rw [show ε - 1 - 1 = ε - 2 by ring] at e₂
    simp only [Pi.mul_apply]
    rw [e₂]
    generalize (z : ℂ) ^ (ε - 2) = Z at *
    generalize ((1 - z : ℝ) : ℂ) ^ (ε - 1) = Y at *
    rw [e₁]
    push_cast
    ring
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 H.1
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hi
    (prim_tendsto h0 hε (Or.inl rfl) nhdsWithin_le_nhds (Ioo_mem_nhdsGT zero_lt_one))
    (prim_tendsto h0 hε (Or.inr rfl) nhdsWithin_le_nhds (Ioo_mem_nhdsLT zero_lt_one))
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hF
  have H₂ := H.2
  rw [hF] at H₂
  linear_combination -H₂

private theorem edge_flip (f : ℝ → ℂ) : (∫ z in J, f (1 - z)) = ∫ z in J, f z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left]
  norm_num

include h0 hε in
private theorem edge_flip_integrable : IntegrableOn (fun z => edge ε (1 - z)) J := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (edge_integrable h0 hε)
  have h' := h.comp_sub_left 1
  norm_num at h'
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h'.symm

include h0 in
private theorem rho_integral {z : ℝ} (hz : z ∈ J) :
    (∫ ρ in J, 1 * i10W ε z * sInt ε z ρ) =
      1 / (ε * (1 + ε)) * (edge ε z + edge ε (1 - z)) := by
  have hn : ε ≠ 0 := fun e => by simp [e] at h0
  have hs : 1 + ε ≠ 0 := fun e => by have := re_one_add h0; simp [e] at this
  have hz' : 0 < 1 - z := sub_pos.mpr hz.2
  have c₀ : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz.1.ne'
  have c₁ : 1 - (z : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
  have i₁ := affine_integral hz' hz.1 hs
  rw [sub_add_cancel, add_sub_cancel_left, ofReal_one, one_cpow] at i₁
  have h₁ : HasI J (fun ρ : ℝ => ((1 - z + z * ρ : ℝ) : ℂ) ^ ε)
      ((1 - ((1 - z : ℝ) : ℂ) ^ (1 + ε)) / ((1 + ε) * z)) := by
    refine ⟨(ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self, i₁⟩
    refine ContinuousOn.cpow_const (by fun_prop) fun x hx => Or.inl ?_
    have : 0 < 1 - z + z * x := by linarith [mul_nonneg hz.1.le hx.1]
    simpa using this
  have h₂ := hasI_cpow (re_one_add h0)
  rw [add_sub_cancel_left] at h₂
  have H := ((h₁.sub (h₂.const_mul ((z : ℂ) ^ ε))).const_mul
    (i10W ε z / (ε * (1 - (z : ℂ))))).congr (g := fun ρ => 1 * i10W ε z * sInt ε z ρ)
      measurableSet_Ioo (fun ρ hρ => by
        rw [sInt, cpow_ofReal_mul hz.1.le hρ.1.le,
          show 1 - z * (1 - ρ) = 1 - z + z * ρ by ring]
        ring) rfl
  rw [H.2, i10W, i9_cpow_c hz, edge, edge, sub_sub_cancel]
  have e₁ := cpow_step hz' ε
  have e₂ := cpow_step hz.1 ε
  have e₃ := cpow_step hz.1 (ε - 1)
  have e₄ := cpow_step hz' (ε - 1)
  have e₅ := cpow_step hz' (1 + ε)
  rw [add_sub_cancel_left] at e₅
  rw [show ε - 1 - 1 = ε - 2 by ring] at e₃ e₄
  rw [e₅, e₁, e₂, e₃, e₄]
  generalize (z : ℂ) ^ (ε - 2) = Z
  generalize ((1 - z : ℝ) : ℂ) ^ (ε - 2) = Y
  push_cast
  field_simp
  ring

include h0 hε in
private theorem join_one : (∫ q in cube, join ε (fun _ => 1) (fun _ => 1) q) = i10S0 ε := by
  have hn : ε ≠ 0 := fun e => by simp [e] at h0
  have hF := join_fubini h0 hε (f := fun _ => 1) measurable_const
    (fun x hx => by rw [norm_one]; linarith [one_bound hx])
  have hi := hF.1
  rw [IntegrableOn, volume_restrict_prod2] at hi
  have hE := edge_integral h0 hε
  have h₁ : HasI J (edge ε) _ := ⟨edge_integrable h0 hε, rfl⟩
  have h₂ : HasI J (fun z => edge ε (1 - z)) _ :=
    ⟨edge_flip_integrable h0 hε, edge_flip (edge ε)⟩
  rw [← hF.2, volume_restrict_prod2, integral_prod _ hi,
    setIntegral_congr_fun measurableSet_Ioo fun z hz => rho_integral h0 hz,
    ((h₁.add h₂).const_mul (1 / (ε * (1 + ε)))).2, i10S0]
  have hr := small_re hε
  have n₁ : ε - 1 ≠ 0 := fun e => by have := congrArg re e; simp at this; linarith
  have n₂ : 2 * ε - 1 ≠ 0 := fun e => by have := congrArg re e; simp at this; linarith
  have n₃ : 3 * ε - 1 ≠ 0 := fun e => by have := congrArg re e; simp at this; linarith
  have n₄ : 2 * ε - 2 ≠ 0 := fun e => n₁ (by linear_combination e / 2)
  have g₁ : Gamma ε = (ε - 1) * Gamma (ε - 1) := by
    simpa using Gamma_add_one (ε - 1) n₁
  have g₂ : Gamma (2 * ε) = (2 * ε - 1) * ((2 * ε - 2) * Gamma (2 * ε - 2)) := by
    rw [← Gamma_add_one _ n₄, show 2 * ε - 2 + 1 = 2 * ε - 1 by ring, ← Gamma_add_one _ n₂,
      sub_add_cancel]
  have g₃ : Gamma (3 * ε) = (3 * ε - 1) * Gamma (3 * ε - 1) := by
    rw [← Gamma_add_one _ n₃, sub_add_cancel]
  have p₂ : Gamma (2 * ε - 2) ≠ 0 := fun e =>
    Gamma_ne_zero_of_re_pos (re_two_mul h0) (by rw [g₂, e]; ring)
  have p₃ : Gamma (3 * ε - 1) ≠ 0 := fun e =>
    Gamma_ne_zero_of_re_pos (show 0 < (3 * ε).re by simpa using h0) (by rw [g₃, e]; ring)
  have E : (∫ z in J, edge ε z) + (∫ z in J, edge ε z) =
      i9Beta (ε - 1) (ε - 1) - 2 * i9Beta (2 * ε) (ε - 1) := by
    refine mul_left_cancel₀ n₁ ?_
    rw [mul_add, hE]
    unfold i9Beta
    rw [show ε + ε = 2 * ε by ring, show ε + 2 * ε = 3 * ε by ring,
      show ε - 1 + (ε - 1) = 2 * ε - 2 by ring, show 2 * ε + (ε - 1) = 3 * ε - 1 by ring, g₃, g₁]
    have q : (2 * ε - 1) * ((ε - 1) * Gamma (ε - 1) * ((ε - 1) * Gamma (ε - 1)) / Gamma (2 * ε)) =
        (ε - 1) * (Gamma (ε - 1) * Gamma (ε - 1) / Gamma (2 * ε - 2)) / 2 := by
      rw [g₂]
      field_simp
    have q' : (3 * ε - 1) * ((ε - 1) * Gamma (ε - 1) * Gamma (2 * ε) /
        ((3 * ε - 1) * Gamma (3 * ε - 1))) =
          (ε - 1) * (Gamma (2 * ε) * Gamma (ε - 1) / Gamma (3 * ε - 1)) := by
      field_simp
    rw [q, q']
    ring
  rw [E]
  ring

include h0 hε in
private theorem join_split :
    (∫ q in cube, join ε (i10A ε) (i10A ε) q) = i10S ε := by
  have h2 : ε.re < 1 / 2 := by linarith [small_re hε]
  have m := (measurable_A ε).sub_const 1
  have b : ∀ x ∈ J, ‖i10A ε x - 1‖ ≤ 2 * (1 - x) ^ (-(1 / 2) : ℝ) := fun _ => A_sub_bound hε h0
  have b₁ : ∀ x ∈ J, ‖(1 : ℂ)‖ ≤ 2 * (1 - x) ^ (-(1 / 2) : ℝ) := fun x hx => by
    rw [norm_one]
    linarith [one_bound hx]
  have h₁ : HasI cube (join ε (fun _ => 1) (fun _ => 1)) _ :=
    ⟨integrableOn_i10Join h0 h2 measurable_const measurable_const b₁ b₁, join_one h0 hε⟩
  have h₂ : HasI cube (join ε (fun x => i10A ε x - 1) (fun _ => 1)) _ :=
    ⟨integrableOn_i10Join h0 h2 m measurable_const b b₁, join_a h0 hε⟩
  have hs : (∫ q in cube, join ε (fun _ => 1) (fun x => i10A ε x - 1) q) =
      i10Ca ε + i10Ka ε / ε := by
    rw [← join_a h0 hε, ← flip_integral]
    congr 1
    funext q
    have e₁ : i10W ε (1 - q.1) = i10W ε q.1 := by
      unfold i10W
      rw [show (1 - q.1) * (1 - (1 - q.1)) = q.1 * (1 - q.1) by ring]
    have e₂ : i10Tau (1 - q.1) q.2.2 q.2.1 = i10Tau q.1 q.2.1 q.2.2 := by
      unfold i10Tau
      ring
    simp only [join, e₁, e₂]
    ring
  have h₃ : HasI cube (join ε (fun _ => 1) (fun x => i10A ε x - 1)) _ :=
    ⟨integrableOn_i10Join h0 h2 measurable_const m b₁ b, hs⟩
  have h₄ : HasI cube (join ε (fun x => i10A ε x - 1) (fun x => i10A ε x - 1)) _ :=
    ⟨integrableOn_i10Join h0 h2 m m b b, join_ab h0 hε⟩
  refine (((h₁.add h₂).add h₃).add h₄).congr measurableSet_cube
    (g := join ε (i10A ε) (i10A ε)) (fun q _ => ?_) ?_ |>.2
  · simp only [join]
    ring
  · rw [i10S]
    ring

end Small

/-- **The subtracted representation of I₁₀** is its Feynman integral where that converges. -/
theorem i10T_eq_i10Feyn {ε : ℂ} (hε : ‖ε‖ < 1 / 40) (h0 : 0 < ε.re) : i10T ε = i10Feyn ε := by
  rw [(feyn_split h0 hε).2, join_split h0 hε, psi_part h0 hε, i10T]
  ring

end QED.ThreeLoopE
