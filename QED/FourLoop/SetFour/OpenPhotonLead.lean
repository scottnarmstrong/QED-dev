/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonSelf
public import QED.FourLoop.SetFour.OpenMeasurable

/-!
# Group IV(c): a photon around one vertex, at small photon parameter

For large `l` a propagator is `l̸ / l²`. With one vertex between two such propagators the integral
over `l` is `1 / (4 s)` times the vertex: the leading term of a vertex correction for `s → 0`. The
rest is smaller by one power of `√s`, with a constant linear in the two momenta.

* `leadProp`: the leading part `l̸ / (1 + l²)` of a propagator; `lineProp_sub_lead` the rest;
* `vertex_lead`: the vertex correction up to `C (1 + |κ| + |κ'|) / √s`, for `0 < s ≤ 1`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open scoped Matrix.Norms.Operator
open QED.TotalProof.Lbl (gammaE slashE numE castE sqE restE pauliE electronDen sqE_nonneg
  continuous_sqE norm_sq_le_sqE)
open QED.TotalProof.Lbl.Word (slashE_sq gammaE_slashE)

namespace QED.FourLoop.OpenPhoton

/-- The size of a propagator with the mass one in the denominator. -/
noncomputable def softRoot (l : E4) : ℝ := (√(1 + sqE l))⁻¹

theorem softRoot_nonneg (l : E4) : 0 ≤ softRoot l := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem softRoot_le_one (l : E4) : softRoot l ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [sqE_nonneg l]))

theorem softRoot_le_root {l : E4} (hl : l ≠ 0) : softRoot l ≤ root l :=
  inv_anti₀ (Real.sqrt_pos.2 (sqE_pos hl)) (Real.sqrt_le_sqrt (by linarith))

theorem softRoot_sq (l : E4) : softRoot l ^ 2 = (1 + sqE l)⁻¹ := by
  rw [softRoot, inv_pow, Real.sq_sqrt (by linarith [sqE_nonneg l])]

/-- The leading part of a propagator for large momentum. -/
noncomputable def leadProp (l : E4) : Mat := (((1 + sqE l)⁻¹ : ℝ) : ℂ) • slashE (castE l)

private theorem norm_mul_softRoot (l : E4) : ‖l‖ * softRoot l ≤ 1 := by
  rw [softRoot, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (by linarith [norm_sq_le_sqE l]))
    (Real.sqrt_nonneg _)

private theorem norm_mul_lineRoot (z : E4) : ‖z‖ * lineRoot z ≤ 1 := by
  rw [lineRoot, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (norm_le_sqrt_den z) (Real.sqrt_nonneg _)

theorem norm_leadProp (l : E4) : ‖leadProp l‖ ≤ 4 * softRoot l := by
  have h0 := softRoot_nonneg l
  have h1 := norm_mul_softRoot l
  have h2 := (norm_slashE (castE l)).trans (mul_le_mul_of_nonneg_left (norm_castE l) zero_le_four)
  rw [leadProp, norm_smul, Complex.norm_real, ← softRoot_sq, Real.norm_of_nonneg (sq_nonneg _)]
  calc _ ≤ softRoot l ^ 2 * (4 * ‖l‖) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 4 * softRoot l * (‖l‖ * softRoot l) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h1

private theorem den_sub_le_lead (κ l : E4) :
    ‖((1 + sqE l : ℝ) : ℂ) - electronDen 1 (κ + l)‖ ≤
      1 + 4 * ‖κ‖ * (‖l‖ + ‖κ + l‖) + 2 * ‖κ + l‖ := by
  have hi : ∀ i, |l i ^ 2 - (κ + l) i ^ 2| ≤ ‖κ‖ * (‖l‖ + ‖κ + l‖) := fun i => by
    have e : l i ^ 2 - (κ + l) i ^ 2 = -(κ i) * (l i + (κ + l) i) := by
      simp only [Pi.add_apply]; ring
    rw [e, abs_mul, abs_neg]
    exact mul_le_mul (norm_le_pi_norm κ i) ((abs_add_le _ _).trans
      (add_le_add (norm_le_pi_norm l i) (norm_le_pi_norm (κ + l) i))) (abs_nonneg _)
      (norm_nonneg _)
  have h1 : |sqE l - sqE (κ + l)| ≤ 4 * (‖κ‖ * (‖l‖ + ‖κ + l‖)) := by
    rw [sqE, sqE, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans_eq ?_)
    simp
  have h2 : |(κ + l) 0| ≤ ‖κ + l‖ := norm_le_pi_norm (κ + l) 0
  have e : ((1 + sqE l : ℝ) : ℂ) - electronDen 1 (κ + l) =
      ((1 + (sqE l - sqE (κ + l)) : ℝ) : ℂ) - ((2 * (κ + l) 0 : ℝ) : ℂ) * I := by
    rw [electronDen]; push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_two]
  have h3 := abs_add_le 1 (sqE l - sqE (κ + l))
  rw [abs_one] at h3
  linarith

/-- The propagator without its leading part. -/
theorem lineProp_sub_lead {κ l : E4} (hz : κ + l ≠ 0) :
    ‖lineProp (κ + l) - leadProp l‖ ≤ 20 * (1 + ‖κ‖) *
      (lineRoot (κ + l) ^ 2 + softRoot l * lineRoot (κ + l)) := by
  have hD := electronDen_ne hz
  have hW : 0 < 1 + sqE l := by linarith [sqE_nonneg l]
  have hWc : ((1 + sqE l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
  have e : lineProp (κ + l) - leadProp l =
      (electronDen 1 (κ + l))⁻¹ • numE 1 (restE 1 - castE κ) +
        ((((1 + sqE l : ℝ) : ℂ) - electronDen 1 (κ + l)) * (electronDen 1 (κ + l))⁻¹ *
          (((1 + sqE l)⁻¹ : ℝ) : ℂ)) • slashE (castE l) := by
    have h1 : numE 1 (restE 1 - castE (κ + l)) =
        numE 1 (restE 1 - castE κ) + slashE (castE l) := by
      have h2 : restE 1 - castE κ = (restE 1 - castE (κ + l)) + castE l := by
        funext i; simp [castE]; ring
      rw [numE, numE, h2, slashE_add]; abel
    have h3 : (((1 + sqE l : ℝ) : ℂ) - electronDen 1 (κ + l)) * (electronDen 1 (κ + l))⁻¹ *
        (((1 + sqE l)⁻¹ : ℝ) : ℂ) =
          (electronDen 1 (κ + l))⁻¹ - (((1 + sqE l)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]; field_simp
    rw [lineProp, leadProp, h1, h3, smul_add, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_inv, ← lineRoot_sq, Complex.norm_real,
    ← softRoot_sq, Real.norm_of_nonneg (sq_nonneg _)]
  have n1 := norm_num_le κ
  have n2 := den_sub_le_lead κ l
  have n3 := (norm_slashE (castE l)).trans
    (mul_le_mul_of_nonneg_left (norm_castE l) zero_le_four)
  set u := lineRoot (κ + l)
  set t := softRoot l
  have hu : 0 ≤ u := lineRoot_nonneg _
  have ht : 0 ≤ t := softRoot_nonneg _
  have ht1 : t ≤ 1 := softRoot_le_one _
  have hk := norm_nonneg κ
  have a0 : 0 ≤ ‖l‖ * t := by positivity
  have a1 : ‖l‖ * t ≤ 1 := norm_mul_softRoot l
  have b0 : 0 ≤ ‖κ + l‖ * u := by positivity
  have b1 : ‖κ + l‖ * u ≤ 1 := norm_mul_lineRoot _
  have ut : 0 ≤ t * u := by positivity
  calc _ ≤ u ^ 2 * (5 + 4 * ‖κ‖) + (1 + 4 * ‖κ‖ * (‖l‖ + ‖κ + l‖) + 2 * ‖κ + l‖) * u ^ 2 *
        t ^ 2 * (4 * ‖l‖) := by gcongr
    _ = u ^ 2 * (5 + 4 * ‖κ‖) + 4 * (t * u ^ 2) * (‖l‖ * t) +
        16 * ‖κ‖ * u ^ 2 * ((‖l‖ * t) * (‖l‖ * t)) +
        (16 * ‖κ‖ + 8) * (t * u) * ((‖l‖ * t) * (‖κ + l‖ * u)) := by ring
    _ ≤ u ^ 2 * (5 + 4 * ‖κ‖) + 4 * (1 * u ^ 2) * 1 + 16 * ‖κ‖ * u ^ 2 * (1 * 1) +
        (16 * ‖κ‖ + 8) * (t * u) * (1 * 1) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hk ut, mul_nonneg hk (sq_nonneg u), sq_nonneg u]

/-! ### The rest of a vertex -/

private theorem cube_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (x - z)),
    mul_nonneg hz (sq_nonneg (x - y)), mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y)),
    mul_nonneg (add_nonneg hy hz) (sq_nonneg (y - z)),
    mul_nonneg (add_nonneg hx hz) (sq_nonneg (x - z)), mul_nonneg (mul_nonneg hx hy) hz]

private theorem rest_real {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (u ^ 2 + t * u) * (v + v ^ 2) + t * (v ^ 2 + t * v) ≤
      9 * (u ^ 3 + v ^ 3 + t ^ 3 + u ^ 4 + v ^ 4) := by
  have c1 := cube_le hu hu hv
  have c2 := cube_le ht hu hv
  have c3 := cube_le hu hv hv
  have c4 := cube_le ht hv hv
  have c5 := cube_le ht ht hv
  have c6 : t * (u * v ^ 2) ≤ u * v ^ 2 := mul_le_of_le_one_left (by positivity) ht1
  have c7 : u ^ 2 * v ^ 2 ≤ u ^ 4 + v ^ 4 := by
    nlinarith [sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u ^ 2), sq_nonneg (v ^ 2)]
  have p1 : 0 ≤ u ^ 3 := by positivity
  have p2 : 0 ≤ v ^ 3 := by positivity
  have p3 : 0 ≤ t ^ 3 := by positivity
  have p4 : 0 ≤ u ^ 4 := by positivity
  have p5 : 0 ≤ v ^ 4 := by positivity
  nlinarith

/-- The majorant of the rest of a vertex. -/
noncomputable def vertexRest (κ κ' l : E4) : ℝ :=
  lineRoot (κ + l) ^ 3 + lineRoot (κ' + l) ^ 3 + root (0 + l) ^ 3 + lineRoot (κ + l) ^ 4 +
    lineRoot (κ' + l) ^ 4

/-- The integral of the majorant for small `s`. -/
theorem gauss_vertexRest : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ κ κ' : E4,
    Integrable (fun l : E4 => Real.exp (-(s * sqE l)) * vertexRest κ κ' l) ∧
      ∫ l : E4, Real.exp (-(s * sqE l)) * vertexRest κ κ' l ≤ C / √s := by
  obtain ⟨A, hA, h3⟩ := gauss_lineRoot (q := 3) (by norm_num)
  obtain ⟨A', hA', h3'⟩ := gauss_root (q := 3) (by norm_num)
  obtain ⟨B, hB, h4⟩ := gauss_lineRoot_four
  refine ⟨2 * A + A' + 2 * B, by positivity, fun s hs κ κ' => ?_⟩
  have h := gauss_add (gauss_add (gauss_add (gauss_add (h3 s hs.1 κ) (h3 s hs.1 κ'))
    (h3' s hs.1 0)) (h4 s hs.1 κ)) (h4 s hs.1 κ')
  refine ⟨h.1, h.2.trans ?_⟩
  have i1 : s ^ (((3 : ℕ) : ℝ) / 2 - 2) = 1 / √s := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hs.1.le]; norm_num
  have i2 : s ^ (-(3 / 8) : ℝ) ≤ 1 / √s := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hs.1.le]
    exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by norm_num)
  rw [i1]
  calc _ ≤ A * (1 / √s) + A * (1 / √s) + A' * (1 / √s) + B * (1 / √s) + B * (1 / √s) := by gcongr
    _ = _ := by ring

private theorem vertex_rest_le {κ κ' l : E4} (hz : κ + l ≠ 0) (hz' : κ' + l ≠ 0) (hl : l ≠ 0)
    (ν μ : Fin 4) :
    ‖gammaE ν * lineProp (κ + l) * gammaE μ * lineProp (κ' + l) * gammaE ν -
      gammaE ν * leadProp l * gammaE μ * leadProp l * gammaE ν‖ ≤
        900 * (1 + ‖κ‖ + ‖κ'‖) * vertexRest κ κ' l := by
  have e : gammaE ν * lineProp (κ + l) * gammaE μ * lineProp (κ' + l) * gammaE ν -
      gammaE ν * leadProp l * gammaE μ * leadProp l * gammaE ν =
      gammaE ν * ((lineProp (κ + l) - leadProp l) * gammaE μ * lineProp (κ' + l) +
        leadProp l * gammaE μ * (lineProp (κ' + l) - leadProp l)) * gammaE ν := by
    noncomm_ring
  have m : ∀ A B : Mat, ‖A * gammaE μ * B‖ ≤ ‖A‖ * ‖B‖ := fun A B =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_gamma_le A μ) (norm_nonneg _))
  have h1 := lineProp_sub_lead hz
  have h2 := lineProp_sub_lead hz'
  have h3 := norm_lineProp (κ' + l)
  have h4 := norm_leadProp l
  have hr := rest_real (lineRoot_nonneg (κ + l)) (lineRoot_nonneg (κ' + l)) (softRoot_nonneg l)
    (softRoot_le_one l)
  have ht := pow_le_pow_left₀ (softRoot_nonneg l) (softRoot_le_root hl) 3
  rw [e]
  refine ((norm_mul_gamma_le _ _).trans (norm_gamma_mul_le _ _)).trans ((norm_add_le _ _).trans
    ((add_le_add (m _ _) (m _ _)).trans ?_))
  unfold propSize at h3
  unfold vertexRest
  rw [zero_add]
  set u := lineRoot (κ + l)
  set v := lineRoot (κ' + l)
  set t := softRoot l
  have hu : 0 ≤ u := lineRoot_nonneg _
  have hv : 0 ≤ v := lineRoot_nonneg _
  have h0 : 0 ≤ t := softRoot_nonneg _
  have k1 := norm_nonneg κ
  have k2 := norm_nonneg κ'
  calc _ ≤ 20 * (1 + ‖κ‖ + ‖κ'‖) * (u ^ 2 + t * u) * (5 * (v + v ^ 2)) +
        4 * t * (20 * (1 + ‖κ‖ + ‖κ'‖) * (v ^ 2 + t * v)) := by
        refine add_le_add (mul_le_mul (h1.trans ?_) h3 (norm_nonneg _) (by positivity))
          (mul_le_mul h4 (h2.trans ?_) (norm_nonneg _) (by positivity)) <;>
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 100 * (1 + ‖κ‖ + ‖κ'‖) * ((u ^ 2 + t * u) * (v + v ^ 2) + t * (v ^ 2 + t * v)) := by
        have : 0 ≤ (1 + ‖κ‖ + ‖κ'‖) * (t * (v ^ 2 + t * v)) := by positivity
        linarith
    _ ≤ 100 * (1 + ‖κ‖ + ‖κ'‖) * (9 * (u ^ 3 + v ^ 3 + t ^ 3 + u ^ 4 + v ^ 4)) := by gcongr
    _ ≤ 100 * (1 + ‖κ‖ + ‖κ'‖) * (9 * (u ^ 3 + v ^ 3 + root l ^ 3 + u ^ 4 + v ^ 4)) := by gcongr
    _ = _ := by ring

/-! ### The leading part -/

private theorem mp_integral {φ : E4 → E4} (h : MeasurePreserving φ volume volume) {f : E4 → ℝ}
    (hf : Measurable f) : ∫ l, f (φ l) = ∫ l, f l := by
  have := integral_map (μ := (volume : Measure E4)) h.measurable.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [h.map_eq] at this
  exact this.symm

/-- The angular mean of two components of the momentum. -/
theorem integral_two_components {F : ℝ → ℝ} (hF : Measurable F)
    (hI : ∀ i, Integrable fun l : E4 => F (sqE l) * l i ^ 2) (μ α : Fin 4) :
    ∫ l : E4, F (sqE l) * (l μ * l α) =
      if μ = α then 1 / 4 * ∫ l : E4, F (sqE l) * sqE l else 0 := by
  have hs : Measurable sqE := continuous_sqE.measurable
  have hm : ∀ i j, Measurable fun l : E4 => F (sqE l) * (l i * l j) := fun i j =>
    (hF.comp hs).mul ((measurable_pi_apply i).mul (measurable_pi_apply j))
  split_ifs with h
  · subst h
    have hd : ∀ i, ∫ l : E4, F (sqE l) * (l i * l i) = ∫ l : E4, F (sqE l) * (l μ * l μ) := by
      intro i
      have hp : MeasurePreserving (fun l : E4 => fun j => l (Equiv.swap i μ j)) volume volume := by
        have h := volume_preserving_arrowCongr' (Equiv.swap i μ) (MeasurableEquiv.refl ℝ)
          (MeasurePreserving.id volume)
        have e : ⇑(MeasurableEquiv.arrowCongr' (Equiv.swap i μ) (MeasurableEquiv.refl ℝ)) =
            fun l : E4 => fun j => l (Equiv.swap i μ j) := by
          funext l j
          simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
        rwa [e] at h
      rw [← mp_integral hp (hm i i)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
      have : sqE (fun j => l (Equiv.swap i μ j)) = sqE l :=
        Equiv.sum_comp (Equiv.swap i μ) fun j => l j ^ 2
      simp only [this, Equiv.swap_apply_left]
    have hsum : ∫ l : E4, F (sqE l) * sqE l = ∑ i, ∫ l : E4, F (sqE l) * (l i * l i) := by
      rw [← integral_finsetSum _ fun i _ => by simpa only [sq] using hI i]
      refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
      simp only [sqE, Finset.mul_sum, sq]
    rw [hsum]
    simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  · have hp : MeasurePreserving (fun l : E4 => fun j => (if j = μ then Neg.neg else id) (l j))
        volume volume := volume_preserving_pi fun j => by
      split_ifs
      · exact Measure.measurePreserving_neg volume
      · exact MeasurePreserving.id volume
    have e := mp_integral hp (hm μ α)
    have e2 : ∀ l : E4, F (sqE fun j => (if j = μ then Neg.neg else id) (l j)) *
        ((if μ = μ then Neg.neg else id) (l μ) * (if α = μ then Neg.neg else id) (l α)) =
          -(F (sqE l) * (l μ * l α)) := fun l => by
      have : sqE (fun j => (if j = μ then Neg.neg else id) (l j)) = sqE l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = μ <;> simp [hj]
      rw [this, ite_eq_left rfl, ite_eq_right (Ne.symm h)]
      simp
    rw [integral_congr_ae (Filter.Eventually.of_forall e2), integral_neg] at e
    linarith

/-- The radial weight of the leading part. -/
noncomputable def leadWeight (s q : ℝ) : ℝ := Real.exp (-(s * q)) * (1 + q)⁻¹ ^ 2

private theorem measurable_leadWeight (s : ℝ) : Measurable (leadWeight s) := by
  unfold leadWeight; fun_prop

private theorem leadWeight_integrable {s : ℝ} (hs : 0 < s) (i j : Fin 4) :
    Integrable fun l : E4 => leadWeight s (sqE l) * (l i * l j) := by
  refine (gauss_inverse hs).1.mono' (((measurable_leadWeight s).comp
    continuous_sqE.measurable).mul ((measurable_pi_apply i).mul
      (measurable_pi_apply j))).aestronglyMeasurable ?_
  filter_upwards [ae_add_ne 0] with l hl
  rw [zero_add] at hl
  have hp := sqE_pos hl
  have h1 : |l i * l j| ≤ sqE l := by
    rw [abs_mul]
    nlinarith [sq_le_sqE l i, sq_le_sqE l j, sq_abs (l i), sq_abs (l j),
      sq_nonneg (|l i| - |l j|)]
  have h2 : (1 + sqE l)⁻¹ ^ 2 * sqE l ≤ (sqE l)⁻¹ := by
    rw [inv_pow, ← div_eq_inv_mul, ← one_div, div_le_div_iff₀ (by positivity) hp]
    nlinarith
  rw [leadWeight, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
    (Real.exp_pos _).le

/-- The radial integral of the leading part is `π² / s` up to `C / √s`. -/
private theorem lead_radial : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
    |(∫ l : E4, leadWeight s (sqE l) * sqE l) - Real.pi ^ 2 / s| ≤ C / √s := by
  obtain ⟨A, hA, h⟩ := gauss_root (q := 3) (by norm_num)
  refine ⟨2 * A, by positivity, fun s hs => ?_⟩
  obtain ⟨g1, g2⟩ := gauss_inverse hs
  have hI : Integrable fun l : E4 => leadWeight s (sqE l) * sqE l := by
    have := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      leadWeight_integrable hs i i
    refine this.congr (Filter.Eventually.of_forall fun l => ?_)
    simp only [sqE, Finset.mul_sum, sq]
  have i1 : s ^ (((3 : ℕ) : ℝ) / 2 - 2) = 1 / √s := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hs.le]; norm_num
  have hh := gauss_const_mul zero_le_two (h s hs 0)
  rw [i1] at hh
  rw [← g2, ← integral_sub hI g1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hh.1 ?_).trans (hh.2.trans_eq (by ring))
  filter_upwards [ae_add_ne 0] with l hl
  have hr : root (0 + l) ^ 3 = (sqE l)⁻¹ * root l := by
    rw [zero_add, pow_succ, root_sq]
  rw [zero_add] at hl
  have hp := sqE_pos hl
  have hq : 0 < √(sqE l) := Real.sqrt_pos.2 hp
  have h1 : (1 + sqE l)⁻¹ ≤ root l := by
    refine inv_anti₀ hq ?_
    nlinarith [Real.sq_sqrt hp.le, sq_nonneg (√(sqE l) - 1)]
  have e : leadWeight s (sqE l) * sqE l - Real.exp (-(s * sqE l)) * (sqE l)⁻¹ =
      -(Real.exp (-(s * sqE l)) * ((sqE l)⁻¹ * ((1 + sqE l)⁻¹ * ((1 + 2 * sqE l) *
        (1 + sqE l)⁻¹)))) := by
    unfold leadWeight; field_simp; ring
  have h2 : (1 + 2 * sqE l) * (1 + sqE l)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  rw [e, norm_neg, Real.norm_of_nonneg (by positivity), hr]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hr0 := root_nonneg l
  calc _ ≤ (sqE l)⁻¹ * (root l * 2) := by gcongr
    _ = _ := by ring

private theorem lead_trace (l : E4) (μ : Fin 4) (X Y : Mat) :
    ∑ ν, trace (X * (gammaE ν * leadProp l * gammaE μ * leadProp l * gammaE ν) * Y) =
      (((1 + sqE l)⁻¹ ^ 2 : ℝ) : ℂ) * (2 * sqE l * trace (X * gammaE μ * Y) -
        ∑ α, 4 * trace (X * gammaE α * Y) * ((l μ * l α : ℝ) : ℂ)) := by
  have h1 : slashE (castE l) * gammaE μ * slashE (castE l) =
      (sqE l : ℂ) • gammaE μ - (2 * l μ : ℂ) • slashE (castE l) := by
    have h2 : slashE (castE l) * gammaE μ =
        (-2 * castE l μ) • (1 : Mat) - gammaE μ * slashE (castE l) :=
      eq_sub_of_add_eq' (gammaE_slashE μ (castE l))
    have h3 : ∑ i, castE l i ^ 2 = (sqE l : ℂ) := by simp [castE, sqE]
    rw [h2, sub_mul, smul_mul_assoc, one_mul, mul_assoc, slashE_sq, h3, mul_smul_comm, mul_one,
      castE]
    module
  have h4 : ∑ ν, gammaE ν * gammaE μ * gammaE ν = (2 : ℂ) • gammaE μ := by
    have h5 : slashE (Pi.single μ 1) = gammaE μ := by
      simp [slashE, Pi.single_apply, ite_smul]
    rw [← h5]; exact sum_sandwich_slash _
  have h6 : ∑ ν, gammaE ν * (slashE (castE l) * gammaE μ * slashE (castE l)) * gammaE ν =
      (2 * sqE l : ℂ) • gammaE μ - (4 * l μ : ℂ) • slashE (castE l) := by
    rw [h1]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Finset.sum_sub_distrib,
      ← Finset.smul_sum, h4, sum_sandwich_slash, smul_smul]
    congr 2 <;> ring
  have h7 : ∑ ν, trace (X * (gammaE ν * leadProp l * gammaE μ * leadProp l * gammaE ν) * Y) =
      (((1 + sqE l)⁻¹ ^ 2 : ℝ) : ℂ) * trace (X * (∑ ν, gammaE ν * (slashE (castE l) * gammaE μ *
        slashE (castE l)) * gammaE ν) * Y) := by
    rw [Finset.mul_sum, Finset.sum_mul, trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [leadProp, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, mul_assoc]
    push_cast; ring
  rw [h7, h6]
  congr 1
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
    slashE, Finset.mul_sum, Finset.sum_mul, trace_sum, castE]
  congr 1
  exact Finset.sum_congr rfl fun α _ => by push_cast; ring

private theorem lead_integral {s : ℝ} (hs : 0 < s) (μ : Fin 4) (X Y : Mat) :
    Integrable (fun l : E4 => (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, trace (X * (gammaE ν * leadProp l * gammaE μ * leadProp l * gammaE ν) * Y)) ∧
    ∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, trace (X * (gammaE ν * leadProp l * gammaE μ * leadProp l * gammaE ν) * Y) =
        ((∫ l : E4, leadWeight s (sqE l) * sqE l : ℝ) : ℂ) * trace (X * gammaE μ * Y) := by
  have hc : ∀ i j, Integrable fun l : E4 => ((leadWeight s (sqE l) * (l i * l j) : ℝ) : ℂ) :=
    fun i j => (leadWeight_integrable hs i j).ofReal
  have hq : Integrable fun l : E4 => ((leadWeight s (sqE l) * sqE l : ℝ) : ℂ) := by
    refine (integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => hc i i).congr
      (Filter.Eventually.of_forall fun l => ?_)
    simp only [sqE, Finset.mul_sum, sq]
    push_cast; rfl
  have e : ∀ l : E4, (Real.exp (-(s * sqE l)) : ℂ) *
      ∑ ν, trace (X * (gammaE ν * leadProp l * gammaE μ * leadProp l * gammaE ν) * Y) =
      2 * trace (X * gammaE μ * Y) * ((leadWeight s (sqE l) * sqE l : ℝ) : ℂ) -
        ∑ α, 4 * trace (X * gammaE α * Y) *
          ((leadWeight s (sqE l) * (l μ * l α) : ℝ) : ℂ) := fun l => by
    rw [lead_trace, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · unfold leadWeight; push_cast; ring
    · exact Finset.sum_congr rfl fun α _ => by unfold leadWeight; push_cast; ring
  have i1 := hq.const_mul (2 * trace (X * gammaE μ * Y))
  have i2 := integrable_finsetSum Finset.univ fun α (_ : α ∈ Finset.univ) =>
    (hc μ α).const_mul (4 * trace (X * gammaE α * Y))
  refine ⟨(i1.sub i2).congr (Filter.Eventually.of_forall fun l => (e l).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_sub i1 i2, integral_const_mul,
    integral_finsetSum _ fun α _ => (hc μ α).const_mul _]
  have h2 : ∀ α, ∫ l : E4, 4 * trace (X * gammaE α * Y) *
      ((leadWeight s (sqE l) * (l μ * l α) : ℝ) : ℂ) = 4 * trace (X * gammaE α * Y) *
        ((if μ = α then 1 / 4 * ∫ l : E4, leadWeight s (sqE l) * sqE l else 0 : ℝ) : ℂ) :=
    fun α => by
      rw [integral_const_mul, integral_complex_ofReal, integral_two_components
        (measurable_leadWeight s) fun i => by simpa only [sq] using leadWeight_integrable hs i i]
  simp only [h2]
  rw [Finset.sum_eq_single μ (fun α _ h => by simp [Ne.symm h]) (by simp), ite_eq_left rfl,
    integral_complex_ofReal]
  push_cast; ring

/-! ### The vertex -/

/-- **A photon around one vertex** at a small photon parameter: its leading term is `1 / (4 s)`
times the vertex. -/
theorem vertex_lead : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (κ κ' : E4) (μ : Fin 4) (X Y : Mat),
    ‖(4 * (Real.pi : ℂ) ^ 2)⁻¹ * (∫ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * ∑ ν, trace (X *
      (gammaE ν * lineProp (κ + l) * gammaE μ * lineProp (κ' + l) * gammaE ν) * Y)) -
        1 / (4 * s) * trace (X * gammaE μ * Y)‖ ≤
      C * (‖X‖ * ‖Y‖) * ((1 + ‖κ‖ + ‖κ'‖) / √s) := by
  obtain ⟨A, hA, hr⟩ := gauss_vertexRest
  obtain ⟨B, hB, hl⟩ := lead_radial
  refine ⟨16 * 900 * A + 4 * B, by positivity, fun s hs κ κ' μ X Y => ?_⟩
  set P : Fin 4 → E4 → Mat := fun ν l =>
    gammaE ν * lineProp (κ + l) * gammaE μ * lineProp (κ' + l) * gammaE ν with hP
  set Q : Fin 4 → E4 → Mat := fun ν l =>
    gammaE ν * leadProp l * gammaE μ * leadProp l * gammaE ν with hQ
  have hκ := norm_nonneg κ
  have hκ' := norm_nonneg κ'
  have hsq : 0 < √s := Real.sqrt_pos.2 hs.1
  obtain ⟨li, lv⟩ := lead_integral hs.1 μ X Y
  have hmS : ∀ κ : E4, MatM fun l : E4 => lineProp (κ + l) := fun κ =>
    lineProp_measurable.comp (measurable_const_add κ)
  have hmL : MatM leadProp := by
    unfold leadProp slashE castE
    exact MatM.smul (Complex.measurable_ofReal.comp
      (continuous_sqE.measurable.const_add 1).inv) (MatM.sum _ fun i _ =>
        MatM.smul (Complex.measurable_ofReal.comp (measurable_pi_apply i)) (MatM.const _))
  have hm : Measurable fun l : E4 => ∑ ν, trace (X * (P ν l - Q ν l) * Y) :=
    Finset.measurable_fun_sum _ fun ν _ => (((MatM.const X).mul
      (((((MatM.const _).mul (hmS κ)).mul (MatM.const _)).mul (hmS κ')).mul (MatM.const _) |>.sub
        ((((MatM.const _).mul hmL).mul (MatM.const _)).mul hmL |>.mul (MatM.const _)))).mul
          (MatM.const Y)).trace
  have hd := gauss_norm hm (G := fun l => 16 * 900 * (‖X‖ * ‖Y‖) * (1 + ‖κ‖ + ‖κ'‖) *
      vertexRest κ κ' l) (by
    filter_upwards [ae_generic κ κ'] with l hz
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (4 * (‖X‖ * (900 * (1 + ‖κ‖ + ‖κ'‖) * vertexRest κ κ' l) * ‖Y‖)) fun ν _ => ?_).trans_eq
        (by simp; ring))
    refine (mat_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_four)
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (vertex_rest_le hz.2.1 hz.2.2 (by simpa using hz.1) ν μ) (norm_nonneg _)))
    (gauss_const_mul (by positivity) (hr s hs κ κ'))
  have e : ∀ l : E4, (Real.exp (-(s * sqE l)) : ℂ) * ∑ ν, trace (X * P ν l * Y) =
      (Real.exp (-(s * sqE l)) : ℂ) * ∑ ν, trace (X * (P ν l - Q ν l) * Y) +
        (Real.exp (-(s * sqE l)) : ℂ) * ∑ ν, trace (X * Q ν l * Y) := fun l => by
    simp only [mul_sub, sub_mul, trace_sub, Finset.sum_sub_distrib]
    ring
  set M : ℝ := ∫ l : E4, leadWeight s (sqE l) * sqE l with hM
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.1.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add hd.1 li, lv]
  have e2 : ∀ J T : ℂ, (4 * (Real.pi : ℂ) ^ 2)⁻¹ * (J + (M : ℂ) * T) - 1 / (4 * s) * T =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ * (J + ((M - Real.pi ^ 2 / s : ℝ) : ℂ) * T) := fun J T => by
    push_cast; field_simp; ring
  rw [e2]
  refine (norm_quarter_mul _).trans ((norm_add_le _ _).trans ?_)
  have t1 : ‖trace (X * gammaE μ * Y)‖ ≤ 4 * (‖X‖ * ‖Y‖) :=
    (mat_trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_gamma_le _ _) (norm_nonneg _))) zero_le_four)
  have t2 := (norm_integral_le_integral_norm _).trans hd.2
  have t3 : ‖((M - Real.pi ^ 2 / s : ℝ) : ℂ) * trace (X * gammaE μ * Y)‖ ≤
      B / √s * (4 * (‖X‖ * ‖Y‖)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hl s hs.1) t1 (norm_nonneg _) (by positivity)
  refine (add_le_add t2 t3).trans ?_
  have hx : 0 ≤ B / √s * (4 * (‖X‖ * ‖Y‖)) * (‖κ‖ + ‖κ'‖) := by positivity
  calc _ ≤ 16 * 900 * (‖X‖ * ‖Y‖) * (1 + ‖κ‖ + ‖κ'‖) * (A / √s) +
        B / √s * (4 * (‖X‖ * ‖Y‖)) * (1 + (‖κ‖ + ‖κ'‖)) := by linarith
    _ = _ := by ring

end QED.FourLoop.OpenPhoton

end
