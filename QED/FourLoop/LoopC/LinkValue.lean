/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkPath
public import QED.FourLoop.LoopC.LinkReal

/-!
# Group IV(c): the coefficient as one integral over four momenta

* `complexAt_fibre`: the integral over the photon momenta at a fixed parameter, with the outer
  energies on the path;
* `complexAt_mean`: the same with the means of the products over the reflection of the loop
  momentum;
* `massValue_eq`: **the coefficient for the loop mass `M`** is one integral over four momenta on the
  path, if the mean of each product is integrable.
-/

@[expose] public section

open Matrix MeasureTheory Complex Set
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton

namespace QED.FourLoop.LoopC

variable {s M : ℝ}

/-! ### Almost every spatial part -/

theorem ae_nS : ∀ᵐ p : Fin 3 → ℝ, 0 < nS p := by
  have h : ∀ᵐ p : Fin 3 → ℝ, p ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h] with p hp
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩

theorem ae_pairs : ∀ᵐ P : (Fin 3 → ℝ) × (Fin 3 → ℝ),
    0 < nS P.1 ∧ 0 < nS P.2 ∧ 0 < nS (P.2 - P.1) := by
  have hT : MeasurePreserving fun P : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (P.1, P.2 - P.1) :=
    (MeasurePreserving.id (volume : Measure (Fin 3 → ℝ))).skew_product (g := fun x y => y - x)
      (by fun_prop) (.of_forall fun x => (measurePreserving_sub_right volume x).map_eq)
  have h1 : ∀ᵐ P : (Fin 3 → ℝ) × (Fin 3 → ℝ), 0 < nS P.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_nS
  have h2 : ∀ᵐ P : (Fin 3 → ℝ) × (Fin 3 → ℝ), 0 < nS P.2 :=
    Measure.quasiMeasurePreserving_snd.ae ae_nS
  filter_upwards [h1, h2, hT.quasiMeasurePreserving.ae h2] with P a b c
  exact ⟨a, b, c⟩

theorem consE_ne {p : Fin 3 → ℝ} (hp : 0 < nS p) (x : ℝ) : consE x p ≠ 0 := by
  intro h
  have : p = 0 := by rw [← tl_consE x p, h]; rfl
  rw [this] at hp
  simp [nS] at hp

/-! ### Fixed parameter -/

/-- An integral over a fibre, one variable after the other. -/
theorem integral_fibre {F : (ℝ × ℝ) × (E4 × E4) → ℂ} (hF : Integrable F) :
    ∫ y, F y = ∫ x, ∫ l, ∫ r, F (x, (l, r)) := by
  refine (integral_prod _ hF).trans (integral_congr_ae ?_)
  filter_upwards [hF.prod_right_ae] with x hx
  exact integral_prod _ hx

/-- **The outer energies on the path**, at a fixed parameter. -/
theorem complexAt_fibre (hM : 1 / 2 < M) (hs : 0 < s) (hi : Integrable (complexAt M s)) :
    ∫ k, complexAt M s k = -(M / (2 * (Real.pi : ℂ) ^ 4)) *
      ∫ P : (Fin 3 → ℝ) × (Fin 3 → ℝ), ∫ y, fibF s M P.1 P.2 (etaP P.1) (etaP P.2) y := by
  have hn : MeasurePreserving fun k : E4 × E4 => (-k.1, -k.2) :=
    (Measure.measurePreserving_neg (volume : Measure E4)).prod
      (Measure.measurePreserving_neg (volume : Measure E4))
  have hg := hn.integrable_comp_of_integrable hi
  rw [← integral_preserving hn hi]
  obtain ⟨-, e⟩ := integral_twoE hg
  refine e.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_pairs] with P ⟨h1, h3, h2⟩
  obtain ⟨a, H⟩ := shifts_path h1 h3 h2
  have H0 : Shifts a P.1 P.2 0 0 := by
    have := H.one
    have := H.three
    have := H.two
    exact ⟨H.pos, le_rfl, le_rfl, by norm_num, by norm_num,
      by nlinarith [sq_nonneg (etaP P.1)], by nlinarith [sq_nonneg (etaP P.2)],
      by nlinarith [sq_nonneg (etaP P.2 - etaP P.1)]⟩
  have η0 : 0 < etaP P.1 := by
    have := Real.sqrt_pos.2 h1
    unfold etaP; positivity
  have pt (x : ℝ × ℝ) : complexAt M s (-consE x.1 P.1, -consE x.2 P.2) =
      -(M / (2 * (Real.pi : ℂ) ^ 4)) * ∫ l, ∫ r, fibF s M P.1 P.2 0 0 (x, (l, r)) := by
    rw [complexAt_eq (by linarith) hs (consE_ne h1 _) (consE_ne h3 _)]
    simp only [fibF, fibM, up_zero]
  calc _ = ∫ x : ℝ × ℝ, -(M / (2 * (Real.pi : ℂ) ^ 4)) *
        ∫ l, ∫ r, fibF s M P.1 P.2 0 0 (x, (l, r)) :=
        integral_congr_ae (.of_forall fun x => pt x)
    _ = _ := by
      rw [integral_const_mul, ← integral_fibre (integrable_fibre hM hs H0),
        move_outer hM hs H η0]

/-- The sum of the means of the products `full lU L`. -/
noncomputable def meanSum (M : ℝ) (L : List Term) (k : Fin 4 → E4) : ℂ :=
  ((full lU L).map fun τ => mean 4 M τ (k, 0)).sum

/-- The weight of the inner photon. -/
noncomputable def weight (s : ℝ) (k : Fin 4 → E4) : ℂ := cexp (-(s * rSq (k 3))) * rSq (k 3)

/-- The integrand on the path with the means. -/
noncomputable def meanTotal (s M : ℝ) (k : Fin 4 → E4) : ℂ :=
  weight s k * meanSum M (lineTerms rU) k +
    8 * (kappaOne s * meanSum M [treeTerm [12, 12, 12]] k -
      kappaTwo s * meanSum M (insTerms [12, 12, 12]) k)

theorem meanTotal_eq (s M : ℝ) (k : Fin 4 → E4) :
    meanTotal s M k = (pathTotal s M k + pathTotal s M (negL k)) / 2 := by
  have h3 : negL k 3 = k 3 := by simp [negL]
  have e1 := sum_mean M (L := lineTerms rU) (fun τ h => List.mem_append_left _
    (List.mem_append_left _ h)) k
  have e2 := sum_mean M (L := [treeTerm [12, 12, 12]]) (fun τ h => List.mem_append_left _
    (List.mem_append_right _ h)) k
  have e3 := sum_mean M (L := insTerms [12, 12, 12]) (fun τ h => List.mem_append_right _ h) k
  rw [meanTotal, meanSum, meanSum, meanSum, e1, e2, e3, pathTotal, pathTotal, h3, weight]
  ring

/-- **The integral of a fibre** with the means of the products. -/
theorem fibre_mean (hM : 1 / 2 < M) (hs : 0 < s) {P : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h₁ : 0 < nS P.1) (h₃ : 0 < nS P.2) (h₂ : 0 < nS (P.2 - P.1))
    (hi : Integrable fun y => meanTotal s M (quadE P y)) :
    ∫ y, meanTotal s M (quadE P y) = ∫ y, fibF s M P.1 P.2 (etaP P.1) (etaP P.2) y := by
  obtain ⟨a, H⟩ := shifts_path h₁ h₃ h₂
  set F := fibF s M P.1 P.2 (etaP P.1) (etaP P.2)
  have hF : Integrable F := integrable_fibre hM hs H
  have hA := volume_preserving_prodAssoc (α₁ := ℝ × ℝ) (β₁ := E4) (γ₁ := E4)
  have iZ := hA.integrable_comp_of_integrable hi
  have iF := hA.integrable_comp_of_integrable hF
  set Q : (ℝ × ℝ) × E4 → ℂ := fun z => ∫ r, F (z.1, (z.2, r)) with hQ
  have iQ : Integrable Q := iF.integral_prod_left
  have hN : MeasurePreserving fun z : (ℝ × ℝ) × E4 => (z.1, -z.2) :=
    (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod
      (Measure.measurePreserving_neg (volume : Measure E4))
  have iQ' := hN.integrable_comp_of_integrable iQ
  have eF : ∫ y, F y = ∫ z, Q z := by
    rw [← integral_preserving hA hF]
    exact integral_prod _ iF
  have pt (z : (ℝ × ℝ) × E4) : ∫ r, meanTotal s M (quadE P (z.1, (z.2, r))) =
      (Q z + Q (z.1, -z.2)) / 2 := by
    have a1 := path_inner hM hs h₁ h₃ h₂ z.1 z.2
    have a2 := path_inner hM hs h₁ h₃ h₂ z.1 (-z.2)
    have e (r : E4) : meanTotal s M (quadE P (z.1, (z.2, r))) =
        (pathTotal s M (quadE P (z.1, (z.2, r))) +
          pathTotal s M (quadE P (z.1, (-z.2, r)))) * (1 / 2) := by
      have : negL (quadE P (z.1, (z.2, r))) = quadE P (z.1, (-z.2, r)) := by
        funext i; fin_cases i <;> simp [negL, quadE]
      rw [meanTotal_eq, this]; ring
    simp only [e]
    rw [integral_mul_const, (a1.add a2).2]
    ring
  calc _ = ∫ z : (ℝ × ℝ) × E4, ∫ r, meanTotal s M (quadE P (z.1, (z.2, r))) := by
        rw [← integral_preserving hA hi]
        exact integral_prod _ iZ
    _ = ∫ z, (Q z + Q (z.1, -z.2)) * (1 / 2) :=
        integral_congr_ae (.of_forall fun z => (pt z).trans (by ring))
    _ = ((∫ z, Q z) + ∫ z, Q z) * (1 / 2) := by
        have h : ∫ z, (Q z + Q (z.1, -z.2)) = (∫ z, Q z) + ∫ z : (ℝ × ℝ) × E4, Q (z.1, -z.2) :=
          integral_add iQ iQ'
        rw [integral_mul_const, h, integral_preserving hN iQ]
    _ = _ := by rw [eF]; ring

/-- **The integral over the photon momenta** at a fixed parameter, on the path. -/
theorem complexAt_mean (hM : 1 / 2 < M) (hs : 0 < s) (hi : Integrable (complexAt M s))
    (hZ : Integrable (meanTotal s M)) :
    ∫ k, complexAt M s k = -(M / (2 * (Real.pi : ℂ) ^ 4)) * ∫ k, meanTotal s M k := by
  obtain ⟨h1, -, h3⟩ := integral_quadE hZ
  rw [complexAt_fibre hM hs hi, h3]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_pairs, h1] with P hP hi
  exact (fibre_mean hM hs hP.1 hP.2.1 hP.2.2 hi).symm

/-! ### The parameter -/

theorem rSq_spec {r : E4} (hr : 0 < nS (tl r)) :
    0 < (rSq r).re ∧ ‖rSq r‖ ≤ 3 * (rSq r).re := by
  obtain ⟨h0, h1, h2⟩ := etaP_spec (tl r)
  have e1 : (rSq r).re = sqE r - etaP (tl r) ^ 2 := dotC_up_re _ _
  have e2 : (rSq r).im = 2 * etaP (tl r) * r 0 := by
    rw [rSq, dotC_up]; simp [-ofReal_sub, -ofReal_mul]
  have e3 := sqE_eq r
  have h3 := norm_le_abs_re_add_abs_im (rSq r)
  have h4 : 0 < (rSq r).re := by rw [e1]; nlinarith [sq_nonneg (r 0)]
  have h5 : |(rSq r).im| ≤ etaP (tl r) ^ 2 + r 0 ^ 2 := by
    rw [e2, abs_le]
    constructor <;> nlinarith [sq_nonneg (etaP (tl r) - r 0), sq_nonneg (etaP (tl r) + r 0)]
  refine ⟨h4, h3.trans ?_⟩
  rw [abs_of_pos h4, e1] at *
  nlinarith [sq_nonneg (r 0)]

theorem ae_inner_path : ∀ᵐ k : Fin 4 → E4, 0 < nS (tl (k 3)) := by
  have h : ∀ᵐ r : E4, 0 < nS (tl r) := by simpa using ae_spatial 0
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure E4)) 3).ae h

theorem measurable_weight : Measurable fun z : ℝ × (Fin 4 → E4) => weight z.1 z.2 := by
  have h : Measurable rSq := by
    have h1 := measurable_up (h := fun r : E4 => etaP (tl r)) (k := fun r => r) (by fun_prop)
      measurable_id
    have h2 : Measurable fun v : Fin 4 → ℂ => dotC v v := by unfold dotC; fun_prop
    exact h2.comp h1
  have h3 : Measurable fun z : ℝ × (Fin 4 → E4) => rSq (z.2 3) :=
    h.comp ((measurable_pi_apply 3).comp measurable_snd)
  unfold weight
  fun_prop

/-- **The integral over the parameter** of the weight is `1`, and its size is bounded. -/
theorem weight_integral {k : Fin 4 → E4} (hk : 0 < nS (tl (k 3))) :
    IntegrableOn (fun s : ℝ => weight s k) (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), weight s k = 1 ∧
      ∫ s in Ioi (0 : ℝ), ‖weight s k‖ ≤ 3 := by
  obtain ⟨h0, h1⟩ := rSq_spec hk
  set z := rSq (k 3) with hz
  have z0 : z ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hre : (-z).re < 0 := by simpa using h0
  have e (s : ℝ) : weight s k = cexp (-z * s) * z := by
    rw [weight, ← hz]; congr 2; ring
  have en (s : ℝ) : ‖weight s k‖ = Real.exp (-z.re * s) * ‖z‖ := by
    rw [e, norm_mul, norm_exp]; congr 2; simp
  simp only [en]
  simp only [e]
  refine ⟨(integrableOn_exp_mul_complex_Ioi hre 0).mul_const z, ?_, ?_⟩
  · rw [integral_mul_const, integral_exp_mul_complex_Ioi hre 0]
    simp [z0]
  · rw [integral_mul_const, integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    rw [neg_div_neg_eq, one_div, inv_mul_le_iff₀ h0]
    linarith

/-- The products with the weight are integrable in all variables. -/
theorem integrable_weight {N : (Fin 4 → E4) → ℂ} (hN : Integrable N) :
    Integrable (fun z : ℝ × (Fin 4 → E4) => weight z.1 z.2 * N z.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × (Fin 4 → E4) => weight z.1 z.2 * N z.2)
      ((volume.restrict (Ioi 0)).prod volume) :=
    measurable_weight.aestronglyMeasurable.mul hN.1.comp_snd
  refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_inner_path] with k hk
    exact (weight_integral hk).1.mul_const _
  · refine (hN.norm.const_mul 3).mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_inner_path] with k hk
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (weight_integral hk).2.2 (norm_nonneg _)

/-! ### The coefficient -/

/-- **The coefficient for the loop mass `M`** as one integral over four momenta on the path, if the
mean of each product is integrable. -/
theorem massValue_eq (hM : 1 / 2 < M)
    (integrable_four : ∀ τ, IsTerm τ → Integrable fun k : Fin 4 → Fin 4 → ℝ => mean 4 M τ (k, 0)) :
    (OpenPhoton.massValue M : ℂ) = (((Real.pi ^ 8)⁻¹ : ℝ) : ℂ) *
      ∫ k : Fin 4 → Fin 4 → ℝ, combine 4 fun τ => mean 4 M τ (k, 0) := by
  have hM0 : 0 < M := by linarith
  have int (L : List Term) (hL : ∀ τ ∈ full lU L, IsTerm τ) : Integrable (meanSum M L) :=
    (integral_sum_list (μ := (volume : Measure (Fin 4 → E4))) (full lU L)
      (f := fun τ k => mean 4 M τ (k, 0)) fun τ hτ => integrable_four τ (hL τ hτ)).1
  have iN := int (lineTerms rU) fun τ h => List.mem_append_left _ (List.mem_append_left _ h)
  have iT := int [treeTerm [12, 12, 12]] fun τ h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  have iS := int (insTerms [12, 12, 12]) fun τ h => List.mem_append_right _ h
  set N := meanSum M (lineTerms rU) with hN
  set T := meanSum M [treeTerm [12, 12, 12]] with hT
  set S := meanSum M (insTerms [12, 12, 12]) with hS
  have iW := integrable_weight iN
  obtain ⟨i1, v1⟩ := integral_kappaOne
  obtain ⟨i2, v2⟩ := integral_kappaTwo
  -- fixed parameter
  have fix : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∫ k, complexAt M s k =
      -(M / (2 * (Real.pi : ℂ) ^ 4)) * ((∫ k, weight s k * N k) +
        ((kappaOne s : ℂ) * (8 * ∫ k, T k) - (kappaTwo s : ℂ) * (8 * ∫ k, S k))) := by
    filter_upwards [(integrable_complexAt_prod hM0).prod_right_ae, iW.prod_right_ae,
      ae_restrict_mem measurableSet_Ioi] with s a1 a2 a3
    have b := ((iT.const_mul (kappaOne s : ℂ)).sub (iS.const_mul (kappaTwo s : ℂ))).const_mul 8
    have iZ : Integrable (meanTotal s M) := a2.add b
    rw [complexAt_mean hM a3 a1 iZ]
    congr 1
    have h1 : ∫ k, meanTotal s M k = (∫ k, weight s k * N k) +
        ∫ k, 8 * ((kappaOne s : ℂ) * T k - (kappaTwo s : ℂ) * S k) := integral_add a2 b
    rw [h1, integral_const_mul, integral_sub (iT.const_mul _) (iS.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  -- the integral over the parameter
  have w : ∫ s in Ioi (0 : ℝ), ∫ k, weight s k * N k = ∫ k, N k := by
    rw [integral_integral_swap iW]
    refine integral_congr_ae ?_
    filter_upwards [ae_inner_path] with k hk
    rw [integral_mul_const, (weight_integral hk).2.1, one_mul]
  have c1 : ∫ s in Ioi (0 : ℝ), (kappaOne s : ℂ) = -(13 / 8) := by
    rw [integral_complex_ofReal, v1]; push_cast; ring
  have c2 : ∫ s in Ioi (0 : ℝ), (kappaTwo s : ℂ) = -(3 / 8) := by
    rw [integral_complex_ofReal, v2]; push_cast; ring
  have j1 := (i1.ofReal (𝕜 := ℂ)).mul_const (8 * ∫ k, T k)
  have j2 := (i2.ofReal (𝕜 := ℂ)).mul_const (8 * ∫ k, S k)
  have total : ∫ s in Ioi (0 : ℝ), ∫ k, complexAt M s k = -(M / (2 * (Real.pi : ℂ) ^ 4)) *
      ((∫ k, N k) + (-(13 / 8) * (8 * ∫ k, T k) - -(3 / 8) * (8 * ∫ k, S k))) := by
    rw [integral_congr_ae fix, integral_const_mul]
    congr 1
    refine (integral_add iW.integral_prod_left (j1.sub j2)).trans ?_
    rw [w]
    congr 1
    refine (integral_sub j1 j2).trans ?_
    rw [← c1, ← c2, ← integral_mul_const, ← integral_mul_const]
    rfl
  -- the combination
  have comb : ∫ k : Fin 4 → Fin 4 → ℝ, combine 4 (fun τ => mean 4 M τ (k, 0)) =
      factor * ((∫ k, N k) + treeCoef 4 * (∫ k, T k) + slashCoef 4 * ∫ k, S k) := by
    have e (k : Fin 4 → Fin 4 → ℝ) : combine 4 (fun τ => mean 4 M τ (k, 0)) =
        factor * (N k + treeCoef 4 * T k + slashCoef 4 * S k) := rfl
    simp only [e]
    have a1 : ∫ k : Fin 4 → E4, (N k + treeCoef 4 * T k + slashCoef 4 * S k) =
        (∫ k, (N k + treeCoef 4 * T k)) + ∫ k, (slashCoef 4 : ℂ) * S k :=
      integral_add (iN.add (iT.const_mul _)) (iS.const_mul _)
    have a2 : ∫ k : Fin 4 → E4, (N k + treeCoef 4 * T k) =
        (∫ k, N k) + ∫ k, (treeCoef 4 : ℂ) * T k := integral_add iN (iT.const_mul _)
    rw [integral_const_mul, a1, a2, integral_const_mul, integral_const_mul]
  have t4 : (treeCoef 4 : ℂ) = -13 := by rw [treeCoef]; push_cast; norm_num
  have s4 : (slashCoef 4 : ℂ) = 3 := by rw [slashCoef]; push_cast; norm_num
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM0.ne'
  rw [massValue_eq_complex hM0, total, comb, t4, s4, factor]
  push_cast
  field_simp
  ring

end QED.FourLoop.LoopC

end
