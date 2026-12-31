module

public import QED.FourLoop.MuonTau.ReduceIa.Nested

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory QED.WickModel QED.ChainProof.HCLimit QED.ChainProof.RepsIntBB
open QED.TwoLoop.NestedVPFubiniBound
open QED.OneLoop (energyFirstIntegral)

namespace QED.ChainPilot.Energy

/-- The joint integrand of independent bubbles multiplied by an outer function. -/
def mixedTerm {n : ℕ} (B : Fin n → Params) (a : Fin n → Pair)
    (O : Vec → ℂ) (ℓ : Fin (n+1) → Vec) : ℂ :=
  O (ℓ 0) * ∏ i, vacuumPolarizationIntegrand (B i) (B i).ε (ℓ 0) (ℓ i.succ) (a i).1 (a i).2

/-- Absolute integrability in the real energies alone at each fixed spatial momentum. -/
theorem mixed_energy_int {n : ℕ} (B : Fin n → Params) (hp : ∀ i, Regular (B i))
    (a : Fin n → Pair) (O : Vec → ℂ) (w : Spatial) (v : Fin n → Spatial)
    (hO : StronglyMeasurable (fun t : ℝ => O (Fin.cons t w)))
    (dO : DecaysLike (fun t : ℝ => O (Fin.cons t w)) (4*n+6)) :
    Integrable fun τ : Fin (n+1) → ℝ =>
      mixedTerm B a O (fun i => Fin.cons (τ i) ((Fin.cons w v : Fin (n+1) → Spatial) i)) := by
  choose c hc hb using fun i => exists_norm_vpIntegrand_cons_le (B i) (hp i).he (v i) w (a i).1 (a i).2
  obtain ⟨D, hD⟩ := dO.mono (n' := (n : ℤ) + 2) (by omega)
  have hD₀ := DecaysLike.const_nonneg hD
  have haxis : Integrable axis := integrable_inv_one_add_abs_pow (by decide)
  have hprod := Integrable.fintype_prod (μ := fun _ : Fin (n+1) => (volume : Measure ℝ))
    (f := fun _ => axis) fun _ => haxis
  rw [← volume_pi] at hprod
  refine (hprod.const_mul (D * ∏ i, c i)).mono' ?_ (Filter.Eventually.of_forall fun τ => ?_)
  · unfold mixedTerm
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine ((hO.comp_measurable (measurable_pi_apply 0)).mul ?_).aestronglyMeasurable
    refine Finset.stronglyMeasurable_fun_prod _ fun i _ => ?_
    exact (continuous_vpIntegrand_comp (B i) (hp i).he
      (continuous_cons_fst (continuous_apply 0) continuous_const)
      (continuous_cons_fst (continuous_apply i.succ) continuous_const) (a i).1 (a i).2).stronglyMeasurable
  simp only [mixedTerm, Fin.cons_zero, Fin.cons_succ, norm_mul, norm_prod]
  have hh (i : Fin n) :
      ‖vacuumPolarizationIntegrand (B i) (B i).ε (Fin.cons (τ 0) w)
        (Fin.cons (τ i.succ) (v i)) (a i).1 (a i).2‖ ≤
        c i * ((1 + |τ 0|) * axis (τ i.succ)) := by
    refine (hb i (τ i.succ) (τ 0)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (hc i)
    calc
      _ ≤ ((1 + |τ 0|) * (1 + |τ i.succ|)⁻¹) * (1 + |τ i.succ|)⁻¹ :=
        mul_le_mul_of_nonneg_right (inv_one_add_abs_add_le _ _) (by positivity)
      _ = _ := by rw [axis, ← inv_pow]; ring
  have hnorm : ‖O (Fin.cons (τ 0) w)‖ ≤ D * (1 + |τ 0|) ^ (-((n:ℤ)+2)) := hD (τ 0)
  have h₀ : 0 < (1 + |τ 0|) := by positivity
  calc
    _ ≤ (D * (1 + |τ 0|) ^ (-((n:ℤ)+2))) *
        ∏ i, c i * ((1 + |τ 0|) * axis (τ i.succ)) := by
      gcongr
      exact hh _
    _ = D * (∏ i, c i) * (∏ i : Fin (n+1), axis (τ i)) := by
      rw [Fin.prod_univ_succ, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (1 + |τ 0|) ^ (-((n:ℤ)+2)) =
        (1 + |τ 0|) ^ (-(n:ℤ)) * (1 + |τ 0|) ^ (-(2:ℤ)) by
          rw [← zpow_add₀ h₀.ne']; congr 1; omega]
      rw [zpow_neg, zpow_natCast, show (1 + |τ 0|) ^ (-(2:ℤ)) = axis (τ 0) by
        rw [axis, zpow_neg, zpow_ofNat]]
      field_simp
    _ = _ := rfl

/-- Separate the real energies for one term with independently regulated bubbles. -/
theorem mixed_separate {n : ℕ} (B : Fin n → Params) (hp : ∀ i, Regular (B i))
    (a : Fin n → Pair) (O : Vec → ℂ) (w : Spatial) (v : Fin n → Spatial)
    (hO : StronglyMeasurable (fun t : ℝ => O (Fin.cons t w)))
    (dO : DecaysLike (fun t : ℝ => O (Fin.cons t w)) (4*n+6)) :
    (∫ τ : Fin (n+1) → ℝ,
      mixedTerm B a O (fun i => Fin.cons (τ i) ((Fin.cons w v : Fin (n+1) → Spatial) i))) =
    ∫ t : ℝ, O (Fin.cons t w) * ∏ i, slice (B i) w (a i) t (v i) := by
  obtain ⟨hi, he⟩ := split_succ _ (mixed_energy_int B hp a O w v hO dO)
  rw [he, integral_prod _ hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [mixedTerm, Fin.cons_zero, Fin.cons_succ]
  rw [integral_const_mul, volume_pi, integral_fintype_prod_eq_prod
    (fun i (x : ℝ) => vacuumPolarizationIntegrand (B i) (B i).ε (Fin.cons t w)
      (Fin.cons x (v i)) (a i).1 (a i).2)]
  rfl

/-- The remaining outer energy integral of the independently integrated bubbles is genuine. -/
theorem mixed_remaining {n : ℕ} (B : Fin n → Params) (hp : ∀ i, Regular (B i))
    (a : Fin n → Pair) (O : Vec → ℂ) (w : Spatial)
    (hO : StronglyMeasurable (fun t : ℝ => O (Fin.cons t w)))
    (dO : DecaysLike (fun t : ℝ => O (Fin.cons t w)) (4*n+6)) :
    Integrable fun t => O (Fin.cons t w) * ∏ i, full (B i) w (a i) t := by
  have h := prod_decay (fun i => full (B i) w (a i)) (fun i => full_decays (hp i) w (a i))
  exact time_int (hO.mul (Finset.stronglyMeasurable_fun_prod _ fun i _ => full_meas (hp i) w (a i)))
    ((dO.mul h).mono (by omega))

/-- The total joint energy-first integral reduces to the nested full bubbles. The integrability
premise refers to the sum, so no joint spacetime integrability of separate summands is needed. -/
theorem mixed_joint_value {ι : Type} [Fintype ι] {n : ℕ}
    (B : ι → Fin n → Params) (hp : ∀ j i, Regular (B j i)) (a : ι → Fin n → Pair)
    (O : ι → Vec → ℂ)
    (hO : ∀ j w, StronglyMeasurable (fun t : ℝ => O j (Fin.cons t w)))
    (dO : ∀ j w, DecaysLike (fun t : ℝ => O j (Fin.cons t w)) (4*n+6))
    (hj : TwoLoop.jointEnergyFirstIntegrable (n+1) (fun ℓ => ∑ j, mixedTerm (B j) (a j) (O j) ℓ)) :
    TwoLoop.jointEnergyFirstIntegral (n+1) (fun ℓ => ∑ j, mixedTerm (B j) (a j) (O j) ℓ) =
      energyFirstIntegral (fun k => ∑ j, O j k * ∏ i, piEps (B j i) k (a j i)) := by
  let f := fun v : Fin (n+1) → Spatial => ∫ τ : Fin (n+1) → ℝ,
    ∑ j, mixedTerm (B j) (a j) (O j) (fun i => Fin.cons (τ i) (v i))
  have hf : Integrable f := hj.2
  have hs (w : Spatial) (v : Fin n → Spatial) : f (Fin.cons w v) =
      ∑ j, ∫ t : ℝ, O j (Fin.cons t w) * ∏ i, slice (B j i) w (a j i) t (v i) := by
    unfold f
    rw [integral_finsetSum _ fun j _ => mixed_energy_int (B j) (hp j) (a j) (O j) w v (hO j w) (dO j w)]
    exact Finset.sum_congr rfl fun j _ =>
      mixed_separate (B j) (hp j) (a j) (O j) w v (hO j w) (dO j w)
  obtain ⟨hi, he⟩ := split_succ f hf
  change (∫ v, f v) = _
  rw [he, integral_prod _ hi]
  unfold energyFirstIntegral
  apply integral_congr_ae
  filter_upwards [(integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1] with w hw
  simp only [hs] at hw ⊢
  rw [mixed_iterated B hp w a (fun j t => O j (Fin.cons t w)) (fun j => hO j w)
    (fun j => dO j w) hw]
  change _ = ∫ t : ℝ, ∑ j, O j (Fin.cons t w) * ∏ i, full (B j i) w (a j i) t
  rw [integral_finsetSum _ fun j _ => mixed_remaining (B j) (hp j) (a j)
      (O j) w (hO j w) (dO j w)]

end QED.ChainPilot.Energy
end
end
