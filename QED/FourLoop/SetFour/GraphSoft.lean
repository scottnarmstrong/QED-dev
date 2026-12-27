/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtProjLines
public import QED.TotalProof.LblEuclidSoft
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# A singular line next to a slowly varying integrand

Let `G ≥ 0` be an integrable function of `n + 1` four-momenta which changes by at most a constant
factor when the momentum `s` moves by a vector of length at most one. Then `G` stays integrable
after multiplication by `u (ℓ s + c ℓ)`, if `c` does not depend on the momentum `s` and `u` is
bounded outside the unit ball and integrable on it (`integrable_mul_soft`).

`majorant_step`: the majorant of the power counting has this property for every momentum.
`integrable_two_soft`: so it stays integrable with the factors `(1 + ‖k‖⁻¹) ^ 3` for `k = ℓ 0` and
`k = ℓ 0 + ℓ 1`.
-/

@[expose] public section

open MeasureTheory Set Metric Module
open scoped ENNReal

namespace QED.FourLoop.Ring

/-- One momentum: the average over the unit ball around the singular point. -/
theorem lintegral_mul_soft {g u : (Fin 4 → ℝ) → ℝ≥0∞} (hg : Measurable g) (hu : Measurable u)
    {C D : ℝ≥0∞} (hC : ∀ k h, ‖h‖ ≤ 1 → g (k + h) ≤ C * g k) (hD : ∀ k, 1 ≤ ‖k‖ → u k ≤ D)
    (x : Fin 4 → ℝ) :
    ∫⁻ k, g k * u (k + x) ≤
      (D + C * C * (∫⁻ k in ball (0 : Fin 4 → ℝ) 1, u k) *
        (volume (ball (0 : Fin 4 → ℝ) 1))⁻¹) * ∫⁻ k, g k := by
  set A := ∫⁻ k in ball (0 : Fin 4 → ℝ) 1, u k
  set v := volume (ball (0 : Fin 4 → ℝ) 1)
  have hv0 : v ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hv1 : v ≠ ∞ := measure_ball_lt_top.ne
  have hum : Measurable fun k => u (k + x) := hu.comp (measurable_id.add_const x)
  -- the value at the singular point
  have h1 : g (-x) * v ≤ C * ∫⁻ k, g k := by
    calc g (-x) * v = ∫⁻ _ in ball (-x) 1, g (-x) := by
          rw [setLIntegral_const, Measure.addHaar_ball_center]
      _ ≤ ∫⁻ k in ball (-x) 1, C * g k := by
          refine setLIntegral_mono (hg.const_mul C) fun k hk => ?_
          have h := hC k (-x - k) (by
            rw [← dist_eq_norm, dist_comm]
            exact (mem_ball.1 hk).le)
          rwa [add_sub_cancel] at h
      _ ≤ ∫⁻ k, C * g k := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul _ hg
  have h2 : ∫⁻ k in ball (-x) 1, g k * u (k + x) ≤ C * g (-x) * A := by
    calc _ ≤ ∫⁻ k in ball (-x) 1, C * g (-x) * u (k + x) := by
          refine setLIntegral_mono (hum.const_mul _) fun k hk => ?_
          have h := hC (-x) (k + x) (by simpa [dist_eq_norm] using (mem_ball.1 hk).le)
          rw [show -x + (k + x) = k by abel] at h
          gcongr
      _ = C * g (-x) * ∫⁻ k in ball (-x) 1, u (k + x) := lintegral_const_mul _ hum
      _ = _ := by
          congr 1
          change _ = ∫⁻ k in ball (0 : Fin 4 → ℝ) 1, u k
          rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
            ← lintegral_add_right_eq_self ((ball (0 : Fin 4 → ℝ) 1).indicator u) x]
          refine lintegral_congr fun k => ?_
          have e : k ∈ ball (-x) 1 ↔ k + x ∈ ball (0 : Fin 4 → ℝ) 1 := by simp [dist_eq_norm]
          by_cases hk : k ∈ ball (-x) 1
          · rw [indicator_of_mem hk, indicator_of_mem (e.1 hk)]
          · rw [indicator_of_notMem hk, indicator_of_notMem fun h => hk (e.2 h)]
  have h3 : ∫⁻ k in (ball (-x) 1)ᶜ, g k * u (k + x) ≤ D * ∫⁻ k, g k := by
    calc _ ≤ ∫⁻ k in (ball (-x) 1)ᶜ, D * g k := by
          refine setLIntegral_mono (hg.const_mul D) fun k hk => ?_
          rw [mul_comm]
          refine mul_le_mul_left (hD _ ?_) _
          simpa [dist_eq_norm] using hk
      _ ≤ ∫⁻ k, D * g k := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul _ hg
  rw [← lintegral_add_compl _ (measurableSet_ball (x := -x) (ε := 1)), add_comm, add_mul]
  refine add_le_add h3 (h2.trans ?_)
  have h4 : g (-x) ≤ C * (∫⁻ k, g k) * v⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (.inl hv0) (.inl hv1)).2 h1
  calc C * g (-x) * A ≤ C * (C * (∫⁻ k, g k) * v⁻¹) * A := by gcongr
    _ = _ := by ring

/-- **A singular line next to a slowly varying integrand.** -/
theorem integrable_mul_soft {n : ℕ} (s : Fin (n + 1)) {G : (Fin (n + 1) → Fin 4 → ℝ) → ℝ}
    (hG : Measurable G) (h0 : ∀ ℓ, 0 ≤ G ℓ) {C : ℝ}
    (hC : ∀ ℓ h, ‖h‖ ≤ 1 → G (Function.update ℓ s (ℓ s + h)) ≤ C * G ℓ) (hI : Integrable G)
    {u : (Fin 4 → ℝ) → ℝ} (hu : Measurable u) (hu0 : ∀ k, 0 ≤ u k) (hu1 : IntegrableOn u (ball 0 1))
    {D : ℝ} (hD : ∀ k, 1 ≤ ‖k‖ → u k ≤ D) {c : (Fin (n + 1) → Fin 4 → ℝ) → Fin 4 → ℝ}
    (hc : Measurable c)
    (hcs : ∀ ℓ k, c (Function.update ℓ s k) = c ℓ) :
    Integrable fun ℓ => G ℓ * u (ℓ s + c ℓ) := by
  have hm : Measurable fun ℓ => G ℓ * u (ℓ s + c ℓ) :=
    hG.mul (hu.comp ((measurable_pi_apply s).add hc))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ℓ => mul_nonneg (h0 ℓ) (hu0 _))]
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Fin 4 → ℝ) s).symm
  set T := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin 4 → ℝ) s).symm
  have hT (k : Fin 4 → ℝ) (z : Fin n → Fin 4 → ℝ) : T (k, z) = s.insertNth k z := rfl
  have hup (k h : Fin 4 → ℝ) (z : Fin n → Fin 4 → ℝ) :
      T (h, z) = Function.update (T (k, z)) s h := by
    rw [hT, hT, Fin.update_insertNth]
  set K := ENNReal.ofReal D + ENNReal.ofReal C * ENNReal.ofReal C *
    (∫⁻ k in ball (0 : Fin 4 → ℝ) 1, ENNReal.ofReal (u k)) * (volume (ball (0 : Fin 4 → ℝ) 1))⁻¹
  have hK : K ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_) ?_⟩
    · exact ((hasFiniteIntegral_iff_ofReal (.of_forall hu0)).1 hu1.2).ne
    · exact ENNReal.inv_ne_top.2 (measure_ball_pos _ _ one_pos).ne'
  have hle (z : Fin n → Fin 4 → ℝ) :
      ∫⁻ k, ENNReal.ofReal (G (T (k, z)) * u (T (k, z) s + c (T (k, z)))) ≤
      K * ∫⁻ k, ENNReal.ofReal (G (T (k, z))) := by
    have h1 (k : Fin 4 → ℝ) : ENNReal.ofReal (G (T (k, z)) * u (T (k, z) s + c (T (k, z)))) =
        ENNReal.ofReal (G (T (k, z))) * ENNReal.ofReal (u (k + c (T (0, z)))) := by
      rw [ENNReal.ofReal_mul (h0 _), show T (k, z) s = k by simp [hT], hup 0 k z, hcs]
    simp only [h1]
    refine lintegral_mul_soft (g := fun k => ENNReal.ofReal (G (T (k, z))))
      (u := fun k => ENNReal.ofReal (u k)) ?_ hu.ennreal_ofReal (fun k h hh => ?_)
      (fun k hk => ENNReal.ofReal_le_ofReal (hD k hk)) _
    · exact (hG.comp (T.measurable.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
    · have h2 := hC (T (k, z)) h hh
      rw [show T (k, z) s = k by simp [hT], ← hup k (k + h) z] at h2
      rw [mul_comm, ← ENNReal.ofReal_mul (h0 _), mul_comm]
      exact ENNReal.ofReal_le_ofReal h2
  rw [← e.lintegral_comp_emb T.measurableEmbedding, Measure.volume_eq_prod, lintegral_prod_symm']
  · refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const_mul' _ _ hK]
    refine ENNReal.mul_lt_top hK.lt_top ?_
    have h3 := (hasFiniteIntegral_iff_ofReal (.of_forall h0)).1 hI.2
    rw [← e.lintegral_comp_emb T.measurableEmbedding, Measure.volume_eq_prod, lintegral_prod_symm'] at h3
    · exact h3
    · exact (hG.comp T.measurable).ennreal_ofReal
  · exact (hm.comp T.measurable).ennreal_ofReal

/-! ### The majorant of the power counting -/

open QED.ChainProof.SetECtProj

/-- The factor of a line of the open electron at rest and of its derivative. -/
noncomputable def soft (k : Fin 4 → ℝ) : ℝ := (1 + ‖k‖⁻¹) ^ 3

theorem one_le_soft (k : Fin 4 → ℝ) : 1 ≤ soft k :=
  one_le_pow₀ (le_add_of_nonneg_right (inv_nonneg.2 (norm_nonneg k)))

theorem soft_neg (k : Fin 4 → ℝ) : soft (-k) = soft k := by rw [soft, soft, norm_neg]

theorem measurable_soft : Measurable soft := by unfold soft; fun_prop

theorem soft_le {k : Fin 4 → ℝ} (hk : 1 ≤ ‖k‖) : soft k ≤ 8 := by
  have h := inv_le_one_of_one_le₀ hk
  have h0 := inv_nonneg.2 (norm_nonneg k)
  calc soft k ≤ (1 + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = 8 := by norm_num

theorem integrableOn_soft : IntegrableOn soft (ball 0 1) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 8) (α := 3) (by simp) (by simp; norm_num) ?_
    measurable_soft.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (Measure.ae_ne volume 0)]
    with k hk h0
  have hn : 0 < ‖k‖ := norm_pos_iff.2 h0
  have h1 : 1 ≤ ‖k‖⁻¹ := one_le_inv₀ hn |>.2 (mem_ball_zero_iff.1 hk).le
  rw [Real.norm_of_nonneg (zero_le_one.trans (one_le_soft k)), Real.rpow_neg hn.le,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc soft k ≤ (2 * ‖k‖⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = 8 * (‖k‖ ^ 3)⁻¹ := by rw [mul_pow, inv_pow]; norm_num

variable {L : ℕ} {ι : Type*} [Fintype ι]

theorem measurable_maj (S : ProjLines L ι) (d : ι → ℕ) :
    Measurable (S.maj d : (Fin L → Fin 4 → ℝ) → ℝ) := by
  unfold ProjLines.maj
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have h : Measurable fun ℓ : Fin L → Fin 4 → ℝ => 1 + ‖rowv (S.row i) ℓ‖ :=
    ((continuous_rowv _).norm.const_add 1).measurable
  exact (h.pow_const _).mul (h.pow_const _).inv

/-- **The majorant varies slowly** with every momentum. -/
theorem majorant_step (S : ProjLines L ι) (d : ι → ℕ) (s : Fin L) : ∃ C, 0 ≤ C ∧
    ∀ (ℓ : Fin L → Fin 4 → ℝ) (h : Fin 4 → ℝ), ‖h‖ ≤ 1 →
      S.maj d (Function.update ℓ s (ℓ s + h)) ≤ C * S.maj d ℓ := by
  set R : ι → ℝ := fun i => 1 + |(S.row i s : ℝ)|
  have hR (i) : 0 < R i := by positivity
  refine ⟨∏ i, (R i ^ d i * R i ^ 2), Finset.prod_nonneg fun i _ => by positivity,
    fun ℓ h hh => ?_⟩
  unfold ProjLines.maj
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have e : rowv (S.row i) (Function.update ℓ s (ℓ s + h)) =
      rowv (S.row i) ℓ + (S.row i s : ℝ) • h := by
    unfold rowv
    have e1 := Finset.sum_erase_add Finset.univ (fun s => (S.row i s : ℝ) • ℓ s)
      (Finset.mem_univ s)
    rw [← e1, ← Finset.sum_erase_add _ _ (Finset.mem_univ s), Function.update_self, smul_add,
      ← add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e]
  set k := rowv (S.row i) ℓ
  have hs : ‖(S.row i s : ℝ) • h‖ ≤ |(S.row i s : ℝ)| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hh
  have h1 : 1 + ‖k + (S.row i s : ℝ) • h‖ ≤ R i * (1 + ‖k‖) := by
    have := norm_add_le k ((S.row i s : ℝ) • h)
    have := mul_nonneg (abs_nonneg (S.row i s : ℝ)) (norm_nonneg k)
    simp only [R]
    nlinarith
  have h2 : 1 + ‖k‖ ≤ R i * (1 + ‖k + (S.row i s : ℝ) • h‖) := by
    have h3 := norm_sub_le (k + (S.row i s : ℝ) • h) ((S.row i s : ℝ) • h)
    rw [add_sub_cancel_right] at h3
    have := mul_nonneg (abs_nonneg (S.row i s : ℝ)) (norm_nonneg (k + (S.row i s : ℝ) • h))
    simp only [R]
    nlinarith
  have h4 : ((1 + ‖k + (S.row i s : ℝ) • h‖) ^ 2)⁻¹ ≤ R i ^ 2 * ((1 + ‖k‖) ^ 2)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_right_comm, ← mul_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ (by positivity) h2 2
  calc _ ≤ (R i * (1 + ‖k‖)) ^ d i * (R i ^ 2 * ((1 + ‖k‖) ^ 2)⁻¹) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) h4 (by positivity)
          (by have := hR i; positivity)
    _ = _ := by rw [mul_pow]; ring

/-- **Two singular lines next to the majorant.** -/
theorem integrable_two_soft {n : ℕ} (S : ProjLines (n + 2) ι) (d : ι → ℕ)
    (h : Integrable (S.maj d : (Fin (n + 2) → Fin 4 → ℝ) → ℝ)) :
    Integrable fun ℓ : Fin (n + 2) → Fin 4 → ℝ => S.maj d ℓ * soft (ℓ 0) * soft (ℓ 0 + ℓ 1) := by
  have hs0 (k : Fin 4 → ℝ) : 0 ≤ soft k := zero_le_one.trans (one_le_soft k)
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  obtain ⟨C, -, hC⟩ := majorant_step S d 0
  obtain ⟨C', -, hC'⟩ := majorant_step S d 1
  have h1 := integrable_mul_soft 0 (measurable_maj S d) (ProjLines.maj_nonneg d) hC h
    measurable_soft hs0 integrableOn_soft (fun _ => soft_le) (c := fun _ => 0) measurable_const
    fun _ _ => rfl
  simp only [add_zero] at h1
  have h2 := integrable_mul_soft 1
    ((measurable_maj S d).mul (measurable_soft.comp (measurable_pi_apply 0)))
    (fun ℓ => mul_nonneg (ProjLines.maj_nonneg d ℓ) (hs0 _)) (C := C') (fun ℓ h hh => ?_) h1
    measurable_soft hs0 integrableOn_soft (fun _ => soft_le) (c := fun ℓ => ℓ 0)
    (measurable_pi_apply 0) fun ℓ k => Function.update_of_ne h01 ..
  · exact h2.congr (.of_forall fun ℓ => by simp only [add_comm (ℓ 1)]; rfl)
  · simp only [Function.comp_apply, Function.update_of_ne h01, Pi.mul_apply]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC' ℓ h hh) (hs0 _)

end QED.FourLoop.Ring

end
