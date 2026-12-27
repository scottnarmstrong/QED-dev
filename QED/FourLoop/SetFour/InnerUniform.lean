/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerPair
public import QED.FourLoop.SetFour.InnerShell
import QED.ChainProof.SetCMainBFub

/-!
# Group IV(d): a bound of one order of the loop, uniform in the outer momenta

`pair_uniform`: for line momenta of length at most `R`, the energy integral of the difference of two
masses in one order of the loop has an integral over the spatial loop momentum of size at most a
constant times `R⁶`. The constant depends only on `ε`, the masses and the vertices.

After the rotation of the energy the denominator is at least a constant times
`1 + ||L|² + g|`, where `g` is the variance of the line momenta. It has no sign and is at most
`8 R²`. The difference of two masses is then at most `R⁶` times the function `shellWeight g`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### Elementary bounds -/

theorem sqE_le (v : Fin 4 → ℝ) : sqE v ≤ 4 * ‖v‖ ^ 2 := by
  have h (μ) : v μ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v μ) 2
  calc sqE v ≤ ∑ _μ : Fin 4, ‖v‖ ^ 2 := Finset.sum_le_sum fun μ _ => h μ
    _ = _ := by simp

theorem abs_sqM_le (v : Fin 4 → ℝ) : |sqM v| ≤ 4 * ‖v‖ ^ 2 := by
  refine le_trans ?_ (sqE_le v)
  have h : 0 ≤ ∑ l : Fin 3, v l.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sqE, Fin.sum_univ_succ, sqM, abs_le]
  constructor <;> nlinarith [sq_nonneg (v 0)]

theorem norm_meanR_le {U : Fin 4 → Fin 4 → ℝ} {R : ℝ} (hU : ∀ j, ‖U j‖ ≤ R) {x : Fin 3 → ℝ}
    (hx : x ∈ simplex) : ‖meanR U x‖ ≤ R := by
  calc ‖meanR U x‖ ≤ ∑ j, ‖weights x j • U j‖ := norm_sum_le _ _
    _ ≤ ∑ j, weights x j * R := Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_of_nonneg (weights_nonneg hx j)]
        exact mul_le_mul_of_nonneg_left (hU j) (weights_nonneg hx j)
    _ = R := by rw [← Finset.sum_mul, weights_sum, one_mul]

theorem abs_gapM_le {U : Fin 4 → Fin 4 → ℝ} {R : ℝ} (hU : ∀ j, ‖U j‖ ≤ R) {x : Fin 3 → ℝ}
    (hx : x ∈ simplex) : |gapM U x| ≤ 8 * R ^ 2 := by
  have h {v : Fin 4 → ℝ} (hv : ‖v‖ ≤ R) : |sqM v| ≤ 4 * R ^ 2 :=
    (abs_sqM_le v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (by norm_num))
  have h1 : |∑ j, weights x j * sqM (U j)| ≤ 4 * R ^ 2 := by
    calc _ ≤ ∑ j, |weights x j * sqM (U j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, weights x j * (4 * R ^ 2) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (weights_nonneg hx j)]
          exact mul_le_mul_of_nonneg_left (h (hU j)) (weights_nonneg hx j)
      _ = _ := by rw [← Finset.sum_mul, weights_sum, one_mul]
  rw [gapM]
  exact (abs_sub _ _).trans (by linarith [h (norm_meanR_le hU hx)])

theorem norm_realE (v : Fin 4 → ℝ) : ‖realE v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ => ?_
  have h := norm_le_pi_norm v μ
  rw [realE_eq]
  fin_cases μ
  · simpa using h
  all_goals exact (norm_real _).trans_le h

theorem entrySize_slashE (v : Fin 4 → ℂ) :
    entrySize (slashE v) ≤ (∑ μ, entrySize (gammaE μ)) * ‖v‖ := by
  refine (entrySize_sum _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [entrySize_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v μ) (entrySize_nonneg _)

private theorem powers {u R l w : ℝ} (hl : 0 ≤ l) (hR : 1 ≤ R) (hw : 1 ≤ w) (hu : l ≤ u)
    (h : u ≤ 4 * R ∨ (R ≤ u ∧ u ≤ 2 * w)) :
    u ^ 2 * (R + l) ^ 4 ≤ 10000 * R ^ 6 * w ^ 7 ∧ u ^ 2 * (R + l) ^ 3 ≤ 10000 * R ^ 6 * w ^ 5 := by
  have hu0 : 0 ≤ u := hl.trans hu
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have r6 : 1 ≤ R ^ 6 := one_le_pow₀ hR
  rcases h with h | ⟨h1, h2⟩
  · have h5 : R + l ≤ 5 * R := by linarith
    constructor
    · calc u ^ 2 * (R + l) ^ 4 ≤ (4 * R) ^ 2 * (5 * R) ^ 4 := by gcongr
        _ = 10000 * R ^ 6 * 1 := by ring
        _ ≤ _ := by
          have : 1 ≤ w ^ 7 := one_le_pow₀ hw
          gcongr
    · calc u ^ 2 * (R + l) ^ 3 ≤ (4 * R) ^ 2 * (5 * R) ^ 3 := by gcongr
        _ = 2000 * R ^ 5 * 1 := by ring
        _ ≤ _ := by
          have : 1 ≤ w ^ 5 := one_le_pow₀ hw
          have : R ^ 5 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
          gcongr
          norm_num
  · have h5 : R + l ≤ 4 * w := by linarith
    constructor
    · calc u ^ 2 * (R + l) ^ 4 ≤ (2 * w) ^ 2 * (4 * w) ^ 4 := by gcongr
        _ = 1024 * 1 * w ^ 6 := by ring
        _ ≤ _ := by
          have : w ^ 6 ≤ w ^ 7 := pow_le_pow_right₀ hw (by norm_num)
          gcongr
          norm_num
    · calc u ^ 2 * (R + l) ^ 3 ≤ (2 * w) ^ 2 * (4 * w) ^ 3 := by gcongr
        _ = 256 * 1 * w ^ 5 := by ring
        _ ≤ _ := by
          gcongr
          norm_num

variable (H : Fin 4 → Spin) (M M' : ℝ) {ε : ℝ}

/-- **The difference of two masses after the rotation**, uniformly in the line momenta. -/
theorem turnedPair_uniform (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Fin 4 → Fin 4 → ℝ) (R : ℝ),
    1 ≤ R → (∀ j, ‖U j‖ ≤ R) → ∀ x ∈ simplex, ∀ L : Fin 4 → ℝ, L ≠ 0 →
      ‖turnedPair H U M M' ε x L‖ ≤ K * R ^ 6 * shellWeight (gapM U x) L := by
  set G : ℝ := ∑ μ, entrySize (gammaE μ)
  have hG : 0 ≤ G := Finset.sum_nonneg fun μ _ => entrySize_nonneg _
  set B : ℝ := entrySize ((M : ℂ) • (1 : Spin)) + entrySize ((M' : ℂ) • (1 : Spin)) + 2 * G
  have hm := entrySize_nonneg ((M : ℂ) • (1 : Spin))
  have hm' := entrySize_nonneg ((M' : ℂ) • (1 : Spin))
  have hB : 0 ≤ B := by positivity
  set P : ℝ := ∏ j, entrySize (H j)
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => entrySize_nonneg _
  set d : ℝ := entrySize (((M : ℂ) - M') • (1 : Spin))
  have hd : 0 ≤ d := entrySize_nonneg _
  set a : ℝ := (1 + (M ^ 2 + M' ^ 2)) / ε + 1
  have ha : 0 < a := by positivity
  set δ : ℝ := |M ^ 2 - M' ^ 2|
  have hδ : 0 ≤ δ := abs_nonneg _
  refine ⟨(P * B ^ 4 * (4 * δ * a ^ 5) + 4 * (P * (d * B ^ 3)) * a ^ 4) * 10000, by positivity,
    fun U R hR hU x hx L hL => ?_⟩
  have hR0 : 0 < R := by linarith
  -- the numerators
  have each (N : ℝ) (hN : entrySize ((N : ℂ) • (1 : Spin)) ≤ B - 2 * G) (j : Fin 4) :
      entrySize (numE N (realE (U j - meanR U x)) - slashE (castE L)) ≤ B * (R + ‖L‖) := by
    have h1 : ‖realE (U j - meanR U x)‖ ≤ 2 * R := (norm_realE _).trans
      ((norm_sub_le _ _).trans (by linarith [hU j, norm_meanR_le hU hx]))
    have h2 := (entrySize_slashE (realE (U j - meanR U x))).trans (mul_le_mul_of_nonneg_left h1 hG)
    refine (entrySize_sub _ _).trans ((add_le_add ((entrySize_sub _ _).trans (add_le_add hN h2))
      (entrySize_slash L)).trans ?_)
    have hl := norm_nonneg L
    have hB' : 0 ≤ B - 2 * G := by simp only [B]; linarith
    change B - 2 * G + G * (2 * R) + G * ‖L‖ ≤ _
    nlinarith [mul_nonneg hB' (by linarith : 0 ≤ R - 1), mul_nonneg hB' hl, mul_nonneg hG hl]
  -- the denominators
  set s : ℝ := sqE L with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity : 0 < ‖L‖ ^ 2) (lblLoop_norm_sq_le L)
  set y : ℝ := 1 + |s + gapM U x| with hy
  have hy0 : 1 ≤ y := le_add_of_nonneg_right (abs_nonneg _)
  set u := √s
  set w := √y
  have hu2 : u ^ 2 = s := Real.sq_sqrt hs0.le
  have hw2 : w ^ 2 = y := Real.sq_sqrt (by linarith)
  have hu0 : 0 < u := Real.sqrt_pos.mpr hs0
  have hw0 : 1 ≤ w := Real.one_le_sqrt.mpr hy0
  have hw00 : 0 < w := by linarith
  have hlu : ‖L‖ ≤ u := Real.le_sqrt_of_sq_le (lblLoop_norm_sq_le L)
  have hcase : u ≤ 4 * R ∨ (R ≤ u ∧ u ≤ 2 * w) := by
    rcases le_or_gt u (4 * R) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨by linarith, ?_⟩
      have h1 := (abs_le.mp (abs_gapM_le hU hx)).1
      have h2 := le_abs_self (s + gapM U x)
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith
  obtain ⟨p1, p2⟩ := powers (norm_nonneg L) hR hw0 hlu hcase
  have hshell : shellWeight (gapM U x) L = (u ^ 2)⁻¹ * (w ^ 3)⁻¹ := by
    rw [shellWeight, ← hs, hu2, ← hy, Real.rpow_neg (by linarith)]
    congr 2
    rw [show w = y ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow y, ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]
    norm_num
  have low {N : ℝ} (hN : N ^ 2 ≤ M ^ 2 + M' ^ 2) :
      w ^ 2 / a ≤ ‖(s : ℂ) + constAt U N ε x‖ := by
    have h := low_im hε (r := s + gapM U x) (b := N ^ 2) (K := M ^ 2 + M' ^ 2)
      (by rwa [abs_of_nonneg (sq_nonneg _)])
    rw [div_le_iff₀ ha, hw2, mul_comm]
    refine h.trans (le_of_eq (congrArg (fun z => a * ‖z‖) ?_))
    simp only [constAt]
    push_cast
    ring
  have he0 : 0 < w ^ 2 / a := by positivity
  have low₁ := low (N := M) (by nlinarith [sq_nonneg M'])
  have low₂ := low (N := M') (by nlinarith [sq_nonneg M])
  have s₁ := each M (by simp only [B]; linarith)
  have s₂ := each M' (by simp only [B]; linarith)
  have n1 := word_entrySize_le H s₁
  have n2 := word_entrySize_sub H (d := d) s₁ s₂ fun j => le_of_eq (congrArg entrySize (by
    simp only [numE, sub_smul]
    abel))
  have n3 := norm_inv_four_sub he0 low₁ low₂
  have e3 : (s : ℂ) + constAt U M ε x - ((s : ℂ) + constAt U M' ε x) =
      ((M ^ 2 - M' ^ 2 : ℝ) : ℂ) := by
    simp only [constAt]
    push_cast
    ring
  rw [e3, norm_real, Real.norm_eq_abs] at n3
  have n4 : ‖(((s : ℂ) + constAt U M' ε x) ^ 4)⁻¹‖ ≤ ((w ^ 2 / a) ^ 4)⁻¹ := by
    rw [norm_inv, norm_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ he0.le low₂ 4)
  have e1 : turnedPair H U M M' ε x L =
      ringWord H (fun j => numE M (realE (U j - meanR U x)) - slashE (castE L)) *
        ((((s : ℂ) + constAt U M ε x) ^ 4)⁻¹ - (((s : ℂ) + constAt U M' ε x) ^ 4)⁻¹) +
      (ringWord H (fun j => numE M (realE (U j - meanR U x)) - slashE (castE L)) -
        ringWord H fun j => numE M' (realE (U j - meanR U x)) - slashE (castE L)) *
          (((s : ℂ) + constAt U M' ε x) ^ 4)⁻¹ := by
    simp only [turnedPair, turned, hs]
    ring
  have q1 : (R + ‖L‖) ^ 4 / w ^ 10 ≤ 10000 * R ^ 6 * ((u ^ 2)⁻¹ * (w ^ 3)⁻¹) := by
    rw [div_le_iff₀ (by positivity)]
    calc (R + ‖L‖) ^ 4 = (u ^ 2 * (R + ‖L‖) ^ 4) * (u ^ 2)⁻¹ := by field_simp
      _ ≤ (10000 * R ^ 6 * w ^ 7) * (u ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp
  have q2 : (R + ‖L‖) ^ 3 / w ^ 8 ≤ 10000 * R ^ 6 * ((u ^ 2)⁻¹ * (w ^ 3)⁻¹) := by
    rw [div_le_iff₀ (by positivity)]
    calc (R + ‖L‖) ^ 3 = (u ^ 2 * (R + ‖L‖) ^ 3) * (u ^ 2)⁻¹ := by field_simp
      _ ≤ (10000 * R ^ 6 * w ^ 5) * (u ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp
  rw [e1, hshell]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ P * (B * (R + ‖L‖)) ^ 4 * (4 * δ / (w ^ 2 / a) ^ 5) +
        4 * (P * (d * (B * (R + ‖L‖)) ^ 3)) * ((w ^ 2 / a) ^ 4)⁻¹ :=
      add_le_add (mul_le_mul n1 n3 (norm_nonneg _) (by positivity))
        (mul_le_mul n2 n4 (norm_nonneg _) (by positivity))
    _ = P * B ^ 4 * (4 * δ * a ^ 5) * ((R + ‖L‖) ^ 4 / w ^ 10) +
        4 * (P * (d * B ^ 3)) * a ^ 4 * ((R + ‖L‖) ^ 3 / w ^ 8) := by field_simp
    _ ≤ P * B ^ 4 * (4 * δ * a ^ 5) * (10000 * R ^ 6 * ((u ^ 2)⁻¹ * (w ^ 3)⁻¹)) +
        4 * (P * (d * B ^ 3)) * a ^ 4 * (10000 * R ^ 6 * ((u ^ 2)⁻¹ * (w ^ 3)⁻¹)) := by gcongr
    _ = _ := by ring

private theorem fin_cons_real (g : (Fin 4 → ℝ) → ℝ) :
    ∫ L, g L = ∫ p : ℝ × (Fin 3 → ℝ), g (Fin.cons p.1 p.2) := by
  have h := QED.ChainProof.SetCMainB.integral_fin_cons (n := 3) fun L => (g L : ℂ)
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact ofReal_injective h

/-- **The difference of two masses in one order of the loop**: after the energy integral the
integral over the spatial momentum is at most `K R⁶`. -/
theorem pair_uniform (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Fin 4 → Fin 4 → ℝ) (R : ℝ),
    1 ≤ R → (∀ j, ‖U j‖ ≤ R) →
      ∫ v : Fin 3 → ℝ, ‖(∫ t : ℝ, wordAt H U M ε (Fin.cons t v)) -
        ∫ t : ℝ, wordAt H U M' ε (Fin.cons t v)‖ ≤ K * R ^ 6 := by
  obtain ⟨K, hK, hb⟩ := turnedPair_uniform H M M' hε
  obtain ⟨C, hC, hshell⟩ := shell_bound
  refine ⟨6 * (K * C * volume.real simplex), by positivity, fun U R hR hU => ?_⟩
  have hR0 : 0 < R := by linarith
  have hint := (pair_integrable H U M M' hε).norm
  have hleft := hint.integral_prod_left
  -- the energy integral
  have hv : ∀ᵐ v : Fin 3 → ℝ, ‖(∫ t : ℝ, wordAt H U M ε (Fin.cons t v)) -
      ∫ t : ℝ, wordAt H U M' ε (Fin.cons t v)‖ ≤ 6 * ∫ x in simplex, ∫ t : ℝ,
        ‖turnedPair H U M M' ε x ((Fin.cons t v : Fin 4 → ℝ) + drift U x)‖ := by
    filter_upwards [hleft.prod_right_ae] with v hiv
    obtain ⟨-, i1, v1⟩ := integral_wordAt H U M hε v
    obtain ⟨-, i2, v2⟩ := integral_wordAt H U M' hε v
    have e : ∫ x in simplex, ((∫ t : ℝ, turned H U M ε x (Fin.cons t v + drift U x)) -
        ∫ t : ℝ, turned H U M' ε x (Fin.cons t v + drift U x)) = ∫ x in simplex, ∫ t : ℝ,
          turnedPair H U M M' ε x ((Fin.cons t v : Fin 4 → ℝ) + drift U x) :=
      integral_congr_ae (.of_forall fun x =>
        (integral_sub (turn_fey H U M hε x v).2.1 (turn_fey H U M' hε x v).2.1).symm)
    rw [v1, v2, ← mul_sub, ← integral_sub i1 i2, e, norm_mul, norm_mul, norm_I, mul_one,
      Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine norm_integral_le_of_norm_le ?_ (.of_forall fun x => norm_integral_le_integral_norm _)
    exact hiv
  have hx (x : Fin 3 → ℝ) (hx : x ∈ simplex) : ‖∫ v : Fin 3 → ℝ, ∫ t : ℝ,
      ‖turnedPair H U M M' ε x ((Fin.cons t v : Fin 4 → ℝ) + drift U x)‖‖ ≤ K * R ^ 6 * C := by
    rw [Real.norm_of_nonneg (integral_nonneg fun v => integral_nonneg fun t => norm_nonneg _)]
    have i := (moment_pair H U M M' hε x).1
    have i' := i.comp_add_right (drift U x)
    have i'' := ((QED.ChainProof.SetCMainB.integrable_fin_cons_iff _).mp i').norm
    have h1 := fin_cons_real
      (fun L : Fin 4 → ℝ => ‖turnedPair H U M M' ε x (L + drift U x)‖)
    rw [integral_add_right_eq_self (fun L => ‖turnedPair H U M M' ε x L‖)] at h1
    refine ((integral_prod_symm _ i'').symm.trans h1.symm).trans_le ?_
    obtain ⟨j, hj⟩ := hshell (gapM U x)
    calc ∫ L, ‖turnedPair H U M M' ε x L‖ ≤ ∫ L, K * R ^ 6 * shellWeight (gapM U x) L := by
          refine integral_mono_ae i.norm (j.const_mul _) ?_
          filter_upwards [Measure.ae_ne volume (0 : Fin 4 → ℝ)] with L hL
          exact hb U R hR hU x hx L hL
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hj (by positivity)
  calc _ ≤ ∫ v : Fin 3 → ℝ, 6 * ∫ x in simplex, ∫ t : ℝ,
        ‖turnedPair H U M M' ε x ((Fin.cons t v : Fin 4 → ℝ) + drift U x)‖ :=
        integral_mono_of_nonneg (.of_forall fun v => norm_nonneg _)
          (hleft.integral_prod_left.const_mul _) hv
    _ = 6 * ∫ x in simplex, ∫ v : Fin 3 → ℝ, ∫ t : ℝ,
        ‖turnedPair H U M M' ε x ((Fin.cons t v : Fin 4 → ℝ) + drift U x)‖ := by
        rw [integral_const_mul, integral_integral_swap hleft]
    _ ≤ 6 * (K * R ^ 6 * C * volume.real simplex) := by
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (by norm_num)
        exact norm_setIntegral_le_of_norm_le_const isCompact_simplex.measure_lt_top hx
    _ = _ := by ring

end QED.FourLoop.InnerLight

end
