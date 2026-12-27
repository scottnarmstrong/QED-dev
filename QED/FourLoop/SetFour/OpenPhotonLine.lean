/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenPhotonShift

/-!
# Group IV(c): bounds of the propagators of the open line

The norm of matrices is the operator norm for the maximum norm.

* `norm_lineWord_le`: the projected line is bounded by the product of its four segments;
* `norm_lineProp_le`, `norm_propAt_le`: the propagators, without and with the shifted inner photon;
* `norm_propAt_sub_le`: their difference has one more power of the shift.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl (gammaE numE castE sqE restE pauliE electronDen slashE)

namespace QED.FourLoop.OpenPhoton

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem norm_entry_le (M : Mat) (i j : Fin 4) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : ‖M i j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ :=
    (Finset.single_le_sum (f := fun j => ‖M i j‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ i))
  exact_mod_cast h

theorem norm_trace_size_le (M : Mat) : ‖trace M‖ ≤ 4 * ‖M‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_entry_le M i i).trans ?_)
  simp

/-- A common bound of the Dirac matrices. -/
noncomputable def gammaSize : ℝ := 1 + ∑ μ, ‖gammaE μ‖

theorem one_le_gammaSize : 1 ≤ gammaSize := by
  have : 0 ≤ ∑ μ, ‖gammaE μ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold gammaSize; linarith

theorem norm_gammaE_size_le (μ : Fin 4) : ‖gammaE μ‖ ≤ gammaSize := by
  have := Finset.single_le_sum (f := fun μ => ‖gammaE μ‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ μ)
  unfold gammaSize; linarith

/-- **The projected line against its segments.** -/
theorem norm_lineWord_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Fin 4 → Mat) a u ρ,
    ‖lineWord S a u ρ‖ ≤ C * (‖S 0‖ * ‖S 1‖ * ‖S 2‖ * ‖S 3‖) := by
  have h0 := one_le_gammaSize
  refine ⟨4 * gammaSize ^ 3 * ∑ u, ∑ ρ, ‖pauliE 1 u ρ‖, by positivity, fun S a u ρ => ?_⟩
  have hP : ‖pauliE 1 u ρ‖ ≤ ∑ u, ∑ ρ, ‖pauliE 1 u ρ‖ :=
    (Finset.single_le_sum (f := fun ρ => ‖pauliE 1 u ρ‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ ρ)).trans (Finset.single_le_sum (f := fun u => ∑ ρ, ‖pauliE 1 u ρ‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u))
  refine (norm_trace_size_le _).trans ?_
  have m {A B : Mat} {x y : ℝ} (h : ‖A‖ ≤ x) (h' : ‖B‖ ≤ y) : ‖A * B‖ ≤ x * y :=
    (norm_mul_le _ _).trans (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))
  have := m (m (m (m (m (m (m (le_refl ‖S 0‖) (norm_gammaE_size_le (a 0))) (le_refl ‖S 1‖))
    (norm_gammaE_size_le (a 1))) (le_refl ‖S 2‖)) (norm_gammaE_size_le (a 2))) (le_refl ‖S 3‖)) hP
  linarith

/-! ### Propagators -/

theorem numE_sub (z w : Fin 4 → ℂ) :
    numE 1 (restE 1 - (z + w)) = numE 1 (restE 1 - z) + slashE w := by
  simp only [numE, slashE, Pi.sub_apply, Pi.add_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  abel

theorem norm_slashE_sum_le (w : Fin 4 → ℂ) : ‖slashE w‖ ≤ gammaSize * ∑ μ, ‖w μ‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_gammaE_size_le μ) (norm_nonneg _)

theorem norm_numE_cast_le (k : E4) : ‖numE 1 (restE 1 - castE k)‖ ≤ 8 * gammaSize * (1 + ‖k‖) := by
  have h0 := one_le_gammaSize
  have e : numE 1 (restE 1 - castE k) = 1 + slashE (castE k - restE 1) := by
    simp only [numE, slashE, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ofReal_one, one_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(1 : Mat)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    simp [Matrix.one_apply, apply_ite]
  have h2 := norm_slashE_sum_le (castE k - restE 1)
  have h3 : ∑ μ, ‖(castE k - restE 1) μ‖ ≤ 4 * ‖k‖ + 1 := by
    have hk (μ : Fin 4) : ‖(k μ : ℂ)‖ ≤ ‖k‖ := by
      rw [Complex.norm_real]; exact norm_le_pi_norm k μ
    have h4 : ‖(k 0 : ℂ) + I‖ ≤ ‖k‖ + 1 := (norm_add_le _ _).trans (by simpa using hk 0)
    simp only [Fin.sum_univ_four, Pi.sub_apply, castE, restE]
    simp only [ofReal_one, mul_one, cons_val_zero, sub_neg_eq_add, cons_val_one, cons_val,
      sub_zero]
    linarith [hk 1, hk 2, hk 3]
  have := norm_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ gammaSize)]

/-- The size of a propagator with the momentum `p - k`. -/
noncomputable def lineRatio (k : E4) : ℝ := (1 + ‖k‖) / ‖electronDen 1 k‖

/-- The size of a propagator with a shifted inner photon. -/
noncomputable def softSize (η : ℝ) (k : E4) : ℝ := (1 + ‖k‖) / (η + ‖electronDen 1 k‖)

theorem lineRatio_nonneg (k : E4) : 0 ≤ lineRatio k := by unfold lineRatio; positivity

theorem softSize_nonneg {η : ℝ} (hη : 0 ≤ η) (k : E4) : 0 ≤ softSize η k := by
  unfold softSize; positivity

theorem norm_lineProp_le (k : E4) : ‖lineProp k‖ ≤ 8 * gammaSize * lineRatio k := by
  rw [lineProp, norm_smul, norm_inv, lineRatio, ← mul_div_assoc, inv_mul_eq_div]
  gcongr
  exact norm_numE_cast_le k

theorem sq_norm_le (k : E4) : ‖k‖ ^ 2 ≤ ‖electronDen 1 k‖ := by
  have h1 : sqE k ≤ ‖electronDen 1 k‖ := by
    refine le_trans (le_of_eq ?_) (re_le_norm _)
    simp [electronDen]
  refine le_trans ?_ h1
  obtain ⟨μ, hμ⟩ := Finite.exists_max fun μ => ‖k μ‖
  have : ‖k‖ = |k μ| := le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hμ)
    (norm_le_pi_norm k μ)
  rw [this, sq_abs]
  exact Finset.single_le_sum (f := fun μ => k μ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)

/-- The part of the denominator which matters at small momenta. -/
noncomputable def soft (k : E4) : ℝ := min 1 ‖electronDen 1 k‖

theorem softSize_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (k : E4) :
    softSize η k ≤ 4 / (η + soft k) := by
  have hs : 0 ≤ soft k := le_min zero_le_one (norm_nonneg _)
  have hk := sq_norm_le k
  have n0 := norm_nonneg k
  have l1 : soft k ≤ 1 := min_le_left _ _
  have l2 : soft k ≤ ‖electronDen 1 k‖ := min_le_right _ _
  rw [softSize, div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total ‖k‖ 1 with h | h <;> nlinarith

theorem softSize_le_lineRatio {η : ℝ} (h0 : 0 ≤ η) {k : E4} (hk : k ≠ 0) :
    softSize η k ≤ lineRatio k := by
  have : 0 < ‖electronDen 1 k‖ := lt_of_lt_of_le (by positivity) (sq_norm_le k)
  unfold softSize lineRatio
  gcongr
  linarith

theorem sum_lower_le {η : ℝ} (h0 : 0 < η) (l : E4) :
    ∑ μ, ‖lower η l μ‖ ≤ 3 * η * (1 + ratio η l) := by
  have h (μ : Fin 4) : ‖(l μ : ℂ)‖ ≤ η * (1 + ratio η l) / 2 := by
    rw [Complex.norm_real]; exact abs_le_ratio h0 l μ
  have h1 : ‖(l 0 : ℂ) - η * I‖ ≤ η * (1 + ratio η l) / 2 + η :=
    (norm_sub_le _ _).trans (by
      have : ‖(η : ℂ) * I‖ = η := by simp [abs_of_pos h0]
      rw [this]; linarith [h 0])
  have hr := ratio_nonneg η l
  simp only [Fin.sum_univ_four, lower, ite_true, Fin.isValue, one_ne_zero, ite_false, sub_zero,
    Fin.reduceEq]
  nlinarith [h 1, h 2, h 3, mul_nonneg h0.le hr]

theorem castE_add_lower (η : ℝ) (k l : E4) : castE k + lower η l = lower η (k + l) := by
  funext μ
  simp only [castE, lower, Pi.add_apply, ofReal_add]
  ring

/-- **The propagator with a shifted inner photon.** -/
theorem norm_propAt_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) (k l : E4) :
    ‖propAt (castE k + lower η l)‖ ≤
      160 * gammaSize * softSize η k * (1 + ratio η l) ^ 2 := by
  have hr := ratio_nonneg η l
  have hg := one_le_gammaSize
  have n0 := norm_nonneg k
  have a : ‖numE 1 (restE 1 - (castE k + lower η l))‖ ≤
      16 * gammaSize * (1 + ‖k‖) * (1 + ratio η l) := by
    rw [numE_sub]
    refine (norm_add_le _ _).trans ((add_le_add (norm_numE_cast_le k)
      ((norm_slashE_sum_le _).trans (mul_le_mul_of_nonneg_left (sum_lower_le h0 l)
        (by linarith)))).trans ?_)
    have : gammaSize * (3 * η * (1 + ratio η l)) ≤ gammaSize * (2 * (1 + ratio η l)) := by
      gcongr; linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ gammaSize) hr, mul_nonneg (mul_nonneg
      (by linarith : 0 ≤ gammaSize) hr) n0, mul_nonneg (by linarith : 0 ≤ gammaSize) n0]
  rw [propAt, norm_smul, castE_add_lower]
  rw [castE_add_lower] at a
  refine (mul_le_mul (denAt_inv_le h0 h1 k l) a (norm_nonneg _) (by positivity)).trans
    (le_of_eq ?_)
  rw [softSize]
  ring

/-- **The difference to the propagator without the inner photon** has one more power of the
shift. -/
theorem norm_propAt_sub_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 2) {k : E4} (hk : k ≠ 0) (l : E4) :
    ‖propAt (castE k + lower η l) - lineProp k‖ ≤
      10000 * gammaSize * (η / (η + soft k)) * lineRatio k * (1 + ratio η l) ^ 3 := by
  have hr := ratio_nonneg η l
  have hg := one_le_gammaSize
  have n0 := norm_nonneg k
  have hD : 0 < ‖electronDen 1 k‖ := lt_of_lt_of_le (by positivity) (sq_norm_le k)
  have hs : 0 ≤ soft k := le_min zero_le_one (norm_nonneg _)
  set R := 1 + ratio η l with hR
  have R1 : 1 ≤ R := by linarith
  have hS := sum_lower_le h0 l
  have hz := denAt_inv_le h0 h1 k l
  have hz0 : denAt (lower η (k + l)) ≠ 0 := by
    have a := height_le (k + l) h0.le h1
    have b := height_pos h0 (k + l)
    intro h
    rw [h, norm_zero] at a
    linarith
  -- the change of the denominator
  have hd : ‖electronDen 1 k - denAt (lower η (k + l))‖ ≤ 30 * η * (1 + ‖k‖) * R ^ 2 := by
    have e : electronDen 1 k - denAt (lower η (k + l)) =
        -(∑ μ, lower η l μ * (2 * k μ + lower η l μ) + 2 * I * lower η l 0) := by
      rw [← denAt_cast, ← castE_add_lower]
      simp only [denAt, Pi.add_apply, castE, Fin.sum_univ_four]
      ring
    have hw (μ : Fin 4) : ‖lower η l μ‖ ≤ 3 * η * R :=
      (Finset.single_le_sum (f := fun μ => ‖lower η l μ‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ μ)).trans hS
    have hk' (μ : Fin 4) : ‖2 * (k μ : ℂ) + lower η l μ‖ ≤ 2 * ‖k‖ + 3 * η * R := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (hw μ))
      rw [norm_mul, Complex.norm_real]
      simpa using norm_le_pi_norm k μ
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖2 * I * lower η l 0‖ ≤ 2 * (3 * η * R) := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      simpa using hw 0
    have h3 : ‖∑ μ, lower η l μ * (2 * k μ + lower η l μ)‖ ≤
        3 * η * R * (2 * ‖k‖ + 3 * η * R) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ μ, ‖lower η l μ‖ * (2 * ‖k‖ + 3 * η * R) := Finset.sum_le_sum fun μ _ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hk' μ) (norm_nonneg _)
        _ ≤ _ := by
              rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hS (by positivity)
    have h4 : 3 * η * R * (2 * ‖k‖ + 3 * η * R) + 2 * (3 * η * R) =
        η * R * (6 * ‖k‖ + 9 * (η * R) + 6) := by ring
    have h5 : η * R ≤ R / 2 := by nlinarith
    have h6 : 30 * η * (1 + ‖k‖) * R ^ 2 = η * R * (30 * (1 + ‖k‖) * R) := by ring
    refine (add_le_add h3 h2).trans ?_
    rw [h4, h6]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_nonneg n0 (by linarith : 0 ≤ R - 1)]
  -- the decomposition
  have e : propAt (castE k + lower η l) - lineProp k =
      (denAt (lower η (k + l)))⁻¹ • slashE (lower η l) +
        ((electronDen 1 k - denAt (lower η (k + l))) * (denAt (lower η (k + l)))⁻¹) •
          lineProp k := by
    have hk0 : electronDen 1 k ≠ 0 := norm_pos_iff.1 hD
    rw [propAt, numE_sub, castE_add_lower, lineProp, smul_add, smul_smul]
    rw [add_comm, add_sub_assoc, ← sub_smul]
    congr 2
    field_simp
  -- the two sizes
  have t1 : 1 / (η + ‖electronDen 1 k‖) ≤ 2 * (lineRatio k / (η + soft k)) := by
    rw [lineRatio, div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have : soft k ≤ 1 := min_le_left _ _
    nlinarith [mul_nonneg n0 hD.le, mul_nonneg n0 h0.le]
  have t2 : softSize η k ≤ 4 / (η + soft k) := softSize_le h0 h1 k
  have P0 := lineRatio_nonneg k
  have a1 : ‖(denAt (lower η (k + l)))⁻¹ • slashE (lower η l)‖ ≤
      60 * gammaSize * (η / (η + soft k)) * lineRatio k * R ^ 2 := by
    rw [norm_smul]
    refine (mul_le_mul hz ((norm_slashE_sum_le _).trans (mul_le_mul_of_nonneg_left hS
      (by linarith))) (norm_nonneg _) (by positivity)).trans ?_
    calc 10 * R / (η + ‖electronDen 1 k‖) * (gammaSize * (3 * η * R)) =
          30 * gammaSize * η * R ^ 2 * (1 / (η + ‖electronDen 1 k‖)) := by ring
      _ ≤ 30 * gammaSize * η * R ^ 2 * (2 * (lineRatio k / (η + soft k))) := by gcongr
      _ = _ := by ring
  have a2 : ‖((electronDen 1 k - denAt (lower η (k + l))) * (denAt (lower η (k + l)))⁻¹) •
      lineProp k‖ ≤ 9600 * gammaSize * (η / (η + soft k)) * lineRatio k * R ^ 3 := by
    rw [norm_smul, norm_mul]
    refine (mul_le_mul (mul_le_mul hd hz (norm_nonneg _) (by positivity)) (norm_lineProp_le k)
      (norm_nonneg _) (by positivity)).trans ?_
    calc 30 * η * (1 + ‖k‖) * R ^ 2 * (10 * R / (η + ‖electronDen 1 k‖)) *
          (8 * gammaSize * lineRatio k) =
          2400 * gammaSize * η * lineRatio k * R ^ 3 * softSize η k := by rw [softSize]; ring
      _ ≤ 2400 * gammaSize * η * lineRatio k * R ^ 3 * (4 / (η + soft k)) := by gcongr
      _ = _ := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
  have hx : 0 ≤ gammaSize * (η / (η + soft k)) * lineRatio k := by positivity
  have hR3 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ R1 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hR3 hx, mul_nonneg hx (by positivity : 0 ≤ R ^ 3)]

end QED.FourLoop.OpenPhoton

end
