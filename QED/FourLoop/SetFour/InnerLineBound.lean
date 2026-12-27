/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerRegulators
public import QED.FourLoop.SetFour.InnerTame
public import Mathlib.Analysis.Matrix.Normed

/-!
# Group IV(d): the size of the projected open line

On the shifted path an electron propagator has the size `1 / ‖a‖`, at small and at large momenta.
At small momenta an insertion costs one more power. A spatial insertion at a soft line does not:
the leading numerators are `1 + γ⁰` and `(1 + γ⁰) γᵏ (1 + γ⁰) = 0`. So two insertions at one soft
line, which are always spatial, cost only one power more than none.

* `lineProj_bound`: the Pauli projection of the line;
* `lineProj_sub_lead`: its difference from the leading part at large momenta. The part of the
  projector without `γ⁰` has the trace of an odd number of gamma matrices in the leading order.
-/

@[expose] public section

open Complex Matrix
open QED.TotalProof.Lbl (gammaE slashE numE castE restE)

namespace QED.FourLoop.InnerLight

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-! ### Norms of spin matrices -/

theorem norm_gammaE_le (μ : Fin 4) : ‖gammaE μ‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [Fin.sum_univ_four]
  fin_cases μ <;> fin_cases i <;> simp [gammaE, Dirac.gamma]

theorem norm_trace_le (X : Spin) : ‖trace X‖ ≤ 4 * ‖X‖ := by
  have h : ∀ i, ‖X i i‖ ≤ ‖X‖ := fun i => by
    rw [Matrix.linfty_opNorm_def]
    refine le_trans ?_ (NNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ i)))
    rw [NNReal.coe_sum]
    exact Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  calc ‖trace X‖ ≤ ∑ i, ‖X i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖X‖ := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

theorem norm_slashE_le (v : Fin 4 → ℂ) : ‖slashE v‖ ≤ 4 * ‖v‖ := by
  calc ‖slashE v‖ ≤ ∑ μ, ‖v μ • gammaE μ‖ := norm_sum_le _ _
    _ ≤ ∑ _μ : Fin 4, ‖v‖ := Finset.sum_le_sum fun μ _ => by
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_gammaE_le μ)).trans
          (norm_le_pi_norm v μ)
    _ = _ := by simp

/-- The projector on the energies of an electron at rest, times two. -/
noncomputable def rest : Spin := 1 + Dirac.gamma 0

theorem gamma_zero_eq : Dirac.gamma 0 = I • gammaE 0 := by
  simp [gammaE, smul_smul]

theorem norm_rest_le : ‖rest‖ ≤ 2 := by
  have h : ‖Dirac.gamma 0‖ ≤ 1 := by
    rw [gamma_zero_eq, norm_smul, norm_I, one_mul]; exact norm_gammaE_le 0
  calc ‖rest‖ ≤ ‖(1 : Spin)‖ + ‖Dirac.gamma 0‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add (by rw [norm_one]) h
    _ = 2 := by norm_num

/-- **A spatial vertex between two electrons at rest vanishes.** -/
theorem rest_gammaE_rest (k : Fin 3) : rest * gammaE k.succ * rest = 0 := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [rest, gammaE, Dirac.gamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-! ### The propagator on the path -/

theorem spaceNorm_sq (a : Fin 4 → ℝ) : spaceNorm a ^ 2 = ∑ k : Fin 3, a k.succ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem spaceNorm_le (a : Fin 4 → ℝ) : spaceNorm a ≤ 2 * ‖a‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ k : Fin 3, a k.succ ^ 2 ≤ ‖a‖ ^ 2 := fun k =>
    sq_le_sq' (by linarith [neg_abs_le (a k.succ), norm_le_pi_norm a k.succ,
      Real.norm_eq_abs (a k.succ)]) ((le_abs_self _).trans (norm_le_pi_norm a k.succ))
  calc _ ≤ ∑ _k : Fin 3, ‖a‖ ^ 2 := Finset.sum_le_sum fun k _ => h k
    _ ≤ _ := by simp; nlinarith [sq_nonneg ‖a‖]

theorem abs_succ_le (a : Fin 4 → ℝ) (k : Fin 3) : |a k.succ| ≤ spaceNorm a := by
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun k : Fin 3 => a k.succ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)

theorem norm_le_add_spaceNorm (a : Fin 4 → ℝ) : ‖a‖ ≤ |a 0| + spaceNorm a := by
  have hr := spaceNorm_nonneg a
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => ?_
  rw [Real.norm_eq_abs]
  refine Fin.cases (by linarith) (fun k => ?_) μ
  linarith [abs_succ_le a k, abs_nonneg (a 0)]

/-- The shift of the energy. -/
noncomputable def shift (a : Fin 4 → ℝ) : ℝ := spaceNorm a / (2 * (1 + spaceNorm a))

theorem shift_nonneg (a : Fin 4 → ℝ) : 0 ≤ shift a := by
  have := spaceNorm_nonneg a; unfold shift; positivity

theorem shift_le (a : Fin 4 → ℝ) : shift a ≤ 1 / 2 ∧ shift a ≤ spaceNorm a / 2 := by
  have h := spaceNorm_nonneg a
  constructor
  · rw [shift, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · rw [shift, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem path_zero (a : Fin 4 → ℝ) : path a 0 = (a 0 : ℂ) - I * (shift a : ℝ) := rfl

theorem path_succ (a : Fin 4 → ℝ) (k : Fin 3) : path a k.succ = (a k.succ : ℂ) := rfl

theorem sqC_path (a : Fin 4 → ℝ) :
    sqC (path a) = ((a 0 : ℂ) - I * (shift a : ℝ)) ^ 2 + (spaceNorm a ^ 2 : ℝ) := by
  rw [sqC, Fin.sum_univ_succ, path_zero, spaceNorm_sq]
  simp [path_succ]

theorem norm_path_sub_le (a : Fin 4 → ℝ) : ‖path a - castE a‖ ≤ shift a := by
  refine (pi_norm_le_iff_of_nonneg (shift_nonneg a)).2 fun μ => ?_
  refine Fin.cases ?_ (fun k => ?_) μ
  · rw [Pi.sub_apply, path_zero, castE, sub_sub_cancel_left, norm_neg, norm_mul, norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (shift_nonneg a)]
  · simpa [path_succ, castE] using shift_nonneg a

theorem norm_castE (a : Fin 4 → ℝ) : ‖castE a‖ = ‖a‖ := by
  simp [Pi.norm_def, castE]

theorem norm_path_le (a : Fin 4 → ℝ) : ‖path a‖ ≤ 2 * ‖a‖ := by
  have h := norm_add_le (path a - castE a) (castE a)
  rw [sub_add_cancel, norm_castE] at h
  linarith [norm_path_sub_le a, (shift_le a).2, spaceNorm_le a]

/-- The electron denominator on the path. -/
noncomputable def pathDen (a : Fin 4 → ℝ) : ℂ := sqC (path a) + 2 * I * path a 0

theorem pathDen_re (a : Fin 4 → ℝ) :
    (pathDen a).re = a 0 ^ 2 - shift a ^ 2 + spaceNorm a ^ 2 + 2 * shift a := by
  rw [pathDen, sqC_path, path_zero]
  simp [pow_two]

theorem pathDen_im (a : Fin 4 → ℝ) : (pathDen a).im = 2 * a 0 * (1 - shift a) := by
  rw [pathDen, sqC_path, path_zero]
  simp [pow_two]
  ring

/-- The denominator vanishes only linearly at zero momentum. -/
theorem le_norm_pathDen (a : Fin 4 → ℝ) : ‖a‖ * (1 + ‖a‖) / 8 ≤ ‖pathDen a‖ := by
  have hr := spaceNorm_nonneg a
  have hA := norm_nonneg a
  have hs := shift_nonneg a
  obtain ⟨h1, h2⟩ := shift_le a
  have h3 := norm_le_add_spaceNorm a
  have h0 := abs_nonneg (a 0)
  have hre := Complex.re_le_norm (pathDen a)
  have him := Complex.abs_im_le_norm (pathDen a)
  rw [pathDen_re] at hre
  rw [pathDen_im, abs_mul, abs_mul, abs_two, abs_of_nonneg (by linarith : 0 ≤ 1 - shift a)] at him
  have him' : |a 0| ≤ ‖pathDen a‖ := by nlinarith
  have h4 : spaceNorm a / 4 ≤ spaceNorm a ^ 2 / 2 + shift a := by
    rcases le_total (spaceNorm a) 1 with h | h
    · have : spaceNorm a / 4 ≤ shift a := by
        rw [shift, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      nlinarith
    · nlinarith
  have h5 : ‖a‖ ^ 2 ≤ 2 * (a 0 ^ 2 + spaceNorm a ^ 2) := by
    rw [← sq_abs (a 0)]
    nlinarith [sq_nonneg (|a 0| - spaceNorm a)]
  nlinarith [sq_nonneg (a 0)]

theorem electron_split (z : Fin 4 → ℂ) :
    electron z = (sqC z + 2 * I * z 0)⁻¹ • rest + (sqC z + 2 * I * z 0)⁻¹ • slashE z := by
  rw [electron, ← smul_add]
  congr 1
  have h : slashE (restE 1 - z) = slashE (restE 1) - slashE z := by
    simp [slashE, sub_smul]
  have h1 : slashE (restE 1) = -Dirac.gamma 0 := by
    simp [slashE, restE, Fin.sum_univ_four, gammaE, smul_smul]
  rw [numE, h, h1, rest]
  simp only [ofReal_one, one_smul]
  abel

/-- The bounds of one propagator, with `x = 1 / ‖a‖`: alone, with one spatial and with two spatial
insertions, and with any insertion. -/
structure LineSmall (S : Spin) (x : ℝ) : Prop where
  one : ‖S‖ ≤ 64 * x
  any : ∀ μ, ‖S * gammaE μ * S‖ ≤ 8192 * x ^ 2
  space : ∀ k : Fin 3, ‖S * gammaE k.succ * S‖ ≤ 8192 * x
  two : ∀ k l : Fin 3, ‖S * gammaE k.succ * S * gammaE l.succ * S‖ ≤ 786432 * x ^ 2
  two' : ∀ k l : Fin 3, ‖S * gammaE k.succ * S * gammaE l.succ * S‖ ≤ 786432 * x ^ 3

theorem norm_mul_gammaE_mul_le (X Y : Spin) (μ : Fin 4) {p q : ℝ} (hX : ‖X‖ ≤ p) (hY : ‖Y‖ ≤ q) :
    ‖X * gammaE μ * Y‖ ≤ p * q := by
  have hp := (norm_nonneg X).trans hX
  calc _ ≤ ‖X‖ * ‖gammaE μ‖ * ‖Y‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ p * 1 * q := by
        gcongr
        exact norm_gammaE_le μ
    _ = _ := by ring

/-- **The propagator on the path.** -/
theorem small_electron {a : Fin 4 → ℝ} (ha : a ≠ 0) : LineSmall (electron (path a)) ‖a‖⁻¹ := by
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha
  set x := ‖a‖⁻¹ with hx
  have hx0 : 0 < x := inv_pos.2 hA
  set y := (1 + ‖a‖)⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 (by positivity)
  have hxy : x * y + y = x := by rw [hx, hy]; field_simp
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hyx : y ≤ x := inv_anti₀ hA (by linarith)
  have hd : ‖(pathDen a)⁻¹‖ ≤ 8 * (x * y) := by
    rw [norm_inv]
    calc _ ≤ (‖a‖ * (1 + ‖a‖) / 8)⁻¹ := inv_anti₀ (by positivity) (le_norm_pathDen a)
      _ = _ := by rw [hx, hy]; field_simp
  set P := (pathDen a)⁻¹ • rest with hP
  set Y := (pathDen a)⁻¹ • slashE (path a) with hY
  have hS : electron (path a) = P + Y := electron_split _
  have hPn : ‖P‖ ≤ 64 * (x * y) := by
    rw [hP, norm_smul]
    calc _ ≤ 8 * (x * y) * 2 := by gcongr; exact norm_rest_le
      _ ≤ _ := by nlinarith [mul_pos hx0 hy0]
  have hYn : ‖Y‖ ≤ 64 * y := by
    rw [hY, norm_smul]
    calc _ ≤ 8 * (x * y) * (4 * (2 * ‖a‖)) := by
          gcongr
          exact (norm_slashE_le _).trans (by linarith [norm_path_le a])
      _ = 64 * y * (x * ‖a‖) := by ring
      _ = _ := by rw [hx, inv_mul_cancel₀ hA.ne', mul_one]
  have hone : ‖electron (path a)‖ ≤ 64 * x := by
    rw [hS]
    calc _ ≤ 64 * (x * y) + 64 * y := norm_add_le_of_le hPn hYn
      _ = 64 * (x * y + y) := by ring
      _ = _ := by rw [hxy]
  have h0 (k : Fin 3) : P * gammaE k.succ * P = 0 := by
    rw [hP, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, rest_gammaE_rest]; simp
  have hD (k : Fin 3) : electron (path a) * gammaE k.succ * electron (path a) =
      P * gammaE k.succ * Y + Y * gammaE k.succ * P + Y * gammaE k.succ * Y := by
    rw [hS, add_mul, add_mul, mul_add, mul_add, h0]; abel
  have hPY (k : Fin 3) := norm_mul_gammaE_mul_le P Y k.succ hPn hYn
  have hYP (k : Fin 3) := norm_mul_gammaE_mul_le Y P k.succ hYn hPn
  have hYY (k : Fin 3) := norm_mul_gammaE_mul_le Y Y k.succ hYn hYn
  have hs (k : Fin 3) : ‖electron (path a) * gammaE k.succ * electron (path a)‖ ≤
      8192 * (x * y) := by
    rw [hD]
    calc _ ≤ 64 * (x * y) * (64 * y) + 64 * y * (64 * (x * y)) + 64 * y * (64 * y) :=
          norm_add_le_of_le (norm_add_le_of_le (hPY k) (hYP k)) (hYY k)
      _ ≤ 8192 * ((x * y + y) * y) := by nlinarith [mul_pos hy0 hy0]
      _ = _ := by rw [hxy]
  have ht (k l : Fin 3) : ‖electron (path a) * gammaE k.succ * electron (path a) *
      gammaE l.succ * electron (path a)‖ ≤ 786432 * (x ^ 2 * y) := by
    have e : electron (path a) * gammaE k.succ * electron (path a) * gammaE l.succ *
        electron (path a) = (P * gammaE k.succ * Y) * gammaE l.succ * P +
          (P * gammaE k.succ * Y) * gammaE l.succ * Y +
          (Y * gammaE k.succ * P) * gammaE l.succ * Y +
          (Y * gammaE k.succ * Y) * gammaE l.succ * P +
          (Y * gammaE k.succ * Y) * gammaE l.succ * Y := by
      have h1 : (Y * gammaE k.succ * P) * gammaE l.succ * P = 0 := by
        rw [Matrix.mul_assoc _ P, Matrix.mul_assoc _ (P * _), h0, Matrix.mul_zero]
      rw [hD, hS]
      simp only [mul_add, add_mul, h1, add_zero]
      abel
    rw [e]
    calc _ ≤ 64 * (x * y) * (64 * y) * (64 * (x * y)) + 64 * (x * y) * (64 * y) * (64 * y) +
          64 * y * (64 * (x * y)) * (64 * y) + 64 * y * (64 * y) * (64 * (x * y)) +
          64 * y * (64 * y) * (64 * y) :=
          norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
            (norm_mul_gammaE_mul_le _ _ _ (hPY k) hPn) (norm_mul_gammaE_mul_le _ _ _ (hPY k) hYn))
            (norm_mul_gammaE_mul_le _ _ _ (hYP k) hYn)) (norm_mul_gammaE_mul_le _ _ _ (hYY k) hPn))
            (norm_mul_gammaE_mul_le _ _ _ (hYY k) hYn)
      _ ≤ 786432 * ((x * y + y) ^ 2 * y) := by
          rw [← sub_nonneg]; ring_nf; positivity
      _ = _ := by rw [hxy]
  refine ⟨hone, fun μ => ?_, fun k => (hs k).trans ?_, fun k l => (ht k l).trans ?_,
    fun k l => (ht k l).trans ?_⟩
  · refine (norm_mul_gammaE_mul_le _ _ μ hone hone).trans ?_
    nlinarith [mul_pos hx0 hx0]
  · nlinarith
  · nlinarith [mul_pos hx0 hx0]
  · nlinarith [mul_pos hx0 hx0]

/-! ### The leading propagator -/

/-- The massless numerator over the denominator at real momentum. -/
noncomputable def leadS (a : Fin 4 → ℝ) : Spin :=
  ((sqC (castE a) + 1)⁻¹ : ℂ) • slashE (castE a)

theorem sqC_castE (a : Fin 4 → ℝ) : sqC (castE a) = ((a 0 ^ 2 + spaceNorm a ^ 2 : ℝ) : ℂ) := by
  rw [sqC, Fin.sum_univ_succ, spaceNorm_sq]
  simp [castE]

theorem le_norm_leadDen (a : Fin 4 → ℝ) : (1 + ‖a‖) ^ 2 / 4 ≤ ‖sqC (castE a) + 1‖ := by
  have h := Complex.re_le_norm (sqC (castE a) + 1)
  rw [sqC_castE] at h ⊢
  simp only [add_re, ofReal_re, one_re] at h
  have hr := spaceNorm_nonneg a
  have h3 := norm_le_add_spaceNorm a
  have hA := norm_nonneg a
  have h5 : ‖a‖ ^ 2 ≤ 2 * (a 0 ^ 2 + spaceNorm a ^ 2) := by
    rw [← sq_abs (a 0)]
    nlinarith [sq_nonneg (|a 0| - spaceNorm a), abs_nonneg (a 0)]
  nlinarith [sq_nonneg (‖a‖ - 1)]

theorem norm_leadS_le {a : Fin 4 → ℝ} (ha : a ≠ 0) : ‖leadS a‖ ≤ 64 * ‖a‖⁻¹ := by
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [leadS, norm_smul, norm_inv]
  calc _ ≤ ((1 + ‖a‖) ^ 2 / 4)⁻¹ * (4 * ‖a‖) := by
        gcongr
        · exact le_norm_leadDen a
        · exact (norm_slashE_le _).trans_eq (by rw [norm_castE])
    _ ≤ _ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        field_simp
        nlinarith

/-- The propagator differs from its leading part by one power more. -/
theorem norm_electron_sub_le {a : Fin 4 → ℝ} (ha : a ≠ 0) :
    ‖electron (path a) - leadS a‖ ≤ 512 * ‖a‖⁻¹ ^ 2 := by
  have hA : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hd := le_norm_pathDen a
  have he := le_norm_leadDen a
  have hd0 : pathDen a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hd)
  have he0 : sqC (castE a) + 1 ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) he)
  have hs := shift_nonneg a
  obtain ⟨hs1, -⟩ := shift_le a
  have hsl : slashE (path a) = slashE (path a - castE a) + slashE (castE a) := by
    simp [slashE, sub_smul]
  have e : electron (path a) - leadS a = (pathDen a)⁻¹ • (rest + slashE (path a - castE a)) +
      ((pathDen a)⁻¹ * (sqC (castE a) + 1)⁻¹ * (sqC (castE a) + 1 - pathDen a)) •
        slashE (castE a) := by
    have h : (pathDen a)⁻¹ * (sqC (castE a) + 1)⁻¹ * (sqC (castE a) + 1 - pathDen a) =
        (pathDen a)⁻¹ - (sqC (castE a) + 1)⁻¹ := by field_simp
    rw [h, electron_split, leadS, ← pathDen, hsl]
    module
  have hdiff : ‖sqC (castE a) + 1 - pathDen a‖ ≤ 3 * (1 + ‖a‖) := by
    have h : sqC (castE a) + 1 - pathDen a =
        ((1 + shift a ^ 2 - 2 * shift a : ℝ) : ℂ) + ((-(2 * a 0 * (1 - shift a)) : ℝ) : ℂ) * I := by
      apply Complex.ext
      · rw [Complex.sub_re, pathDen_re, sqC_castE]; simp [pow_two]; ring
      · rw [Complex.sub_im, pathDen_im, sqC_castE]; simp [pow_two]
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 + shift a ^ 2 - 2 * shift a), norm_mul, norm_mul,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - shift a), Real.norm_two]
    have := norm_le_pi_norm a 0
    nlinarith [norm_nonneg (a 0)]
  rw [e]
  have h1 : ‖(pathDen a)⁻¹‖ ≤ (‖a‖ * (1 + ‖a‖) / 8)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by positivity) hd
  have h2 : ‖(sqC (castE a) + 1)⁻¹‖ ≤ ((1 + ‖a‖) ^ 2 / 4)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (by positivity) he
  have h3 : ‖rest + slashE (path a - castE a)‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    linarith [norm_rest_le, norm_slashE_le (path a - castE a), norm_path_sub_le a]
  have h4 : ‖slashE (castE a)‖ ≤ 4 * ‖a‖ := (norm_slashE_le _).trans_eq (by rw [norm_castE])
  calc _ ≤ (‖a‖ * (1 + ‖a‖) / 8)⁻¹ * 4 +
        (‖a‖ * (1 + ‖a‖) / 8)⁻¹ * ((1 + ‖a‖) ^ 2 / 4)⁻¹ * (3 * (1 + ‖a‖)) * (4 * ‖a‖) := by
        refine norm_add_le_of_le ?_ ?_
        · rw [norm_smul]; gcongr
        · rw [norm_smul, norm_mul, norm_mul]; gcongr
    _ ≤ _ := by
        have e1 : (‖a‖ * (1 + ‖a‖) / 8)⁻¹ * 4 = 32 * (‖a‖⁻¹ * (1 + ‖a‖)⁻¹) := by
          field_simp; norm_num
        have e2 : (‖a‖ * (1 + ‖a‖) / 8)⁻¹ * ((1 + ‖a‖) ^ 2 / 4)⁻¹ * (3 * (1 + ‖a‖)) * (4 * ‖a‖) =
            384 * ((1 + ‖a‖)⁻¹ * (1 + ‖a‖)⁻¹) := by
          field_simp; norm_num
        rw [e1, e2]
        have hy : (1 + ‖a‖)⁻¹ ≤ ‖a‖⁻¹ := inv_anti₀ hA (by linarith)
        have hx : 0 < ‖a‖⁻¹ := by positivity
        have hy0 : 0 < (1 + ‖a‖)⁻¹ := by positivity
        nlinarith [mul_le_mul hy hy hy0.le hx.le, mul_le_mul_of_nonneg_left hy hx.le]

end QED.FourLoop.InnerLight

end
