/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELinkPowerCount
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Product majorants for open-line contractions

The photon rows give an invertible linear change of coordinates. The remaining fermion
rows control the norm of the photon coordinates by injectivity and finite dimensionality.
-/

public section

open MeasureTheory

namespace QED.ChainProof.SetELink

variable {L d : ℕ}

/-- A row of a loop routing acts by the same linear map on every spacetime component. -/
@[expose] def setE_row (a : Fin L → ℝ) (x : Fin L → Fin d → ℝ) : Fin d → ℝ :=
  fun c => ∑ s, a s * x s c

private def setE_rows {ι : Type*} (a : ι → Fin L → ℝ) :
    (Fin L → Fin d → ℝ) →ₗ[ℝ] (ι → Fin d → ℝ) where
  toFun x i := setE_row (a i) x
  map_add' x y := by ext i c; simp [setE_row, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext i c
    simp only [setE_row, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem setE_rows_injective {ι : Type*} (a : ι → Fin L → ℝ)
    (hspan : ∀ y : Fin L → ℝ, (∀ i, ∑ s, a i s * y s = 0) → y = 0) :
    Function.Injective (setE_rows (d := d) a) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  funext s c
  have hc : (fun s => x s c) = 0 := hspan _ (fun i => congrFun (congrFun hx i) c)
  exact congrFun hc s

private theorem setE_continuous_row (a : Fin L → ℝ) :
    Continuous (setE_row (d := d) a) := by
  refine continuous_pi fun c => ?_
  unfold setE_row
  fun_prop

private theorem setE_norm_bracket {x : Fin d → ℝ} :
    (1 + ‖x‖) ^ (2 : ℕ) ≤ 2 * (1 + ∑ c, x c ^ 2) := by
  have hsum : 0 ≤ ∑ c, x c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg (x c)
  have hx : ‖x‖ ≤ Real.sqrt (∑ c, x c ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro c
    have hc : x c ^ 2 ≤ ∑ c, x c ^ 2 := Finset.single_le_sum
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ c)
    exact (Real.le_sqrt (norm_nonneg _) hsum).mpr (by simpa [Real.norm_eq_abs, sq_abs] using hc)
  have hn : ‖x‖ ^ 2 ≤ ∑ c, x c ^ 2 := by
    calc
      _ ≤ (Real.sqrt (∑ c, x c ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx _
      _ = _ := Real.sq_sqrt hsum
  nlinarith [sq_nonneg (‖x‖ - 1)]

private theorem setE_sqSum_add_pos (x : Fin d → ℝ) : 0 < 1 + ∑ c, x c ^ 2 :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun c _ => sq_nonneg (x c))

private theorem setE_row_decay {x : Fin d → ℝ} (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (1 + ‖x‖) ^ k * (1 + ∑ c, x c ^ 2)⁻¹ ≤
      2 * (if k = 1 then (1 + ‖x‖)⁻¹ else 1) := by
  have hp : 0 < 1 + ‖x‖ := by positivity
  have hs := setE_sqSum_add_pos x
  have h := (div_le_iff₀ hs).mpr (setE_norm_bracket (x := x))
  rw [div_eq_mul_inv] at h
  rcases hk with rfl | rfl
  · simp only [pow_one, ite_true]
    calc
      _ = ((1 + ‖x‖) ^ 2 * (1 + ∑ c, x c ^ 2)⁻¹) * (1 + ‖x‖)⁻¹ := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hp.le)
  · simpa using h

private theorem setE_photon_decay (x : Fin d → ℝ) :
    ((1 + ∑ c, x c ^ 2) ^ (2 : ℕ))⁻¹ ≤ 4 * ((1 + ‖x‖) ^ (4 : ℕ))⁻¹ := by
  have h := pow_le_pow_left₀ (by positivity) (setE_norm_bracket (x := x)) 2
  rw [← pow_mul, mul_pow] at h
  have hs := pow_pos (setE_sqSum_add_pos x) 2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hs).mpr (by norm_num at h ⊢; exact h)

private theorem setE_rows_growth {F : Type*} [Fintype F] (S : Finset F)
    (a : F → Fin L → ℝ) (b : Fin L → Fin L → ℝ)
    (ha : ∀ y : Fin L → ℝ, (∀ f ∈ S, ∑ s, a f s * y s = 0) → y = 0) :
    ∃ B > (0 : ℝ), ∀ x : Fin L → Fin d → ℝ,
      1 + ‖setE_rows b x‖ ≤ B * ∏ f ∈ S, (1 + ‖setE_row (a f) x‖) := by
  let R : (Fin L → Fin d → ℝ) →ₗ[ℝ] (S → Fin d → ℝ) := setE_rows (fun j : S => a j.1)
  have hR : Function.Injective R := setE_rows_injective _ fun y hy =>
    ha y (fun f hf => hy ⟨f, hf⟩)
  obtain ⟨T, hT⟩ := R.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hR)
  let A := LinearMap.toContinuousLinearMap ((setE_rows (d := d) b).comp T)
  refine ⟨1 + ‖A‖, by positivity, fun x => ?_⟩
  have he : A (R x) = setE_rows b x := by
    have ht : T (R x) = x := LinearMap.congr_fun hT x
    change setE_rows b (T (R x)) = setE_rows b x
    rw [ht]
  have hq := A.le_opNorm (R x)
  rw [he] at hq
  let V := ∏ f ∈ S, (1 + ‖setE_row (a f) x‖)
  have hV : 1 ≤ V := Finset.one_le_prod₀ fun f _ => by
    linarith [norm_nonneg (setE_row (a f) x)]
  have hs : ‖R x‖ ≤ V := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hV)).mpr
    intro f
    change ‖setE_row (a f.1) x‖ ≤ V
    apply (show ‖setE_row (a f.1) x‖ ≤ 1 + ‖setE_row (a f.1) x‖ by linarith).trans
    classical
    have hrest := Finset.one_le_prod₀ (s := S.erase f.1)
      (f := fun j => 1 + ‖setE_row (a j) x‖) fun j _ => by
        linarith [norm_nonneg (setE_row (a j) x)]
    rw [show V = _ from (Finset.prod_erase_mul S (fun j => 1 + ‖setE_row (a j) x‖) f.2).symm]
    exact le_mul_of_one_le_left (by positivity) hrest
  nlinarith [mul_le_mul_of_nonneg_left hs (norm_nonneg A)]

/-- A positive product bound for a graph in dimension at most four, with photon factors
of power two and one or two numerator factors attached to each fermion line. -/
theorem integrable_setE_lineProduct {F : Type*} [Fintype F] [DecidableEq F] (S : Finset F)
    (a : F → Fin L → ℝ) (b : Fin L → Fin L → ℝ) (hL : 0 < L) (hd : d ≤ 4)
    (ha : ∀ y : Fin L → ℝ, (∀ f ∈ S, ∑ s, a f s * y s = 0) → y = 0)
    (hb : ∀ y : Fin L → ℝ, (∀ i, ∑ s, b i s * y s = 0) → y = 0) :
    Integrable (fun x : Fin L → Fin d → ℝ =>
      (∏ f, (1 + ‖setE_row (a f) x‖) ^ (if f ∈ S then 1 else 2 : ℕ) *
        (1 + ∑ c, setE_row (a f) x c ^ 2)⁻¹) *
      ∏ i, ((1 + ∑ c, setE_row (b i) x c ^ 2) ^ (2 : ℕ))⁻¹) := by
  let e := (setE_rows (d := d) b).linearEquivOfInjective (setE_rows_injective b hb) rfl
  obtain ⟨B, hB, hnorm⟩ := setE_rows_growth (d := d) S a b ha
  have hint := setE_integrable_linear_comp e (integrable_setE_photonPowerCount hL hd)
  refine (hint.const_mul (2 ^ Fintype.card F * B * 4 ^ L)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hc (u : Fin L → ℝ) : Continuous fun x : Fin L → Fin d → ℝ =>
        1 + ∑ c, setE_row u x c ^ 2 := by
      have h := setE_continuous_row (d := d) u
      fun_prop
    apply Continuous.mul (continuous_finsetProd _ fun f _ => ?_)
      (continuous_finsetProd _ fun i _ => ?_)
    · apply Continuous.mul
      · exact continuous_const.add (setE_continuous_row (a f)).norm |>.pow _
      · exact (hc (a f)).inv₀ fun x => (setE_sqSum_add_pos (setE_row (a f) x)).ne'
    · exact ((hc (b i)).pow 2).inv₀ fun x =>
        pow_ne_zero _ (setE_sqSum_add_pos (setE_row (b i) x)).ne'
  · filter_upwards with x
    have hpos (u : Fin L → ℝ) := setE_sqSum_add_pos (setE_row u x)
    have hnonF : 0 ≤ ∏ f : F, (1 + ‖setE_row (a f) x‖) ^ (if f ∈ S then 1 else 2 : ℕ) *
        (1 + ∑ c, setE_row (a f) x c ^ 2)⁻¹ :=
      Finset.prod_nonneg fun f _ => mul_nonneg (by positivity) (inv_nonneg.mpr (hpos _).le)
    have hnonG : 0 ≤ ∏ i : Fin L, ((1 + ∑ c, setE_row (b i) x c ^ 2) ^ (2 : ℕ))⁻¹ :=
      Finset.prod_nonneg fun i _ => inv_nonneg.mpr (pow_nonneg (hpos _).le _)
    rw [Real.norm_of_nonneg (mul_nonneg hnonF hnonG)]
    have hf : (∏ f, (1 + ‖setE_row (a f) x‖) ^ (if f ∈ S then 1 else 2 : ℕ) *
        (1 + ∑ c, setE_row (a f) x c ^ 2)⁻¹) ≤
        2 ^ Fintype.card F * (∏ f ∈ S, (1 + ‖setE_row (a f) x‖))⁻¹ := by
      calc
        _ ≤ ∏ f : F, 2 * (if f ∈ S then (1 + ‖setE_row (a f) x‖)⁻¹ else 1) := by
          apply Finset.prod_le_prod₀ (fun f _ =>
            mul_nonneg (by positivity) (inv_nonneg.mpr (hpos _).le))
          intro f _
          by_cases h : f ∈ S
          · simpa [h] using setE_row_decay (x := setE_row (a f) x) 1 (Or.inl rfl)
          · simpa [h] using setE_row_decay (x := setE_row (a f) x) 2 (Or.inr rfl)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            ← Finset.prod_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ S),
            Finset.prod_inv_distrib]
    have hg : (∏ i, ((1 + ∑ c, setE_row (b i) x c ^ 2) ^ (2 : ℕ))⁻¹) ≤
        4 ^ L * ∏ i, ((1 + ‖e x i‖) ^ (4 : ℕ))⁻¹ := by
      calc
        _ ≤ ∏ i : Fin L, 4 * ((1 + ‖e x i‖) ^ (4 : ℕ))⁻¹ :=
          Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (pow_nonneg (hpos _).le _))
            (fun i _ => setE_photon_decay _)
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
    have hInv : (∏ f ∈ S, (1 + ‖setE_row (a f) x‖))⁻¹ ≤ B * (1 + ‖e x‖)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Finset.prod_pos fun _ _ => by positivity)).mpr (hnorm x)
    refine (mul_le_mul hf hg hnonG (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left hInv
      (show 0 ≤ (2 : ℝ) ^ Fintype.card F * (4 ^ L * ∏ i, ((1 + ‖e x i‖) ^ (4 : ℕ))⁻¹)
        by positivity)
    convert h using 1 <;> ring

end QED.ChainProof.SetELink

end
