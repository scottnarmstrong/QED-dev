/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopOuter

/-!
# Absolute convergence of the loops with five sites and an inner photon

At a fixed parameter `s > 0` of the inner photon each of the fifteen places converges absolutely in
the loop momentum `L` and the photon momentum `l` together. A line with the momentum `p + l` is
bounded by `1 + ‖l‖` times the weight at `p`. So each term is bounded by a function of `l`, which
the Gauss factor makes integrable, times the product of the five weights without `l`.
-/

@[expose] public section

open MeasureTheory Matrix
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-! ### Continuity -/

section Continuity

variable {X : Type*} [TopologicalSpace X]

private theorem continuous_five {N S : X → Fin 5 → Mat} (hN : Continuous N) (hS : Continuous S) :
    Continuous fun x => five (N x) (S x) := by
  have f (i : Fin 5) := ((continuous_apply i).comp hN).matrix_mul ((continuous_apply i).comp hS)
  simp only [five_eq]
  exact ((f 0).matrix_mul ((f 1).matrix_mul ((f 2).matrix_mul
    ((f 3).matrix_mul (f 4))))).matrix_trace

variable {P : X → Fin 5 → E4} {l : X → E4} (hP : Continuous P) (hl : Continuous l)
  (m : Fin 5 → Fin 4) (j : Fin 5)

include hP

private theorem continuous_line (i : Fin 5) : Continuous fun x => propE (P x i) :=
  continuous_propE.comp ((continuous_apply i).comp hP)

private theorem continuous_props : Continuous fun x => props (P x) :=
  continuous_pi fun i => continuous_line hP i

include hl

private theorem continuous_inner (i : Fin 5) : Continuous fun x => propE (P x i + l x) :=
  continuous_propE.comp (((continuous_apply i).comp hP).add hl)

private theorem continuous_self :
    Continuous fun x => selfFive (fun i => gammaE (m i)) (P x) (l x) j := by
  have h : Continuous fun x => selfE (P x j) (l x) := continuous_finsetSum _ fun ν _ =>
    (continuous_const.matrix_mul (continuous_inner hP hl j)).matrix_mul continuous_const
  exact continuous_five continuous_const ((continuous_props hP).update j
    (((continuous_line hP j).matrix_mul h).matrix_mul (continuous_line hP j)))

private theorem continuous_vert :
    Continuous fun x => vertFive (fun i => gammaE (m i)) (P x) (l x) j := by
  have h : Continuous fun x => vertE (gammaE (m j)) (P x (j - 1)) (P x j) (l x) :=
    continuous_finsetSum _ fun ν _ =>
      (((continuous_const.matrix_mul (continuous_inner hP hl (j - 1))).matrix_mul
        continuous_const).matrix_mul (continuous_inner hP hl j)).matrix_mul continuous_const
  exact continuous_five (continuous_const.update j h) (continuous_props hP)

private theorem continuous_pair :
    Continuous fun x => pairFive (fun i => gammaE (m i)) (P x) (l x) j := by
  refine continuous_finsetSum _ fun ν _ => continuous_five ?_
    ((continuous_props hP).update j (continuous_inner hP hl j))
  exact (continuous_const.update j ((continuous_const.matrix_mul
    (continuous_inner hP hl (j - 1))).matrix_mul continuous_const)).update (j + 1)
      ((continuous_const.matrix_mul (continuous_inner hP hl (j + 1))).matrix_mul continuous_const)

end Continuity

/-! ### Bounds -/

section Bounds

open scoped Matrix.Norms.Operator

private theorem propE_shift {B : ℝ} (hB : PropBounds B) (p l : E4) :
    ‖propE (p + l)‖ ≤ B * ((1 + ‖l‖) * wt p) := by
  refine (hB.size _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hB.one_le))
  have := wt_shift (p + l) (-l)
  rw [add_neg_cancel_right, wt_neg, wt_eq l, inv_inv] at this
  linarith

private theorem propE_one {B : ℝ} (hB : PropBounds B) (p : E4) : ‖propE p‖ ≤ B :=
  (hB.size p).trans (mul_le_of_le_one_right (zero_le_one.trans hB.one_le) (wt_le_one p))

/-- A loop whose factors are bounded by the weights, and by `1 + ‖l‖` in addition at one place. -/
private theorem five_le {K y : ℝ} {N S : Fin 5 → Mat} {P : Fin 5 → E4} {j : Fin 5}
    (h : ∀ i, ‖N i * S i‖ ≤ K * ((if i = j then y else 1) * wt (P i))) :
    ‖five N S‖ ≤ 64 * K ^ 5 * (y * ∏ i, wt (P i)) := by
  have := (near_five (e := 0) (N' := N) (S' := S) fun i => Near.const le_rfl (h i)).1
  refine this.trans (le_of_eq ?_)
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private theorem norm_sum_four {X : Fin 4 → Mat} {c : ℝ} (h : ∀ ν, ‖X ν‖ ≤ c) :
    ‖∑ ν, X ν‖ ≤ 4 * c := by
  calc _ ≤ ∑ _ν : Fin 4, c := norm_sum_le_of_le _ fun ν _ => h ν
    _ = _ := by simp

variable {B : ℝ} (hB : PropBounds B) (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (j : Fin 5)

include hB

private theorem factor_le {y c : ℝ} {X : Mat} {i : Fin 5} {n : ℕ} (hn : n ≤ 6)
    (hy : 1 ≤ y) (hc4 : c ≤ 4) (h : ‖X‖ ≤ c * B ^ n * (y * wt (P i))) :
    ‖X‖ ≤ 4 * B ^ 6 * (y * wt (P i)) := by
  have hb : 0 ≤ B := zero_le_one.trans hB.one_le
  have := wt_pos (P i)
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul hc4 (pow_le_pow_right₀ hB.one_le hn)
    (by positivity) (by norm_num)) (by positivity))

private theorem plain_le {y : ℝ} {i : Fin 5} (hij : i ≠ j) : ‖gammaE (m i) * propE (P i)‖ ≤
    4 * B ^ 6 * ((if i = j then y else 1) * wt (P i)) := by
  rw [ite_eq_right hij]
  refine factor_le hB P (n := 2) (c := 1) (by norm_num) le_rfl (by norm_num) ?_
  exact (norm_mul_le_of_le (hB.gamma (m i)) (hB.size (P i))).trans_eq (by ring)

private theorem self_le : ‖selfFive (fun i => gammaE (m i)) P l j‖ ≤
    64 * (4 * B ^ 6) ^ 5 * ((1 + ‖l‖) * ∏ i, wt (P i)) := by
  have hl : 1 ≤ 1 + ‖l‖ := by linarith [norm_nonneg l]
  refine five_le (j := j) fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self, ite_eq_left rfl]
    refine factor_le hB P (n := 6) (c := 4) le_rfl hl le_rfl ?_
    have h1 : ‖selfE (P i) l‖ ≤ 4 * (B * B * B) := norm_sum_four fun ν =>
      norm_mul_le_of_le (norm_mul_le_of_le (hB.gamma ν) (propE_one hB _)) (hB.gamma ν)
    refine (norm_mul_le_of_le (hB.gamma (m i)) (norm_mul_le_of_le (norm_mul_le_of_le
      (hB.size (P i)) h1) (propE_one hB _))).trans ?_
    have hb : 0 ≤ B := zero_le_one.trans hB.one_le
    have hw := wt_pos (P i)
    calc _ = 4 * B ^ 6 * (1 * wt (P i)) := by ring
      _ ≤ _ := by gcongr
  · rw [Function.update_of_ne hij]
    exact plain_le hB m P j hij

private theorem vert_le : ‖vertFive (fun i => gammaE (m i)) P l j‖ ≤
    64 * (4 * B ^ 6) ^ 5 * ((1 + ‖l‖) * ∏ i, wt (P i)) := by
  have hl : 1 ≤ 1 + ‖l‖ := by linarith [norm_nonneg l]
  refine five_le (j := j) fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self, ite_eq_left rfl]
    refine factor_le hB P (n := 6) (c := 4) le_rfl hl le_rfl ?_
    have h1 : ‖vertE (gammaE (m i)) (P (i - 1)) (P i) l‖ ≤ 4 * (B * B * B * B * B) :=
      norm_sum_four fun ν => norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
        (norm_mul_le_of_le (hB.gamma ν) (propE_one hB _)) (hB.gamma (m i))) (propE_one hB _))
          (hB.gamma ν)
    refine (norm_mul_le_of_le h1 (hB.size (P i))).trans ?_
    have hb : 0 ≤ B := zero_le_one.trans hB.one_le
    have hw := wt_pos (P i)
    calc _ = 4 * B ^ 6 * (1 * wt (P i)) := by ring
      _ ≤ _ := by gcongr
  · rw [Function.update_of_ne hij]
    exact plain_le hB m P j hij

private theorem pair_le : ‖pairFive (fun i => gammaE (m i)) P l j‖ ≤
    4 * (64 * (4 * B ^ 6) ^ 5 * ((1 + ‖l‖) * ∏ i, wt (P i))) := by
  have hl : 1 ≤ 1 + ‖l‖ := by linarith [norm_nonneg l]
  have hj : j ≠ j + 1 := (by decide : ∀ j : Fin 5, j ≠ j + 1) j
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 64 * (4 * B ^ 6) ^ 5 * ((1 + ‖l‖) * ∏ i, wt (P i)))
      fun ν _ => five_le (j := j) fun i => ?_).trans_eq (by simp))
  by_cases hij : i = j
  · subst hij
    rw [Function.update_of_ne hj, Function.update_self, Function.update_self, ite_eq_left rfl]
    refine factor_le hB P (n := 4) (c := 1) (by norm_num) hl (by norm_num) ?_
    exact (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (hB.gamma ν)
      (propE_one hB _)) (hB.gamma (m i))) (propE_shift hB (P i) l)).trans_eq (by ring)
  · by_cases hi : i = j + 1
    · subst hi
      rw [Function.update_self, Function.update_of_ne hij, ite_eq_right hij]
      refine factor_le hB P (n := 4) (c := 1) (by norm_num) le_rfl (by norm_num) ?_
      exact (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (hB.gamma (m (j + 1)))
        (propE_one hB _)) (hB.gamma ν)) (hB.size (P (j + 1)))).trans_eq (by ring)
    · rw [Function.update_of_ne hi, Function.update_of_ne hij, Function.update_of_ne hij]
      exact plain_le hB m P j hij

end Bounds

/-! ### Integrability -/

private theorem integrable_gauss_one {s : ℝ} (hs : 0 < s) :
    Integrable fun l : E4 => gaussE s l * (1 + ‖l‖) := by
  have hm : Measurable fun l : E4 => gaussE s l * (1 + ‖l‖) := by unfold gaussE sqE; fun_prop
  refine ((integrable_gaussE (half_pos hs)).const_mul (2 + 2 / s)).mono' hm.aestronglyMeasurable
    (.of_forall fun l => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gaussE_pos s l).le (by positivity))]
  have h1 : gaussE s l = gaussE (s / 2) l * gaussE (s / 2) l := by
    rw [gaussE, gaussE, ← Real.exp_add]; congr 1; ring
  have h2 : gaussE (s / 2) l * (1 + ‖l‖) ≤ 2 + 2 / s := by
    have e : gaussE (s / 2) l = (Real.exp (s / 2 * sqE l))⁻¹ := by
      rw [gaussE, ← Real.exp_neg]; congr 1; ring
    rw [e, inv_mul_le_iff₀ (Real.exp_pos _)]
    have h3 := Real.add_one_le_exp (s / 2 * sqE l)
    have h4 := norm_sq_le_sqE l
    have h5 : s / 2 * ‖l‖ ^ 2 + 1 ≤ Real.exp (s / 2 * sqE l) :=
      (add_le_add_left (mul_le_mul_of_nonneg_left h4 (half_pos hs).le) 1).trans h3
    calc 1 + ‖l‖ ≤ (s / 2 * ‖l‖ ^ 2 + 1) * (2 + 2 / s) := by
          have : (s / 2 * ‖l‖ ^ 2 + 1) * (2 + 2 / s) = s * ‖l‖ ^ 2 + ‖l‖ ^ 2 + 2 + 2 / s := by
            field_simp; ring
          rw [this]
          have : 0 ≤ s * ‖l‖ ^ 2 := by positivity
          have : 0 ≤ 2 / s := by positivity
          nlinarith [sq_nonneg (‖l‖ - 1)]
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
  rw [h1, mul_assoc, mul_comm (2 + 2 / s)]
  exact mul_le_mul_of_nonneg_left h2 (gaussE_pos _ l).le

private theorem integrable_of_le {s : ℝ} (hs : 0 < s) (q : Fin 5 → E4)
    {f : (Fin 5 → E4) → E4 → ℂ} {C : ℝ}
    (hc : Continuous fun x : E4 × E4 => f (fun j => x.1 + q j) x.2)
    (hf : ∀ P l, ‖f P l‖ ≤ C * ((1 + ‖l‖) * ∏ i, wt (P i))) :
    Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) * f (fun j => x.1 + q j) x.2 := by
  obtain ⟨_, _, h⟩ := one_loop (n := 4) (fun _ => 1) (fun _ => zero_le_one) (by norm_num)
  have h1 := (h q).1
  simp only [Real.rpow_one] at h1
  have hg : Measurable fun x : E4 × E4 => (gaussE s x.2 : ℂ) := by unfold gaussE sqE; fun_prop
  refine ((h1.mul_prod (integrable_gauss_one hs)).const_mul C).mono'
    (hg.aestronglyMeasurable.mul hc.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussE_pos s x.2).le]
  refine (mul_le_mul_of_nonneg_left (hf _ _) (gaussE_pos s x.2).le).trans_eq ?_
  ring

private theorem exists_bounds : ∃ B : ℝ, PropBounds B := by
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_prop_bound
  exact ⟨B, h1, h2, h3, h4⟩

variable {s : ℝ} (hs : 0 < s) (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (j : Fin 5)

include hs

/-- The self-energy on the line `j`. -/
theorem integrable_selfFive : Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
    selfFive (fun i => gammaE (m i)) (fun j => x.1 + q j) x.2 j := by
  obtain ⟨B, hB⟩ := exists_bounds
  exact integrable_of_le hs q (f := fun P l => selfFive (fun i => gammaE (m i)) P l j)
    (continuous_self (by fun_prop) continuous_snd m j) fun P l => self_le hB m P l j

/-- The vertex correction at the site `j`. -/
theorem integrable_vertFive : Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
    vertFive (fun i => gammaE (m i)) (fun j => x.1 + q j) x.2 j := by
  obtain ⟨B, hB⟩ := exists_bounds
  exact integrable_of_le hs q (f := fun P l => vertFive (fun i => gammaE (m i)) P l j)
    (continuous_vert (by fun_prop) continuous_snd m j) fun P l => vert_le hB m P l j

/-- The inner photon around the sites `j` and `j + 1`. -/
theorem integrable_pairFive : Integrable fun x : E4 × E4 => (gaussE s x.2 : ℂ) *
    pairFive (fun i => gammaE (m i)) (fun j => x.1 + q j) x.2 j := by
  obtain ⟨B, hB⟩ := exists_bounds
  exact integrable_of_le hs q (f := fun P l => pairFive (fun i => gammaE (m i)) P l j)
    (continuous_pair (by fun_prop) continuous_snd m j) fun P l =>
      (pair_le hB m P l j).trans_eq (mul_assoc _ _ _).symm

end QED.FourLoop.LoopB

end
