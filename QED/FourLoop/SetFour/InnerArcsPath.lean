/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.InnerArcs
public import QED.FourLoop.SetFour.InnerShiftOne
import QED.FourLoop.SetFour.InnerSlit
import QED.FourLoop.SetFour.InnerLineBound
import QED.DimReg.LPLiftAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Group IV(d): the tensor with two factors of photon momenta on the shifted path

`box_path`: at photon momenta on the path with the part `τ < 1` of the shift, the light-by-light
tensor is the sum of five integrals over a real loop momentum, and these converge absolutely.

* `lineC`, `lineZ`: the propagator of the loop and the momenta of its lines, at complex momenta;
* `arcTerm`, `boxZ`: the integrand for one order and for the sum of the three orders;
* `arcTerm_bound`: the bound by the power `-6` of the loop momentum.

Both sides are holomorphic in one complex variable `w` which multiplies the shift of the energies.
They agree for real `w` by `box_arcs`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl

namespace QED.FourLoop.InnerLight

/-! ### Definitions -/

/-- The propagator of the loop of mass `1` at a complex momentum. -/
noncomputable def lineC (w : Fin 4 → ℂ) : Spin := (sqC w + 1)⁻¹ • numE 1 w

/-- The momenta of the lines of the loop without the loop momentum. -/
def lineZ (F : Fin 3) (z : Fin 3 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![z 0, z 1, z 2, 0], ![z 0, z 1, z 1 - z 2, 0], ![z 0, z 0 - z 1 + z 2, z 2, 0]] F

/-- One order of the loop with two factors of photon momenta. The photons `0` and `3` have the
momenta `z₀` and `-z₂`; the signs of the momentum and of the derivatives cancel. -/
noncomputable def arcTerm (F : Fin 3) (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) (l : Fin 4 → ℝ) :
    ℂ :=
  arcSum F fun i j => insertWord (fun j => ends (z 0) (z 2) ν (ordT F j))
    (fun j => lineC (castE l + lineZ F z j)) i j (gammaE (ν 0)) (gammaE (ν 3))

/-- **The three orders**, with the factor `2` for the opposite orders. -/
noncomputable def boxZ (z : Fin 3 → Fin 4 → ℂ) (ν : Fin 4 → Fin 4) (l : Fin 4 → ℝ) : ℂ :=
  ∑ F : Fin 3, 2 * arcTerm F z ν l

/-! ### Bounds -/

section Norms

open scoped Matrix.Norms.Operator

/-- Momenta with real spatial parts, bounded energies and a small imaginary part. -/
structure Slim (τ R : ℝ) (w : Fin 4 → ℂ) : Prop where
  space : ∀ l : Fin 3, (w l.succ).im = 0
  energy : |(w 0).im| ≤ τ
  size : ‖w‖ ≤ R

private theorem slim_den {τ R : ℝ} {w : Fin 4 → ℂ} (h : Slim τ R w) (l : Fin 4 → ℝ) :
    ‖l + fun μ => (w μ).re‖ ^ 2 + (1 - τ ^ 2) ≤ (sqC (castE l + w) + 1).re := by
  have h1 := sum_sq_ge (l + fun μ => (w μ).re)
  have h2 : (w 0).im ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h.energy 2
  have e (μ : Fin 4) : ((castE l + w) μ ^ 2).re = (l μ + (w μ).re) ^ 2 - (w μ).im ^ 2 := by
    simp [castE, sq]
  simp only [sqC, add_re, one_re, re_sum, e, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun μ => (w μ).im ^ 2)]
  simp only [h.space, Pi.add_apply] at h1 ⊢
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  linarith

theorem slim_ne {τ R : ℝ} (hτ : |τ| < 1) {w : Fin 4 → ℂ} (h : Slim τ R w) (l : Fin 4 → ℝ) :
    sqC (castE l + w) + 1 ≠ 0 := by
  intro e
  have h1 := slim_den h l
  rw [e, zero_re] at h1
  have := (sq_lt_one_iff_abs_lt_one τ).2 hτ
  nlinarith [sq_nonneg ‖l + fun μ => (w μ).re‖]

/-- **The bound of a propagator** of the loop, uniform in the photon momenta of a bounded set. -/
theorem lineC_bound {τ R : ℝ} (hτ : |τ| < 1) {w : Fin 4 → ℂ} (h : Slim τ R w) (l : Fin 4 → ℝ) :
    ‖lineC (castE l + w)‖ ≤ 8 * (1 + R) ^ 3 / (1 - τ ^ 2) * (1 + ‖l‖)⁻¹ := by
  have ht : 0 < 1 - τ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one τ).2 hτ)
  have ht1 : 1 - τ ^ 2 ≤ 1 := by linarith [sq_nonneg τ]
  have hR : 0 ≤ R := (norm_nonneg w).trans h.size
  have hl := norm_nonneg l
  set y := ‖l + fun μ => (w μ).re‖ with hy
  have y0 : 0 ≤ y := norm_nonneg _
  have h1 : 1 + ‖l‖ ≤ (1 + R) * (1 + y) := by
    have h2 : ‖fun μ => (w μ).re‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).2 fun μ =>
      ((abs_re_le_norm (w μ)).trans (norm_le_pi_norm w μ)).trans h.size
    have h3 : ‖l‖ ≤ y + ‖fun μ => (w μ).re‖ := by
      simpa using norm_sub_le (l + fun μ => (w μ).re) fun μ => (w μ).re
    nlinarith
  have h4 : (1 - τ ^ 2) * (1 + y) ^ 2 / 2 ≤ ‖sqC (castE l + w) + 1‖ := by
    refine le_trans ?_ ((slim_den h l).trans (re_le_norm _))
    nlinarith [sq_nonneg (1 - y), mul_nonneg (sub_nonneg.2 ht1) (sq_nonneg y)]
  have h5 : ‖numE 1 (castE l + w)‖ ≤ 4 * (1 + R) * (1 + ‖l‖) := by
    refine (numE_norm_le _).trans ?_
    have := (norm_add_le (castE l) w).trans (add_le_add (norm_castE l).le h.size)
    nlinarith [mul_nonneg hR hl]
  rw [lineC, norm_smul, norm_inv]
  have h6 : 0 < (1 - τ ^ 2) * (1 + y) ^ 2 / 2 := by positivity
  refine (mul_le_mul (inv_anti₀ h6 h4) h5 (norm_nonneg _) (by positivity)).trans ?_
  rw [inv_mul_le_iff₀ h6]
  have h7 : (1 + ‖l‖) ^ 2 ≤ (1 + R) ^ 2 * (1 + y) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have e : (1 - τ ^ 2) * (1 + y) ^ 2 / 2 * (8 * (1 + R) ^ 3 / (1 - τ ^ 2) * (1 + ‖l‖)⁻¹) =
      4 * (1 + R) * ((1 + R) ^ 2 * (1 + y) ^ 2) * (1 + ‖l‖)⁻¹ := by
    field_simp
    ring
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 4 * (1 + R))]

private theorem ringWord_bound {H S : Fin 4 → Spin} {h s : Fin 4 → ℝ} (hH : ∀ j, ‖H j‖ ≤ h j)
    (hS : ∀ j, ‖S j‖ ≤ s j) : ‖ringWord H S‖ ≤ 4 * ((∏ j, h j) * ∏ j, s j) := by
  refine (spin_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have m {A B : Spin} {a b : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) := norm_mul_le_of_le hA hB
  refine (m (m (m (m (m (m (m (hH 0) (hS 0)) (hH 1)) (hS 1)) (hH 2)) (hS 2)) (hH 3))
    (hS 3)).trans_eq ?_
  simp only [Fin.prod_univ_four]
  ring

/-- The bound of a word with two insertions of gamma matrices into different lines. -/
theorem insertWord_bound {H L : Fin 4 → Spin} {h : Fin 4 → ℝ} {b : ℝ} (hH : ∀ j, ‖H j‖ ≤ h j)
    (hL : ∀ j, ‖L j‖ ≤ b) {i j : Fin 4} (hij : i ≠ j) (μ ρ : Fin 4) :
    ‖insertWord H L i j (gammaE μ) (gammaE ρ)‖ ≤ 4 * ((∏ j, h j) * b ^ 6) := by
  have two (j μ : Fin 4) : ‖L j * gammaE μ * L j‖ ≤ b ^ 2 :=
    (norm_mul_le_of_le (norm_mul_le_of_le (hL j) (gammaE_norm_le μ)) (hL j)).trans_eq (by ring)
  have h1 := ringWord_bound (S := Function.update (Function.update L i (L i * gammaE μ * L i)) j
    (L j * gammaE ρ * L j)) (s := fun m => if m = j then b ^ 2 else if m = i then b ^ 2 else b)
    hH fun m => by
      simp only [Function.update_apply]
      split_ifs
      · exact two j ρ
      · exact two i μ
      · exact hL m
  refine h1.trans_eq (congrArg (fun x => 4 * ((∏ j, h j) * x)) ?_)
  rw [Fin.prod_univ_four]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; ring)

theorem arcSum_bound (F : Fin 3) {f : Fin 4 → Fin 4 → ℂ} {b : ℝ}
    (h : ∀ i j, i ≠ j → ‖f i j‖ ≤ b) : ‖arcSum F f‖ ≤ 2 * b := by
  have h0 := (norm_nonneg _).trans (h 0 1 (by decide))
  fin_cases F
  · exact (norm_add_le_of_le (h 0 2 (by decide)) (h 1 2 (by decide))).trans_eq (by ring)
  · exact (h 3 2 (by decide)).trans (by linarith)
  · exact (norm_add_le_of_le (h 0 1 (by decide)) (h 0 2 (by decide))).trans_eq (by ring)

/-- **The bound of one order**, uniform in the photon momenta of a bounded set. -/
theorem arcTerm_bound {τ R : ℝ} (hτ : |τ| < 1) {z : Fin 3 → Fin 4 → ℂ} (F : Fin 3)
    (hs : ∀ j, Slim τ R (lineZ F z j)) (h0 : ‖z 0‖ ≤ R) (h2 : ‖z 2‖ ≤ R) (ν : Fin 4 → Fin 4)
    (l : Fin 4 → ℝ) : ‖arcTerm F z ν l‖ ≤
      128 * R ^ 2 * (8 * (1 + R) ^ 3 / (1 - τ ^ 2)) ^ 6 * ((1 + ‖l‖) ^ 6)⁻¹ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans h0
  let e : Fin 4 → ℝ := ![4 * R, 1, 1, 4 * R]
  have hH (j : Fin 4) : ‖ends (z 0) (z 2) ν j‖ ≤ e j := by
    have s {x : Fin 4 → ℂ} (h : ‖x‖ ≤ R) : ‖slashE x‖ ≤ 4 * R :=
      (slashE_norm_le x).trans (by linarith)
    fin_cases j
    · exact s h0
    · exact gammaE_norm_le _
    · exact gammaE_norm_le _
    · exact s h2
  have hp : ∏ j, e (ordT F j) = 16 * R ^ 2 := by
    fin_cases F <;> simp [Fin.prod_univ_four, ordT, e] <;> ring
  refine (arcSum_bound F fun i j hij => insertWord_bound (h := fun j => e (ordT F j))
    (fun j => hH _) (fun j => lineC_bound hτ (hs j) l) hij _ _).trans_eq ?_
  rw [hp, mul_pow, inv_pow]
  ring

/-! ### Regularity -/

theorem continuous_arcTerm {τ R : ℝ} (hτ : |τ| < 1) {z : Fin 3 → Fin 4 → ℂ} (F : Fin 3)
    (hs : ∀ j, Slim τ R (lineZ F z j)) (ν : Fin 4 → Fin 4) : Continuous (arcTerm F z ν) := by
  have hL (j : Fin 4) : Continuous fun l : Fin 4 → ℝ => lineC (castE l + lineZ F z j) := by
    have h1 : Continuous fun l : Fin 4 → ℝ => sqC (castE l + lineZ F z j) + 1 := by
      unfold sqC castE
      fun_prop
    have h2 : Continuous fun l : Fin 4 → ℝ => numE 1 (castE l + lineZ F z j) := by
      unfold numE slashE castE
      fun_prop
    exact (h1.inv₀ fun l => slim_ne hτ (hs j) l).smul h2
  have hI (i j : Fin 4) : Continuous fun l : Fin 4 → ℝ => insertWord
      (fun j => ends (z 0) (z 2) ν (ordT F j)) (fun j => lineC (castE l + lineZ F z j)) i j
        (gammaE (ν 0)) (gammaE (ν 3)) := by
    have hS (m : Fin 4) : Continuous fun l : Fin 4 → ℝ => Function.update (Function.update
        (fun j => lineC (castE l + lineZ F z j)) i (lineC (castE l + lineZ F z i) *
          gammaE (ν 0) * lineC (castE l + lineZ F z i))) j (lineC (castE l + lineZ F z j) *
            gammaE (ν 3) * lineC (castE l + lineZ F z j)) m := by
      have hi := hL i
      have hj := hL j
      have hm := hL m
      simp only [Function.update_apply]
      split_ifs <;> fun_prop
    unfold insertWord ringWord
    have h0 := hS 0
    have h1 := hS 1
    have h2 := hS 2
    have h3 := hS 3
    fun_prop
  unfold arcTerm
  fin_cases F
  · exact (hI 0 2).add (hI 1 2)
  · exact hI 3 2
  · exact (hI 0 1).add (hI 0 2)

theorem integrable_arcTerm {τ R : ℝ} (hτ : |τ| < 1) {z : Fin 3 → Fin 4 → ℂ} (F : Fin 3)
    (hs : ∀ j, Slim τ R (lineZ F z j)) (h0 : ‖z 0‖ ≤ R) (h2 : ‖z 2‖ ≤ R) (ν : Fin 4 → Fin 4) :
    Integrable (arcTerm F z ν) :=
  (integrable_six _).mono' (continuous_arcTerm hτ F hs ν).aestronglyMeasurable
    (.of_forall fun l => arcTerm_bound hτ F hs h0 h2 ν l)

private theorem differentiable_slashE : Differentiable ℂ slashE := by
  unfold slashE
  fun_prop

private theorem differentiableAt_lineC {v : Fin 4 → ℂ} (h : sqC v + 1 ≠ 0) :
    DifferentiableAt ℂ lineC v := by
  have h1 : Differentiable ℂ fun v : Fin 4 → ℂ => sqC v + 1 := by
    unfold sqC
    fun_prop
  have h2 : Differentiable ℂ (numE 1) := by
    unfold numE
    exact (differentiable_const _).sub differentiable_slashE
  exact ((h1 v).fun_inv h).fun_smul (h2 v)

/-- One order depends holomorphically on a complex variable in the photon momenta. -/
theorem differentiableAt_arcTerm {τ R : ℝ} (hτ : |τ| < 1) {z : ℂ → Fin 3 → Fin 4 → ℂ} {w : ℂ}
    (hz : Differentiable ℂ z) (F : Fin 3) (hs : ∀ j, Slim τ R (lineZ F (z w) j))
    (ν : Fin 4 → Fin 4) (l : Fin 4 → ℝ) : DifferentiableAt ℂ (fun w => arcTerm F (z w) ν l) w := by
  have hz' (j : Fin 3) : Differentiable ℂ fun w => z w j := fun w =>
    differentiableAt_pi.1 (hz w) j
  have hZ (j : Fin 4) : Differentiable ℂ fun w => castE l + lineZ F (z w) j := by
    have h0 := hz' 0
    have h1 := hz' 1
    have h2 := hz' 2
    fin_cases F <;> fin_cases j <;> simp [lineZ] <;> fun_prop
  have hL (j : Fin 4) : DifferentiableAt ℂ (fun w => lineC (castE l + lineZ F (z w) j)) w :=
    DifferentiableAt.comp w (g := lineC) (differentiableAt_lineC (slim_ne hτ (hs j) l)) (hZ j w)
  have hE (j : Fin 4) : DifferentiableAt ℂ (fun w => ends (z w 0) (z w 2) ν j) w := by
    fin_cases j
    · exact (differentiable_slashE.comp (hz' 0)) w
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact (differentiable_slashE.comp (hz' 2)) w
  have hI (i j : Fin 4) : DifferentiableAt ℂ (fun w => insertWord
      (fun j => ends (z w 0) (z w 2) ν (ordT F j)) (fun j => lineC (castE l + lineZ F (z w) j)) i j
        (gammaE (ν 0)) (gammaE (ν 3))) w := by
    have hS (m : Fin 4) : DifferentiableAt ℂ (fun w => Function.update (Function.update
        (fun j => lineC (castE l + lineZ F (z w) j)) i (lineC (castE l + lineZ F (z w) i) *
          gammaE (ν 0) * lineC (castE l + lineZ F (z w) i))) j (lineC (castE l + lineZ F (z w) j) *
            gammaE (ν 3) * lineC (castE l + lineZ F (z w) j)) m) w := by
      simp only [Function.update_apply]
      split_ifs
      · exact ((hL j).mul_const _).mul (hL j)
      · exact ((hL i).mul_const _).mul (hL i)
      · exact hL m
    have e (m : Fin 4) := hE (ordT F m)
    have h1 := (((((((e 0).mul (hS 0)).mul (e 1)).mul (hS 1)).mul (e 2)).mul (hS 2)).mul
      (e 3)).mul (hS 3)
    exact (LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin 4) ℂ ℂ)).differentiableAt.comp _ h1
  unfold arcTerm
  fin_cases F
  · exact (hI 0 2).add (hI 1 2)
  · exact hI 3 2
  · exact (hI 0 1).add (hI 0 2)

end Norms

/-! ### Real momenta -/

private theorem lineR_eq (q w : Fin 4 → ℝ) : lineR 1 q w = lineC (castE q + castE w) := by
  simp [lineR, lineC, lineDen]

private theorem castE_add (x y : Fin 4 → ℝ) : castE (x + y) = castE x + castE y := by
  funext μ
  simp [castE]

private theorem photon_real (a : Fin 3 → Fin 4 → ℝ) :
    (photon fun j => castE (a j)) = fun j => castE (realPhoton a j) := by
  funext j μ
  fin_cases j <;> simp [photon, realPhoton, castE]

private theorem slim_real (a : Fin 3 → Fin 4 → ℝ) : ∃ R : ℝ, (∀ F j, Slim 0 R (lineZ F
    (fun j => castE (a j)) j)) ∧ ∀ j, ‖castE (a j)‖ ≤ R := by
  have e (F : Fin 3) (j : Fin 4) : ∃ v : Fin 4 → ℝ,
      lineZ F (fun j => castE (a j)) j = castE v := by
    have e0 : (0 : Fin 4 → ℂ) = castE 0 := by funext μ; simp [castE]
    have e1 : castE (a 1) - castE (a 2) = castE (a 1 - a 2) := by funext μ; simp [castE]
    have e2 : castE (a 0) - castE (a 1) + castE (a 2) = castE (a 0 - a 1 + a 2) := by
      funext μ; simp [castE]
    fin_cases F <;> fin_cases j <;>
      first
      | exact ⟨a 0, rfl⟩
      | exact ⟨a 1, rfl⟩
      | exact ⟨a 2, rfl⟩
      | exact ⟨0, e0⟩
      | exact ⟨_, e1⟩
      | exact ⟨_, e2⟩
  choose v hv using e
  refine ⟨∑ F, ∑ j, ‖v F j‖ + ∑ j, ‖a j‖, fun F j => ⟨fun l => ?_, ?_, ?_⟩, fun j => ?_⟩
  · rw [hv]; simp [castE]
  · rw [hv]; simp [castE]
  · rw [hv, norm_castE]
    have h1 := Finset.single_le_sum (f := fun j => ‖v F j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun F => ∑ j, ‖v F j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ F)
    have h3 : 0 ≤ ∑ j, ‖a j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact h1.trans (h2.trans (by linarith))
  · rw [norm_castE]
    have h1 := Finset.single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)
    have h3 : 0 ≤ ∑ F, ∑ j, ‖v F j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact h1.trans (by linarith)

/-- The five integrals at real momenta. -/
private theorem box_real (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) :
    (Real.pi : ℂ) ^ 2 * box (photon fun j => castE (a j)) ν =
      ∫ l, boxZ (fun j => castE (a j)) ν l := by
  have hsum : ∑ j, realPhoton a j = 0 := by simp [realPhoton, Fin.sum_univ_four]
  obtain ⟨R, hR, hR'⟩ := slim_real a
  have hi (F : Fin 3) := integrable_arcTerm (τ := 0) (by simp) F (hR F) (hR' 0) (hR' 2) ν
  -- the loop momentum of the second order
  let v : Fin 3 → Fin 4 → ℝ := ![0, a 0, 0]
  have hv (F : Fin 3) (j : Fin 4) (l : Fin 4 → ℝ) : lineC (castE (l + v F) + castE
      (momT F (realPhoton a) j)) = lineC (castE l + lineZ F (fun j => castE (a j)) j) := by
    congr 1
    funext μ
    fin_cases F <;> fin_cases j <;> simp [v, momT, lineZ, realPhoton, castE]
    ring
  have hF (F : Fin 3) (l : Fin 4 → ℝ) : (arcSum F fun i j => insertWord (fun j => ends
      (castE (realPhoton a 0)) (castE (realPhoton a 3)) ν (ordT F j))
        (lineT F (realPhoton a) (l + v F)) i j (gammaE (ν 0)) (gammaE (ν 3))) =
          -arcTerm F (fun j => castE (a j)) ν l := by
    have e1 : lineT F (realPhoton a) (l + v F) = fun j =>
        lineC (castE l + lineZ F (fun j => castE (a j)) j) := by
      funext j
      rw [lineT, lineR_eq, hv]
    have e2 (S : Fin 4 → Spin) : ringWord (fun j => ends (castE (realPhoton a 0))
        (castE (realPhoton a 3)) ν (ordT F j)) S =
          -ringWord (fun j => ends (castE (a 0)) (castE (a 2)) ν (ordT F j)) S := by
      have h0 : castE (realPhoton a 0) = castE (a 0) := by simp [realPhoton]
      have h3 : slashE (castE (realPhoton a 3)) = -slashE (castE (a 2)) := by
        simp [realPhoton, slashE, castE]
      fin_cases F <;> simp [ringWord, ends, ordT, h0, h3]
    simp only [e1, insertWord, e2, arcTerm]
    fin_cases F <;> simp [arcSum] <;> ring
  rw [photon_real, box_arcs hsum]
  have iF (F : Fin 3) : Integrable fun q => 2 * arcSum F fun i j => insertWord (fun j => ends
      (castE (realPhoton a 0)) (castE (realPhoton a 3)) ν (ordT F j))
        (lineT F (realPhoton a) q) i j (gammaE (ν 0)) (gammaE (ν 3)) := by
    refine Integrable.const_mul ?_ 2
    have h := (hi F).neg.comp_add_right (-v F)
    refine h.congr (.of_forall fun q => ?_)
    have h2 := hF F (q + -v F)
    rw [neg_add_cancel_right] at h2
    exact h2.symm
  unfold boxZ
  rw [integral_finsetSum _ fun F _ => iF F, integral_finsetSum _ fun F _ => (hi F).const_mul 2,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [integral_const_mul, integral_const_mul, ← integral_add_right_eq_self _ (v F)]
  simp only [hF, integral_neg, mul_neg, neg_neg]

/-! ### Continuation to the path -/

/-- The momenta with the multiple `w` of the direction of the shift. -/
private noncomputable def along (a : Fin 3 → Fin 4 → ℝ) (w : ℂ) (j : Fin 3) : Fin 4 → ℂ :=
  castE (a j) + w • Pi.single 0 (pathShift a j : ℂ)

private theorem along_path (a : Fin 3 → Fin 4 → ℝ) (τ : ℝ) :
    along a (-(τ * I)) = constPath (partShift τ a) a := by
  funext j μ
  refine Fin.cases ?_ (fun l => ?_) μ
  · simp [along, constPath, partShift, castE]
    ring
  · simp [along, constPath, castE]

private theorem along_real (a : Fin 3 → Fin 4 → ℝ) (t : ℝ) :
    along a t = fun j => castE (a j + t • Pi.single 0 (pathShift a j)) := by
  funext j μ
  refine Fin.cases ?_ (fun l => ?_) μ <;> simp [along, castE]

private theorem along_im (a : Fin 3 → Fin 4 → ℝ) (w : ℂ) (j : Fin 3) :
    (along a w j 0).im = w.im * pathShift a j ∧ ∀ l : Fin 3, (along a w j l.succ).im = 0 := by
  constructor
  · simp [along, castE]
  · intro l
    simp [along, castE]

private theorem along_slim (a : Fin 3 → Fin 4 → ℝ) {τ B : ℝ} {w : ℂ} (hw : |w.im| ≤ τ)
    (hB : ∀ j, ‖along a w j‖ ≤ B) (F : Fin 3) (j : Fin 4) :
    Slim τ (3 * B) (lineZ F (along a w) j) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hw
  have s0 := fun l => (along_im a w 0).2 l
  have s1 := fun l => (along_im a w 1).2 l
  have s2 := fun l => (along_im a w 2).2 l
  have e0 := (along_im a w 0).1
  have e1 := (along_im a w 1).1
  have e2 := (along_im a w 2).1
  have n (i : Fin 3) := pathShift_nonneg a i
  have u (i : Fin 3) := pathShift_le a i
  have small {c : ℝ} (hc : |c| ≤ 1) : |w.im * c| ≤ τ := by
    rw [abs_mul]
    exact (mul_le_mul hw hc (abs_nonneg _) hτ).trans_eq (mul_one τ)
  have c1 (i : Fin 3) : |pathShift a i| ≤ 1 := by
    rw [abs_of_nonneg (n i)]
    linarith [u i]
  have c2 : |pathShift a 1 - pathShift a 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [n 1, n 2, u 1, u 2]
  have c3 : |pathShift a 0 - pathShift a 1 + pathShift a 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [n 0, n 1, n 2, u 0, u 1, u 2]
  have z0 : Slim τ (3 * B) 0 := ⟨by simp, by simpa using hτ, by simpa using hB0⟩
  have zj (i : Fin 3) : Slim τ (3 * B) (along a w i) :=
    ⟨(along_im a w i).2, by rw [(along_im a w i).1]; exact small (c1 i), by linarith [hB i]⟩
  have z12 : Slim τ (3 * B) (along a w 1 - along a w 2) := by
    refine ⟨fun l => by simp [s1, s2], ?_, ?_⟩
    · rw [Pi.sub_apply, sub_im, e1, e2, ← mul_sub]
      exact small c2
    · exact (norm_sub_le _ _).trans (by linarith [hB 1, hB 2])
  have z012 : Slim τ (3 * B) (along a w 0 - along a w 1 + along a w 2) := by
    refine ⟨fun l => by simp [s0, s1, s2], ?_, ?_⟩
    · rw [Pi.add_apply, Pi.sub_apply, add_im, sub_im, e0, e1, e2, ← mul_sub, ← mul_add]
      exact small c3
    · have g0 := norm_sub_le (along a w 0) (along a w 1)
      have g1 := hB 0
      have g2 := hB 1
      have g3 := hB 2
      exact (norm_add_le _ _).trans (by linarith)
  fin_cases F <;> fin_cases j <;>
    first
    | exact z0
    | exact zj 0
    | exact zj 1
    | exact zj 2
    | exact z12
    | exact z012

private theorem along_wide (a : Fin 3 → Fin 4 → ℝ) {w : ℂ} (hw : |w.im| < 1) :
    Wide (photon (along a w)) := by
  have e (i : Fin 3) := (along_im a w i).1
  have hd (i : Fin 3) : |w.im * pathShift a i| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (pathShift_nonneg a i)]
    nlinarith [pathShift_nonneg a i, pathShift_le a i, abs_nonneg w.im]
  have h0 := abs_le.1 (hd 0)
  have h1 := abs_le.1 (hd 1)
  have h2 := abs_le.1 (hd 2)
  refine ⟨by simp [photon, Fin.sum_univ_four], fun j l => ?_, fun j => ?_, fun i j hij => ?_⟩
  · fin_cases j <;> simp [photon, (along_im a w _).2]
  · rw [abs_le]
    fin_cases j <;> simp [photon, e] <;> constructor <;> linarith
  · rw [abs_le]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [photon, e]; constructor <;> linarith)

/-- The strip of the variable `w`. -/
private def strip : Set ℂ := {w | |w.im| < 1}

private theorem differentiable_along (a : Fin 3 → Fin 4 → ℝ) : Differentiable ℂ (along a) := by
  unfold along
  fun_prop

/-- Bounds on a bounded set. -/
private theorem along_bound (a : Fin 3 → Fin 4 → ℝ) (r : ℝ) :
    ∃ B : ℝ, ∀ w : ℂ, ‖w‖ ≤ r → ∀ j, ‖along a w j‖ ≤ B := by
  refine ⟨‖a‖ + r, fun w hw j => ?_⟩
  have hr : 0 ≤ r := (norm_nonneg w).trans hw
  have hs : ‖(Pi.single 0 (pathShift a j : ℂ) : Fin 4 → ℂ)‖ ≤ 1 := by
    rw [Pi.norm_single, norm_real, Real.norm_of_nonneg (pathShift_nonneg a j)]
    linarith [pathShift_le a j]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_castE]
    exact norm_le_pi_norm a j
  · rw [norm_smul]
    exact (mul_le_mul hw hs (norm_nonneg _) hr).trans_eq (mul_one r)

private theorem along_integrable (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) {w : ℂ}
    (hw : |w.im| < 1) (F : Fin 3) : Integrable (arcTerm F (along a w) ν) := by
  obtain ⟨B, hB⟩ := along_bound a ‖w‖
  have hB' := hB w le_rfl
  have hB0 := (norm_nonneg _).trans (hB' 0)
  exact integrable_arcTerm (by rwa [abs_abs]) F (along_slim a le_rfl hB' F)
    (by linarith [hB' 0]) (by linarith [hB' 2]) ν

private theorem right_analytic (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) :
    AnalyticOnNhd ℂ (fun w => ∫ l, boxZ (along a w) ν l) strip := by
  refine QED.DimReg.LPLift.analyticOnNhd_integral_of_dominated (f := fun w l =>
    boxZ (along a w) ν l) (isOpen_strip 1) (fun w hw => ?_)
      (.of_forall fun l => ?_) fun w₀ hw₀ => ?_
  · exact (integrable_finsetSum _ fun F _ => (along_integrable a ν hw F).const_mul
      2).aestronglyMeasurable
  · refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) (isOpen_strip 1)
    obtain ⟨B, hB⟩ := along_bound a ‖w‖
    exact (DifferentiableAt.fun_sum fun F _ => (differentiableAt_arcTerm (τ := |w.im|)
        (by rwa [abs_abs]) (differentiable_along a) F
      (along_slim a le_rfl (hB w le_rfl) F) ν l).const_mul 2).differentiableWithinAt
  · obtain ⟨B, hB⟩ := along_bound a (‖w₀‖ + 1)
    obtain ⟨τ', h2, h3⟩ := exists_between (show |w₀.im| < 1 from hw₀)
    have hτ' : 0 ≤ τ' := (abs_nonneg _).trans h2.le
    refine ⟨min 1 (τ' - |w₀.im|), lt_min one_pos (sub_pos.2 h2), fun l => ∑ _F : Fin 3, 2 *
      (128 * (3 * B) ^ 2 * (8 * (1 + 3 * B) ^ 3 / (1 - τ' ^ 2)) ^ 6 * ((1 + ‖l‖) ^ 6)⁻¹),
      integrable_finsetSum _ fun _ _ => (integrable_six _).const_mul 2, fun w hw =>
        .of_forall fun l => ?_⟩
    have hw' : ‖w - w₀‖ < min 1 (τ' - |w₀.im|) := by simpa [dist_eq_norm] using hw
    have hn : ‖w‖ ≤ ‖w₀‖ + 1 := by
      have := norm_sub_norm_le w w₀
      have := hw'.le.trans (min_le_left _ _)
      linarith
    have him : |w.im| ≤ τ' := by
      have g1 := abs_im_le_norm (w - w₀)
      have g2 := hw'.le.trans (min_le_right _ _)
      have g3 := abs_sub_abs_le_abs_sub w.im w₀.im
      rw [sub_im] at g1
      linarith
    have hB' := hB w hn
    have hB0 := (norm_nonneg _).trans (hB' 0)
    refine norm_sum_le_of_le _ fun F _ => ?_
    rw [norm_mul]
    refine mul_le_mul (by simp) (arcTerm_bound (by rwa [abs_of_nonneg hτ']) F
      (along_slim a him hB' F) (by linarith [hB' 0]) (by linarith [hB' 2]) ν l)
        (norm_nonneg _) (by norm_num)

private theorem left_analytic (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) :
    AnalyticOnNhd ℂ (fun w => (Real.pi : ℂ) ^ 2 * box (photon (along a w)) ν) strip := by
  have e (w : ℂ) : photon (along a w) = photon (along a 0) +
      w • photon fun j => Pi.single 0 (pathShift a j : ℂ) := by
    funext j μ
    fin_cases j <;> simp [photon, along] <;> ring
  have h := box_analytic (photon (along a 0))
    (photon fun j => Pi.single 0 (pathShift a j : ℂ)) ν (isOpen_strip 1) fun w hw => by
      rw [← e]
      exact (along_wide a hw).good
  simp only [← e] at h
  exact analyticOnNhd_const.mul h

/-- **The tensor on the shifted path** as the sum of five integrals over a real loop momentum, for
the part `τ < 1` of the shift. The integrals converge absolutely. -/
theorem box_path (a : Fin 3 → Fin 4 → ℝ) (ν : Fin 4 → Fin 4) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1) :
    Integrable (boxZ (constPath (partShift τ a) a) ν) ∧
      (Real.pi : ℂ) ^ 2 * box (photon (constPath (partShift τ a) a)) ν =
        ∫ l, boxZ (constPath (partShift τ a) a) ν l := by
  have Uc : IsPreconnected strip := by
    have e : strip = imLm ⁻¹' Ioo (-1) 1 := by
      ext w
      simp [strip, abs_lt]
    rw [e]
    exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage imLm).isPreconnected
  have real (t : ℝ) : (Real.pi : ℂ) ^ 2 * box (photon (along a t)) ν =
      ∫ l, boxZ (along a t) ν l := by
    have h := box_real (fun j => a j + t • Pi.single 0 (pathShift a j)) ν
    rwa [← along_real] at h
  have freq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (Real.pi : ℂ) ^ 2 * box (photon (along a w)) ν =
      ∫ l, boxZ (along a w) ν l := by
    have h : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with t ht
        exact ofReal_ne_zero.2 ht
    exact h.frequently (Eventually.of_forall real).frequently
  have mem : -(τ * I) ∈ strip := by simpa [strip, abs_of_nonneg h0] using h1
  have h := (left_analytic a ν).eqOn_of_preconnected_of_frequently_eq (right_analytic a ν) Uc
    (by simp [strip]) freq mem
  rw [← along_path]
  exact ⟨integrable_finsetSum _ fun F _ => (along_integrable a ν mem F).const_mul 2, h⟩

end QED.FourLoop.InnerLight

end
