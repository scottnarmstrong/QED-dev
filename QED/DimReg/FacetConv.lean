/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetFamily
import QED.DimReg.Convergence
import QED.DimReg.Analytic

/-!
# Convergence of Lee–Pomeransky integrals from the facets

* `FacetFamily.lpConvergent_of_slack`: if all slacks at `(ν, d)` have positive real part, the
  integral converges absolutely. By completeness `x ^ y ≤ G ^ s` for all real `(y, s)` with
  nonnegative slacks; this is used at the points `ν ± η` near `ν`.
* `FacetFamily.analyticAt_lpIntegral_line`: at such a point of a line `λ ↦ (n + λv, d + 2kλ)` the
  integral is analytic in `λ`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-- The slope of the slack of `u` along the line of direction `(v, k)`. -/
def rowSlope (u : List ℤ) (v : Fin N → ℕ) (k : ℕ) : ℤ :=
  ∑ i : Fin N, u.getD i 0 * (v i : ℤ) + u.getD N 0 * k

theorem slack_line (u : List ℤ) (v : Fin N → ℕ) (k : ℕ) (n : Fin N → ℤ) (d l : ℂ) :
    slack u (lineNu v n l) (lineD k d l) = slack u (fun i => (n i : ℂ)) d + rowSlope u v k * l := by
  simp only [slack, lineNu, lineD, rowSlope, mul_add, Finset.sum_add_distrib]
  push_cast
  rw [add_mul, Finset.sum_mul]
  simp only [mul_assoc]
  ring

theorem re_slack (u : List ℤ) (ν : Fin N → ℂ) (d : ℂ) : (slack u ν d).re =
    ∑ i : Fin N, (u.getD i 0 : ℝ) * (ν i).re + (u.getD N 0 : ℝ) * (d.re / 2) := by
  simp [slack]

/-- A common small factor for finitely many rows. -/
theorem exists_small {β : Type*} (L : List β) (A s : β → ℝ) (hA : ∀ u ∈ L, 0 ≤ A u)
    (hs : ∀ u ∈ L, 0 < s u) : ∃ η > 0, ∀ u ∈ L, η * A u < s u := by
  induction L with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons a L ih =>
    obtain ⟨η, hη, h⟩ := ih (fun u hu => hA u (List.mem_cons_of_mem a hu))
      fun u hu => hs u (List.mem_cons_of_mem a hu)
    have h1 := hA a List.mem_cons_self
    have h2 := hs a List.mem_cons_self
    refine ⟨min η (s a / (A a + 1)), lt_min hη (by positivity), fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · calc _ ≤ s u / (A u + 1) * A u := mul_le_mul_of_nonneg_right (min_le_right _ _) h1
        _ < s u := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (hA u (List.mem_cons_of_mem a hu))).trans_lt (h u hu)

namespace FacetFamily

variable (F : FacetFamily N)

/-- **Completeness bounds monomials**: `x ^ y ≤ G ^ s` if all slacks at `(y, s)` are `≥ 0`. -/
theorem prod_rpow_le {y : Fin N → ℝ} {s : ℝ}
    (h : ∀ u ∈ F.U, 0 ≤ ∑ i : Fin N, (u.getD i 0 : ℝ) * y i + (u.getD N 0 : ℝ) * s)
    {x : Fin N → ℝ} (hx : x ∈ posOrthant N) : ∏ i, x i ^ y i ≤ F.g x ^ s := by
  obtain ⟨t, ht, hy, rfl⟩ := F.complete y s h
  have hg := F.g_pos hx
  have hx' := mem_posOrthant.1 hx
  have h1 : ∏ i, x i ^ y i = ∏ j, mono (F.G.get j).1 x ^ t j := by
    simp only [hy, Real.rpow_sum_of_pos (hx' _) _ _]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mono, ← Real.finsetProd_rpow _ _ (fun i _ => pow_nonneg (hx' i).le _) _]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, Real.rpow_natCast_mul (hx' i).le]
  rw [h1, Real.rpow_sum_of_pos hg]
  exact Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg
      (Finset.prod_nonneg fun i _ => pow_nonneg (hx' i).le _) _)
    fun j _ => Real.rpow_le_rpow (Finset.prod_nonneg fun i _ => pow_nonneg (hx' i).le _)
      (F.mono_le_g (List.get_mem _ _) fun i => (hx' i).le) (ht j)

/-- **Convergence**: all slacks with positive real part give absolute convergence. -/
theorem lpConvergent_of_slack {ν : Fin N → ℂ} {d : ℂ} (h : ∀ u ∈ F.U, 0 < (slack u ν d).re) :
    LPConvergent F.g ν d := by
  classical
  obtain ⟨η, hη, hs⟩ := exists_small F.U (fun u => ∑ i : Fin N, |(u.getD i 0 : ℝ)|)
    (fun u => (slack u ν d).re) (fun u _ => Finset.sum_nonneg fun i _ => abs_nonneg _) h
  let θ : Finset (Fin N) → Fin N → ℝ := fun T i => if i ∈ T then η else -η
  have hθ : ∀ T i, |θ T i| = η := fun T i => by
    simp only [θ]; split_ifs <;> simp [abs_of_pos hη]
  refine lpConvergent_of_box_bound F.measurable_g (fun x hx => F.g_pos hx) ν d (fun _ => 1)
    (fun T i => -θ T i - 1) (fun T i hi => ?_) (fun T i hi => ?_) fun T x hx => ?_
  · simp only [θ, hi, ite_false]; linarith
  · simp only [θ, hi, ite_true]; linarith
  have hx' := mem_posOrthant.1 hx.2
  have hg := F.g_pos hx.2
  have hb := F.prod_rpow_le (y := fun i => (ν i).re + θ T i) (s := d.re / 2) (fun u hu => by
    have h1 := hs u hu
    simp only [re_slack] at h1
    have h2 : -(η * ∑ i : Fin N, |(u.getD i 0 : ℝ)|) ≤ ∑ i : Fin N, (u.getD i 0 : ℝ) * θ T i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := neg_abs_le ((u.getD i 0 : ℝ) * θ T i)
      rwa [abs_mul, hθ, mul_comm |_| η] at this
    simp only [mul_add, Finset.sum_add_distrib]
    linarith) hx.2
  have hsplit : ∏ i, x i ^ ((ν i).re - 1) =
      (∏ i, x i ^ ((ν i).re + θ T i)) * ∏ i, x i ^ (-θ T i - 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← Real.rpow_add (hx' i)]; congr 1; ring
  have hP : 0 ≤ ∏ i, x i ^ (-θ T i - 1) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx' i).le _
  rw [hsplit, one_mul, Real.rpow_neg hg.le, mul_right_comm]
  refine mul_le_of_le_one_left hP ?_
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ hb (Real.rpow_nonneg hg.le _)

/-- On a line the integrand is the integrand at `λ = 0` times `exp (λ φ)` with `φ` real. -/
theorem lpIntegrand_line (v : Fin N → ℕ) (k : ℕ) (n : Fin N → ℤ) (d l : ℂ) {x : Fin N → ℝ}
    (hx : x ∈ posOrthant N) : lpIntegrand F.g (lineNu v n l) (lineD k d l) x =
      lpIntegrand F.g (fun i => (n i : ℂ)) d x *
        exp (l * ((∑ i, v i * Real.log (x i) - k * Real.log (F.g x) : ℝ) : ℂ)) := by
  have hx' := mem_posOrthant.1 hx
  have hg := F.g_pos hx
  have h1 : ∀ i, (x i : ℂ) ^ (lineNu v n l i - 1) =
      (x i : ℂ) ^ ((n i : ℂ) - 1) * exp (l * (v i * Real.log (x i) : ℝ)) := fun i => by
    have h0 : (x i : ℂ) ≠ 0 := ofReal_ne_zero.2 (hx' i).ne'
    rw [show lineNu v n l i - 1 = ((n i : ℂ) - 1) + v i * l by simp only [lineNu]; ring,
      cpow_add _ _ h0, cpow_def_of_ne_zero h0 (v i * l), ← ofReal_log (hx' i).le]
    congr 2
    push_cast
    ring
  have h2 : (F.g x : ℂ) ^ (-(lineD k d l / 2)) =
      (F.g x : ℂ) ^ (-(d / 2)) * exp (l * (-(k * Real.log (F.g x)) : ℝ)) := by
    have h0 : (F.g x : ℂ) ≠ 0 := ofReal_ne_zero.2 hg.ne'
    rw [show -(lineD k d l / 2) = -(d / 2) + -(k * l) by simp only [lineD]; ring,
      cpow_add _ _ h0, cpow_def_of_ne_zero h0 (-(k * l)), ← ofReal_log hg.le]
    congr 2
    push_cast
    ring
  simp only [lpIntegrand, h1, h2, Finset.prod_mul_distrib, ← exp_sum]
  rw [mul_mul_mul_comm, ← exp_add]
  congr 2
  rw [← Finset.mul_sum, ← mul_add]
  push_cast
  ring

/-- **The integral is analytic along a line** where all slacks have positive real part. -/
theorem analyticAt_lpIntegral_line (v : Fin N → ℕ) (k : ℕ) (n : Fin N → ℤ) (d : ℂ) {l₀ : ℂ}
    (h : ∀ u ∈ F.U, 0 < (slack u (lineNu v n l₀) (lineD k d l₀)).re) :
    AnalyticAt ℂ (fun l => lpIntegral F.g (lineNu v n l) (lineD k d l)) l₀ := by
  obtain ⟨r, hr, hs⟩ := exists_small F.U (fun u => |(rowSlope u v k : ℝ)|) _
    (fun u _ => abs_nonneg _) h
  have hconv : ∀ c : ℝ, |c - l₀.re| ≤ r → LPConvergent F.g (lineNu v n c) (lineD k d c) := by
    refine fun c hc => F.lpConvergent_of_slack fun u hu => ?_
    have h1 := hs u hu
    simp only [slack_line, add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero,
      ofReal_re] at h1 ⊢
    have h2 := neg_abs_le ((rowSlope u v k : ℝ) * (c - l₀.re))
    rw [abs_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left hc (abs_nonneg (rowSlope u v k : ℝ))
    linarith [mul_sub (rowSlope u v k : ℝ) c l₀.re]
  let φ : (Fin N → ℝ) → ℝ := fun x => ∑ i, v i * Real.log (x i) - k * Real.log (F.g x)
  have hφ : Measurable φ := (Finset.measurable_fun_sum _ fun i _ =>
    (Real.measurable_log.comp (measurable_pi_apply i)).const_mul _).sub
      ((Real.measurable_log.comp F.measurable_g).const_mul _)
  have hint : ∀ c : ℝ, |c - l₀.re| ≤ r → Integrable (fun x =>
      ‖lpIntegrand F.g (fun i => (n i : ℂ)) d x‖ * Real.exp (c * φ x))
      (volume.restrict (posOrthant N)) := fun c hc =>
    (hconv c hc).norm.congr ((ae_restrict_mem (measurableSet_posOrthant N)).mono fun x hx => by
      dsimp only
      rw [F.lpIntegrand_line v k n d c hx, norm_mul, norm_exp, ← ofReal_mul, ofReal_re])
  have hD := differentiableOn_integral_mul_exp
    (measurable_lpIntegrand F.measurable_g (fun i => (n i : ℂ)) d).aestronglyMeasurable
    hφ.aestronglyMeasurable (hint (l₀.re - r) (by simp [abs_of_pos hr]))
    (hint (l₀.re + r) (by simp [abs_of_pos hr]))
  have hO : IsOpen {s : ℂ | l₀.re - r < s.re ∧ s.re < l₀.re + r} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  refine (hD.analyticAt (hO.mem_nhds ⟨by linarith, by linarith⟩)).congr
    (Eventually.of_forall fun l => ?_)
  exact setIntegral_congr_fun (measurableSet_posOrthant N) fun x hx =>
    (F.lpIntegrand_line v k n d l hx).symm

end FacetFamily

end QED.DimReg.LineCont
