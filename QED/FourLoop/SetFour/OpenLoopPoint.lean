/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenLoopWord
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Group IV(c): the light-by-light loop at one point of the Feynman triangle

The momenta are real momenta `u` times a complex factor `τ` near a real `t`, plus a small complex
vector (`Near`). There the denominator is comparable with its real value `scaleD`, the momenta of
the lines are at most `2 √(scaleD / x_q)`, and `termC` is analytic and at most a constant times
`(x₀ x₁ x₂)^(-1/2) scaleD^(-1/2)` (`exists_near_le`).

* `exists_plain_le`: `τ · termC (τ u)` for `|τ - t| ≤ t / 4`;
* `exists_diff_le`: the difference of two momenta, by a Cauchy estimate in the difference.

The weight in the Feynman parameters is `(x₀ x₁ x₂)^(-7/8)`; of the exponent `3/8` comes the decay
`(1 + ‖u₁‖ + ‖u₃‖)^(-3/4)`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl QED.ThreeLoopD.SetDTrace
open QED.FourLoop.InnerLight (sqC)
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.OpenPhoton

/-! ### Real momenta -/

/-- The real momenta of the three lines. -/
def lineU (u₁ u₃ : E4) (x y : ℝ) (q : Fin 3) : E4 :=
  (![0, u₁, u₃] : Fin 3 → E4) q - x • u₁ - y • u₃

/-- The Feynman denominator at the real momenta `t u`. -/
def scaleD (u₁ u₃ : E4) (x y t : ℝ) : ℝ :=
  1 + t ^ 2 * ∑ q, bary x y q * sqE (lineU u₁ u₃ x y q)

theorem sqE_nonneg' (p : E4) : 0 ≤ sqE p := Finset.sum_nonneg fun _ _ => sq_nonneg _

section Point
variable {x y : ℝ}

/-- A point of the open triangle. -/
structure Inner (x y : ℝ) : Prop where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < 1 - x - y

theorem Inner.quad_nonneg (h : Inner x y) (u₁ u₃ : E4) :
    0 ≤ ∑ q, bary x y q * sqE (lineU u₁ u₃ x y q) :=
  Finset.sum_nonneg fun q _ => mul_nonneg (bary_pos h.hx h.hy h.hz q).le (sqE_nonneg' _)

theorem Inner.one_le_scaleD (h : Inner x y) (u₁ u₃ : E4) (t : ℝ) : 1 ≤ scaleD u₁ u₃ x y t := by
  have := mul_nonneg (sq_nonneg t) (h.quad_nonneg u₁ u₃)
  unfold scaleD
  linarith

private theorem quad_eq (u₁ u₃ : E4) (x y : ℝ) :
    ∑ q, bary x y q * sqE (lineU u₁ u₃ x y q) =
      x * y * sqE (u₃ - u₁) + x * (1 - x - y) * sqE u₁ + y * (1 - x - y) * sqE u₃ := by
  simp [sqE, bary, lineU, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- The product of the three Feynman parameters. -/
def prodX (x y : ℝ) : ℝ := x * y * (1 - x - y)

theorem Inner.prodX_pos (h : Inner x y) : 0 < prodX x y := mul_pos (mul_pos h.hx h.hy) h.hz

theorem Inner.prodX_le_one (h : Inner x y) : prodX x y ≤ 1 := by
  obtain ⟨hx, hy, hz⟩ := h
  have h1 : x * y ≤ 1 := (mul_le_of_le_one_left hy.le (by linarith)).trans (by linarith)
  exact (mul_le_of_le_one_left hz.le h1).trans (by linarith)

theorem Inner.scaleD_ge (h : Inner x y) (u₁ u₃ : E4) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : K ≤ 1 + ‖u₁‖ + ‖u₃‖) :
    prodX x y * t ^ 2 * K ^ 2 / 3 ≤ scaleD u₁ u₃ x y t := by
  have hp := h.prodX_pos
  have hp1 := h.prodX_le_one
  obtain ⟨hx, hy, hz⟩ := h
  rw [scaleD, quad_eq]
  have n1 := norm_nonneg u₁
  have n3 := norm_nonneg u₃
  have e1 : prodX x y * ‖u₁‖ ^ 2 ≤ x * (1 - x - y) * sqE u₁ := by
    have h1 : prodX x y ≤ x * (1 - x - y) := by
      unfold prodX
      nlinarith [mul_pos hx hz]
    exact mul_le_mul h1 (sq_norm_le_sqE u₁) (sq_nonneg _) (by positivity)
  have e3 : prodX x y * ‖u₃‖ ^ 2 ≤ y * (1 - x - y) * sqE u₃ := by
    have h1 : prodX x y ≤ y * (1 - x - y) := by
      unfold prodX
      nlinarith [mul_pos hy hz]
    exact mul_le_mul h1 (sq_norm_le_sqE u₃) (sq_nonneg _) (by positivity)
  have e2 : 0 ≤ x * y * sqE (u₃ - u₁) := mul_nonneg (by positivity) (sqE_nonneg' _)
  have hK2 : K ^ 2 ≤ 3 * (1 + ‖u₁‖ ^ 2 + ‖u₃‖ ^ 2) := by
    refine (pow_le_pow_left₀ hK0 hK 2).trans ?_
    nlinarith [sq_nonneg (1 - ‖u₁‖), sq_nonneg (1 - ‖u₃‖), sq_nonneg (‖u₁‖ - ‖u₃‖)]
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht
  have hpt : prodX x y * t ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) hp1).trans ht2
  calc prodX x y * t ^ 2 * K ^ 2 / 3
      ≤ prodX x y * t ^ 2 * (3 * (1 + ‖u₁‖ ^ 2 + ‖u₃‖ ^ 2)) / 3 := by gcongr
    _ = prodX x y * t ^ 2 + t ^ 2 * (prodX x y * ‖u₁‖ ^ 2 + prodX x y * ‖u₃‖ ^ 2) := by ring
    _ ≤ 1 + t ^ 2 * (x * y * sqE (u₃ - u₁) + x * (1 - x - y) * sqE u₁ +
          y * (1 - x - y) * sqE u₃) := by
        refine add_le_add hpt (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t))
        linarith

/-! ### Complex momenta near the real ones -/

/-- The momenta `τ u + η` with `τ` near `t` and a small `η`. -/
structure Near (u₁ u₃ : E4) (x y t : ℝ) (w₁ w₃ : Fin 4 → ℂ) : Prop where
  ex : ∃ (τ : ℂ) (η₁ η₃ : Fin 4 → ℂ), ‖τ - t‖ ≤ t / 4 ∧
    ‖η₁‖ ≤ √(scaleD u₁ u₃ x y t) / 1000 ∧ ‖η₃‖ ≤ √(scaleD u₁ u₃ x y t) / 1000 ∧
    w₁ = τ • castE u₁ + η₁ ∧ w₃ = τ • castE u₃ + η₃

private theorem lineC_split (u₁ u₃ : E4) (τ : ℂ) (η₁ η₃ : Fin 4 → ℂ) (x y : ℝ) (q : Fin 3) :
    lineC (τ • castE u₁ + η₁) (τ • castE u₃ + η₃) x y q =
      τ • castE (lineU u₁ u₃ x y q) + lineC η₁ η₃ x y q := by
  funext μ
  fin_cases q <;> simp [lineC, lineU, castE] <;> ring

private theorem norm_lineC_le {η₁ η₃ : Fin 4 → ℂ} {e : ℝ} (he : 0 ≤ e) (h₁ : ‖η₁‖ ≤ e)
    (h₃ : ‖η₃‖ ≤ e) (h : Inner x y) (q : Fin 3) : ‖lineC η₁ η₃ x y q‖ ≤ 3 * e := by
  obtain ⟨hx, hy, hz⟩ := h
  have a0 : ‖(![0, η₁, η₃] : Fin 3 → Fin 4 → ℂ) q‖ ≤ e := by
    fin_cases q
    · simpa using he
    · exact h₁
    · exact h₃
  have s {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {v : Fin 4 → ℂ} (hv : ‖v‖ ≤ e) :
      ‖(r : ℂ) • v‖ ≤ e := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hv
  refine (norm_sub_le_of_le (norm_sub_le_of_le a0 (s hx (by linarith) h₁))
    (s hy (by linarith) h₃)).trans_eq ?_
  ring

private theorem sqC_add_smul (τ : ℂ) (p : E4) (v : Fin 4 → ℂ) :
    ‖sqC (τ • castE p + v) - τ ^ 2 * (sqE p : ℂ)‖ ≤ 8 * (‖τ‖ * ‖p‖) * ‖v‖ + 4 * ‖v‖ ^ 2 := by
  have e : sqC (τ • castE p + v) - τ ^ 2 * (sqE p : ℂ) =
      ∑ μ, (2 * (τ * (p μ : ℂ)) * v μ + v μ ^ 2) := by
    simp only [sqC, sqE, castE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_pow,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [e]
  have h (μ : Fin 4) : ‖2 * (τ * (p μ : ℂ)) * v μ + v μ ^ 2‖ ≤
      2 * (‖τ‖ * ‖p‖) * ‖v‖ + ‖v‖ ^ 2 := by
    refine norm_add_le_of_le ?_ ?_
    · rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, norm_real]
      gcongr
      · exact norm_le_pi_norm p μ
      · exact norm_le_pi_norm v μ
    · rw [norm_pow]
      gcongr
      exact norm_le_pi_norm v μ
  refine (norm_sum_le_of_le _ fun μ _ => h μ).trans_eq ?_
  simp
  ring

/-- The bounds for the lines and the denominator near real momenta. -/
theorem Near.bounds {u₁ u₃ : E4} {t : ℝ} {w₁ w₃ : Fin 4 → ℂ} (hn : Near u₁ u₃ x y t w₁ w₃)
    (h : Inner x y) (ht0 : 0 < t) :
    (∀ q, ‖numE 1 (lineC w₁ w₃ x y q)‖ ≤
      (1 + 2 * gammaSum) * (√(scaleD u₁ u₃ x y t) * (√(bary x y q))⁻¹)) ∧
      scaleD u₁ u₃ x y t / 8 ≤ ‖denC w₁ w₃ x y‖ := by
  obtain ⟨τ, η₁, η₃, hτ, h₁, h₃, rfl, rfl⟩ := hn.ex
  set Δ := scaleD u₁ u₃ x y t with hΔ
  have hΔ1 : 1 ≤ Δ := h.one_le_scaleD u₁ u₃ t
  set d := √Δ with hd
  have hd1 : 1 ≤ d := Real.one_le_sqrt.2 hΔ1
  have hdd : d ^ 2 = Δ := Real.sq_sqrt (by linarith)
  have hτn : ‖τ‖ ≤ 5 / 4 * t := by
    have h1 : ‖τ‖ ≤ ‖τ - t‖ + ‖(t : ℂ)‖ := by
      simpa using norm_add_le (τ - (t : ℂ)) (t : ℂ)
    rw [norm_real, Real.norm_of_nonneg ht0.le] at h1
    linarith
  -- one line
  have hline (q : Fin 3) : √(bary x y q) * (t * ‖lineU u₁ u₃ x y q‖) ≤ d := by
    refine Real.le_sqrt_of_sq_le ?_
    have hb := (bary_pos h.hx h.hy h.hz q).le
    rw [mul_pow, Real.sq_sqrt hb, mul_pow]
    have h1 : bary x y q * sqE (lineU u₁ u₃ x y q) ≤
        ∑ q, bary x y q * sqE (lineU u₁ u₃ x y q) :=
      Finset.single_le_sum (f := fun q => bary x y q * sqE (lineU u₁ u₃ x y q))
        (fun q _ => mul_nonneg (bary_pos h.hx h.hy h.hz q).le (sqE_nonneg' _)) (Finset.mem_univ q)
    calc bary x y q * (t ^ 2 * ‖lineU u₁ u₃ x y q‖ ^ 2)
        = t ^ 2 * (bary x y q * ‖lineU u₁ u₃ x y q‖ ^ 2) := by ring
      _ ≤ t ^ 2 * ∑ q, bary x y q * sqE (lineU u₁ u₃ x y q) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (sq_nonneg t)
          exact mul_le_mul_of_nonneg_left (sq_norm_le_sqE _) hb
      _ ≤ Δ := by rw [hΔ, scaleD]; linarith
  have hη (q : Fin 3) : ‖lineC η₁ η₃ x y q‖ ≤ 3 * (d / 1000) :=
    norm_lineC_le (by positivity) h₁ h₃ h q
  constructor
  · intro q
    have hs : 0 < √(bary x y q) := Real.sqrt_pos.2 (bary_pos h.hx h.hy h.hz q)
    have hs1 : 1 ≤ (√(bary x y q))⁻¹ :=
      (one_le_inv₀ hs).2 (Real.sqrt_le_one.2 (bary_le_one h.hx h.hy h.hz q))
    set A := d * (√(bary x y q))⁻¹ with hA
    have hA1 : d ≤ A := le_mul_of_one_le_right (by linarith) hs1
    have hp : t * ‖lineU u₁ u₃ x y q‖ ≤ A := by
      rw [hA, ← div_eq_mul_inv, le_div_iff₀ hs, mul_comm]
      exact hline q
    have hl : ‖lineC (τ • castE u₁ + η₁) (τ • castE u₃ + η₃) x y q‖ ≤ 2 * A := by
      rw [lineC_split]
      refine (norm_add_le_of_le ?_ (hη q)).trans (?_ : 5 / 4 * A + 3 * (d / 1000) ≤ 2 * A)
      · rw [norm_smul]
        calc ‖τ‖ * ‖castE (lineU u₁ u₃ x y q)‖ ≤ 5 / 4 * t * ‖lineU u₁ u₃ x y q‖ :=
              mul_le_mul hτn (norm_castE_le _) (norm_nonneg _) (by positivity)
          _ = 5 / 4 * (t * ‖lineU u₁ u₃ x y q‖) := by ring
          _ ≤ _ := by linarith
      · linarith
    rw [numE, ofReal_one, one_smul]
    refine (norm_sub_le _ _).trans ?_
    have h5 : ‖slashE (lineC (τ • castE u₁ + η₁) (τ • castE u₃ + η₃) x y q)‖ ≤
        2 * A * gammaSum :=
      (norm_slashE_le _).trans (mul_le_mul_of_nonneg_right hl gammaSum_nonneg)
    rw [norm_one]
    linarith
  · set E := ∑ q, bary x y q * sqE (lineU u₁ u₃ x y q) with hE
    have hE0 : 0 ≤ E := h.quad_nonneg u₁ u₃
    have hR : ‖denC (τ • castE u₁ + η₁) (τ • castE u₃ + η₃) x y - (1 + τ ^ 2 * (E : ℂ))‖ ≤
        1 / 5 * Δ := by
      have e : denC (τ • castE u₁ + η₁) (τ • castE u₃ + η₃) x y - (1 + τ ^ 2 * (E : ℂ)) =
          ∑ q, (bary x y q : ℂ) * (sqC (τ • castE (lineU u₁ u₃ x y q) + lineC η₁ η₃ x y q) -
            τ ^ 2 * (sqE (lineU u₁ u₃ x y q) : ℂ)) := by
        simp only [denC, lineC_split, hE, ofReal_sum, ofReal_mul, Finset.mul_sum, mul_sub,
          Finset.sum_sub_distrib]
        have e1 : ∑ q, τ ^ 2 * ((bary x y q : ℂ) * (sqE (lineU u₁ u₃ x y q) : ℂ)) =
            ∑ q, (bary x y q : ℂ) * (τ ^ 2 * (sqE (lineU u₁ u₃ x y q) : ℂ)) :=
          Finset.sum_congr rfl fun q _ => by ring
        rw [e1]
        ring
      rw [e]
      have hq (q : Fin 3) : ‖(bary x y q : ℂ) *
          (sqC (τ • castE (lineU u₁ u₃ x y q) + lineC η₁ η₃ x y q) -
            τ ^ 2 * (sqE (lineU u₁ u₃ x y q) : ℂ))‖ ≤ 1 / 15 * Δ := by
        have hb := bary_pos h.hx h.hy h.hz q
        have hb1 := bary_le_one h.hx h.hy h.hz q
        set s := √(bary x y q) with hs
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hb1
        have hss : bary x y q = s ^ 2 := (Real.sq_sqrt hb.le).symm
        rw [norm_mul, norm_real, Real.norm_of_nonneg hb.le]
        set n := ‖lineU u₁ u₃ x y q‖ with hn
        have hn0 : 0 ≤ n := norm_nonneg _
        set m := ‖lineC η₁ η₃ x y q‖ with hm
        have hm0 : 0 ≤ m := norm_nonneg _
        have h6 : bary x y q * (t * n) ≤ d := by
          rw [hss]
          calc s ^ 2 * (t * n) = s * (s * (t * n)) := by ring
            _ ≤ 1 * d := mul_le_mul hs1 (hline q) (by positivity) zero_le_one
            _ = d := one_mul d
        calc _ ≤ bary x y q * (8 * (‖τ‖ * n) * m + 4 * m ^ 2) :=
              mul_le_mul_of_nonneg_left (sqC_add_smul _ _ _) hb.le
          _ ≤ bary x y q * (8 * (5 / 4 * t * n) * m) + 1 * (4 * m ^ 2) := by
              rw [mul_add]
              gcongr
          _ = 10 * (bary x y q * (t * n)) * m + 4 * m ^ 2 := by ring
          _ ≤ 10 * d * (3 * (d / 1000)) + 4 * (3 * (d / 1000)) ^ 2 := by
              gcongr
              · exact hη q
              · exact hη q
          _ = (3 / 100 + 36 / 1000000) * d ^ 2 := by ring
          _ ≤ 1 / 15 * Δ := by rw [hdd]; nlinarith
      refine (norm_sum_le_of_le _ fun q _ => hq q).trans_eq ?_
      simp
      ring
    have hre : Δ / 2 ≤ (1 + τ ^ 2 * (E : ℂ)).re := by
      have h7 : (1 + τ ^ 2 * (E : ℂ)).re = 1 + (τ.re ^ 2 - τ.im ^ 2) * E := by
        simp [pow_two]
      have hr : |(τ - t).re| ≤ t / 4 := (abs_re_le_norm _).trans hτ
      have hi : |(τ - t).im| ≤ t / 4 := (abs_im_le_norm _).trans hτ
      rw [sub_re, ofReal_re, abs_le] at hr
      rw [sub_im, ofReal_im, sub_zero, abs_le] at hi
      have h8 : t ^ 2 / 2 ≤ τ.re ^ 2 - τ.im ^ 2 := by
        have a1 : (3 / 4 * t) ^ 2 ≤ τ.re ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have a2 : τ.im ^ 2 ≤ (t / 4) ^ 2 := sq_le_sq' (by linarith) hi.2
        nlinarith
      rw [h7, hΔ, scaleD]
      nlinarith [mul_le_mul_of_nonneg_right h8 hE0]
    have h9 := hre.trans ((le_abs_self _).trans (abs_re_le_norm (1 + τ ^ 2 * (E : ℂ))))
    have h10 := norm_sub_norm_le (1 + τ ^ 2 * (E : ℂ))
      (denC (τ • castE u₁ + η₁) (τ • castE u₃ + η₃) x y)
    rw [norm_sub_rev] at h10
    linarith

theorem Near.den_ne {u₁ u₃ : E4} {t : ℝ} {w₁ w₃ : Fin 4 → ℂ} (hn : Near u₁ u₃ x y t w₁ w₃)
    (h : Inner x y) (ht0 : 0 < t) : denC w₁ w₃ x y ≠ 0 := by
  have h1 := (hn.bounds h ht0).2
  have h2 := h.one_le_scaleD u₁ u₃ t
  exact norm_pos_iff.1 (by linarith)

private theorem prod_bary (h : Inner x y) :
    ∏ q, (√(bary x y q))⁻¹ = prodX x y ^ (-(1 / 2) : ℝ) := by
  have hp := h.prodX_pos
  obtain ⟨hx, hy, hz⟩ := h
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, prodX, Real.sqrt_mul (by positivity),
    Real.sqrt_mul hx.le, Fin.prod_univ_three]
  simp only [bary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_inv, mul_inv]
  ring

/-- **One term near real momenta.** -/
theorem exists_near_le (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y t : ℝ) (u₁ u₃ : E4) (w₁ w₃ : Fin 4 → ℂ), Inner x y → 0 < t →
      Near u₁ u₃ x y t w₁ w₃ → ‖termC σ j w₁ w₃ x y a u ρ‖ ≤
        C * prodX x y ^ (-(1 / 2) : ℝ) * (√(scaleD u₁ u₃ x y t))⁻¹ := by
  obtain ⟨C, hC, h⟩ := termC_le σ j a u ρ (c := 1 + 2 * gammaSum)
    (by linarith [gammaSum_nonneg])
  refine ⟨C, hC, fun x y t u₁ u₃ w₁ w₃ hi ht hn => ?_⟩
  have h1 := h w₁ w₃ x y (scaleD u₁ u₃ x y t) hi.hx hi.hy hi.hz
    (by linarith [hi.one_le_scaleD u₁ u₃ t]) (hn.bounds hi ht).1 (hn.bounds hi ht).2
  rwa [prod_bary hi] at h1

/-! ### Powers -/

/-- The weight in the Feynman parameters. -/
noncomputable def weightX (x y : ℝ) : ℝ := prodX x y ^ (-(7 / 8) : ℝ)

/-- The decay in terms of the lower bound of the denominator. -/
private theorem inv_pow_le (h : Inner x y) {t K Δ : ℝ} (ht0 : 0 < t) (hK : 1 ≤ K) (hΔ : 1 ≤ Δ)
    (hle : prodX x y * t ^ 2 * K ^ 2 / 3 ≤ Δ) {e : ℝ} (he : 3 / 8 ≤ e) :
    prodX x y ^ (-(1 / 2) : ℝ) * Δ ^ (-e) ≤
      3 * weightX x y * t ^ (-(3 / 4) : ℝ) * K ^ (-(3 / 4) : ℝ) := by
  have hp := h.prodX_pos
  have hK0 : 0 < K := by linarith
  have h1 : Δ ^ (-e) ≤ Δ ^ (-(3 / 8) : ℝ) := Real.rpow_le_rpow_of_exponent_le hΔ (by linarith)
  have h2 : Δ ^ (-(3 / 8) : ℝ) ≤ (prodX x y * t ^ 2 * K ^ 2 / 3) ^ (-(3 / 8) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
  have sq {r : ℝ} (hr : 0 < r) : (r ^ 2) ^ (-(3 / 8) : ℝ) = r ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have h3 : (prodX x y * t ^ 2 * K ^ 2 / 3) ^ (-(3 / 8) : ℝ) =
      prodX x y ^ (-(3 / 8) : ℝ) * t ^ (-(3 / 4) : ℝ) * K ^ (-(3 / 4) : ℝ) *
        (3⁻¹ : ℝ) ^ (-(3 / 8) : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hp.le (by positivity),
      sq ht0, sq hK0]
  have h4 : (3⁻¹ : ℝ) ^ (-(3 / 8) : ℝ) ≤ 3 := by
    rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num :
      (3 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 3)
  have h5 : prodX x y ^ (-(1 / 2) : ℝ) * prodX x y ^ (-(3 / 8) : ℝ) = weightX x y := by
    rw [weightX, ← Real.rpow_add hp]
    norm_num
  calc _ ≤ prodX x y ^ (-(1 / 2) : ℝ) * (prodX x y ^ (-(3 / 8) : ℝ) * t ^ (-(3 / 4) : ℝ) *
        K ^ (-(3 / 4) : ℝ) * 3) := by
        refine mul_le_mul_of_nonneg_left ((h1.trans h2).trans ?_) (by positivity)
        rw [h3]
        gcongr
    _ = 3 * (prodX x y ^ (-(1 / 2) : ℝ) * prodX x y ^ (-(3 / 8) : ℝ)) * t ^ (-(3 / 4) : ℝ) *
        K ^ (-(3 / 4) : ℝ) := by ring
    _ = _ := by rw [h5]

theorem weightX_nonneg (h : Inner x y) : 0 ≤ weightX x y := Real.rpow_nonneg h.prodX_pos.le _

/-- **One term at a complex factor of real momenta.** -/
theorem exists_plain_le (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y t : ℝ) (u₁ u₃ : E4) (τ : ℂ), Inner x y → 0 < t → t ≤ 1 →
      ‖τ - t‖ ≤ t / 4 → ‖τ * termC σ j (τ • castE u₁) (τ • castE u₃) x y a u ρ‖ ≤
        C * weightX x y * t ^ (1 / 4 : ℝ) * (1 + ‖u₁‖ + ‖u₃‖) ^ (-(3 / 4) : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_near_le σ j a u ρ
  refine ⟨5 / 4 * C * 3, by positivity, fun x y t u₁ u₃ τ hi ht0 ht hτ => ?_⟩
  have hΔ := hi.one_le_scaleD u₁ u₃ t
  have hn : Near u₁ u₃ x y t (τ • castE u₁) (τ • castE u₃) :=
    ⟨τ, 0, 0, hτ, by simp; positivity, by simp; positivity, by simp, by simp⟩
  have h1 := h x y t u₁ u₃ _ _ hi ht0 hn
  have hτn : ‖τ‖ ≤ 5 / 4 * t := by
    have h1 : ‖τ‖ ≤ ‖τ - t‖ + ‖(t : ℂ)‖ := by
      simpa using norm_add_le (τ - (t : ℂ)) (t : ℂ)
    rw [norm_real, Real.norm_of_nonneg ht0.le] at h1
    linarith
  have hK : 1 ≤ 1 + ‖u₁‖ + ‖u₃‖ := by linarith [norm_nonneg u₁, norm_nonneg u₃]
  have h2 := inv_pow_le hi ht0 hK hΔ
    (hi.scaleD_ge u₁ u₃ ht0 ht (by linarith) le_rfl) (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2)
  have h3 : (√(scaleD u₁ u₃ x y t))⁻¹ = scaleD u₁ u₃ x y t ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
  rw [h3, mul_assoc] at h1
  have h4 : t * t ^ (-(3 / 4) : ℝ) = t ^ (1 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]
    norm_num
  rw [norm_mul]
  calc _ ≤ 5 / 4 * t * (C * (3 * weightX x y * t ^ (-(3 / 4) : ℝ) *
        (1 + ‖u₁‖ + ‖u₃‖) ^ (-(3 / 4) : ℝ))) :=
        mul_le_mul hτn (h1.trans (mul_le_mul_of_nonneg_left h2 hC)) (norm_nonneg _) (by positivity)
    _ = 5 / 4 * C * 3 * weightX x y * (t * t ^ (-(3 / 4) : ℝ)) *
        (1 + ‖u₁‖ + ‖u₃‖) ^ (-(3 / 4) : ℝ) := by ring
    _ = _ := by rw [h4]

/-! ### The difference of two momenta -/

/-- **The change of one term with the real momenta**, at a complex common factor. `K` is a lower
bound for the size of the momenta on the segment. -/
theorem exists_diff_le (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y t δ K : ℝ) (u₁ u₃ v₁ v₃ : E4) (τ : ℂ), Inner x y → 0 < t → t ≤ 1 →
      ‖τ - t‖ ≤ t / 4 → 0 < δ → ‖v₁‖ ≤ δ → ‖v₃‖ ≤ δ → 1 ≤ K →
      (∀ s ∈ Icc (0 : ℝ) 1, K ≤ 1 + ‖u₁ + s • v₁‖ + ‖u₃ + s • v₃‖) →
        ‖τ * (termC σ j (τ • castE (u₁ + v₁)) (τ • castE (u₃ + v₃)) x y a u ρ -
          termC σ j (τ • castE u₁) (τ • castE u₃) x y a u ρ)‖ ≤
          C * weightX x y * t ^ (1 / 4 : ℝ) * (δ * K ^ (-(3 / 4) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_near_le σ j a u ρ
  refine ⟨5 / 4 * (1250 * C * 3), by positivity,
    fun x y t δ K u₁ u₃ v₁ v₃ τ hi ht0 ht hτ hδ hv₁ hv₃ hK hseg => ?_⟩
  have hτn : ‖τ‖ ≤ 5 / 4 * t := by
    have h1 : ‖τ‖ ≤ ‖τ - t‖ + ‖(t : ℂ)‖ := by
      simpa using norm_add_le (τ - (t : ℂ)) (t : ℂ)
    rw [norm_real, Real.norm_of_nonneg ht0.le] at h1
    linarith
  set w₁ : ℂ → Fin 4 → ℂ := fun s => τ • castE u₁ + (s * τ) • castE v₁ with hw₁
  set w₃ : ℂ → Fin 4 → ℂ := fun s => τ • castE u₃ + (s * τ) • castE v₃ with hw₃
  set f : ℂ → ℂ := fun s => termC σ j (w₁ s) (w₃ s) x y a u ρ with hf
  set B := 1250 * C * 3 * weightX x y * (t * t ^ (-(3 / 4) : ℝ)) * (δ * K ^ (-(3 / 4) : ℝ)) with hB
  -- the derivative on the segment
  have key (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℂ f s ∧ ‖deriv f s‖ ≤ B := by
    set Δ := scaleD (u₁ + s • v₁) (u₃ + s • v₃) x y t with hΔ
    have hΔ1 : 1 ≤ Δ := hi.one_le_scaleD _ _ t
    have hd0 : 0 < √Δ := Real.sqrt_pos.2 (by linarith)
    set R := √Δ / (1250 * (t * δ)) with hR
    have hR0 : 0 < R := by positivity
    have small {v : E4} (hv : ‖v‖ ≤ δ) {z : ℂ} (hz : ‖z - s‖ ≤ R) :
        ‖((z - s) * τ) • castE v‖ ≤ √Δ / 1000 := by
      rw [norm_smul, norm_mul]
      calc ‖z - s‖ * ‖τ‖ * ‖castE v‖ ≤ R * (5 / 4 * t) * δ :=
            mul_le_mul (mul_le_mul hz hτn (norm_nonneg _) hR0.le) ((norm_castE_le v).trans hv)
              (norm_nonneg _) (by positivity)
        _ = √Δ / 1000 := by rw [hR]; field_simp; norm_num
    have split (p v : E4) (z : ℂ) : τ • castE p + (z * τ) • castE v =
        τ • castE (p + s • v) + ((z - s) * τ) • castE v := by
      funext μ
      simp [castE]
      ring
    have hn (z : ℂ) (hz : ‖z - s‖ ≤ R) :
        Near (u₁ + s • v₁) (u₃ + s • v₃) x y t (w₁ z) (w₃ z) :=
      ⟨τ, _, _, hτ, small hv₁ hz, small hv₃ hz, split u₁ v₁ z, split u₃ v₃ z⟩
    have hdiff (z : ℂ) (hz : ‖z - s‖ ≤ R) : DifferentiableAt ℂ f z := by
      refine differentiableAt_termC σ j (fun μ => ?_) (fun μ => ?_) x y a u ρ
        ((hn z hz).den_ne hi ht0)
      · simp only [hw₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      · simp only [hw₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
    refine ⟨hdiff s (by simpa using hR0.le), ?_⟩
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (s : ℂ)) (f := f)
      (C := C * prodX x y ^ (-(1 / 2) : ℝ) * (√Δ)⁻¹) hR0
      (DifferentiableOn.diffContOnCl fun z hz => (hdiff z (by
        have h1 := Metric.closure_ball_subset_closedBall hz
        rwa [mem_closedBall_iff_norm] at h1)).differentiableWithinAt)
      fun z hz => h x y t _ _ _ _ hi ht0 (hn z (mem_sphere_iff_norm.1 hz).le)
    refine hc.trans ?_
    have hdd : (√Δ)⁻¹ * (√Δ)⁻¹ = Δ ^ (-1 : ℝ) := by
      rw [← mul_inv, Real.mul_self_sqrt (by linarith), Real.rpow_neg_one]
    have h2 := inv_pow_le hi ht0 hK hΔ1
      (hi.scaleD_ge _ _ ht0 ht (by linarith) (hseg s hs)) (by norm_num : (3 / 8 : ℝ) ≤ 1)
    calc C * prodX x y ^ (-(1 / 2) : ℝ) * (√Δ)⁻¹ / R
        = 1250 * C * (t * δ) * (prodX x y ^ (-(1 / 2) : ℝ) * ((√Δ)⁻¹ * (√Δ)⁻¹)) := by
          rw [hR]
          field_simp
      _ ≤ 1250 * C * (t * δ) * (3 * weightX x y * t ^ (-(3 / 4) : ℝ) * K ^ (-(3 / 4) : ℝ)) := by
          rw [hdd]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B := by rw [hB]; ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => f s)
    (f' := fun s : ℝ => deriv f s) (C := B)
    (fun s hs => ((key s hs).1.hasDerivAt.comp_ofReal).hasDerivWithinAt)
    fun s hs => (key s (Ico_subset_Icc_self hs)).2
  have e1 : f ((1 : ℝ) : ℂ) = termC σ j (τ • castE (u₁ + v₁)) (τ • castE (u₃ + v₃)) x y a u ρ := by
    have e (p v : E4) : τ • castE p + (((1 : ℝ) : ℂ) * τ) • castE v = τ • castE (p + v) := by
      funext μ
      simp [castE]
      ring
    simp only [hf, hw₁, hw₃, e]
  have e0 : f ((0 : ℝ) : ℂ) = termC σ j (τ • castE u₁) (τ • castE u₃) x y a u ρ := by
    simp [hf, hw₁, hw₃]
  rw [e1, e0] at hmv
  have h4 : t * t ^ (-(3 / 4) : ℝ) = t ^ (1 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht0]
    norm_num
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hmv
  rw [norm_mul]
  calc _ ≤ 5 / 4 * B := mul_le_mul (hτn.trans (by linarith)) hmv (norm_nonneg _) (by norm_num)
    _ = _ := by rw [hB, h4]; ring

/-- One term is analytic in the common factor. -/
theorem differentiableAt_factor (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)
    (u₁ u₃ : E4) (hi : Inner x y) {t : ℝ} (ht0 : 0 < t) {τ : ℂ} (hτ : ‖τ - t‖ ≤ t / 4) :
    DifferentiableAt ℂ (fun z : ℂ => z * termC σ j (z • castE u₁) (z • castE u₃) x y a u ρ) τ := by
  have hn : Near u₁ u₃ x y t (τ • castE u₁) (τ • castE u₃) :=
    ⟨τ, 0, 0, hτ, by simp; positivity, by simp; positivity, by simp, by simp⟩
  refine differentiableAt_id.mul (differentiableAt_termC σ j (fun μ => ?_) (fun μ => ?_) x y a u ρ
    (hn.den_ne hi ht0))
  · simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop

end Point

end QED.FourLoop.OpenPhoton

end
