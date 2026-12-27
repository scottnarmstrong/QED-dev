/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkOuter

/-!
# Group IV(c): the energy of the inner photon on the path

At fixed outer momenta and loop momentum the products of the open line are polynomials in the inner
photon divided by lines, and the Gaussian function falls faster than any power.

* `innerF_le`: the bound of the sum of the products, at a moved energy;
* `move_inner`: **the energy of the inner photon can be moved** by `etaP`.
-/

@[expose] public section

open Matrix MeasureTheory Complex Filter Topology Set
open QED.DimReg QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton

namespace QED.FourLoop.LoopC

/-! ### Growth of the numerators -/

theorem norm_dotC_le (v w : Fin 4 → ℂ) : ‖dotC v w‖ ≤ 4 * (‖v‖ * ‖w‖) := by
  have h : ∀ μ ∈ Finset.univ, ‖v μ * w μ‖ ≤ ‖v‖ * ‖w‖ := fun μ _ => by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm v μ) (norm_le_pi_norm w μ) (norm_nonneg _) (norm_nonneg _)
  refine (norm_sum_le_of_le _ h).trans (le_of_eq ?_)
  simp

theorem lineAt_le (M : ℝ) (h : Fin 15) : ∃ C, 0 ≤ C ∧ ∀ m : Fin 5 → Fin 4 → ℂ,
    ‖(formU M).lineAt (gramC m) h‖ ≤ C * (1 + ‖m‖) ^ 2 := by
  refine ⟨∑ a, ∑ b, ‖((formU M).B h a b : ℂ)‖ * 4 + ‖((formU M).m h : ℂ)‖, by positivity,
    fun m => ?_⟩
  have h0 : 0 ≤ ‖m‖ := norm_nonneg m
  have h1 : 1 ≤ (1 + ‖m‖) ^ 2 := one_le_pow₀ (by linarith)
  rw [GaussForm.lineAt, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun a _ => ?_)) (le_mul_of_one_le_right (norm_nonneg _) h1))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_dotC_le _ _).trans ?_) (norm_nonneg _)
  have ha := norm_le_pi_norm m a
  have hb := norm_le_pi_norm m b
  have : ‖m a‖ * ‖m b‖ ≤ ‖m‖ * ‖m‖ := mul_le_mul ha hb (norm_nonneg _) h0
  nlinarith

/-- A polynomial of the lines grows at most with a power of the momenta. -/
theorem poly_le (M : ℝ) (P : MvPolynomial (Fin 15) ℝ) : ∃ C N, 0 ≤ C ∧
    ∀ m : Fin 5 → Fin 4 → ℂ, ‖P.aeval ((formU M).lineAt (gramC m))‖ ≤ C * (1 + ‖m‖) ^ (N : ℕ) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖, 0, norm_nonneg _, fun m => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, N, hC, h⟩ := hp
    obtain ⟨C', N', hC', h'⟩ := hq
    refine ⟨C + C', N + N', by positivity, fun m => ?_⟩
    have h1 : 1 ≤ 1 + ‖m‖ := by linarith [norm_nonneg m]
    rw [map_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((h m).trans ?_) ((h' m).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC'
  | mul_X p i hp =>
    obtain ⟨C, N, hC, h⟩ := hp
    obtain ⟨C', hC', h'⟩ := lineAt_le M i
    refine ⟨C * C', N + 2, by positivity, fun m => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X, norm_mul]
    refine (mul_le_mul (h m) (h' m) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- A power under a Gaussian function. -/
theorem pow_exp_le {s : ℝ} (hs : 0 < s) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N ≤ C * Real.exp (s * t ^ 2) := by
  refine ⟨N.factorial * (s ^ N)⁻¹ * Real.exp (2 * s), by positivity, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (s * (1 + t)) (by positivity) N
  have h1 : Real.exp (s * (1 + t)) ≤ Real.exp (2 * s) * Real.exp (s * t ^ 2) := by
    have h0 := mul_nonneg hs.le (sq_nonneg (t - 1 / 2))
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [mul_pow, div_le_iff₀ h2] at h
  have h3 : 0 < s ^ N := pow_pos hs N
  calc (1 + t) ^ N = (s ^ N)⁻¹ * (s ^ N * (1 + t) ^ N) := by field_simp
    _ ≤ (s ^ N)⁻¹ * (Real.exp (2 * s) * Real.exp (s * t ^ 2) * (N.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right h1 h2.le))
          (inv_nonneg.2 h3.le)
    _ = _ := by ring

/-! ### The lines -/

/-- All lines that occur beside the photon, with their largest powers. -/
def topDen : Multiset ℕ := {4, 4, 5, 5, 12, 12, 6, 6, 7, 8}

theorem line_dens : ∀ b ∈ lineTerms rU, ∃ d : List ℕ,
    b.den = 3 :: d ∧ (d : Multiset ℕ) ≤ topDen := by
  intro b hb
  simp only [lineTerms, vertexTerms, selfTerms, wholeTerms, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hb
  repeat' rcases hb with hb | hb
  all_goals exact ⟨_, rfl, by decide⟩

theorem prod_le_top {u : ℕ → ℝ} (hu : ∀ n, 1 ≤ u n) {d : List ℕ}
    (h : (d : Multiset ℕ) ≤ topDen) : (d.map u).prod ≤ (topDen.map u).prod := by
  obtain ⟨e, he⟩ := Multiset.le_iff_exists_add.1 h
  rw [he, Multiset.map_add, Multiset.prod_add, Multiset.map_coe, Multiset.prod_coe]
  have one (L : List ℕ) : 1 ≤ (L.map u).prod := by
    induction L with
    | nil => simp
    | cons n L ih =>
      rw [List.map_cons, List.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (hu n) ih
  induction e using Quotient.inductionOn with
  | h L => exact le_mul_of_one_le_right (zero_le_one.trans (one d)) (one L)

/-! ### The bound -/

/-- The sum of the products of the open line, times the photon and the Gaussian function. -/
noncomputable def innerF (s M : ℝ) (q₁ q₃ l r : Fin 4 → ℂ) : ℂ :=
  cexp (-(s * dotC r r)) * (dotC r r * sumV M (moms q₁ q₃ l r) (lineTerms rU))

theorem norm_moms_le (q₁ q₃ l r : Fin 4 → ℂ) :
    ‖moms q₁ q₃ l r‖ ≤ ‖q₁‖ + ‖q₃‖ + ‖l‖ + 1 + ‖r‖ := by
  have a := norm_nonneg q₁
  have b := norm_nonneg q₃
  have c := norm_nonneg l
  have d := norm_nonneg r
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have e : ‖restE 1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun μ => by
    fin_cases μ <;> simp [restE]
  fin_cases i
  · change ‖q₁‖ ≤ _; linarith
  · change ‖q₃‖ ≤ _; linarith
  · change ‖l‖ ≤ _; linarith
  · change ‖r‖ ≤ _; linarith
  · change ‖restE 1‖ ≤ _; linarith

/-- The lines without the inner photon. -/
theorem outer_lines (M : ℂ) (q₁ q₃ l r : Fin 4 → ℂ) {α : Term} (hα : α ∈ loops lU) :
    (([0, 1, 2] ++ α.den).map fun n => (lineVal M (moms q₁ q₃ l r) n)⁻¹) =
      ([0, 1, 2] ++ α.den).map fun n => (lineVal M (moms q₁ q₃ l 0) n)⁻¹ := by
  have v (w : Mom) (hw : w 3 = 0) : vecAt (moms q₁ q₃ l r) w = vecAt (moms q₁ q₃ l 0) w := by
    simp only [vecAt_moms, hw, Int.cast_zero, zero_mul]
  have hn (n : ℕ) (h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 9 ∨ n = 10 ∨ n = 11) :
      lineVal M (moms q₁ q₃ l r) n = lineVal M (moms q₁ q₃ l 0) n := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [lineVal, List.getD_cons_succ, List.getD_cons_zero, sqAt] <;>
        rw [v _ (by decide)]
  refine List.map_congr_left fun n h => ?_
  rw [hn]
  simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl | rfl <;>
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at h <;> omega

variable {s M a c h₁ h₃ : ℝ}

/-- The lines with the inner photon. -/
theorem inner_lines (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1) (q₁ q₃ : E4) (l : Fin 4 → ℂ)
    {hr : ℝ} {r : E4} (hr2 : hr ≤ 1 / 2) (H : Apart a c h₁ h₃ hr q₁ q₃ r) {B : ℝ}
    (hB : B = 1 + (a / 4)⁻¹) {d : List ℕ} (hd : (d : Multiset ℕ) ≤ topDen) :
    ‖(d.map fun n => (lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) n)⁻¹).prod‖ ≤
      B ^ 4 * 16 * (B ^ 3 * (3 * (8 / c ^ 2)) *
        (1 + pole r + pole (q₁ + r) + pole (q₃ + r))) := by
  obtain ⟨hB1, b4, b5, hs⟩ := poles_le ha hc hc1 H hB
  have B0 : 0 ≤ B := zero_le_one.trans hB1
  set u : ℕ → ℝ := fun n =>
    1 + ‖lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) n‖⁻¹ with hu
  have u1 (n : ℕ) : 1 ≤ u n := le_add_of_nonneg_right (by positivity)
  have u0 (n : ℕ) : 0 ≤ u n := zero_le_one.trans (u1 n)
  have e4 : u 4 = invL h₁ q₁ := by simp only [hu, lineVal_four]; rfl
  have e5 : u 5 = invL h₃ q₃ := by simp only [hu, lineVal_five]; rfl
  have e6 : u 6 = invL hr r := by simp only [hu, lineVal_six]; rfl
  have e7 : u 7 = invL (h₁ + hr) (q₁ + r) := by simp only [hu, lineVal_seven, up_add]; rfl
  have e8 : u 8 = invL (h₃ + hr) (q₃ + r) := by simp only [hu, lineVal_eight, up_add]; rfl
  have e12 : u 12 ≤ 4 := by
    have h2 : lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) 12 =
        dotC (up hr r) (up hr r) + 1 := by
      rw [← lineVal_three (M : ℂ) (up h₁ q₁) (up h₃ q₃) l (up hr r)]; rfl
    have h3 : 1 / 3 ≤ ‖lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) 12‖ := by
      refine le_trans ?_ (re_le_norm _)
      rw [h2, add_re, dotC_up_re, one_re]
      nlinarith [sqE_nonneg r, H.posr]
    have := inv_anti₀ (by norm_num) h3
    simp only [hu]
    norm_num at this ⊢
    linarith
  have h4 : ‖(d.map fun n =>
      (lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) n)⁻¹).prod‖ ≤ (d.map u).prod := by
    clear hd
    induction d with
    | nil => simp
    | cons n d ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul, norm_inv]
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one) ih (norm_nonneg _) (u0 n)
  have h5 : (topDen.map u).prod = u 4 * u 4 * (u 5 * u 5) * (u 12 * u 12) *
      (u 6 * u 6 * u 7 * u 8) := by
    simp only [topDen, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    ring
  refine h4.trans ((prod_le_top u1 hd).trans ?_)
  rw [h5]
  rw [← e6, ← e7, ← e8] at hs
  rw [← e4] at b4
  rw [← e5] at b5
  have y4 := u0 4
  have y5 := u0 5
  have y12 := u0 12
  have y : 0 ≤ u 6 * u 6 * u 7 * u 8 :=
    mul_nonneg (mul_nonneg (mul_nonneg (u0 6) (u0 6)) (u0 7)) (u0 8)
  calc _ ≤ B * B * (B * B) * (4 * 4) * (B ^ 3 * (3 * (8 / c ^ 2)) *
        (1 + pole r + pole (q₁ + r) + pole (q₃ + r))) := by gcongr
    _ = _ := by ring

/-- The numerator under the Gaussian function. -/
theorem num_le (hs : 0 < s) (P : MvPolynomial (Fin 15) ℝ) (q₁ q₃ l : Fin 4 → ℂ) : ∃ C, 0 ≤ C ∧
    ∀ (hr : ℝ) (r : E4), 0 ≤ hr → hr ≤ 1 / 2 → ‖cexp (-(s * dotC (up hr r) (up hr r)))‖ *
      ‖P.aeval ((formU M).lineAt (gramC (moms q₁ q₃ l (up hr r))))‖ ≤
        C * Real.exp (-(s / 2 * sqE r)) := by
  obtain ⟨C, N, hC, hp⟩ := poly_le M P
  obtain ⟨C', hC', hexp⟩ := pow_exp_le (half_pos hs) N
  set K := 3 + ‖q₁‖ + ‖q₃‖ + ‖l‖ with hK
  have k1 := norm_nonneg q₁
  have k3 := norm_nonneg q₃
  have kl := norm_nonneg l
  refine ⟨Real.exp (s / 4) * (C * K ^ N * C'), by positivity, fun hr r hr0 hr2 => ?_⟩
  have r0 := norm_nonneg r
  have g1 : ‖cexp (-(s * dotC (up hr r) (up hr r)))‖ ≤
      Real.exp (s / 4) * Real.exp (-(s * sqE r)) := by
    rw [norm_exp, neg_re, re_ofReal_mul, dotC_up_re, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : hr ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have h1 : 1 + ‖moms q₁ q₃ l (up hr r)‖ ≤ K * (1 + ‖r‖) := by
    have h2 := norm_moms_le q₁ q₃ l (up hr r)
    have h3 := norm_up_le hr0 r
    have h4 : K * (1 + ‖r‖) = K + 3 * ‖r‖ + (‖q₁‖ + ‖q₃‖ + ‖l‖) * ‖r‖ := by rw [hK]; ring
    have h5 : 0 ≤ (‖q₁‖ + ‖q₃‖ + ‖l‖) * ‖r‖ := by positivity
    rw [h4]
    linarith
  have h2 := hexp ‖r‖ r0
  have h3 : Real.exp (s / 2 * ‖r‖ ^ 2) ≤ Real.exp (s / 2 * sqE r) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sq_norm_le_sqE r) (by linarith))
  have h4 : 0 ≤ 1 + ‖moms q₁ q₃ l (up hr r)‖ := by positivity
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have g2 := calc
    ‖P.aeval ((formU M).lineAt (gramC (moms q₁ q₃ l (up hr r))))‖ ≤
        C * (1 + ‖moms q₁ q₃ l (up hr r)‖) ^ N := hp _
    _ ≤ C * (K * (1 + ‖r‖)) ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h1 N) hC
    _ = C * K ^ N * (1 + ‖r‖) ^ N := by rw [mul_pow]; ring
    _ ≤ C * K ^ N * (C' * Real.exp (s / 2 * sqE r)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC')) (by positivity)
  refine (mul_le_mul g1 g2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have eE : Real.exp (-(s * sqE r)) * Real.exp (s / 2 * sqE r) = Real.exp (-(s / 2 * sqE r)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination Real.exp (s / 4) * (C * K ^ N * C') * eE

/-- The bound of one product. -/
theorem product_le (hs : 0 < s) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1) (q₁ q₃ : E4)
    (l : Fin 4 → ℂ) {τ : List (Factor Mom) × Term} (hτ : τ ∈ full lU (lineTerms rU)) :
    ∃ C, 0 ≤ C ∧ ∀ (hr : ℝ) (r : E4), hr ≤ 1 / 2 → Apart a c h₁ h₃ hr q₁ q₃ r →
      ‖cexp (-(s * dotC (up hr r) (up hr r))) * (dotC (up hr r) (up hr r) *
        fracV M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) τ)‖ ≤ C *
          (Real.exp (-(s / 2 * sqE r)) * (1 + pole r + pole (q₁ + r) + pole (q₃ + r))) := by
  obtain ⟨α, hα, hτ⟩ := List.mem_flatMap.1 hτ
  obtain ⟨b, hb, hτ⟩ := List.mem_flatMap.1 hτ
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hτ
  obtain ⟨d, hd, hle⟩ := line_dens b hb
  generalize hσ : ((α.word, ⟨α.coef * b.coef * e.coef, b.word ++ e.word,
    [0, 1, 2] ++ α.den ++ b.den⟩) : List (Factor Mom) × Term) = σ
  have hden : σ.2.den = ([0, 1, 2] ++ α.den) ++ 3 :: d := by rw [← hσ, ← hd]
  obtain ⟨C, hC, hnum⟩ := num_le (M := M) hs (polyC M σ) (up h₁ q₁) (up h₃ q₃) l
  set J := ‖(([0, 1, 2] ++ α.den).map fun n =>
    (lineVal M (moms (up h₁ q₁) (up h₃ q₃) l 0) n)⁻¹).prod‖ with hJ
  have J0 : 0 ≤ J := norm_nonneg _
  set B := 1 + (a / 4)⁻¹ with hB
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨C * (J * (B ^ 4 * 16 * (B ^ 3 * (3 * (8 / c ^ 2))))), by positivity,
    fun hr r hr2 H => ?_⟩
  have n3 : dotC (up hr r) (up hr r) ≠ 0 := by
    intro h
    have h1 := congrArg re h
    rw [dotC_up_re, sqE_eq, zero_re] at h1
    nlinarith [sq_nonneg (r 0), H.ner]
  have g3 : dotC (up hr r) (up hr r) * (σ.2.den.map fun n =>
      (lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) n)⁻¹).prod =
        (([0, 1, 2] ++ α.den).map fun n =>
          (lineVal M (moms (up h₁ q₁) (up h₃ q₃) l 0) n)⁻¹).prod *
            (d.map fun n => (lineVal M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)) n)⁻¹).prod := by
    rw [hden, List.map_append, List.prod_append, outer_lines _ _ _ _ _ hα, List.map_cons,
      List.prod_cons, lineVal_three]
    field_simp
  rw [fracV_eq M rfl, mul_left_comm (dotC _ _), g3, norm_mul, norm_mul, norm_mul, ← mul_assoc]
  refine (mul_le_mul (hnum hr r H.posr hr2) (mul_le_mul_of_nonneg_left
    (inner_lines ha hc hc1 q₁ q₃ l hr2 H hB hle) J0) (by positivity) (by positivity)).trans
      (le_of_eq (by ring))

/-- **The bound of the products** at a moved energy of the inner photon. -/
theorem innerF_le (hs : 0 < s) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1) (q₁ q₃ : E4)
    (l : Fin 4 → ℂ) : ∃ C, 0 ≤ C ∧ ∀ (hr : ℝ) (r : E4), hr ≤ 1 / 2 →
      Apart a c h₁ h₃ hr q₁ q₃ r → ‖innerF s M (up h₁ q₁) (up h₃ q₃) l (up hr r)‖ ≤ C *
        (Real.exp (-(s / 2 * sqE r)) * (1 + pole r + pole (q₁ + r) + pole (q₃ + r))) := by
  have sum (L : List (List (Factor Mom) × Term)) (hL : ∀ τ ∈ L, τ ∈ full lU (lineTerms rU)) :
      ∃ C, 0 ≤ C ∧ ∀ (hr : ℝ) (r : E4), hr ≤ 1 / 2 → Apart a c h₁ h₃ hr q₁ q₃ r →
        ‖cexp (-(s * dotC (up hr r) (up hr r))) * (dotC (up hr r) (up hr r) *
          (L.map (fracV M (moms (up h₁ q₁) (up h₃ q₃) l (up hr r)))).sum)‖ ≤ C *
            (Real.exp (-(s / 2 * sqE r)) * (1 + pole r + pole (q₁ + r) + pole (q₃ + r))) := by
    induction L with
    | nil => exact ⟨0, le_rfl, fun hr r _ _ => by simp⟩
    | cons τ L ih =>
      obtain ⟨C, hC, h⟩ := product_le (M := M) (h₁ := h₁) (h₃ := h₃) hs ha hc hc1 q₁ q₃ l
        (hL τ (by simp))
      obtain ⟨C', hC', h'⟩ := ih fun τ hτ => hL τ (List.mem_cons_of_mem _ hτ)
      refine ⟨C + C', by positivity, fun hr r hr2 H => ?_⟩
      rw [List.map_cons, List.sum_cons, mul_add, mul_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h hr r hr2 H) (h' hr r hr2 H))
  exact sum _ fun _ h => h

/-! ### The shift -/

/-- The shift of the energy on the path. -/
noncomputable def etaP (p : Fin 3 → ℝ) : ℝ := √(nS p) / (2 * (1 + √(nS p)))

theorem etaP_spec (p : Fin 3 → ℝ) : 0 ≤ etaP p ∧ etaP p < 1 / 2 ∧ 4 * etaP p ^ 2 ≤ nS p := by
  have h0 := Real.sqrt_nonneg (nS p)
  have h1 : etaP p < 1 / 2 := by
    rw [etaP, div_lt_iff₀ (by positivity)]; linarith
  have h2 : 0 ≤ etaP p := by unfold etaP; positivity
  have h3 : 2 * etaP p ≤ √(nS p) := by
    have : 2 * etaP p = √(nS p) / (1 + √(nS p)) := by rw [etaP]; field_simp
    rw [this]
    exact div_le_self h0 (by linarith)
  refine ⟨h2, h1, ?_⟩
  have := pow_le_pow_left₀ (by positivity) h3 2
  rw [Real.sq_sqrt (nS_nonneg p)] at this
  linarith

@[fun_prop] theorem measurable_etaP : Measurable etaP := by unfold etaP nS; fun_prop

@[fun_prop] theorem measurable_tl : Measurable tl := by unfold tl; fun_prop

theorem integrable_poles {s : ℝ} (hs : 0 < s) (q₁ q₃ : E4) : Integrable fun r : E4 =>
    Real.exp (-(s * sqE r)) * (1 + pole r + pole (q₁ + r) + pole (q₃ + r)) := by
  have hg : Integrable fun r : E4 => Real.exp (-(s * sqE r)) := by
    have := (integral_gauss hs).1.norm
    simpa only [norm_real, Real.norm_eq_abs, Real.abs_exp] using this
  have i0 := integrable_poleG
  have i1 := i0.comp_add_left q₁
  have i3 := i0.comp_add_left q₃
  refine ((hg.const_mul 4).add (((i0.add i1).add i3).const_mul (Real.exp 1))).mono' (by fun_prop)
    (.of_forall fun r => ?_)
  have z0 := pole_nonneg r
  have z1 := pole_nonneg (q₁ + r)
  have z3 := pole_nonneg (q₃ + r)
  have b0 := pole_le r
  have b1 := pole_le (q₁ + r)
  have b3 := pole_le (q₃ + r)
  have e1 : Real.exp (-(s * sqE r)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := sqE_nonneg r
    nlinarith)
  have g0 (k : E4) : 0 ≤ poleG k := by
    have := pole_nonneg k
    unfold poleG; positivity
  have P0 : 0 ≤ Real.exp 1 * (poleG r + poleG (q₁ + r) + poleG (q₃ + r)) := by
    have := g0 r
    have := g0 (q₁ + r)
    have := g0 (q₃ + r)
    positivity
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  have := mul_le_mul_of_nonneg_left (a := Real.exp (-(s * sqE r))) (show
    1 + pole r + pole (q₁ + r) + pole (q₃ + r) ≤
      4 + Real.exp 1 * (poleG r + poleG (q₁ + r) + poleG (q₃ + r)) by linarith) (Real.exp_pos _).le
  nlinarith

theorem measurable_innerF {α : Type*} [MeasurableSpace α] (s M : ℝ) {q₁ q₃ l r : α → Fin 4 → ℂ}
    (h₁ : Measurable q₁) (h₃ : Measurable q₃) (hl : Measurable l) (hr : Measurable r) :
    Measurable fun x => innerF s M (q₁ x) (q₃ x) (l x) (r x) := by
  have h1 : Measurable fun x => dotC (r x) (r x) := by unfold dotC; fun_prop
  have h2 := measurable_sumV M (measurable_moms h₁ h₃ hl hr) (fun _ => rfl) (lineTerms rU)
  exact ((h1.const_mul _).neg.cexp).mul (h1.mul h2)

/-- **The energy of the inner photon can be moved** in the products of the open line. -/
theorem move_inner {s M a h₁ h₃ : ℝ} {p₁ p₃ : Fin 3 → ℝ} (hM : 1 / 2 < M) (hs : 0 < s)
    (H : Shifts a p₁ p₃ h₁ h₃) (h₁' : h₁ < 1 / 2) (h₃' : h₃ < 1 / 2) (x₁ x₃ : ℝ) (l : E4) :
    let Φ := innerF s M (up h₁ (consE x₁ p₁)) (up h₃ (consE x₃ p₃)) (castE l)
    Integrable (fun r : E4 => Φ (castE r)) ∧ Integrable (fun r : E4 => Φ (up (etaP (tl r)) r)) ∧
      ∫ r : E4, Φ (up (etaP (tl r)) r) = ∫ r : E4, Φ (castE r) := by
  intro Φ
  set c := 1 / 2 - max h₁ h₃ with hc
  have c0 : 0 < c := by rw [hc]; linarith [max_lt h₁' h₃']
  have c1 : h₁ ≤ 1 / 2 - c := by rw [hc]; linarith [le_max_left h₁ h₃]
  have c3 : h₃ ≤ 1 / 2 - c := by rw [hc]; linarith [le_max_right h₁ h₃]
  have c2 : c ≤ 1 / 2 := by linarith [H.pos₁]
  have ap (hr : ℝ) (r : E4) (r0 : 0 ≤ hr) (r1 : hr ≤ etaP (tl r)) (n : 0 < nS (tl r) ∧
      0 < nS (p₁ + tl r) ∧ 0 < nS (p₃ + tl r)) :
      Apart a c h₁ h₃ hr (consE x₁ p₁) (consE x₃ p₃) r := by
    obtain ⟨e0, e1, e2⟩ := etaP_spec (tl r)
    refine ⟨H.pos₁, H.pos₃, r0, by linarith, by linarith, H.one, H.three, H.two, ?_, n.2.1,
      n.2.2⟩
    have := pow_le_pow_left₀ r0 r1 2
    nlinarith [n.1]
  obtain ⟨C, hC, hb⟩ := innerF_le (M := M) (h₁ := h₁) (h₃ := h₃) hs H.pos c0 (by linarith)
    (consE x₁ p₁) (consE x₃ p₃) (castE l)
  have maj := (integrable_poles (half_pos hs) (consE x₁ p₁) (consE x₃ p₃)).const_mul C
  have int (η : E4 → ℝ) (hη : Measurable η) (h0 : ∀ r, 0 ≤ η r ∧ η r ≤ etaP (tl r)) :
      Integrable fun r : E4 => Φ (up (η r) r) := by
    refine maj.mono' (measurable_innerF s M measurable_const measurable_const measurable_const
      (measurable_up hη measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_inner p₁ p₃] with r hr
    exact hb (η r) r ((h0 r).2.trans (etaP_spec _).2.1.le) (ap _ r (h0 r).1 (h0 r).2 hr)
  have i0 : Integrable fun r : E4 => Φ (castE r) := by
    simpa only [up_zero] using int (fun _ => 0) measurable_const
      fun r => ⟨le_rfl, (etaP_spec _).1⟩
  have i1 := int (fun r => etaP (tl r)) (by fun_prop) fun r => ⟨(etaP_spec _).1, le_rfl⟩
  refine ⟨i0, i1, integral_upper_energy i0 i1 ?_⟩
  have aep : ∀ᵐ p : Fin 3 → ℝ, 0 < nS p ∧ 0 < nS (p₁ + p) ∧ 0 < nS (p₃ + p) := by
    have h (v : Fin 3 → ℝ) : ∀ᵐ p : Fin 3 → ℝ, 0 < nS (v + p) := by
      have h : ∀ᵐ p : Fin 3 → ℝ, p ≠ -v := by simp [ae_iff, measure_singleton]
      filter_upwards [h] with p hp
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _,
        sq_pos_of_ne_zero fun h => hj (by
          simp only [Pi.add_apply] at h
          simp only [Pi.neg_apply]; linarith)⟩
    filter_upwards [h 0, h p₁, h p₃] with p a b c
    rw [zero_add] at a
    exact ⟨a, b, c⟩
  filter_upwards [aep] with p hp
  have big (x : ℝ) (v : ℝ) (w : Fin 3 → ℝ) (hw : 0 < nS (w + p)) :
      pole (consE v w + consE x p) ≤ (nS (w + p))⁻¹ ^ 2 := by
    have h := sqE_le_shell le_rfl zero_le_one (consE v w + consE x p)
    rw [up_zero, sqE_eq] at h
    change (_ : ℝ) ^ 2 + nS (w + p) ≤ _ at h
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hw (by nlinarith [sq_nonneg ((consE v w + consE x p) 0)])) 2
  have big0 (x : ℝ) : pole (consE x p) ≤ (nS p)⁻¹ ^ 2 := by
    have h := sqE_le_shell le_rfl zero_le_one (consE x p)
    rw [up_zero, sqE_eq, tl_consE] at h
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hp.1 (by nlinarith [sq_nonneg (consE x p 0)])) 2
  set B := 1 + (nS p)⁻¹ ^ 2 + (nS (p₁ + p))⁻¹ ^ 2 + (nS (p₃ + p))⁻¹ ^ 2 with hB
  refine ⟨(etaP_spec p).1, fun x y y0 y1 => ?_, fun t => C * (Real.exp (-(s / 2 * t ^ 2)) * B),
    ?_, fun x y y0 y1 => ?_⟩
  · have d : Differentiable ℂ fun z => energy z p := differentiable_energy differentiable_id p
    have dd : Differentiable ℂ fun z => dotC (energy z p) (energy z p) := by
      unfold dotC; fun_prop
    have e := lines_ne hM H.pos c0.le (ap y (consE x p) y0 y1 hp) H.le₁ H.le₃ l
    have d2 := differentiableAt_sumV M (z := x + y * I) (f := fun z => moms (up h₁ (consE x₁ p₁))
      (up h₃ (consE x₃ p₃)) (castE l) (energy z p)) (differentiable_moms (differentiable_const _)
        (differentiable_const _) (differentiable_const _) d) (fun _ => rfl)
      (fun n => by simpa only [energy_eq_up] using e n) (lineTerms rU)
    exact (((dd _).const_mul _).fun_neg.cexp).fun_mul ((dd _).fun_mul d2)
  · have h1 : Tendsto (fun t : ℝ => s / 2 * t ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (half_pos hs)
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const B).const_mul C
    simpa [Function.comp_def] using this
  · refine (hb y (consE x p) (y1.trans (etaP_spec p).2.1.le) (ap y _ y0 y1 hp)).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 ?_) ?_ ?_
      (Real.exp_pos _).le) hC
    · rw [sqE_eq, sq_abs, consE_zero, tl_consE]
      nlinarith [nS_nonneg p]
    · rw [hB]
      linarith [big0 x, big x x₁ p₁ hp.2.1, big x x₃ p₃ hp.2.2]
    · have := pole_nonneg (consE x p)
      have := pole_nonneg (consE x₁ p₁ + consE x p)
      have := pole_nonneg (consE x₃ p₃ + consE x p)
      positivity

end QED.FourLoop.LoopC

end
