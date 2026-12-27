/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.OpenLoopSoft

/-!
# Group IV(c): one word of the light-by-light loop at complex momenta

`termC` is `loopTerm` with complex photon momenta. `x₀ = 1 - x - y`, `x₁ = x`, `x₂ = y` are the
Feynman parameters of the three lines (`bary`), and `lineC` are the momenta of the lines after the
shift of the loop momentum.

* `loopTerm_eq`: at real momenta `termC` is `loopTerm`;
* `differentiableAt_termC`: `termC` is analytic where its denominator is not zero;
* `termC_le`: if every line momentum is at most `√(Δ / x_q)` and the denominator at least `Δ / 8`,
  up to constants, then `termC` is at most a constant times `(x₀ x₁ x₂)^(-1/2) Δ^(-1/2)`.
-/

@[expose] public section

open Complex MeasureTheory Matrix Set Filter Topology
open QED.TotalProof.Lbl QED.ThreeLoopD.SetDTrace
open QED.FourLoop.InnerLight (sqC)
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.OpenPhoton

/-! ### Definitions -/

/-- The Feynman parameters of the lines `L`, `L + k₁`, `L + k₃`. -/
def bary (x y : ℝ) : Fin 3 → ℝ := ![1 - x - y, x, y]

/-- The momenta of the three lines at `L = -(x w₁ + y w₃)`. -/
def lineC (w₁ w₃ : Fin 4 → ℂ) (x y : ℝ) (q : Fin 3) : Fin 4 → ℂ :=
  (![0, w₁, w₃] : Fin 3 → Fin 4 → ℂ) q - (x : ℂ) • w₁ - (y : ℂ) • w₃

/-- The Feynman denominator. -/
def denC (w₁ w₃ : Fin 4 → ℂ) (x y : ℝ) : ℂ :=
  1 + ∑ q, (bary x y q : ℂ) * sqC (lineC w₁ w₃ x y q)

/-- One term of the loop at complex photon momenta. -/
noncomputable def termC (σ : Fin 6) (j : Fin 4) (w₁ w₃ : Fin 4 → ℂ) (x y : ℝ)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) : ℂ :=
  let H := loopVertex σ j a u ρ
  let S := fun i => numE 1 (lineC w₁ w₃ x y (loopLine σ j i))
  let D := denC w₁ w₃ x y
  (loopWeight σ j x y : ℂ) *
    (2 * loopNum₀ H S / D ^ 3 + loopNum₂ H S / (2 * D ^ 2) + loopNum₄ H S / (4 * D))

theorem loopTerm_eq (σ : Fin 6) (j : Fin 4) (k₁ k₃ : E4) (x y : ℝ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) :
    loopTerm σ j k₁ k₃ x y a u ρ = termC σ j (castE k₁) (castE k₃) x y a u ρ := by
  have h (q : Fin 3) : loopNumerator k₁ k₃ x y q =
      numE 1 (lineC (castE k₁) (castE k₃) x y q) := by
    rw [loopNumerator]
    congr 1
    funext μ
    fin_cases q <;> simp [castE, lineC]
  have hD : (loopDen k₁ k₃ x y : ℂ) = denC (castE k₁) (castE k₃) x y := by
    simp [loopDen, denA, denC, sqE, sqC, bary, lineC, castE, Fin.sum_univ_three,
      Fin.sum_univ_four]
    ring
  simp only [loopTerm, termC, h, hD]

/-! ### Analyticity -/

section Diff
variable {z : ℂ}

private theorem diff_word (H : Fin 5 → Mat) {S : ℂ → Fin 5 → Mat}
    (hS : ∀ l i j, DifferentiableAt ℂ (fun s => S s l i j) z) :
    DifferentiableAt ℂ (fun s => loopWord H (S s)) z := by
  have m {A B : ℂ → Mat} (hA : ∀ i j, DifferentiableAt ℂ (fun s => A s i j) z)
      (hB : ∀ i j, DifferentiableAt ℂ (fun s => B s i j) z) (i j : Fin 4) :
      DifferentiableAt ℂ (fun s => (A s * B s) i j) z := by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ => (hA i l).mul (hB l j)
  have c (A : Mat) (i j : Fin 4) : DifferentiableAt ℂ (fun _ : ℂ => A i j) z :=
    differentiableAt_const _
  have h := m (m (m (m (m (m (m (m (m (c (H 0)) (hS 0)) (c (H 1))) (hS 1)) (c (H 2))) (hS 2))
    (c (H 3))) (hS 3)) (c (H 4))) (hS 4)
  exact DifferentiableAt.fun_sum (u := Finset.univ) fun i _ => h i i

private theorem diff_update {S : ℂ → Fin 5 → Mat}
    (hS : ∀ l i j, DifferentiableAt ℂ (fun s => S s l i j) z) (n : Fin 5) (A : Mat) (l : Fin 5)
    (i j : Fin 4) : DifferentiableAt ℂ (fun s => Function.update (S s) n A l i j) z := by
  by_cases h : l = n
  · subst h
    simp only [Function.update_self]
    exact differentiableAt_const _
  · simp only [Function.update_of_ne h]
    exact hS l i j

/-- `termC` is analytic where its denominator is not zero. -/
theorem differentiableAt_termC (σ : Fin 6) (j : Fin 4) {w₁ w₃ : ℂ → Fin 4 → ℂ}
    (h₁ : ∀ μ, DifferentiableAt ℂ (fun s => w₁ s μ) z)
    (h₃ : ∀ μ, DifferentiableAt ℂ (fun s => w₃ s μ) z) (x y : ℝ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) (hD : denC (w₁ z) (w₃ z) x y ≠ 0) :
    DifferentiableAt ℂ (fun s => termC σ j (w₁ s) (w₃ s) x y a u ρ) z := by
  have hl (q : Fin 3) (μ : Fin 4) :
      DifferentiableAt ℂ (fun s => lineC (w₁ s) (w₃ s) x y q μ) z := by
    simp only [lineC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine DifferentiableAt.sub (DifferentiableAt.sub ?_ ((h₁ μ).const_mul _))
      ((h₃ μ).const_mul _)
    fin_cases q
    · exact differentiableAt_const _
    · exact h₁ μ
    · exact h₃ μ
  have hd : DifferentiableAt ℂ (fun s => denC (w₁ s) (w₃ s) x y) z := by
    unfold denC sqC
    exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun q _ =>
      (DifferentiableAt.fun_sum fun μ _ => (hl q μ).pow 2).const_mul _)
  have hS (l : Fin 5) (i i' : Fin 4) : DifferentiableAt ℂ (fun s =>
      numE 1 (lineC (w₁ s) (w₃ s) x y (loopLine σ j l)) i i') z := by
    simp only [numE, slashE, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun μ _ =>
      (hl _ μ).mul_const _)
  set H := loopVertex σ j a u ρ
  have n0 : DifferentiableAt ℂ (fun s => loopNum₀ H fun l =>
      numE 1 (lineC (w₁ s) (w₃ s) x y (loopLine σ j l))) z := diff_word H hS
  have n2 : DifferentiableAt ℂ (fun s => loopNum₂ H fun l =>
      numE 1 (lineC (w₁ s) (w₃ s) x y (loopLine σ j l))) z := by
    unfold loopNum₂
    exact DifferentiableAt.fun_sum fun _ _ => DifferentiableAt.fun_sum fun _ _ =>
      DifferentiableAt.fun_sum fun _ _ => diff_word H (diff_update (diff_update hS _ _) _ _)
  have n4 : DifferentiableAt ℂ (fun s => loopNum₄ H fun l =>
      numE 1 (lineC (w₁ s) (w₃ s) x y (loopLine σ j l))) z := by
    unfold loopNum₄
    refine DifferentiableAt.fun_sum fun _ _ => DifferentiableAt.fun_sum fun _ _ =>
      DifferentiableAt.fun_sum fun _ _ => DifferentiableAt.fun_sum fun _ _ => ?_
    split_ifs
    · exact DifferentiableAt.fun_sum fun _ _ => DifferentiableAt.fun_sum fun _ _ =>
        diff_word H (diff_update (diff_update (diff_update (diff_update hS _ _) _ _) _ _) _ _)
    · exact differentiableAt_const _
  exact (((((n0.const_mul 2).div (hd.pow 3) (pow_ne_zero 3 hD)).add
    (n2.div ((hd.pow 2).const_mul 2) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hD)))).add
    (n4.div (hd.const_mul 4) (mul_ne_zero (by norm_num) hD))).const_mul _)

end Diff

/-! ### The size of the words -/

/-- The sum of the norms of the gamma matrices. -/
noncomputable def gammaSum : ℝ := ∑ μ, ‖gammaE μ‖

theorem gammaSum_nonneg : 0 ≤ gammaSum := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_gammaE_le (μ : Fin 4) : ‖gammaE μ‖ ≤ gammaSum :=
  Finset.single_le_sum (f := fun μ => ‖gammaE μ‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ μ)

private theorem word_le (H T : Fin 5 → Mat) {b : Fin 5 → ℝ} (h : ∀ i, ‖T i‖ ≤ b i) :
    ‖loopWord H T‖ ≤ 4 * (∏ i, ‖H i‖) * ∏ i, b i := by
  have m {A B : Mat} {r s : ℝ} (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ s) : ‖A * B‖ ≤ r * s :=
    norm_mul_le_of_le hA hB
  have h0 (i : Fin 5) : ‖H i‖ ≤ ‖H i‖ := le_rfl
  have h1 := m (m (m (m (m (m (m (m (m (h0 0) (h 0)) (h0 1)) (h 1)) (h0 2)) (h 2)) (h0 3)) (h 3))
    (h0 4)) (h 4)
  have h2 := (norm_trace_le _).trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4))
  refine h2.trans_eq ?_
  simp only [Fin.prod_univ_five]
  ring

private theorem sum_five_le {s : Finset (Fin 5)} {f : Fin 5 → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ 5 * M := by
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hM
  exact_mod_cast (Finset.card_le_univ s).trans_eq (by simp)

private theorem sum_four_le {f : Fin 4 → ℂ} {M : ℝ} (h : ∀ i, ‖f i‖ ≤ M) :
    ‖∑ i, f i‖ ≤ 4 * M := by
  refine (norm_sum_le_of_le _ fun i _ => h i).trans_eq ?_
  simp

/-- The bounds `b` with a factor `r` at the place `i`. -/
private def damp (b : Fin 5 → ℝ) (r : ℝ) (i : Fin 5) : Fin 5 → ℝ := Function.update b i (b i * r)

private theorem prod_damp (b : Fin 5 → ℝ) (r : ℝ) (i : Fin 5) :
    ∏ l, damp b r i l = (∏ l, b l) * r := by
  rw [damp, Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase _ b
    (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ring

private theorem damp_of_ne (b : Fin 5 → ℝ) (r : ℝ) {i l : Fin 5} (h : l ≠ i) :
    damp b r i l = b l := Function.update_of_ne h _ _

private theorem update_le {T : Fin 5 → Mat} {b : Fin 5 → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ i, ‖T i‖ ≤ b i) {i : Fin 5} (hi : d ≤ b i) (ν : Fin 4) (l : Fin 5) :
    ‖Function.update T i (gammaE ν) l‖ ≤ damp b (gammaSum / d) i l := by
  by_cases hl : l = i
  · subst hl
    rw [Function.update_self, damp, Function.update_self]
    refine (norm_gammaE_le ν).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm]
    exact mul_le_mul_of_nonneg_right hi gammaSum_nonneg
  · rw [Function.update_of_ne hl, damp_of_ne _ _ hl]
    exact h l

private theorem num_two_le (H T : Fin 5 → Mat) {b : Fin 5 → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ i, ‖T i‖ ≤ b i) (hb : ∀ i, d ≤ b i) :
    ‖loopNum₂ H T‖ ≤ 100 * (4 * (∏ i, ‖H i‖) * ((∏ i, b i) * (gammaSum / d) ^ 2)) := by
  have hr : 0 ≤ gammaSum / d := div_nonneg gammaSum_nonneg hd.le
  have hp : 0 ≤ ∏ i, b i := Finset.prod_nonneg fun i _ => hd.le.trans (hb i)
  have hH : 0 ≤ ∏ i, ‖H i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  set M := 4 * (∏ i, ‖H i‖) * ((∏ i, b i) * (gammaSum / d) ^ 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have h1 : ‖loopNum₂ H T‖ ≤ 5 * (5 * (4 * M)) := by
    refine sum_five_le (by positivity) fun i _ => sum_five_le (by positivity) fun j hj =>
      sum_four_le fun ν => ?_
    have hij : j ≠ i := (Finset.mem_Ioi.1 hj).ne'
    refine (word_le H _ (update_le hd (update_le hd h (hb i) ν)
      (by rw [damp_of_ne _ _ hij]; exact hb j) ν)).trans_eq ?_
    rw [prod_damp, prod_damp, hM]
    ring
  linarith

private theorem num_four_le (H T : Fin 5 → Mat) {b : Fin 5 → ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ i, ‖T i‖ ≤ b i) (hb : ∀ i, d ≤ b i) :
    ‖loopNum₄ H T‖ ≤ 10000 * (4 * (∏ i, ‖H i‖) * ((∏ i, b i) * (gammaSum / d) ^ 4)) := by
  have hr : 0 ≤ gammaSum / d := div_nonneg gammaSum_nonneg hd.le
  have hp : 0 ≤ ∏ i, b i := Finset.prod_nonneg fun i _ => hd.le.trans (hb i)
  have hH : 0 ≤ ∏ i, ‖H i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  set M := 4 * (∏ i, ‖H i‖) * ((∏ i, b i) * (gammaSum / d) ^ 4) with hM
  have hM0 : 0 ≤ M := by positivity
  have h1 : ‖loopNum₄ H T‖ ≤ 5 * (5 * (5 * (5 * (4 * (4 * M))))) := by
    refine sum_five_le (by positivity) fun i _ => sum_five_le (by positivity) fun j hj =>
      sum_five_le (by positivity) fun n hn => sum_five_le (by positivity) fun l hl => ?_
    split_ifs with hc
    · refine sum_four_le fun ν => sum_four_le fun τ => ?_
      have hij : j ≠ i := (Finset.mem_Ioi.1 hj).ne'
      have hin : n ≠ i := (Finset.mem_Ioi.1 hn).ne'
      have hnl : l ≠ n := (Finset.mem_Ioi.1 hl).ne'
      have hil : l ≠ i := ((Finset.mem_Ioi.1 hn).trans (Finset.mem_Ioi.1 hl)).ne'
      refine (word_le H _ (update_le hd (update_le hd (update_le hd (update_le hd h (hb i) ν)
        (by rw [damp_of_ne _ _ hij]; exact hb j) ν)
        (by rw [damp_of_ne _ _ hc.1, damp_of_ne _ _ hin]; exact hb n) τ)
        (by rw [damp_of_ne _ _ hnl, damp_of_ne _ _ hc.2, damp_of_ne _ _ hil]; exact hb l)
        τ)).trans_eq ?_
      rw [prod_damp, prod_damp, prod_damp, prod_damp, hM]
      ring
    · rw [norm_zero]
      positivity
  linarith

/-! ### The Feynman weight -/

theorem bary_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y) (q : Fin 3) :
    0 < bary x y q := by
  fin_cases q
  exacts [hz, hx, hy]

theorem bary_le_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < 1 - x - y) (q : Fin 3) :
    bary x y q ≤ 1 := by
  fin_cases q <;> simp [bary] <;> linarith

private theorem mult_pos (σ : Fin 6) (j : Fin 4) (q : Fin 3) : 1 ≤ loopMult σ j q := by
  revert σ j q
  decide

/-- The weight compensates the singularities of five lines up to `∏ x_q^(-1/2)`. -/
private theorem weight_le (σ : Fin 6) (j : Fin 4) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : loopWeight σ j x y * ∏ i, (√(bary x y (loopLine σ j i)))⁻¹ ≤
      ∏ q, (√(bary x y q))⁻¹ := by
  have h1 : ∏ i, (√(bary x y (loopLine σ j i)))⁻¹ =
      ∏ q, (√(bary x y q))⁻¹ ^ loopMult σ j q := by
    rw [← Finset.prod_fiberwise (g := loopLine σ j)]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [loopMult, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have h2 : loopWeight σ j x y =
      ∏ q, bary x y q ^ (loopMult σ j q - 1) / ((loopMult σ j q - 1).factorial : ℝ) := rfl
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun q _ => ?_) fun q _ => ?_
  · have := bary_pos hx hy hz q
    positivity
  · have hb := bary_pos hx hy hz q
    have hs : 0 < √(bary x y q) := Real.sqrt_pos.2 hb
    have hs1 : √(bary x y q) ≤ 1 := Real.sqrt_le_one.2 (bary_le_one hx hy hz q)
    obtain ⟨n, hn⟩ : ∃ n, loopMult σ j q = n + 1 := ⟨_, (Nat.sub_add_cancel (mult_pos σ j q)).symm⟩
    rw [hn, Nat.add_sub_cancel]
    set s := √(bary x y q) with hsdef
    have hbs : bary x y q = s ^ 2 := (Real.sq_sqrt hb.le).symm
    have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have e : (s ^ 2) ^ n / (n.factorial : ℝ) * s⁻¹ ^ (n + 1) = s ^ n / (n.factorial : ℝ) * s⁻¹ := by
      have h3 : s ^ n * s⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs.ne', one_pow]
      calc _ = s ^ n / (n.factorial : ℝ) * s⁻¹ * (s ^ n * s⁻¹ ^ n) := by ring
        _ = _ := by rw [h3, mul_one]
    rw [hbs, e]
    refine mul_le_of_le_one_left (inv_nonneg.2 hs.le) ?_
    exact (div_le_one (by positivity)).2 ((pow_le_one₀ hs.le hs1).trans hf)

theorem loopWeight_nonneg (σ : Fin 6) (j : Fin 4) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < 1 - x - y) : 0 ≤ loopWeight σ j x y := by
  have h2 : loopWeight σ j x y =
      ∏ q, bary x y q ^ (loopMult σ j q - 1) / ((loopMult σ j q - 1).factorial : ℝ) := rfl
  rw [h2]
  refine Finset.prod_nonneg fun q _ => ?_
  have := bary_pos hx hy hz q
  positivity

/-! ### The size of a term -/

/-- **The size of one term** at a scale `Δ` of the denominator. -/
theorem termC_le (σ : Fin 6) (j : Fin 4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) {c : ℝ} (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w₁ w₃ : Fin 4 → ℂ) (x y Δ : ℝ), 0 < x → 0 < y → 0 < 1 - x - y → 0 < Δ →
      (∀ q, ‖numE 1 (lineC w₁ w₃ x y q)‖ ≤ c * (√Δ * (√(bary x y q))⁻¹)) →
      Δ / 8 ≤ ‖denC w₁ w₃ x y‖ →
        ‖termC σ j w₁ w₃ x y a u ρ‖ ≤ C * (∏ q, (√(bary x y q))⁻¹) * (√Δ)⁻¹ := by
  set H := loopVertex σ j a u ρ with hH
  set h := 4 * ∏ i, ‖H i‖ with hh
  have hh0 : 0 ≤ h := mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => norm_nonneg _)
  have hG := gammaSum_nonneg
  refine ⟨h * c ^ 5 * (1024 + 3200 * gammaSum ^ 2 + 20000 * gammaSum ^ 4), by positivity,
    fun w₁ w₃ x y Δ hx hy hz hΔ hS hD => ?_⟩
  set S := fun i => numE 1 (lineC w₁ w₃ x y (loopLine σ j i)) with hSdef
  set D := denC w₁ w₃ x y with hDdef
  set d := √Δ with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hΔ
  have hdd : Δ = d ^ 2 := (Real.sq_sqrt hΔ.le).symm
  set b : Fin 5 → ℝ := fun i => c * (d * (√(bary x y (loopLine σ j i)))⁻¹) with hb
  have hb1 (i : Fin 5) : d ≤ b i := by
    have h1 : (1 : ℝ) ≤ (√(bary x y (loopLine σ j i)))⁻¹ :=
      (one_le_inv₀ (Real.sqrt_pos.2 (bary_pos hx hy hz _))).2
        (Real.sqrt_le_one.2 (bary_le_one hx hy hz _))
    have h2 : d ≤ d * (√(bary x y (loopLine σ j i)))⁻¹ := le_mul_of_one_le_right hd0.le h1
    exact h2.trans (le_mul_of_one_le_left (hd0.le.trans h2) hc)
  have hSb (i : Fin 5) : ‖S i‖ ≤ b i := hS _
  set P := ∏ i, b i with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => hd0.le.trans (hb1 i)
  have n0 : ‖loopNum₀ H S‖ ≤ h * P := word_le H S hSb
  have n2 : ‖loopNum₂ H S‖ ≤ 100 * (h * (P * (gammaSum / d) ^ 2)) := num_two_le H S hd0 hSb hb1
  have n4 : ‖loopNum₄ H S‖ ≤ 10000 * (h * (P * (gammaSum / d) ^ 4)) := num_four_le H S hd0 hSb hb1
  have hDn : 0 < ‖D‖ := (by positivity : 0 < Δ / 8).trans_le hD
  have hinv : ‖D‖⁻¹ ≤ 8 * (d ^ 2)⁻¹ := by
    rw [← hdd]
    refine (inv_anti₀ (by positivity) hD).trans_eq ?_
    rw [inv_div, div_eq_mul_inv]
  have hinv0 : 0 ≤ ‖D‖⁻¹ := inv_nonneg.2 hDn.le
  have t0 : ‖2 * loopNum₀ H S / D ^ 3‖ ≤ 1024 * (h * P * (d⁻¹) ^ 6) := by
    rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv, ← inv_pow, RCLike.norm_ofNat]
    calc 2 * ‖loopNum₀ H S‖ * ‖D‖⁻¹ ^ 3 ≤ 2 * (h * P) * (8 * (d ^ 2)⁻¹) ^ 3 := by gcongr
      _ = _ := by rw [← inv_pow]; ring
  have t2 : ‖loopNum₂ H S / (2 * D ^ 2)‖ ≤ 3200 * gammaSum ^ 2 * (h * P * (d⁻¹) ^ 6) := by
    rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv, mul_inv, ← inv_pow, RCLike.norm_ofNat]
    calc ‖loopNum₂ H S‖ * (2⁻¹ * ‖D‖⁻¹ ^ 2) ≤
        100 * (h * (P * (gammaSum / d) ^ 2)) * (2⁻¹ * (8 * (d ^ 2)⁻¹) ^ 2) := by gcongr
      _ = _ := by rw [← inv_pow, div_eq_mul_inv]; ring
  have t4 : ‖loopNum₄ H S / (4 * D)‖ ≤ 20000 * gammaSum ^ 4 * (h * P * (d⁻¹) ^ 6) := by
    rw [norm_div, norm_mul, div_eq_mul_inv, mul_inv, RCLike.norm_ofNat]
    calc ‖loopNum₄ H S‖ * (4⁻¹ * ‖D‖⁻¹) ≤
        10000 * (h * (P * (gammaSum / d) ^ 4)) * (4⁻¹ * (8 * (d ^ 2)⁻¹)) := by gcongr
      _ = _ := by rw [← inv_pow, div_eq_mul_inv]; ring
  have hW0 := loopWeight_nonneg σ j hx hy hz
  have hW : loopWeight σ j x y * P ≤ c ^ 5 * d ^ 5 * ∏ q, (√(bary x y q))⁻¹ := by
    have e : P = c ^ 5 * d ^ 5 * ∏ i, (√(bary x y (loopLine σ j i)))⁻¹ := by
      simp only [hP, hb, Fin.prod_univ_five]
      ring
    rw [e]
    calc _ = c ^ 5 * d ^ 5 *
          (loopWeight σ j x y * ∏ i, (√(bary x y (loopLine σ j i)))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weight_le σ j hx hy hz) (by positivity)
  set K := 1024 + 3200 * gammaSum ^ 2 + 20000 * gammaSum ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hsum : ‖2 * loopNum₀ H S / D ^ 3 + loopNum₂ H S / (2 * D ^ 2) + loopNum₄ H S / (4 * D)‖ ≤
      K * (h * P * (d⁻¹) ^ 6) := by
    refine (norm_add₃_le.trans (add_le_add (add_le_add t0 t2) t4)).trans_eq ?_
    rw [hK]
    ring
  change ‖(loopWeight σ j x y : ℂ) *
    (2 * loopNum₀ H S / D ^ 3 + loopNum₂ H S / (2 * D ^ 2) + loopNum₄ H S / (4 * D))‖ ≤ _
  rw [norm_mul, norm_real, Real.norm_of_nonneg hW0]
  calc _ ≤ loopWeight σ j x y * (K * (h * P * (d⁻¹) ^ 6)) := mul_le_mul_of_nonneg_left hsum hW0
    _ = K * h * (d⁻¹) ^ 6 * (loopWeight σ j x y * P) := by ring
    _ ≤ K * h * (d⁻¹) ^ 6 * (c ^ 5 * d ^ 5 * ∏ q, (√(bary x y q))⁻¹) :=
        mul_le_mul_of_nonneg_left hW (by positivity)
    _ = h * c ^ 5 * K * (∏ q, (√(bary x y q))⁻¹) * d⁻¹ * (d * d⁻¹) ^ 5 := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd0.ne', one_pow, mul_one]

end QED.FourLoop.OpenPhoton

end
