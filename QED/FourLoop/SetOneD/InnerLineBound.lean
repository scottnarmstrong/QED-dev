/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerLineSlope
import QED.FourLoop.SetOneD.ElectronMeasure
import QED.FourLoop.SetOneD.TraceMassFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loops with at most one photon are integrable over the parameters of their lines

For fixed parameters of the photon and a fixed momentum, a product of `p` scalar products in a word
with `m` lines gives at most a constant times `(1 + 1 / T) ^ p * exp (-T / 2)`, where `T` is the sum
of the parameters of the lines. This is integrable for `p < m`.

`loopPart_weighted`: `loopPart` is integrable over the parameters of the lines, also with a weight
that grows like the power `a` of their sum, if the products have less than `m + a` factors, and at
most three.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Products of scalar products -/

section Pairs

variable {c : Fin 9 → Fin 9 → ℝ} {m : Fin 9 → ℝ}

private theorem abs_add' {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x + y| ≤ a + b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private theorem abs_mul' {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem abs_four : |(4 : ℝ)| ≤ 4 := by norm_num

theorem pairCoeff_unit (hc : ∀ i k, |c i k| ≤ 1) (hm : ∀ i, |m i| ≤ 1)
    (P : List (Fin 9 × Fin 9)) (k : Fin 4) : |pairCoeff c m P k| ≤ 1000 := by
  match P with
  | [] => fin_cases k <;> simp [pairCoeff]
  | [p] =>
    fin_cases k <;> simp only [pairCoeff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero, Nat.ofNat_nonneg] <;>
      (apply le_trans
       · repeat' first | exact hc _ _ | exact hm _ | exact abs_four | apply abs_mul'
       · norm_num)
  | [p, q] =>
    fin_cases k <;> simp only [pairCoeff, linkFree, linkMean, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero,
      Nat.ofNat_nonneg] <;>
      (apply le_trans
       · repeat'
           first | exact hc _ _ | exact hm _ | exact abs_four | apply abs_add' | apply abs_mul'
       · norm_num)
  | [p, q, r] =>
    fin_cases k <;> simp only [pairCoeff, linkFree, linkMean, circle, chain, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      (apply le_trans
       · repeat'
           first | exact hc _ _ | exact hm _ | exact abs_four | apply abs_add' | apply abs_mul'
       · norm_num)
  | _ :: _ :: _ :: _ :: _ => simp [pairCoeff]

theorem pairCoeff_scale (C : ℝ) (P : List (Fin 9 × Fin 9)) (k : Fin 4) :
    pairCoeff (fun i j => C * c i j) m P k * C ^ (k : ℕ) = C ^ P.length * pairCoeff c m P k := by
  match P with
  | [] => fin_cases k <;> simp [pairCoeff]
  | [p] => fin_cases k <;> simp [pairCoeff] <;> ring
  | [p, q] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean] <;> ring
  | [p, q, r] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean, circle, chain] <;> ring
  | _ :: _ :: _ :: _ :: _ => simp [pairCoeff]

/-- **The coefficients of the mean of a product** by the length of the product, with a bound `C` of
the covariances. -/
theorem pairCoeff_bound {C : ℝ} (hC : 0 < C) (hc : ∀ i k, |c i k| ≤ C) (hm : ∀ i, |m i| ≤ 1)
    (P : List (Fin 9 × Fin 9)) (k : Fin 4) :
    |pairCoeff c m P k| * C ^ (k : ℕ) ≤ 1000 * C ^ P.length := by
  have h := pairCoeff_scale (c := fun i j => C⁻¹ * c i j) (m := m) C P k
  have e : (fun i j => C * (C⁻¹ * c i j)) = c := by
    funext i j
    field_simp
  rw [e] at h
  rw [← abs_of_pos (pow_pos hC (k : ℕ)), ← abs_mul, h, abs_mul, abs_of_pos (pow_pos hC _),
    mul_comm]
  refine mul_le_mul_of_nonneg_right (pairCoeff_unit (fun i j => ?_) hm P k) (by positivity)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hC), inv_mul_le_iff₀ hC, mul_one]
  exact hc i j

end Pairs

/-- `expRest` by the absolute values of the coefficients. -/
theorem expRest_abs {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (q : Fin 4 → ℝ) : |expRest r q s| ≤
    s ^ 2 * (r ^ 2 * |q 0|) + s ^ 2 * (r * |q 1|) + s ^ 2 * |q 2| + s ^ 3 * |q 3| := by
  have hy : 0 ≤ s * r := mul_nonneg hs hr
  set E := Real.exp (-(s * r)) with hE
  have e0 : 0 < E := Real.exp_pos _
  have e1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e2 : 1 - s * r ≤ E := by linarith [Real.add_one_le_exp (-(s * r))]
  have e3 : E - 1 + s * r ≤ (s * r) ^ 2 := by
    have h : (1 + s * r) * E ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s * r)) e0.le
      rwa [hE, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm (s * r)] at h
    nlinarith [mul_nonneg hy (by linarith : 0 ≤ E - (1 - s * r))]
  have a0 : |(E - 1 + s * r) * q 0| ≤ s ^ 2 * (r ^ 2 * |q 0|) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ E - 1 + s * r)]
    calc _ ≤ (s * r) ^ 2 * |q 0| := by gcongr
      _ = _ := by ring
  have a1 : |s * (E - 1) * q 1| ≤ s ^ 2 * (r * |q 1|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonpos (by linarith : E - 1 ≤ 0)]
    calc _ ≤ s * (s * r) * |q 1| := by gcongr; linarith
      _ = _ := by ring
  have a2 : |E * (s ^ 2 * q 2 + s ^ 3 * q 3)| ≤ s ^ 2 * |q 2| + s ^ 3 * |q 3| := by
    rw [abs_mul, abs_of_pos e0]
    refine (mul_le_of_le_one_left (abs_nonneg _) e1).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hs 2), abs_of_nonneg (pow_nonneg hs 3)]
  rw [expRest]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) a2).trans ?_)
  linarith

/-! ### The rational functions -/

namespace Two

variable {τ T X E Y a b ε : ℝ}

theorem det_ge (hX : 0 ≤ X) (hXT : X ≤ T) : τ * T ≤ det τ T X := by
  rw [det]
  nlinarith [mul_nonneg hX (sub_nonneg.mpr hXT)]

theorem cov_abs (hτ : 0 < τ) (hT : 0 < T) (hX : 0 ≤ X) (hXT : X ≤ T) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) : |cov τ T X a b| ≤ (1 + τ⁻¹) * (1 + T⁻¹) := by
  have hd := det_ge (τ := τ) hX hXT
  have h0 : 0 < τ * T := mul_pos hτ hT
  have hn : |τ + X - X * (a + b) + T * (a * b)| ≤ τ + T := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rw [abs_le] <;> constructor <;>
      linarith
  rw [cov, abs_div, abs_of_pos (by linarith : 0 < 2 * det τ T X)]
  calc _ ≤ (τ + T) / (τ * T) := by
        refine div_le_div₀ (by linarith) hn h0 (by linarith)
    _ = T⁻¹ + τ⁻¹ := by field_simp
    _ ≤ _ := by
      have h1 : 0 < T⁻¹ := inv_pos.mpr hT
      have h2 : 0 < τ⁻¹ := inv_pos.mpr hτ
      nlinarith [mul_pos h1 h2]

/-- The means are between minus one and one. -/
theorem mean_abs (hτ : 0 < τ) (hT : 0 < T) (hX : 0 ≤ X) (hXT : X ≤ T) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hYE : Y ≤ E) (hEY : E - Y ≤ T - X) (ha : a = 0 ∨ a = 1) (hε : ε = 0 ∨ ε = 1) :
    |mean τ T X E Y a ε| ≤ 1 := by
  have hd := det_ge (τ := τ) hX hXT
  have hd0 : 0 < det τ T X := (mul_pos hτ hT).trans_le hd
  have h : 0 ≤ ((τ + X) * E - X * Y + a * (T * Y - X * E)) / det τ T X ∧
      ((τ + X) * E - X * Y + a * (T * Y - X * E)) / det τ T X ≤ 1 := by
    rw [div_le_one hd0]
    have hE : 0 ≤ E := hY.trans hYE
    have hET : E ≤ T := by linarith
    have k1 : 0 ≤ X * (E - Y) := mul_nonneg hX (by linarith)
    have k2 : 0 ≤ (T - X) * Y := mul_nonneg (by linarith) hY
    have k3 : 0 ≤ τ * E := by positivity
    have k4 : τ * E ≤ τ * T := by gcongr
    have k5 : X * (E - Y) ≤ X * (T - X) := by gcongr
    have k6 : (T - X) * Y ≤ (T - X) * X := mul_le_mul_of_nonneg_left hYX (by linarith)
    constructor
    · refine div_nonneg ?_ hd0.le
      rcases ha with rfl | rfl <;> nlinarith
    · rw [det]
      rcases ha with rfl | rfl <;> nlinarith
  rw [mean, abs_le]
  rcases hε with rfl | rfl <;> constructor <;> linarith [h.1, h.2]

theorem rate_bounds (hτ : 0 < τ) (hT : 0 < T) (hX : 0 ≤ X) (hXT : X ≤ T) (hY : 0 ≤ Y)
    (hYX : Y ≤ X) (hYE : Y ≤ E) (hEY : E - Y ≤ T - X) :
    0 ≤ rate τ T X E Y ∧ rate τ T X E Y ≤ T := by
  have hd := det_ge (τ := τ) hX hXT
  have hd0 : 0 < det τ T X := (mul_pos hτ hT).trans_le hd
  have hE : 0 ≤ E := hY.trans hYE
  have hET : E ≤ T := by linarith
  have e : (τ + X) * E ^ 2 - 2 * X * E * Y + T * Y ^ 2 =
      τ * E ^ 2 + X * (E - Y) ^ 2 + (T - X) * Y ^ 2 := by ring
  have h0 : 0 ≤ (T - X) * Y ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  constructor
  · rw [rate, sub_nonneg, div_le_iff₀ hd0, e, det]
    have k1 : 0 ≤ τ * E * (T - E) := mul_nonneg (by positivity) (by linarith)
    have k2 : 0 ≤ X * (E - Y) * (T - X - (E - Y)) :=
      mul_nonneg (mul_nonneg hX (by linarith)) (by linarith)
    have k3 : 0 ≤ (T - X) * Y * (X - Y) :=
      mul_nonneg (mul_nonneg (by linarith) hY) (by linarith)
    nlinarith
  · rw [rate, e]
    have : 0 ≤ (τ * E ^ 2 + X * (E - Y) ^ 2 + (T - X) * Y ^ 2) / det τ T X := by positivity
    linarith

end Two

/-! ### The bound of a loop -/

section Loop

variable {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) {α : Fin m → ℝ} (hm : m ≤ 6)

theorem lineSum_mono (hα : ∀ i, 0 ≤ α i) {g g' : Fin 9 → ℝ} (h : ∀ i, g i ≤ g' i) :
    lineSum α hm g ≤ lineSum α hm g' :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hα i)

theorem lineSum_add (g g' : Fin 9 → ℝ) :
    lineSum α hm g + lineSum α hm g' = lineSum α hm fun i => g i + g' i := by
  simp only [lineSum, mul_add, Finset.sum_add_distrib]

/-- The inequalities between the four sums. -/
theorem sums_le (hα : ∀ i, 0 ≤ α i) : 0 ≤ sumX l α hm ∧ sumX l α hm ≤ sumT α hm ∧
    0 ≤ sumY l α hm ∧ sumY l α hm ≤ sumX l α hm ∧ sumY l α hm ≤ sumE l α hm ∧
      sumE l α hm - sumY l α hm ≤ sumT α hm - sumX l α hm := by
  have h0 : lineSum α hm (fun _ => (0 : ℝ)) = 0 := by simp [lineSum]
  have k (i : Fin 9) := And.intro (inside_cases l i) (outer_cases l i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0]
    exact lineSum_mono hm hα fun i => by rcases k i with ⟨h | h, -⟩ <;> rw [h]; norm_num
  · exact lineSum_mono hm hα fun i => by rcases k i with ⟨h | h, -⟩ <;> rw [h]; norm_num
  · rw [← h0]
    exact lineSum_mono hm hα fun i => by
      rcases k i with ⟨h | h, h' | h'⟩ <;> rw [h, h'] <;> norm_num
  · exact lineSum_mono hm hα fun i => by
      rcases k i with ⟨h | h, h' | h'⟩ <;> rw [h, h'] <;> norm_num
  · exact lineSum_mono hm hα fun i => by
      rcases k i with ⟨h | h, h' | h'⟩ <;> rw [h, h'] <;> norm_num
  · have h : sumE l α hm + sumX l α hm ≤ sumT α hm + sumY l α hm := by
      rw [lineSum_add, lineSum_add]
      exact lineSum_mono hm hα fun i => by
        rcases k i with ⟨h | h, h' | h'⟩ <;> rw [h, h'] <;> norm_num
    linarith

theorem sumT_pos (h0 : 0 < m) (hα : ∀ i, 0 < α i) : 0 < sumT α hm := by
  simp only [sumT, lineSum, mul_one]
  exact Finset.sum_pos (fun i _ => hα i) ⟨⟨0, h0⟩, Finset.mem_univ _⟩

/-- The sum of the absolute values of the coefficients of a table. -/
def tableSize (T : Pairs) : ℝ := (T.map fun r => |(r.1 : ℝ)| * 1000).sum

theorem tableSize_nonneg (T : Pairs) : 0 ≤ tableSize T :=
  List.sum_nonneg fun x hx => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    positivity

theorem tableR_bound (h0 : 0 < m) (hα : ∀ i, 0 < α i) (hτ : 0 < lightParam t) {T : Pairs} {p : ℕ}
    (hT : ∀ r ∈ T, r.2.length ≤ p) (k : Fin 4) :
    |tableR l t α hm T k| * ((1 + (lightParam t)⁻¹) * (1 + (sumT α hm)⁻¹)) ^ (k : ℕ) ≤
      tableSize T * ((1 + (lightParam t)⁻¹) * (1 + (sumT α hm)⁻¹)) ^ p := by
  have hS := sumT_pos hm h0 hα
  obtain ⟨x0, x1, y0, y1, y2, y3⟩ := sums_le l hm fun i => (hα i).le
  have i1 : 0 < (lightParam t)⁻¹ := inv_pos.mpr hτ
  have i2 : 0 < (sumT α hm)⁻¹ := inv_pos.mpr hS
  have hC1 : 1 ≤ (1 + (lightParam t)⁻¹) * (1 + (sumT α hm)⁻¹) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hc (i k : Fin 9) := Two.cov_abs hτ hS x0 x1 (inside_cases l i) (inside_cases l k)
  have hm' (i : Fin 9) :=
    Two.mean_abs hτ hS x0 x1 y0 y1 y2 y3 (inside_cases l i) (outer_cases l i)
  generalize (1 + (lightParam t)⁻¹) * (1 + (sumT α hm)⁻¹) = C at hC1 hc ⊢
  have hC : 0 < C := by linarith
  unfold tableR tableSize
  induction T with
  | nil => simp
  | cons r T ih =>
    have h1 := pairCoeff_bound (c := covR l t α hm) (m := meanR l t α hm) hC hc hm' r.2 k
    have h2 := ih fun q hq => hT q (List.mem_cons_of_mem _ hq)
    have h3 : C ^ r.2.length ≤ C ^ p := pow_le_pow_right₀ hC1 (hT r List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons]
    have hk : 0 < C ^ (k : ℕ) := pow_pos hC _
    calc _ ≤ (|(r.1 : ℝ)| * |pairCoeff (covR l t α hm) (meanR l t α hm) r.2 k| +
          |(T.map fun r => (r.1 : ℝ) *
            pairCoeff (covR l t α hm) (meanR l t α hm) r.2 k).sum|) * C ^ (k : ℕ) := by
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hk.le
          rw [abs_mul]
      _ = |(r.1 : ℝ)| * (|pairCoeff (covR l t α hm) (meanR l t α hm) r.2 k| * C ^ (k : ℕ)) +
          |(T.map fun r => (r.1 : ℝ) *
            pairCoeff (covR l t α hm) (meanR l t α hm) r.2 k).sum| * C ^ (k : ℕ) := by ring
      _ ≤ |(r.1 : ℝ)| * (1000 * C ^ p) + (T.map fun r => |(r.1 : ℝ)| * 1000).sum * C ^ p := by
          refine add_le_add (mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg _)) h2
          gcongr
      _ = _ := by ring

/-- The constant of the bound of a loop. -/
def loopConst (T : Pairs) (p : ℕ) (s : ℝ) : ℝ :=
  (lightParam t)⁻¹ ^ 2 * tableSize T * (1 + (lightParam t)⁻¹) ^ p * (3 * s ^ 2 + s ^ 3)

/-- **The bound of a loop with at most one photon** by the sum of the parameters of its lines. -/
theorem loopPart_bound (hn : n ≤ 1) (h0 : 0 < m) (hα : ∀ i, 0 < α i) (hτ : 0 < lightParam t)
    {T : Pairs} {p : ℕ} (hS : Short 3 T) (hT : ∀ r ∈ T, r.2.length ≤ p) {s : ℝ} (hs : 0 < s) :
    |loopPart l T t s α| ≤ loopConst t T p s * ((1 + (sumT α hm)⁻¹) ^ p *
      Real.exp (-sumT α hm)) := by
  have hT0 := sumT_pos hm h0 hα
  obtain ⟨x0, x1, y0, y1, y2, y3⟩ := sums_le l hm fun i => (hα i).le
  obtain ⟨r0, r1⟩ := Two.rate_bounds hτ hT0 x0 x1 y0 y1 y2 y3
  have hd := Two.det_ge (τ := lightParam t) x0 x1
  have i1 : 0 < (lightParam t)⁻¹ := inv_pos.mpr hτ
  have i2 : 0 < (sumT α hm)⁻¹ := inv_pos.mpr hT0
  have hB := tableR_bound l t hm h0 hα hτ hT
  have hD := tableSize_nonneg T
  rw [loopPart_two l t α hm hn hS, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hq (k : Fin 4) : |(detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T k| ≤
      ((lightParam t)⁻¹ * (sumT α hm)⁻¹) ^ 2 * |tableR l t α hm T k| := by
    have hp : 0 < detR l t α hm := (mul_pos hτ hT0).trans_le hd
    rw [abs_mul, abs_of_nonneg (by positivity), ← mul_inv]
    gcongr
  have h := expRest_abs r0 hs.le fun k => (detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T k
  set S := sumT α hm with hSdef
  set R := Two.rate (lightParam t) S (sumX l α hm) (sumE l α hm) (sumY l α hm)
  set τ := lightParam t
  have hC1 : 1 ≤ (1 + τ⁻¹) * (1 + S⁻¹) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hCT : S⁻¹ ≤ (1 + τ⁻¹) * (1 + S⁻¹) := by nlinarith [mul_pos i1 i2]
  set C := (1 + τ⁻¹) * (1 + S⁻¹) with hC
  set M := tableSize T * C ^ p
  have hC0 : 0 < C := by linarith
  have hM : 0 ≤ M := by positivity
  have b0 : |tableR l t α hm T 0| ≤ M := by simpa using hB 0
  have b1 : |tableR l t α hm T 1| * S⁻¹ ≤ M :=
    (mul_le_mul_of_nonneg_left hCT (abs_nonneg _)).trans (by simpa using hB 1)
  have b2 : |tableR l t α hm T 2| * S⁻¹ ^ 2 ≤ M :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i2.le hCT 2) (abs_nonneg _)).trans
      (by simpa using hB 2)
  have b3 : |tableR l t α hm T 3| * S⁻¹ ^ 2 ≤ M := by
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ i2.le hCT 2).trans
      (pow_le_pow_right₀ hC1 (by norm_num : 2 ≤ 3))) (abs_nonneg _)).trans ?_
    simpa using hB 3
  have hSS : S * S⁻¹ = 1 := mul_inv_cancel₀ hT0.ne'
  have q0 := hq 0
  have q1 := hq 1
  have q2 := hq 2
  have q3 := hq 3
  have t0 : R ^ 2 * |(detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T 0| ≤ τ⁻¹ ^ 2 * M := by
    calc _ ≤ S ^ 2 * ((τ⁻¹ * S⁻¹) ^ 2 * |tableR l t α hm T 0|) := by gcongr
      _ = τ⁻¹ ^ 2 * |tableR l t α hm T 0| * (S * S⁻¹) ^ 2 := by ring
      _ ≤ _ := by rw [hSS, one_pow, mul_one]; gcongr
  have t1 : R * |(detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T 1| ≤ τ⁻¹ ^ 2 * M := by
    calc _ ≤ S * ((τ⁻¹ * S⁻¹) ^ 2 * |tableR l t α hm T 1|) := by gcongr
      _ = τ⁻¹ ^ 2 * (|tableR l t α hm T 1| * S⁻¹) * (S * S⁻¹) := by ring
      _ ≤ _ := by rw [hSS, mul_one]; gcongr
  have t2 : |(detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T 2| ≤ τ⁻¹ ^ 2 * M := by
    calc _ ≤ (τ⁻¹ * S⁻¹) ^ 2 * |tableR l t α hm T 2| := q2
      _ = τ⁻¹ ^ 2 * (|tableR l t α hm T 2| * S⁻¹ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have t3 : |(detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T 3| ≤ τ⁻¹ ^ 2 * M := by
    calc _ ≤ (τ⁻¹ * S⁻¹) ^ 2 * |tableR l t α hm T 3| := q3
      _ = τ⁻¹ ^ 2 * (|tableR l t α hm T 3| * S⁻¹ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hf : |expRest R (fun k => (detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T k) s| ≤
      (3 * s ^ 2 + s ^ 3) * (τ⁻¹ ^ 2 * M) := by
    refine h.trans ?_
    calc _ ≤ s ^ 2 * (τ⁻¹ ^ 2 * M) + s ^ 2 * (τ⁻¹ ^ 2 * M) + s ^ 2 * (τ⁻¹ ^ 2 * M) +
          s ^ 3 * (τ⁻¹ ^ 2 * M) := by gcongr
      _ = _ := by ring
  calc _ ≤ Real.exp (-S) * ((3 * s ^ 2 + s ^ 3) * (τ⁻¹ ^ 2 * M)) :=
        mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
    _ = _ := by
      rw [loopConst]
      simp only [M, hC, mul_pow]
      ring

theorem lineSum_measurable (g : Fin 9 → ℝ) :
    Measurable fun α : Fin m → ℝ => lineSum α hm g := by
  unfold lineSum
  fun_prop

theorem loopPart_measurable (hn : n ≤ 1) {T : Pairs} (hT : Short 3 T) (hm : m ≤ 6) (s : ℝ) :
    Measurable (loopPart (m := m) l T t s) := by
  have h1 := lineSum_measurable (m := m) hm fun _ => 1
  have h2 := lineSum_measurable (m := m) hm (inside l)
  have h3 := lineSum_measurable (m := m) hm (outer l)
  have h4 := lineSum_measurable (m := m) hm fun i => outer l i * inside l i
  have hd : Measurable fun α : Fin m → ℝ => detR l t α hm := by
    simp only [detR, Two.det]
    fun_prop
  have hR : Measurable fun α : Fin m → ℝ => Two.rate (lightParam t) (sumT α hm)
      (sumX l α hm) (sumE l α hm) (sumY l α hm) := by
    simp only [Two.rate, Two.det]
    fun_prop
  have hc (i k : Fin 9) : Measurable fun α : Fin m → ℝ => covR l t α hm i k := by
    simp only [covR, Two.cov, Two.det]
    fun_prop
  have hm' (i : Fin 9) : Measurable fun α : Fin m → ℝ => meanR l t α hm i := by
    simp only [meanR, Two.mean, Two.det]
    fun_prop
  have ht (k : Fin 4) : Measurable fun α : Fin m → ℝ => tableR l t α hm T k := by
    unfold tableR
    clear hT
    induction T with
    | nil => simp
    | cons r T ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((pairCoeff_measurable hc hm' r.2 k).const_mul _).add ih
  rw [show loopPart (m := m) l T t s = fun α => _ from
    funext fun α => loopPart_two l t α hm hn hT s]
  simp only [expRest]
  have e0 := ht 0
  have e1 := ht 1
  have e2 := ht 2
  have e3 := ht 3
  fun_prop

/-! ### Integrability -/

/-- A polynomial in the sum of the parameters is at most a constant times the exponential. -/
theorem poly_exp (a : ℕ) {x : ℝ} (hx : 0 ≤ x) : (1 + x) ^ a * Real.exp (-x) ≤
    2 ^ a * a.factorial * Real.exp (1 / 2) * Real.exp (-(x / 2)) := by
  have h := Real.pow_div_factorial_le_exp ((1 + x) / 2) (by linarith) a
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
  calc _ ≤ Real.exp ((1 + x) / 2) * a.factorial * 2 ^ a * Real.exp (-x) := by gcongr
    _ = 2 ^ a * a.factorial * (Real.exp ((1 + x) / 2) * Real.exp (-x)) := by ring
    _ = 2 ^ a * a.factorial * (Real.exp (1 / 2) * Real.exp (-(x / 2))) := by
        rw [← Real.exp_add, ← Real.exp_add, show (1 + x) / 2 + -x = 1 / 2 + -(x / 2) by ring]
    _ = _ := by ring

/-- **A loop with at most one photon is integrable over the parameters of its lines**, also with a
weight that is at most the power `a` of their sum. The products in the table have at most three
factors and less than `m + a`, and only electron lines. -/
theorem loopPart_weighted (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6) (ht : ∀ i, 0 < t i) {T : Pairs}
    (hS : Short 3 T) {a : ℕ} (hT : ∀ r ∈ T, r.2.length < m + a) {w : (Fin m → ℝ) → ℝ}
    (hw : Measurable w) (hwa : ∀ α ∈ posT m, |w α| ≤ (∑ i, α i) ^ a) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun α => w α * loopPart l T t s α) (posT m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hτ := lightParam_pos t ht
  refine Integrable.mono' ((total_majorant r).const_mul (loopConst t T (r + 1 + a) s *
      (2 ^ a * a.factorial * Real.exp (1 / 2))))
    (hw.mul (loopPart_measurable l t hn hS hm s)).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_posT _)).mpr (.of_forall fun α hα => ?_))
  have hα' : ∀ i, 0 < α i := hα
  have h0 : 0 < total α := total_pos hα
  have e1 : sumT α hm = total α := by simp only [sumT, lineSum, mul_one, total]
  have hb := loopPart_bound l t hm hn (by omega) hα' hτ hS (p := r + 1 + a)
    (fun q hq => by have := hT q hq; omega) hs
  have hw' : |w α| ≤ total α ^ a := hwa α hα
  rw [e1] at hb
  have hK : 0 ≤ loopConst t T (r + 1 + a) s := by
    have := tableSize_nonneg T
    unfold loopConst
    positivity
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ total α ^ a * (loopConst t T (r + 1 + a) s * ((1 + (total α)⁻¹) ^ (r + 1 + a) *
        Real.exp (-total α))) := by gcongr
    _ = loopConst t T (r + 1 + a) s * (1 + (total α)⁻¹) ^ (r + 1) *
        ((total α * (1 + (total α)⁻¹)) ^ a * Real.exp (-total α)) := by
          rw [pow_add, mul_pow]
          ring
    _ = loopConst t T (r + 1 + a) s * (1 + (total α)⁻¹) ^ (r + 1) *
        ((1 + total α) ^ a * Real.exp (-total α)) := by
          rw [mul_add, mul_one, mul_inv_cancel₀ h0.ne', add_comm (total α)]
    _ ≤ loopConst t T (r + 1 + a) s * (1 + (total α)⁻¹) ^ (r + 1) *
        (2 ^ a * a.factorial * Real.exp (1 / 2) * Real.exp (-(total α / 2))) := by
          exact mul_le_mul_of_nonneg_left (poly_exp a h0.le) (by positivity)
    _ = _ := by ring

/-- **A loop with at most one photon is integrable**: products of less than `m` factors, and at most
three. -/
theorem loopPart_integrable (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6) (ht : ∀ i, 0 < t i) {T : Pairs}
    (hS : Short 3 T) (hT : ∀ r ∈ T, r.2.length < m) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (loopPart l T t s) (posT m) := by
  have h := loopPart_weighted l t hn h2 hm ht hS (a := 0) hT (w := fun _ => 1) measurable_const
    (fun α _ => by simp) hs
  simpa using h

end Loop

end

end QED.FourLoop.QuenchedLoop.Electron
end
