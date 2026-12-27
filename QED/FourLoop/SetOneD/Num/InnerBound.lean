/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerFubini
public import QED.FourLoop.SetOneD.InnerLineDeriv
public import QED.FourLoop.SetOneD.Num.InnerSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds of a loop with at most one photon in the dimension `d`

This is `QED.FourLoop.SetOneD.InnerLineBound` for `0 < d ≤ 4`. The power `-d / 2` of the determinant
is bounded by its power for `d = 4` and a constant (`power_bound`), so that the conditions on the
tables are the same as for `d = 4`.

* `loopPart_weighted`: `loopPart` is integrable over the parameters of the lines, also with a weight
  that grows like a power of their sum;
* `Low N m T`: the products of the table `T` have at most `N` factors, less than `m`, and only the
  first `m` lines;
* `loopPart_lineDeriv`: for `Low 2 m T` the derivative in the parameter of the line `j` is the loop
  with the table `cutTable j T`, in the sense of `LineDeriv`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Products of scalar products -/

section Pairs

variable {d : ℝ} {c : Fin 9 → Fin 9 → ℝ} {m : Fin 9 → ℝ}

private theorem abs_add' {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x + y| ≤ a + b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private theorem abs_mul' {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem pairCoeff_unit (hd : |d| ≤ 4) (hc : ∀ i k, |c i k| ≤ 1) (hm : ∀ i, |m i| ≤ 1)
    (P : List (Fin 9 × Fin 9)) (k : Fin 4) : |pairCoeff d c m P k| ≤ 1000 := by
  match P with
  | [] => fin_cases k <;> simp [pairCoeff]
  | [p] =>
    fin_cases k <;> simp only [pairCoeff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero, Nat.ofNat_nonneg] <;>
      (apply le_trans
       · repeat' first | exact hc _ _ | exact hm _ | exact hd | apply abs_mul'
       · norm_num)
  | [p, q] =>
    fin_cases k <;> simp only [pairCoeff, linkFree, linkMean, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero,
      Nat.ofNat_nonneg] <;>
      (apply le_trans
       · repeat'
           first | exact hc _ _ | exact hm _ | exact hd | apply abs_add' | apply abs_mul'
       · norm_num)
  | [p, q, r] =>
    fin_cases k <;> simp only [pairCoeff, linkFree, linkMean, circle, chain, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      (apply le_trans
       · repeat'
           first | exact hc _ _ | exact hm _ | exact hd | apply abs_add' | apply abs_mul'
       · norm_num)
  | _ :: _ :: _ :: _ :: _ => simp [pairCoeff]

theorem pairCoeff_scale (d C : ℝ) (P : List (Fin 9 × Fin 9)) (k : Fin 4) :
    pairCoeff d (fun i j => C * c i j) m P k * C ^ (k : ℕ) = C ^ P.length * pairCoeff d c m P k :=
        by
  match P with
  | [] => fin_cases k <;> simp [pairCoeff]
  | [p] => fin_cases k <;> simp [pairCoeff] <;> ring
  | [p, q] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean] <;> ring
  | [p, q, r] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean, circle, chain] <;> ring
  | _ :: _ :: _ :: _ :: _ => simp [pairCoeff]

/-- **The coefficients of the mean of a product** by the length of the product, with a bound `C` of
the covariances. -/
theorem pairCoeff_bound {C : ℝ} (hd : |d| ≤ 4) (hC : 0 < C) (hc : ∀ i k, |c i k| ≤ C)
    (hm : ∀ i, |m i| ≤ 1)
    (P : List (Fin 9 × Fin 9)) (k : Fin 4) :
    |pairCoeff d c m P k| * C ^ (k : ℕ) ≤ 1000 * C ^ P.length := by
  have h := pairCoeff_scale (c := fun i j => C⁻¹ * c i j) (m := m) d C P k
  have e : (fun i j => C * (C⁻¹ * c i j)) = c := by
    funext i j
    field_simp
  rw [e] at h
  rw [← abs_of_pos (pow_pos hC (k : ℕ)), ← abs_mul, h, abs_mul, abs_of_pos (pow_pos hC _),
    mul_comm]
  refine mul_le_mul_of_nonneg_right (pairCoeff_unit hd (fun i j => ?_) hm P k) (by positivity)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hC), inv_mul_le_iff₀ hC, mul_one]
  exact hc i j

end Pairs

theorem pairCoeff_measurable (d : ℝ) {A : Type*} [MeasurableSpace A] {c : A → Fin 9 → Fin 9 → ℝ}
    {m : A → Fin 9 → ℝ} (hc : ∀ i j, Measurable fun a => c a i j)
    (hm : ∀ i, Measurable fun a => m a i) (P : List (Fin 9 × Fin 9)) (k : Fin 4) :
    Measurable fun a => pairCoeff d (c a) (m a) P k := by
  match P with
  | [] => fin_cases k <;> simp [pairCoeff]
  | [p] => fin_cases k <;> simp [pairCoeff] <;> fun_prop
  | [p, q] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean] <;> fun_prop
  | [p, q, s] => fin_cases k <;> simp [pairCoeff, linkFree, linkMean, circle, chain] <;> fun_prop
  | _ :: _ :: _ :: _ :: _ => simp [pairCoeff]

/-! ### The bound of a loop -/

section Loop

variable {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) {α : Fin m → ℝ} (hm : m ≤ 6)

/-- The sum of the absolute values of the coefficients of a table. -/
def tableSize (d : ℝ) (T : Pairs) : ℝ := (T.map fun r => |polyAt r.1 d| * 1000).sum

theorem tableSize_nonneg (d : ℝ) (T : Pairs) : 0 ≤ tableSize d T :=
  List.sum_nonneg fun x hx => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    positivity

theorem tableR_bound {d : ℝ} (hd : |d| ≤ 4) (h0 : 0 < m) (hα : ∀ i, 0 < α i) (hτ : 0 < lightParam t)
    {T : Pairs} {p : ℕ}
    (hT : ∀ r ∈ T, r.2.length ≤ p) (k : Fin 4) :
    |tableR d l t α hm T k| * ((1 + (lightParam t)⁻¹) * (1 + (sumT α hm)⁻¹)) ^ (k : ℕ) ≤
      tableSize d T * ((1 + (lightParam t)⁻¹) * (1 + (sumT α hm)⁻¹)) ^ p := by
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
    have h1 := pairCoeff_bound (c := covR l t α hm) (m := meanR l t α hm) hd hC hc hm' r.2 k
    have h2 := ih fun q hq => hT q (List.mem_cons_of_mem _ hq)
    have h3 : C ^ r.2.length ≤ C ^ p := pow_le_pow_right₀ hC1 (hT r List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons]
    have hk : 0 < C ^ (k : ℕ) := pow_pos hC _
    calc _ ≤ (|polyAt r.1 d| * |pairCoeff d (covR l t α hm) (meanR l t α hm) r.2 k| +
          |(T.map fun r => polyAt r.1 d *
            pairCoeff d (covR l t α hm) (meanR l t α hm) r.2 k).sum|) * C ^ (k : ℕ) := by
          refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hk.le
          rw [abs_mul]
      _ = |polyAt r.1 d| * (|pairCoeff d (covR l t α hm) (meanR l t α hm) r.2 k| * C ^ (k : ℕ)) +
          |(T.map fun r => polyAt r.1 d *
            pairCoeff d (covR l t α hm) (meanR l t α hm) r.2 k).sum| * C ^ (k : ℕ) := by ring
      _ ≤ |polyAt r.1 d| * (1000 * C ^ p) + (T.map fun r => |polyAt r.1 d| * 1000).sum * C ^ p := by
          refine add_le_add (mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg _)) h2
          gcongr
      _ = _ := by ring

/-- The constant of the bound of a loop. -/
def loopConst (d : ℝ) (T : Pairs) (p : ℕ) (s : ℝ) : ℝ :=
  (1 + (lightParam t)⁻¹) ^ 2 * tableSize d T * (1 + (lightParam t)⁻¹) ^ p * (3 * s ^ 2 + s ^ 3)

theorem loopConst_nonneg (d : ℝ) (hτ : 0 < lightParam t) (T : Pairs) (p : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ loopConst t d T p s := by
  have := tableSize_nonneg d T
  unfold loopConst
  positivity

/-- A negative power of the determinant with exponent at most two. -/
theorem power_bound {d D τ S : ℝ} (hd0 : 0 < d) (hd4 : d ≤ 4) (hτ : 0 < τ) (hS : 0 < S)
    (hD : τ * S ≤ D) : D ^ (-d / 2) ≤ ((1 + τ⁻¹) * (1 + S⁻¹)) ^ 2 := by
  have i1 : 0 < τ⁻¹ := inv_pos.mpr hτ
  have i2 : 0 < S⁻¹ := inv_pos.mpr hS
  have h0 : 0 < τ * S := mul_pos hτ hS
  have hD0 : 0 < D := h0.trans_le hD
  have hC : 1 ≤ (1 + τ⁻¹) * (1 + S⁻¹) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have e : D ^ (-d / 2) = D⁻¹ ^ (d / 2) := by
    rw [Real.inv_rpow hD0.le, ← Real.rpow_neg hD0.le]
    congr 1
    ring
  rw [e, ← Real.rpow_natCast]
  calc D⁻¹ ^ (d / 2) ≤ ((1 + τ⁻¹) * (1 + S⁻¹)) ^ (d / 2) := by
        refine Real.rpow_le_rpow (inv_pos.mpr hD0).le ?_ (by linarith)
        calc D⁻¹ ≤ (τ * S)⁻¹ := inv_anti₀ h0 hD
          _ = τ⁻¹ * S⁻¹ := mul_inv _ _
          _ ≤ _ := by gcongr <;> linarith
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hC (by push_cast; linarith)

/-- **The bound of a loop with at most one photon** by the sum of the parameters of its lines. -/
theorem loopPart_bound {d : ℝ} (hd0 : 0 < d) (hd4 : d ≤ 4) (hn : n ≤ 1) (h0 : 0 < m)
    (hα : ∀ i, 0 < α i) (hτ : 0 < lightParam t) {T : Pairs} {p : ℕ} (hS : Short 3 T)
    (hT : ∀ r ∈ T, r.2.length ≤ p) {s : ℝ} (hs : 0 < s) :
    |loopPart d l T t s α| ≤ loopConst t d T p s * ((1 + (sumT α hm)⁻¹) ^ p *
      ((1 + sumT α hm) ^ 2 * Real.exp (-sumT α hm))) := by
  have hT0 := sumT_pos hm h0 hα
  obtain ⟨x0, x1, y0, y1, y2, y3⟩ := sums_le l hm fun i => (hα i).le
  obtain ⟨r0, r1⟩ := Two.rate_bounds hτ hT0 x0 x1 y0 y1 y2 y3
  have hd := Two.det_ge (τ := lightParam t) x0 x1
  have i1 : 0 < (lightParam t)⁻¹ := inv_pos.mpr hτ
  have i2 : 0 < (sumT α hm)⁻¹ := inv_pos.mpr hT0
  have hB := tableR_bound l t hm (abs_le.mpr ⟨by linarith, hd4⟩) h0 hα hτ hT
  have hD := tableSize_nonneg d T
  have hP := power_bound hd0 hd4 hτ hT0 hd
  have hP0 : 0 < detR l t α hm ^ (-d / 2) :=
    Real.rpow_pos_of_pos ((mul_pos hτ hT0).trans_le hd) _
  rw [loopPart_two l t α hm d hn hS, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h := expRest_abs r0 hs.le fun k => detR l t α hm ^ (-d / 2) * tableR d l t α hm T k
  change detR l t α hm ^ (-d / 2) ≤ _ at hP
  simp only [abs_mul, abs_of_pos hP0] at h
  set S := sumT α hm with hSdef
  set R := Two.rate (lightParam t) S (sumX l α hm) (sumE l α hm) (sumY l α hm)
  set G := detR l t α hm ^ (-d / 2)
  set τ := lightParam t
  have hC1 : 1 ≤ (1 + τ⁻¹) * (1 + S⁻¹) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hSC : S * ((1 + τ⁻¹) * (1 + S⁻¹)) = (1 + τ⁻¹) * (1 + S) := by field_simp; ring
  have hA : 1 ≤ (1 + τ⁻¹) * (1 + S) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  set C := (1 + τ⁻¹) * (1 + S⁻¹) with hC
  set A := (1 + τ⁻¹) * (1 + S) with hAdef
  set M := tableSize d T * C ^ p
  have hC0 : 0 < C := by linarith
  have hM : 0 ≤ M := by positivity
  have b0 : |tableR d l t α hm T 0| ≤ M := by simpa using hB 0
  have b1 : |tableR d l t α hm T 1| * C ≤ M := by simpa using hB 1
  have b2 : |tableR d l t α hm T 2| * C ^ 2 ≤ M := by simpa using hB 2
  have b3 : |tableR d l t α hm T 3| * C ^ 2 ≤ M :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC1 (by norm_num : 2 ≤ 3))
      (abs_nonneg _)).trans (by simpa using hB 3)
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have hA1 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have t0 : R ^ 2 * (G * |tableR d l t α hm T 0|) ≤ A ^ 2 * M := by
    calc _ ≤ S ^ 2 * (C ^ 2 * M) := by gcongr
      _ = (S * C) ^ 2 * M := by ring
      _ = _ := by rw [hSC]
  have t1 : R * (G * |tableR d l t α hm T 1|) ≤ A ^ 2 * M := by
    calc _ ≤ S * (C ^ 2 * |tableR d l t α hm T 1|) := by gcongr
      _ = S * C * (|tableR d l t α hm T 1| * C) := by ring
      _ = A * (|tableR d l t α hm T 1| * C) := by rw [hSC]
      _ ≤ _ := by gcongr
  have t2 : G * |tableR d l t α hm T 2| ≤ A ^ 2 * M := by
    calc _ ≤ C ^ 2 * |tableR d l t α hm T 2| := by gcongr
      _ = 1 * (|tableR d l t α hm T 2| * C ^ 2) := by ring
      _ ≤ _ := by gcongr
  have t3 : G * |tableR d l t α hm T 3| ≤ A ^ 2 * M := by
    calc _ ≤ C ^ 2 * |tableR d l t α hm T 3| := by gcongr
      _ = 1 * (|tableR d l t α hm T 3| * C ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hf : |expRest R (fun k => G * tableR d l t α hm T k) s| ≤
      (3 * s ^ 2 + s ^ 3) * (A ^ 2 * M) := by
    refine h.trans ?_
    calc _ ≤ s ^ 2 * (A ^ 2 * M) + s ^ 2 * (A ^ 2 * M) + s ^ 2 * (A ^ 2 * M) +
          s ^ 3 * (A ^ 2 * M) := by gcongr
      _ = _ := by ring
  calc _ ≤ Real.exp (-S) * ((3 * s ^ 2 + s ^ 3) * (A ^ 2 * M)) :=
        mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
    _ = _ := by
      rw [loopConst]
      simp only [M, hC, hAdef, mul_pow]
      ring

theorem loopPart_measurable (d : ℝ) (hn : n ≤ 1) {T : Pairs} (hT : Short 3 T) (hm : m ≤ 6) (s : ℝ) :
    Measurable (loopPart (m := m) d l T t s) := by
  have h1 := lineSum_measurable (m := m) hm fun _ => 1
  have h2 := lineSum_measurable (m := m) hm (inside l)
  have h3 := lineSum_measurable (m := m) hm (outer l)
  have h4 := lineSum_measurable (m := m) hm fun i => outer l i * inside l i
  have hd : Measurable fun α : Fin m → ℝ => detR l t α hm := by
    simp only [detR, Two.det]
    fun_prop
  have hp : Measurable fun α : Fin m → ℝ => detR l t α hm ^ (-d / 2) := hd.pow_const _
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
  have ht (k : Fin 4) : Measurable fun α : Fin m → ℝ => tableR d l t α hm T k := by
    unfold tableR
    clear hT
    induction T with
    | nil => simp
    | cons r T ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((pairCoeff_measurable d hc hm' r.2 k).const_mul _).add ih
  rw [show loopPart (m := m) d l T t s = fun α => _ from
    funext fun α => loopPart_two l t α hm d hn hT s]
  simp only [expRest]
  have e0 := ht 0
  have e1 := ht 1
  have e2 := ht 2
  have e3 := ht 3
  fun_prop

/-! ### Integrability -/

/-- **A loop with at most one photon is integrable over the parameters of its lines**, also with a
weight that is at most the power `a` of their sum. The products in the table have at most three
factors and less than `m + a`, and only electron lines. -/
theorem loopPart_weighted {d : ℝ} (hd0 : 0 < d) (hd4 : d ≤ 4) (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6)
    (ht : ∀ i, 0 < t i) {T : Pairs}
    (hS : Short 3 T) {a : ℕ} (hT : ∀ r ∈ T, r.2.length < m + a) {w : (Fin m → ℝ) → ℝ}
    (hw : Measurable w) (hwa : ∀ α ∈ posT m, |w α| ≤ (∑ i, α i) ^ a) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun α => w α * loopPart d l T t s α) (posT m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hτ := lightParam_pos t ht
  refine Integrable.mono' ((total_majorant r).const_mul (loopConst t d T (r + 1 + a) s *
      (2 ^ (a + 2) * (a + 2).factorial * Real.exp (1 / 2))))
    (hw.mul (loopPart_measurable l t d hn hS hm s)).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_posT _)).mpr (.of_forall fun α hα => ?_))
  have hα' : ∀ i, 0 < α i := hα
  have h0 : 0 < total α := total_pos hα
  have e1 : sumT α hm = total α := by simp only [sumT, lineSum, mul_one, total]
  have hb := loopPart_bound l t hm hd0 hd4 hn (by omega) hα' hτ hS (p := r + 1 + a)
    (fun q hq => by have := hT q hq; omega) hs
  have hw' : |w α| ≤ total α ^ a := hwa α hα
  rw [e1] at hb
  have hK := loopConst_nonneg t d hτ T (r + 1 + a) hs
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ total α ^ a * (loopConst t d T (r + 1 + a) s * ((1 + (total α)⁻¹) ^ (r + 1 + a) *
        ((1 + total α) ^ 2 * Real.exp (-total α)))) := by gcongr
    _ = loopConst t d T (r + 1 + a) s * (1 + (total α)⁻¹) ^ (r + 1) *
        ((total α * (1 + (total α)⁻¹)) ^ a * ((1 + total α) ^ 2 * Real.exp (-total α))) := by
          rw [pow_add, mul_pow]
          ring
    _ = loopConst t d T (r + 1 + a) s * (1 + (total α)⁻¹) ^ (r + 1) *
        ((1 + total α) ^ (a + 2) * Real.exp (-total α)) := by
          rw [mul_add, mul_one, mul_inv_cancel₀ h0.ne', add_comm (total α), pow_add _ a 2]
          ring
    _ ≤ loopConst t d T (r + 1 + a) s * (1 + (total α)⁻¹) ^ (r + 1) *
        (2 ^ (a + 2) * (a + 2).factorial * Real.exp (1 / 2) * Real.exp (-(total α / 2))) := by
          exact mul_le_mul_of_nonneg_left (poly_exp (a + 2) h0.le) (by positivity)
    _ = _ := by ring

/-- **A loop with at most one photon is integrable**: products of less than `m` factors, and at most
three. -/
theorem loopPart_integrable {d : ℝ} (hd0 : 0 < d) (hd4 : d ≤ 4) (hn : n ≤ 1) (h2 : 2 ≤ m)
    (hm : m ≤ 6) (ht : ∀ i, 0 < t i) {T : Pairs}
    (hS : Short 3 T) (hT : ∀ r ∈ T, r.2.length < m) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (loopPart d l T t s) (posT m) := by
  have h := loopPart_weighted l t hd0 hd4 hn h2 hm ht hS (a := 0) hT (w := fun _ => 1)
      measurable_const
    (fun α _ => by simp) hs
  simpa using h

end Loop

/-! ### The derivative in the parameter of a line -/

/-- The products of the table have at most `N` factors, less than `m`, and only the first `m`
lines. -/
def Low (N m : ℕ) (T : Pairs) : Prop :=
  ∀ r ∈ T, r.2.length ≤ N ∧ r.2.length < m ∧ ∀ p ∈ r.2, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m

instance (N m : ℕ) (T : Pairs) : Decidable (Low N m T) := by
  unfold Low
  infer_instance

section

variable {n m N : ℕ} (l : List (Letter n)) {t : Fin n → ℝ} {T : Pairs} {d s : ℝ}

theorem Low.short (h : Low N m T) (hm : m ≤ 6) : Short N T := fun r hr =>
  ⟨(h r hr).1, fun p hp => ⟨((h r hr).2.2 p hp).1.trans_le hm, ((h r hr).2.2 p hp).2.trans_le hm⟩⟩

theorem cutTable_length {j : Fin 9} {M : ℕ} (h : ∀ r ∈ T, r.2.length < M) :
    ∀ r ∈ cutTable j T, r.2.length < M + 1 := by
  intro r hr
  obtain ⟨q, hq, h1⟩ := List.mem_flatMap.mp hr
  have h2 := h q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rcases h1 with rfl | rfl
  · exact h2.trans (Nat.lt_succ_self M)
  · simpa using h2

/-- **A loop with at most one photon is integrable over the parameters of its lines.** -/
theorem loopPart_fits (hd0 : 0 < d) (hd4 : d ≤ 4) (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6)
    (hT : Low 3 m T)
    (ht : ∀ i, 0 < t i) (hs : 0 < s) : IntegrableOn (loopPart d l T t s) (posT m) :=
  loopPart_integrable l t hd0 hd4 hn h2 hm ht (hT.short hm) (fun r hr => (hT r hr).2.1) hs

private theorem det_ne (hm : m ≤ 6) (h2 : 2 ≤ m) (ht : ∀ i, 0 < t i) {α : Fin m → ℝ}
    (hα : α ∈ posT m) : detR l t α hm ≠ 0 := by
  have hα' : ∀ i, 0 < α i := hα
  obtain ⟨x0, x1, -⟩ := sums_le l hm fun i => (hα' i).le
  exact ((mul_pos (lightParam_pos t ht) (sumT_pos hm (by omega) hα')).trans_le
    (Two.det_ge x0 x1)).ne'

private theorem cut_short (hm : m ≤ 6) (j : Fin m) (hT : Short N T) :
    Short (N + 1) (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T) :=
  cutTable_short (j := Fin.castLE (hm.trans (by norm_num)) j) (j.2.trans_le hm) hT

private theorem line_le {α : Fin m → ℝ} (hα : α ∈ posT m) (i : Fin m) : |α i| ≤ ∑ k, α k := by
  have hα' : ∀ i, 0 < α i := hα
  rw [abs_of_pos (hα' i)]
  exact Finset.single_le_sum (fun k _ => (hα' k).le) (Finset.mem_univ i)

/-- **The derivative of a loop with at most one photon in the parameter of the line `j`** is the
loop with the table `cutTable j T`, with the integrability that integration by parts needs. -/
theorem loopPart_lineDeriv (hd0 : 0 < d) (hd4 : d ≤ 4) (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6)
    (hT : Low 2 m T)
    (ht : ∀ i, 0 < t i) (hs : 0 < s) (j : Fin m) :
    LineDeriv j (loopPart d l T t s)
      (loopPart d l (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T) t s) where
  deriv _ hβ := loopPart_deriv hm d hn (hT.short hm) j (det_ne l hm h2 ht hβ) s
  int := loopPart_integrable l t hd0 hd4 hn h2 hm ht ((hT.short hm).mono (by norm_num))
    (fun r hr => (hT r hr).2.1) hs
  weighted := loopPart_weighted l t hd0 hd4 hn h2 hm ht (cut_short hm j (hT.short hm))
    (a := 1) (cutTable_length fun r hr => (hT r hr).2.1) (measurable_pi_apply j)
    (fun α hα => by simpa using line_le hα j) hs

/-- The derivative in a second line `i`, for `LineDeriv.merged`. -/
theorem loopPart_twice_deriv (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6) (hT : Low 1 m T)
    (ht : ∀ i, 0 < t i) (i j : Fin m) : ∀ β ∈ posT m, HasDerivAt
      (fun x => loopPart d l (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T) t s
        (Function.update β i x))
      (loopPart d l (cutTable (Fin.castLE (hm.trans (by norm_num)) i)
        (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T)) t s β) (β i) := fun _ hβ =>
  loopPart_deriv hm d hn (cut_short hm j (hT.short hm)) i (det_ne l hm h2 ht hβ) s

/-- The second derivative with the weights of both lines is integrable, for `LineDeriv.merged`. -/
theorem loopPart_twice (hd0 : 0 < d) (hd4 : d ≤ 4) (hn : n ≤ 1) (h2 : 2 ≤ m) (hm : m ≤ 6)
    (hT : Low 1 m T)
    (ht : ∀ i, 0 < t i) (hs : 0 < s) (i j : Fin m) :
    IntegrableOn (fun β => β i * (β j * loopPart d l
      (cutTable (Fin.castLE (hm.trans (by norm_num)) i)
        (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T)) t s β)) (posT m) := by
  have h := loopPart_weighted l t hd0 hd4 hn h2 hm ht (cut_short hm i
    (cut_short hm j (hT.short hm))) (a := 2)
    (cutTable_length (cutTable_length fun r hr => (hT r hr).2.1))
    ((measurable_pi_apply i).mul (measurable_pi_apply j)) (fun α hα => by
      rw [Pi.mul_apply, abs_mul, pow_two]
      exact mul_le_mul (line_le hα i) (line_le hα j) (abs_nonneg _)
        ((abs_nonneg _).trans (line_le hα i))) hs
  exact h.congr (.of_forall fun β => by simp only [Pi.mul_apply, mul_assoc])

end

/-! ### The words that occur -/

theorem low_plain_two : ∀ l ∈ ([[.leg, .light 0, .light 0], [.light 0, .leg, .light 0],
    [.light 0, .light 0, .leg]] : List (List (Letter 1))), Low 2 4 (traceTable l) := by
  decide +kernel

theorem low_plain_none : Low 1 2 (traceTable ([.leg] : List (Letter 0))) := by
  decide +kernel

theorem low_mass_none : ∀ l ∈ loopWords 0 1, Low 2 3 (traceTable l) := by
  decide +kernel

theorem low_mass_double : ∀ l ∈ loopWords 0 2, Low 3 4 (traceTable l) := by
  decide +kernel

theorem low_mass_photon : ∀ l ∈ loopWords 1 1, Low 3 5 (traceTable l) := by
  decide +kernel

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
