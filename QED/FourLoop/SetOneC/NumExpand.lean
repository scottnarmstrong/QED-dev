/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module
public import QED.FourLoop.SetOneC.NumExpandMoment
public import QED.FourLoop.SetOneC.NumFlowLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Group I(c), decimals: expansions of the inner functions for large `L`

For fixed `K > 0` the functions `J`, `E`, `Q`, `N`, `A`, `F` have expansions in powers of `1 / L`
with one logarithm as `L → ∞`. For `E`, `Q`, `N`, `F` the inverse root is replaced by five terms of
its expansion in `1 / (s + L)`, and the integrals of these terms are the moments. The expansion of
`A` follows by integration of its derivative in `L`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Asymptotics

namespace QED.FourLoop.DressedLoop.Num.Expand
open _root_.QED.FourLoop.DressedLoop.Num.Bound _root_.QED.FourLoop.DressedLoop.Num.Ends

noncomputable section

variable {K L s : ℝ}

/-! ### The inverse root -/

/-- Five terms of the expansion of `1 / r` in powers of `1 / R`, `R = s + L`. -/
def rootS (K L R : ℝ) : ℝ := 1 / R - K / R ^ 2 + (2 * K * L + K ^ 2) / R ^ 3 -
  6 * K ^ 2 * L / R ^ 4 + 6 * K ^ 2 * L ^ 2 / R ^ 5

/-- The error of the first three terms of the generating function of the Legendre polynomials. -/
theorem legendre_error {x m y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 4) (hm : |m| ≤ 1) (hy : 0 < y)
    (h : y ^ 2 * (1 + 2 * x * m + x ^ 2) = 1) :
    |y - (1 - x * m + x ^ 2 * (3 * m ^ 2 - 1) / 2)| ≤ 88 * x ^ 3 := by
  obtain ⟨m₁, m₂⟩ := abs_le.1 hm
  have hm2 : m ^ 2 ≤ 1 := by nlinarith
  obtain ⟨p, hp⟩ : ∃ p, p = (3 * m ^ 2 - 1) / 2 := ⟨_, rfl⟩
  have hp1 : |p| ≤ 1 := by rw [hp]; exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hxm : |x * m| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hx]
    calc x * |m| ≤ 1 / 4 * 1 := by gcongr
      _ = _ := mul_one _
  have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith
  have hxp : |x ^ 2 * p| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    calc x ^ 2 * |p| ≤ 1 / 16 * 1 := by gcongr
      _ = _ := mul_one _
  have hy2 : y ^ 2 ≤ 2 := by
    have := (abs_le.1 hxm).1
    nlinarith [sq_nonneg y, sq_nonneg x]
  have hP : 1 / 2 ≤ 1 - x * m + x ^ 2 * p := by
    linarith [(abs_le.1 hxm).2, (abs_le.1 hxp).1]
  rw [show x ^ 2 * (3 * m ^ 2 - 1) / 2 = x ^ 2 * p by rw [hp]; ring]
  obtain ⟨c, hc⟩ : ∃ c, c = (5 * m ^ 3 - 3 * m) + x * (p ^ 2 - 4 * m ^ 2 * p + m ^ 2 + 2 * p) +
    x ^ 2 * (2 * m * p * (p - 1)) + x ^ 3 * p ^ 2 := ⟨_, rfl⟩
  have e : (y - (1 - x * m + x ^ 2 * p)) * (y + (1 - x * m + x ^ 2 * p)) =
      -(y ^ 2 * (x ^ 3 * c)) := by
    rw [hc, hp]
    linear_combination (1 - x * m + x ^ 2 * ((3 * m ^ 2 - 1) / 2)) ^ 2 * h
  have hc1 : |c| ≤ 22 := by
    have b₀ : |m| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hm
    have b₁ : |p| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hp1
    have b₂ : |m| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hm
    have b₃ : |m| ^ 2 * |p| ≤ 1 :=
      (mul_le_mul b₂ hp1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have b₄ : |m| * |p| ≤ 1 :=
      (mul_le_mul hm hp1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have x₁ : |x| ≤ 1 := by rw [abs_of_nonneg hx]; linarith
    have x₂ : |x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) x₁
    have x₃ : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) x₁
    have t₁ : |5 * m ^ 3 - 3 * m| ≤ 8 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have t₂ : |p ^ 2 - 4 * m ^ 2 * p + m ^ 2 + 2 * p| ≤ 8 := by
      have q₁ := abs_le.1 (show |m ^ 2 * p| ≤ 1 by rw [abs_mul, abs_pow]; exact b₃)
      have q₂ := abs_le.1 hp1
      have q₃ : p ^ 2 ≤ 1 := by rw [← sq_abs]; exact b₁
      exact abs_le.2 ⟨by nlinarith [sq_nonneg p, sq_nonneg m], by nlinarith⟩
    have t₃ : |2 * m * p * (p - 1)| ≤ 4 := by
      have q : |p - 1| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
      calc _ = 2 * (|m| * |p|) * |p - 1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        _ ≤ 2 * 1 * 2 := by gcongr
        _ = _ := by norm_num
    rw [hc]
    calc _ ≤ |5 * m ^ 3 - 3 * m| + |x| * |p ^ 2 - 4 * m ^ 2 * p + m ^ 2 + 2 * p| +
          |x| ^ 2 * |2 * m * p * (p - 1)| + |x| ^ 3 * |p| ^ 2 := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_) <;>
          simp only [abs_mul, abs_pow, le_refl]
      _ ≤ 8 + 1 * 8 + 1 * 4 + 1 * 1 := by gcongr
      _ ≤ 22 := by norm_num
  have h4 : |y - (1 - x * m + x ^ 2 * p)| * (1 / 2) ≤ 2 * (x ^ 3 * 22) := by
    calc _ ≤ |y - (1 - x * m + x ^ 2 * p)| * |y + (1 - x * m + x ^ 2 * p)| := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact le_trans (by linarith) (le_abs_self _)
      _ = y ^ 2 * (x ^ 3 * |c|) := by
          rw [← abs_mul, e, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y),
            abs_of_nonneg (pow_nonneg hx 3)]
      _ ≤ _ := by gcongr
  linarith

/-- **The inverse root**: `|1 / r - S| ≤ 88 K³ / R⁴` for `L ≥ 4 K`. -/
theorem rootS_error (hK : 0 < K) (hL : 4 * K ≤ L) (hs : 4 < s) :
    |1 / rootR K L s - rootS K L (s + L)| ≤ 88 * K ^ 3 / (s + L) ^ 4 := by
  have hL0 : 0 < L := by linarith
  have hR : 0 < s + L := by linarith
  have hr := Bound.rootR_pos hK.le hL0.le hs
  have h := legendre_error (x := K / (s + L)) (m := 1 - 2 * (L / (s + L)))
    (y := (s + L) / rootR K L s) (by positivity)
    (by rw [div_le_iff₀ hR]; linarith)
    (by
      have h1 : L / (s + L) ≤ 1 := (div_le_one hR).2 (by linarith)
      have h2 : 0 ≤ L / (s + L) := by positivity
      exact abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
    (by
      have e := Bound.rootR_sq hK.le hL0.le hs
      rw [sumN] at e
      field_simp
      linear_combination -e)
  have e : 1 / rootR K L s - rootS K L (s + L) = ((s + L) / rootR K L s -
      (1 - K / (s + L) * (1 - 2 * (L / (s + L))) +
        (K / (s + L)) ^ 2 * (3 * (1 - 2 * (L / (s + L))) ^ 2 - 1) / 2)) / (s + L) := by
    rw [rootS]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hR, div_le_iff₀ hR]
  refine h.trans_eq ?_
  field_simp

/-! ### Integration of the expansion -/

/-- An estimate of a function against a weight by moments of the weight. -/
theorem reduce {ρ f : ℝ → ℝ} {C : ℝ} {k : ℕ} (c : Fin 5 → ℝ) (hρ : ∀ s, 4 < s → 0 ≤ ρ s)
    (hi : ∀ i : ℕ, IntegrableOn (fun s => ρ s / (s + L) ^ (i + 1)) (Ioi 4))
    (hf : IntegrableOn (fun s => ρ s * f s) (Ioi 4))
    (h : ∀ s, 4 < s → |f s - ∑ i, c i / (s + L) ^ (i.1 + 1)| ≤ C / (s + L) ^ (k + 1)) :
    |(∫ s in Ioi (4 : ℝ), ρ s * f s) -
        ∑ i, c i * ∫ s in Ioi (4 : ℝ), ρ s / (s + L) ^ (i.1 + 1)| ≤
      C * ∫ s in Ioi (4 : ℝ), ρ s / (s + L) ^ (k + 1) := by
  have hj : ∀ i ∈ Finset.univ, IntegrableOn
      (fun s => c i * (ρ s / (s + L) ^ ((i : Fin 5).1 + 1))) (Ioi 4) :=
    fun i _ => (hi i.1).const_mul (c i)
  have e : (∫ s in Ioi (4 : ℝ), ρ s * f s) -
      ∑ i, c i * ∫ s in Ioi (4 : ℝ), ρ s / (s + L) ^ (i.1 + 1) =
      ∫ s in Ioi (4 : ℝ), (ρ s * f s - ∑ i, c i * (ρ s / (s + L) ^ (i.1 + 1))) := by
    rw [integral_sub hf (integrable_finsetSum _ hj), integral_finsetSum _ hj]
    simp only [integral_const_mul]
  rw [e, ← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hi k).const_mul C)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun s hs => ?_))
  have e' : ρ s * f s - ∑ i, c i * (ρ s / (s + L) ^ (i.1 + 1)) =
      ρ s * (f s - ∑ i, c i / (s + L) ^ (i.1 + 1)) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e', norm_eq_abs, abs_mul, abs_of_nonneg (hρ s hs)]
  calc _ ≤ ρ s * (C / (s + L) ^ (k + 1)) := mul_le_mul_of_nonneg_left (h s hs) (hρ s hs)
    _ = _ := by ring

theorem weight_eq (b : ℕ) :
    ∫ s in Ioi (4 : ℝ), 1 / rootW s / (s + L) ^ b = moment b L := by
  simp only [moment, div_div]

theorem weight_int (hL : 0 < L) (b : ℕ) :
    IntegrableOn (fun s => 1 / rootW s / (s + L) ^ (b + 1)) (Ioi 4) := by
  simp only [div_div]
  exact moment_int hL.le b

theorem weight_nonneg (s : ℝ) (hs : 4 < s) : 0 ≤ 1 / rootW s := by
  have := rootW_pos hs; positivity

/-- `E` in terms of moments. -/
theorem funE_moments (hK : 0 < K) (hL : 4 * K ≤ L) :
    |funE K L - (moment 1 L - K * moment 2 L + (2 * K * L + K ^ 2) * moment 3 L -
      6 * K ^ 2 * L * moment 4 L + 6 * K ^ 2 * L ^ 2 * moment 5 L)| ≤
      88 * K ^ 3 * moment 4 L := by
  have hL0 : 0 < L := by linarith
  have e : (fun s => 1 / rootW s * (1 / rootR K L s)) = fun s => 1 / (rootR K L s * rootW s) := by
    funext s; ring
  have h := reduce (L := L) (ρ := fun s => 1 / rootW s) (f := fun s => 1 / rootR K L s)
    (C := 88 * K ^ 3) (k := 3)
    ![1, -K, 2 * K * L + K ^ 2, -6 * K ^ 2 * L, 6 * K ^ 2 * L ^ 2] weight_nonneg
    (weight_int hL0) (by rw [e]; exact integrand_E hK.le hL0.le) fun s hs => by
      refine le_trans (le_of_eq ?_) (rootS_error hK hL hs)
      simp only [Fin.sum_univ_five, rootS, Matrix.cons_val]
      congr 1; simp; ring
  simp only [Fin.sum_univ_five, weight_eq, e] at h
  refine le_trans (le_of_eq ?_) h
  rw [funE]
  simp only [Matrix.cons_val]
  congr 1; simp; ring

/-- `Q` in terms of moments. -/
theorem funQ_moments (hK : 0 < K) (hL : 4 * K ≤ L) :
    |funQ K L - (mixed K 1 L - K * mixed K 2 L + (2 * K * L + K ^ 2) * mixed K 3 L -
      6 * K ^ 2 * L * mixed K 4 L + 6 * K ^ 2 * L ^ 2 * mixed K 5 L)| ≤
      88 * K ^ 3 * mixed K 4 L := by
  have hL0 : 0 < L := by linarith
  have e : (fun s => s / (rootW s * denQ K L s) * (1 / rootR K L s)) =
      fun s => s / (rootR K L s * rootW s * denQ K L s) := by
    funext s; ring
  have e' (b : ℕ) : ∫ s in Ioi (4 : ℝ), s / (rootW s * denQ K L s) / (s + L) ^ b =
      mixed K b L := by simp only [mixed, div_div]
  have h := reduce (L := L) (ρ := fun s => s / (rootW s * denQ K L s))
    (f := fun s => 1 / rootR K L s) (C := 88 * K ^ 3) (k := 3)
    ![1, -K, 2 * K * L + K ^ 2, -6 * K ^ 2 * L, 6 * K ^ 2 * L ^ 2]
    (fun s hs => by
      have := rootW_pos hs
      have := Bound.denQ_pos hK.le hL0.le hs
      have : 0 < s := by linarith
      positivity)
    (fun b => by simp only [div_div]; exact mixed_int hK hL0 (b + 1))
    (by rw [e]; exact integrand_Q hK.le hL0.le) fun s hs => by
      refine le_trans (le_of_eq ?_) (rootS_error hK hL hs)
      simp only [Fin.sum_univ_five, rootS, Matrix.cons_val]
      congr 1; simp; ring
  simp only [Fin.sum_univ_five, e', e] at h
  refine le_trans (le_of_eq ?_) h
  rw [funQ]
  simp only [Matrix.cons_val]
  congr 1; simp; ring

/-- `N` in terms of moments. -/
theorem funN_moments (hK : 0 < K) (hL : 4 * K ≤ L) :
    |funN K L - (2 * K * L * moment 2 L + (K ^ 3 - 4 * K ^ 2 * L) * moment 3 L +
      (6 * K ^ 2 * L ^ 2 - 6 * K ^ 3 * L) * moment 4 L + 6 * K ^ 3 * L ^ 2 * moment 5 L)| ≤
      176 * K ^ 3 * moment 3 L := by
  have hL0 : 0 < L := by linarith
  have e : (fun s => 1 / rootW s * (sumN K L s / rootR K L s - 1)) =
      fun s => (sumN K L s / rootR K L s - 1) / rootW s := by
    funext s; ring
  have h := reduce (L := L) (ρ := fun s => 1 / rootW s)
    (f := fun s => sumN K L s / rootR K L s - 1) (C := 176 * K ^ 3) (k := 2)
    ![0, 2 * K * L, K ^ 3 - 4 * K ^ 2 * L, 6 * K ^ 2 * L ^ 2 - 6 * K ^ 3 * L, 6 * K ^ 3 * L ^ 2]
    weight_nonneg (weight_int hL0) (by rw [e]; exact integrand_N hK.le hL0.le) fun s hs => by
      have hR : 0 < s + L := by linarith
      have h1 := rootS_error hK hL hs
      have hn : sumN K L s = s + L + K := by rw [sumN]; ring
      have h2 : |s + L + K| ≤ 2 * (s + L) := by rw [abs_of_pos (by positivity)]; linarith
      calc _ = |(s + L + K) * (1 / rootR K L s - rootS K L (s + L))| := by
            simp only [Fin.sum_univ_five, rootS, Matrix.cons_val]
            congr 1
            rw [hn]
            generalize rootR K L s = r
            generalize s + L = R at *
            simp
            field_simp
            ring_nf
        _ ≤ 2 * (s + L) * (88 * K ^ 3 / (s + L) ^ 4) := by
            rw [abs_mul]
            exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
  simp only [Fin.sum_univ_five, weight_eq, e] at h
  refine le_trans (le_of_eq ?_) h
  rw [funN]
  simp only [Matrix.cons_val]
  congr 1; simp

/-- `F` in terms of moments. -/
theorem funF_moments (hK : 0 < K) (hL : 4 * K ≤ L) :
    |funF K L - (2 * K * L * moment 1 L + (-2 * K ^ 2 * L - K ^ 3) * moment 2 L +
      (2 * K ^ 2 * L ^ 2 + 14 * K ^ 3 * L - K ^ 4) * moment 3 L +
      (-36 * K ^ 3 * L ^ 2 + 6 * K ^ 4 * L) * moment 4 L +
      (-6 * K ^ 4 * L ^ 2 + 24 * K ^ 3 * L ^ 3) * moment 5 L)| ≤
      352 * K ^ 3 * moment 2 L := by
  have hL0 : 0 < L := by linarith
  have e : (fun s => 1 / rootW s * (sumN K L s - rootR K L s)) =
      fun s => (sumN K L s - rootR K L s) / rootW s := by
    funext s; ring
  have h := reduce (L := L) (ρ := fun s => 1 / rootW s)
    (f := fun s => sumN K L s - rootR K L s) (C := 352 * K ^ 3) (k := 1)
    ![2 * K * L, -2 * K ^ 2 * L - K ^ 3, 2 * K ^ 2 * L ^ 2 + 14 * K ^ 3 * L - K ^ 4,
      -36 * K ^ 3 * L ^ 2 + 6 * K ^ 4 * L, -6 * K ^ 4 * L ^ 2 + 24 * K ^ 3 * L ^ 3]
    weight_nonneg (weight_int hL0) (by rw [e]; exact integrand_F hK.le hL0.le) fun s hs => by
      have hR : 0 < s + L := by linarith
      have h1 := rootS_error hK hL hs
      have hn : sumN K L s = s + L + K := by rw [sumN]; ring
      have hr := Bound.rootR_pos hK.le hL0.le hs
      have hr2 := Bound.rootR_sq hK.le hL0.le hs
      have h2 : rootR K L s ^ 2 ≤ (2 * (s + L)) ^ 2 := by
        refine pow_le_pow_left₀ hr.le ((Bound.rootR_le hK.le hL0.le hs).trans ?_) 2
        rw [hn]; linarith
      have h3 : rootR K L s = rootR K L s ^ 2 * (1 / rootR K L s) := by field_simp
      calc _ = |-(rootR K L s ^ 2 * (1 / rootR K L s - rootS K L (s + L)))| := by
            congr 1
            rw [mul_sub, ← h3, hr2, hn]
            simp only [Fin.sum_univ_five, rootS, Matrix.cons_val]
            generalize rootR K L s = r
            generalize s + L = R at *
            simp
            field_simp
            ring_nf
        _ ≤ (2 * (s + L)) ^ 2 * (88 * K ^ 3 / (s + L) ^ 4) := by
            rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
  simp only [Fin.sum_univ_five, weight_eq, e] at h
  refine le_trans (le_of_eq ?_) h
  rw [funF]
  simp only [Matrix.cons_val]
  congr 1

/-! ### The expansions -/

theorem of_bound {f g h : ℝ → ℝ} {C x₀ : ℝ} {n : ℕ} (hg : g =O[atTop] fun L => log L / L ^ n)
    (h' : ∀ L, x₀ ≤ L → |f L - h L| ≤ C * g L) :
    (fun L => f L - h L) =O[atTop] fun L => log L / L ^ n := by
  refine IsBigO.trans (IsBigO.of_bound |C| ?_) hg
  filter_upwards [eventually_ge_atTop x₀] with L hL
  rw [norm_eq_abs, norm_eq_abs, ← abs_mul]
  exact (h' L hL).trans (le_abs_self _)

/-- **`E` for large `L`** in the calculus. -/
theorem far_funE (hK : 0 < K) : Far 1 0 1 (2 - 2 * K) (K - 2) (-3 * K ^ 2 + 16 * K - 7)
    (K ^ 2 - 8 * K + 6) (funE K) := by
  refine Far.change ?_ (of_bound far_four.isBigO fun L hL => funE_moments hK hL)
  refine Far.to ((((far_one.add (far_two.pad.smul (-K))).add ((far_three.mulL.pad.smul (2 * K)).add
    (far_three.pad.pad.smul (K ^ 2)))).add (far_four.mulL.pad.pad.smul (-6 * K ^ 2))).add
      (far_five.mulL.mulL.pad.pad.smul (6 * K ^ 2))) (.of_forall fun L => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ring

/-- **`Q` for large `L`** in the calculus. -/
theorem far_funQ (hK : 0 < K) : Far 2 (loopJ K / 2) 0 (-2 - (K + 6) / 2 * loopJ K) 2
    ((21 - 3 * K) + (K ^ 2 + 10 * K + 30) / 2 * loopJ K) (-18) (funQ K) := by
  refine Far.change ?_ (of_bound (far_mixed_four hK).isBigO fun L hL => funQ_moments hK hL)
  refine Far.to (((((far_mixed_one hK).add ((far_mixed_two hK).pad.smul (-K))).add
    (((far_mixed_three hK).mulL.pad.smul (2 * K)).add
      ((far_mixed_three hK).pad.pad.smul (K ^ 2)))).add
        ((far_mixed_four hK).mulL.pad.pad.smul (-6 * K ^ 2))).add
          ((far_mixed_five hK).mulL.mulL.pad.pad.smul (6 * K ^ 2))) (.of_forall fun L => ?_)
            ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  all_goals field_simp; ring

/-- **`N` for large `L`** in the calculus. -/
theorem far_funN (hK : 0 < K) : Far 0 0 0 (-2 * K) (2 * K) (-(K * (5 * K - 12)))
    (2 * K * (K - 4)) (funN K) := by
  refine Far.change ?_ (of_bound far_three.isBigO fun L hL => funN_moments hK hL)
  refine Far.to ((((far_two.mulL.pad.smul (2 * K)).add ((far_three.pad.pad.pad.smul (K ^ 3)).add
    (far_three.mulL.pad.pad.smul (-4 * K ^ 2)))).add ((far_four.mulL.mulL.pad.pad.smul
      (6 * K ^ 2)).add (far_four.mulL.pad.pad.pad.smul (-6 * K ^ 3)))).add
        (far_five.mulL.mulL.pad.pad.pad.smul (6 * K ^ 3))) (.of_forall fun L => ?_)
          ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ring

/-- **`F / L` for large `L`** in the calculus. -/
theorem far_funF (hK : 0 < K) : Far 0 0 0 0 (2 * K) (-(K * (K - 4))) (-4 * K)
    (fun L => funF K L / L ^ 1) := by
  have h : (fun L => funF K L / L ^ 1 - (2 * K * L * moment 1 L +
      (-2 * K ^ 2 * L - K ^ 3) * moment 2 L +
      (2 * K ^ 2 * L ^ 2 + 14 * K ^ 3 * L - K ^ 4) * moment 3 L +
      (-36 * K ^ 3 * L ^ 2 + 6 * K ^ 4 * L) * moment 4 L +
      (-6 * K ^ 4 * L ^ 2 + 24 * K ^ 3 * L ^ 3) * moment 5 L) / L ^ 1) =O[atTop]
        fun L => log L / L ^ (0 + 3) := by
    have h1 := (of_bound far_two.isBigO fun L hL => funF_moments hK hL).mul
      (isBigO_refl (fun L : ℝ => 1 / L ^ 1) atTop)
    refine (h1.congr_left fun L => by ring).congr_right fun L => by ring
  refine Far.change ?_ h
  refine Far.to (((((far_one.pad.smul (2 * K)).add ((far_two.pad.pad.smul (-2 * K ^ 2)).add
    ((far_two.divL 1).pad.pad.pad.smul (-K ^ 3)))).add (((far_three.mulL.pad.pad.smul
      (2 * K ^ 2)).add (far_three.pad.pad.pad.smul (14 * K ^ 3))).add
        ((far_three.divL 1).pad.pad.pad.pad.smul (-K ^ 4)))).add
          ((far_four.mulL.pad.pad.pad.smul (-36 * K ^ 3)).add
            (far_four.pad.pad.pad.pad.smul (6 * K ^ 4)))).add
              ((far_five.mulL.pad.pad.pad.pad.smul (-6 * K ^ 4)).add
                (far_five.mulL.mulL.pad.pad.pad.smul (24 * K ^ 3)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    field_simp
    ring
  all_goals ring

/-- **`J` for large `L`.** -/
theorem loopJ_expand : (fun L => loopJ L -
    (2 * log L / L + (4 - 4 * log L) / L ^ 2 + (12 * log L - 14) / L ^ 3))
      =O[atTop] fun L => log L / L ^ 4 := by
  refine IsBigO.congr_left far_loopJ fun L => ?_
  simp only [tail]
  ring

/-- **`E` for large `L`.** -/
theorem funE_expand (hK : 0 < K) : (fun L => funE K L -
    (log L / L + ((K - 2) * log L + (2 - 2 * K)) / L ^ 2 +
      ((K ^ 2 - 8 * K + 6) * log L + (-3 * K ^ 2 + 16 * K - 7)) / L ^ 3))
      =O[atTop] fun L => log L / L ^ 4 := by
  refine IsBigO.congr_left (far_funE hK) fun L => ?_
  simp only [tail]
  ring

/-- **`Q` for large `L`.** -/
theorem funQ_expand (hK : 0 < K) : (fun L => funQ K L -
    (loopJ K / 2 / L ^ 2 + (2 * log L - 2 - (K + 6) / 2 * loopJ K) / L ^ 3 +
      (-18 * log L + (21 - 3 * K) + (K ^ 2 + 10 * K + 30) / 2 * loopJ K) / L ^ 4))
      =O[atTop] fun L => log L / L ^ 5 := by
  refine IsBigO.congr_left (far_funQ hK) fun L => ?_
  simp only [tail]
  ring

/-- **`N` for large `L`.** -/
theorem funN_expand (hK : 0 < K) : (fun L => funN K L -
    ((2 * K * log L - 2 * K) / L + (2 * K * (K - 4) * log L - K * (5 * K - 12)) / L ^ 2))
      =O[atTop] fun L => log L / L ^ 3 := by
  refine IsBigO.congr_left (far_funN hK) fun L => ?_
  simp only [tail]
  ring

/-- **`F` for large `L`.** -/
theorem funF_expand (hK : 0 < K) : (fun L => funF K L -
    (2 * K * log L + (-4 * K * log L - K * (K - 4)) / L))
      =O[atTop] fun L => log L / L ^ 2 := by
  have h := (isBigO_refl (fun L : ℝ => L) atTop).mul (far_funF hK)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with L hL
    simp only [tail]
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop 0] with L hL
    rw [zero_add]
    field_simp

/-! ### The function `A` -/

/-- The three elementary relations between the integrals over `s`. -/
theorem elementary (hK : 0 < K) (hL : 0 < L) : Flow.Elementary K L where
  mixed := Elem.funN_eq hK hL
  first := (Elem.integral_s_div hK hL).2
  zeroth := fun h => (Elem.integral_one_div hK hL h).2

/-- The derivative of `A` in `L`. -/
theorem funA_deriv (hK : 0 < K) (hL : 0 < L) (h : K ≠ L) : HasDerivAt (funA K)
    (-(funN K L / L ^ 1) + funE K L + K * (K + 4) * funQ K L - loopJ L / 2) L := by
  have h1 := Flow.hasDerivAt_funA hL hK h.symm (elementary hL hK)
  rw [show (fun L => funA L K) = funA K from funext fun L => funA_symm L K, funN_symm L K,
    funE_symm L K, funQ_symm L K] at h1
  simpa using h1

theorem model_deriv (a a' b b' : ℝ) (hL : 0 < L) :
    HasDerivAt (fun L => (a + a' * log L) / L + (b + b' * log L) / L ^ 2)
      ((a' - a - a' * log L) / L ^ 2 + (b' - 2 * b - 2 * b' * log L) / L ^ 3) L := by
  have hl := hasDerivAt_log hL.ne'
  refine ((((hl.const_mul a').const_add a).div (hasDerivAt_id L) hL.ne').add
    (((hl.const_mul b').const_add b).div (hasDerivAt_pow 2 L) (pow_pos hL 2).ne')).congr_deriv ?_
  simp only [id]
  field_simp
  push_cast
  ring

/-- **`A` for large `L`.** -/
theorem funA_expand (hK : 0 < K) : (fun L => funA K L -
    ((K * log L + K - K * (K + 4) / 2 * loopJ K) / L +
      (-(K * (K + 8) / 2) * log L - K ^ 2 / 4 + K * (K + 4) * (K + 6) / 4 * loopJ K) / L ^ 2))
      =O[atTop] fun L => log L / L ^ 3 := by
  obtain ⟨a, ha⟩ : ∃ a, a = K - K * (K + 4) / 2 * loopJ K := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -K ^ 2 / 4 + K * (K + 4) * (K + 6) / 4 * loopJ K := ⟨_, rfl⟩
  have e : (fun L => funA K L - ((K * log L + K - K * (K + 4) / 2 * loopJ K) / L +
      (-(K * (K + 8) / 2) * log L - K ^ 2 / 4 + K * (K + 4) * (K + 6) / 4 * loopJ K) / L ^ 2)) =
      fun L => funA K L -
        ((a + K * log L) / L + (b + -(K * (K + 8) / 2) * log L) / L ^ 2) := by
    funext L
    rw [ha, hb]
    ring
  rw [e]
  refine primitive_decay (δ := fun L => (-(funN K L / L ^ 1) + funE K L +
    K * (K + 4) * funQ K L - loopJ L / 2) - ((K - a - K * log L) / L ^ 2 +
      (-(K * (K + 8) / 2) - 2 * b - 2 * -(K * (K + 8) / 2) * log L) / L ^ 3)) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop K, eventually_gt_atTop 0] with L hKL hL
    exact (funA_deriv hK hL hKL.ne).sub (model_deriv _ _ _ _ hL)
  · have h : Far 1 0 0 (K - a) (-K) (-(K * (K + 8) / 2) - 2 * b) (K * (K + 8))
        (fun L => -(funN K L / L ^ 1) + funE K L + K * (K + 4) * funQ K L - loopJ L / 2) := by
      refine Far.to (((((far_funN hK).divL 1).smul (-1)).add (far_funE hK)).add
        (((far_funQ hK).pad.smul (K * (K + 4))).add (far_loopJ.smul (-1 / 2))))
          (.of_forall fun L => ?_) ?_ ?_ ?_ ?_ ?_ ?_
      · ring
      all_goals first | ring1 | (simp only [ha, hb]; ring1)
    refine IsBigO.congr_left h fun L => ?_
    simp only [tail]
    ring
  · have h1 : Tendsto (fun L : ℝ => log L / L ^ 1) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := ((term_small a K (le_refl 1)).add
      (term_small b (-(K * (K + 8) / 2)) one_le_two)).trans_tendsto h1
    simpa using (far_A hK.le).sub h2

end

end QED.FourLoop.DressedLoop.Num.Expand

end
