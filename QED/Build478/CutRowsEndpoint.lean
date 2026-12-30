/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsSound
public import QED.FourLoop.Passage.RowEndLimitLeg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The exact further rows and their rates for the finite endpoint readout -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Filter Topology Finset
open QED.FourLoop.Passage
open QED.FourLoop.Passage.Leg

noncomputable section

variable {N : ℕ}

/-- The function represented by a Laurent polynomial row. -/
def approx (H : ℝ → Fin N → ℝ) (s : ℕ) (R : Fin N → ℝ[X]) (t : ℝ) : ℝ :=
  (∑ j, (R j).eval t * H t j) / t^s

/-- A Laurent approximation has an error of order `M` when the functions in the row are bounded. -/
theorem Rep.error_bound {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s M : ℕ}
    {R : Fin N → ℝ[X]} (h : Rep H Y s (s+M) R)
    (hB : ∀ j, ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |H t j| ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), |approx H s R t - Y t| ≤ C * t^M := by
  obtain ⟨ρ, hρ, heq⟩ := h
  choose K hK using hB
  let C (j : Fin N) := |ρ j 0|+1
  have hC (j : Fin N) : 0 ≤ C j := by dsimp [C]; positivity
  refine ⟨∑ j, C j * |K j|, sum_nonneg (fun j _ => mul_nonneg (hC j) (abs_nonneg _)), ?_⟩
  have hρB : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, |ρ j t| ≤ C j :=
    (eventually_all.2 fun j => (hρ j).continuousAt.tendsto.abs.eventually_le_const
      (lt_add_one |ρ j 0|)).filter_mono nhdsWithin_le_nhds
  filter_upwards [heq, isGoodEnd_zero.pos, hρB, eventually_all.2 hK] with t ht hpos hrt hKt
  have herr : Y t - approx H s R t = t^M * ∑ j, ρ j t * H t j := by
    apply mul_left_cancel₀ (pow_ne_zero s hpos.ne')
    rw [mul_sub, approx, mul_div_cancel₀ _ (pow_ne_zero s hpos.ne'), ht]
    simp only [add_mul, sum_add_distrib, pow_add, mul_assoc, ← mul_sum]
    ring
  rw [abs_sub_comm, herr, abs_mul, abs_pow, abs_of_pos hpos, mul_comm]
  refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (pow_nonneg hpos.le _)
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hrt j) ((hKt j).trans (le_abs_self _)) (abs_nonneg _) (hC j)

/-- A proved size of the physical function is inherited by the approximate row if the error
power is at least the required exponent. -/
theorem Rep.inherit_rate {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s M : ℕ}
    {R : Fin N → ℝ[X]} {r : ℝ} (h : Rep H Y s (s+M) R)
    (hB : ∀ j, ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |H t j| ≤ K)
    (hY : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |Y t| ≤ K * t^r)
    (hr : r ≤ (M : ℝ)) : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |approx H s R t| ≤ C * t^r := by
  obtain ⟨C, hC, he⟩ := h.error_bound hB
  obtain ⟨K, hK⟩ := hY
  refine ⟨C + K, ?_⟩
  filter_upwards [he, hK, eventually_rpow_le_rpow hr] with t h1 h2 h3
  have h4 : t^M ≤ t^r := by simpa only [Real.rpow_natCast] using h3
  calc
    |approx H s R t| = |approx H s R t - Y t + Y t| := by rw [sub_add_cancel]
    _ ≤ |approx H s R t - Y t| + |Y t| := abs_add_le _ _
    _ ≤ C * t^M + K * t^r := add_le_add h1 h2
    _ ≤ (C+K) * t^r := by rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left h4 hC) le_rfl

/-- A size with nonnegative exponent and a possible constant gives an ordinary bound. -/
theorem bounded_of_rate {H : ℝ → ℝ} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |H t - c| ≤ K * t^r) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |H t| ≤ K := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K| + |c|, ?_⟩
  filter_upwards [hK, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t h1 h2
  have h3 : t^r ≤ 1 := Real.rpow_le_one h2.1.le h2.2.le hr
  have h4 : |H t-c| ≤ |K| := h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
    (Real.rpow_nonneg h2.1.le _)).trans (by simpa using mul_le_mul_of_nonneg_left h3 (abs_nonneg K)))
  calc
    |H t| = |H t-c+c| := by rw [sub_add_cancel]
    _ ≤ |H t-c| + |c| := abs_add_le _ _
    _ ≤ _ := add_le_add h4 le_rfl

/-- The monomial denominator and the cleared numerators of the endpoint row agree with the
rational polynomials of the Laurent representation. -/
def endpointLink (N s D : ℕ) (r : ℕ → FracPoly) (X : Further) : Bool :=
  (0 < D) && (X.1 == shiftL s [D]) && (List.range N).all fun j =>
    (0 < (r j).den) && (smulL (D : ℤ) (r j).num == smulL ((r j).den : ℤ) (X.get j))

/-- The link check gives the exact identity of the endpoint further row with the Laurent row. -/
theorem endpointLink_sound {s D : ℕ} {r : ℕ → FracPoly} {X : Further}
    (h : endpointLink N s D r X = true) :
    intPoly X.1 = C (D : ℝ) * Polynomial.X^s ∧ 0 < D ∧
      (∀ j : Fin N, (r j).poly = C ((D : ℝ)⁻¹) * intPoly (X.get j)) := by
  simp only [endpointLink, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hD, hL⟩, hR⟩ := h
  refine ⟨?_, hD, fun j => ?_⟩
  · rw [hL, intPoly_shift]
    simp only [intPoly, polL_cons, polL_nil, mul_zero, add_zero, map_C]
    change Polynomial.X^s * C (((D : ℕ) : ℤ) : ℝ) = C (D : ℝ) * Polynomial.X^s
    push_cast
    ring
  · obtain ⟨hj, he⟩ := (Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp hR j.val (List.mem_range.mpr j.isLt))
    have hh := congrArg intPoly (eq_of_beq he)
    simp only [intPoly, polL_smulL, Polynomial.map_mul, map_C] at hh
    have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hr : ((r j).den : ℝ) ≠ 0 := by exact_mod_cast (of_decide_eq_true hj).ne'
    have hD' : C (D : ℝ) ≠ 0 := C_ne_zero.mpr hd
    have hr' : C ((r j).den : ℝ) ≠ 0 := C_ne_zero.mpr hr
    have hh' : C (D : ℝ) * intPoly (r j).num = C ((r j).den : ℝ) * intPoly (X.get j) := hh
    have hnum : C ((r j).den : ℝ) * (r j).poly = intPoly (r j).num := by
      rw [FracPoly.poly, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hr, C_1, one_mul]
    have hinv : C (D : ℝ) * (C ((D : ℝ)⁻¹) * intPoly (X.get j)) = intPoly (X.get j) := by
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hd, C_1, one_mul]
    apply mul_left_cancel₀ (mul_ne_zero hD' hr')
    calc
      _ = C (D : ℝ) * intPoly (r j).num := by rw [mul_assoc, hnum]
      _ = C ((r j).den : ℝ) * intPoly (X.get j) := hh'
      _ = _ := by rw [mul_comm (C (D : ℝ)), mul_assoc, hinv]


/-- The function represented exactly by the numerator and denominator of a further row. -/
def cutFurtherValue (X : Further) (H : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  (∑ j : Fin N, evp (X.get j) t * H t j) / evp X.1 t

/-- The linked further row has the exact cleared identity and the size required by the endpoint. -/
theorem endpoint_further {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s M D : ℕ}
    {r : ℕ → FracPoly} {X : Further} {rate : ℝ}
    (hrep : Rep H Y s (s+M) (fun j => (r j).poly))
    (hlink : endpointLink N s D r X = true)
    (hB : ∀ j, ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |H t j| ≤ K)
    (hY : ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |Y t| ≤ K * t^rate)
    (hr : rate ≤ (M : ℝ)) :
    IsCombination (𝓝[>] (0 : ℝ)) H (cutFurtherValue X H) X ∧
      ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |cutFurtherValue X H t| ≤ K * t^rate := by
  obtain ⟨hL, hD, hR⟩ := endpointLink_sound hlink
  have hl (t : ℝ) : evp X.1 t = (D : ℝ) * t^s := by
    rw [← eval_intPoly, hL, eval_mul, eval_pow, eval_X, eval_C]
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have he : (cutFurtherValue X H) =ᶠ[𝓝[>] (0 : ℝ)] approx H s (fun j => (r j).poly) := by
    filter_upwards [isGoodEnd_zero.pos] with t ht
    simp only [cutFurtherValue, approx, hl, ← eval_intPoly, hR, eval_mul, eval_C, mul_assoc, ← mul_sum]
    field_simp
  refine ⟨?_, ?_⟩
  · filter_upwards [isGoodEnd_zero.pos] with t ht
    exact mul_div_cancel₀ _ (by rw [hl]; exact mul_ne_zero hd (pow_ne_zero _ ht.ne'))
  · obtain ⟨K, hK⟩ := hrep.inherit_rate hB hY hr
    refine ⟨K, ?_⟩
    filter_upwards [he, hK] with t ht hKt
    rwa [ht]

end

end QED.FourLoop.GroupV.CutRows
