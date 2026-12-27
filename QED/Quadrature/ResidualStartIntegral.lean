/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.ResidualStart
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The integral over the panel at a singular end point

The integrand is a linear form in the solution whose coefficients have a pole of order `k` at
`t = 0`. The solution is known up to an error of the order `t ^ k`, so that the integrand is known
up to a bounded error. Its approximate primitives are tested like the equations of the system.
-/

@[expose] public section
namespace QED.Quadrature.Residual
open Polynomial Finset Set Filter Topology MeasureTheory

noncomputable section

/-- **The residual of one equation**, whose unknown function need not be among the `P`. -/
theorem row_sound {b a w q n p N : ℕ} {D c : Code} {P : List Code} {r : Row}
    (hN : P.length = N) (h : row b a w q n D P c r = true) {x : ℝ} (hx : |x| ≤ 1) :
    |val b 0 D x * der a p c x -
        ∑ j : Fin N, val b 0 (r.terms.getD j nil) x * val a p (P.getD j nil) x -
          val a p r.f x| ≤ n * 2 ^ r.e / 2 ^ p * |x| ^ q := by
  have hs := aeval_le (close_sound (S := crossPoly b a r.terms P + poly a r.f) (fun hw => ?_)
    (fun k => ?_) h) hx
  · rw [map_sub, map_mul, map_mul, map_add, aeval_cross, hN, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval x (poly b (r.terms.getD j nil)) * aeval x (poly a (P.getD j nil)))] at hs
    have hp : (0 : ℝ) < 2 ^ p := by positivity
    rw [show (n : ℝ) * 2 ^ r.e / 2 ^ p * |x| ^ q = n * 2 ^ r.e * |x| ^ q / 2 ^ p by ring,
      le_div_iff₀ hp]
    refine le_trans (le_of_eq ?_) hs
    rw [← abs_of_pos hp, ← abs_mul]
    congr 1
    simp only [val, der, pow_zero, div_one, map_one, one_mul, sub_mul, sum_mul]
    have hsum : ∀ j : Fin N, aeval x (poly b (r.terms.getD j nil)) *
        (aeval x (poly a (P.getD j nil)) / 2 ^ p) * 2 ^ p =
        aeval x (poly b (r.terms.getD j nil)) * aeval x (poly a (P.getD j nil)) := by
      intro j; field_simp
    rw [sum_congr rfl fun j _ => hsum j]
    field_simp
    ring
  · have h1 := cross_value hw b a r.terms P
    have h2 := value hw a r.f
    rw [eval_add, ← h1, ← h2]
    simp only [Nat.add_eq]; push_cast; ring
  · rw [coeff_add]
    have h1 := cross_le b a r.terms P k
    have h2 := coeff_poly_le a r.f k
    simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq]
    push_cast at h1 ⊢
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem lval_replicate (k : ℕ) (E : List ℤ) (t : ℝ) :
    lval (List.replicate k 0 ++ E) t = t ^ k * lval E t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, lval_cons, ih, pow_succ]; push_cast; ring

theorem continuous_lval_start (l : List ℤ) : Continuous (lval l) := by
  induction l with
  | nil => exact continuous_const
  | cons c l ih => exact continuous_const.add (continuous_id.mul ih)

/-- The combination of the approximate primitives. -/
def prim {S : ℕ} (a p : ℕ) (J : Fin S → Code) (κ : Fin S → ℝ) (r t : ℝ) : ℝ :=
  ∑ σ, κ σ * val a p (J σ) ((t - 0) / r)

/-- The constant of the error of the integrand. -/
def primErr (k n p g e len w : ℕ) (r m μ K L B : ℝ) : ℝ :=
  L * w * B + K * (n * 2 ^ e / 2 ^ p) * g / (r * m ^ len * μ) / r ^ k

/-- **The integral over the panel at a singular end point.** -/
theorem start_integral {S b a wd n p g k δ x y s : ℕ} {H H₁ : ℤ} {m m₁ : ℕ} {D : Code}
    {P : Fin S → List Code} {J : Fin S → Code} {ρ : Row} {w : List ℕ} {E : List ℤ}
    {l : List (List ℤ)} {Y : ℝ → Fin w.length → ℝ} {κ : Fin S → ℝ} {K B : ℝ}
    (hw : 0 < w.length) (hY : ContinuousOn Y (Ioc (0 : ℝ) (H / m)))
    (h0 : (Nat.ble 1 m && Nat.ble 1 m₁ && Nat.ble 1 y && Nat.ble 1 δ && Nat.ble 1 s &&
      Nat.ble 1 g && decide (0 < H) && decide (0 < H₁) && decide (2 * H₁ * s * m = H * m₁) &&
      Nat.beq ρ.f.len 0) = true)
    (hP : ∀ σ, (P σ).length = w.length)
    (h1 : ∀ σ, row b a wd k n D (P σ) (J σ) ρ = true)
    (h2 : matchAll b g 0 H m D [ρ] (List.replicate k 0 ++ E) [l] = true)
    (h3 : rateAll 0 H₁ m₁ δ x y w E [l] s = true)
    (hκ : ∑ σ, |κ σ| ≤ K)
    (he : ∀ t ∈ Ioc (0 : ℝ) (H / m), ∀ i,
      |Y t i - mix a p P κ (H / m) t i| ≤ (w.getD i 0 : ℝ) * (B * t ^ k)) :
    IntegrableOn (fun t => ∑ j, gmat (List.replicate k 0 ++ E) [l] t ⟨0, hw⟩ j * Y t j)
        (Ioc (0 : ℝ) (H / m)) ∧
      |(∫ t in Ioc (0 : ℝ) (H / m),
          ∑ j, gmat (List.replicate k 0 ++ E) [l] t ⟨0, hw⟩ j * Y t j) -
        ∑ σ, κ σ * (val a p (J σ) 1 - val a p (J σ) 0)| ≤
      primErr k n p g ρ.e (k + E.length) (w.getD 0 0) (H / m) m (m₁ * δ / m₁ ^ E.length) K (x / y) B
        * (H / m) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hm₁⟩, hy⟩, hδ⟩, hs⟩, hg⟩, hH⟩, hH₁⟩, hr⟩, hf⟩ := h0
  replace hm : 0 < m := Nat.le_of_ble_eq_true hm
  replace hm₁ : 0 < m₁ := Nat.le_of_ble_eq_true hm₁
  replace hy : 0 < y := Nat.le_of_ble_eq_true hy
  replace hδ : 0 < δ := Nat.le_of_ble_eq_true hδ
  replace hs : 0 < s := Nat.le_of_ble_eq_true hs
  replace hg : 0 < g := Nat.le_of_ble_eq_true hg
  replace hf : ρ.f.len = 0 := Nat.eq_of_beq_eq_true hf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm₁' : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hr' : (((0 : ℤ) : ℝ) + 2 * H₁ * s) / m₁ = H / m := by
    rw [div_eq_div_iff hm₁'.ne' hm'.ne', Int.cast_zero, zero_add]; exact_mod_cast hr
  set r : ℝ := H / m with hrdef
  have hr0 : 0 < r := by positivity
  set μ : ℝ := m₁ * δ / m₁ ^ E.length with hμ
  have hμ0 : 0 < μ := by positivity
  have key := rateAll_sound hm₁ hy hδ hH₁ hs h3
  rw [hr', Int.cast_zero, zero_div] at key
  set i₀ : Fin w.length := ⟨0, hw⟩
  set F : ℝ → ℝ := fun t => ∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * Y t j with hF
  have lowE : ∀ t ∈ Ioc (0 : ℝ) r, μ ≤ |lval E t| := by
    intro t ht
    have h := (key t ⟨ht.1.le, ht.2⟩).1
    rw [hμ, div_le_iff₀ (by positivity)]
    linarith
  have spl (t : ℝ) (j : Fin w.length) :
      gmat (List.replicate k 0 ++ E) [l] t i₀ j = gmat E [l] t i₀ j / t ^ k := by
    rw [gmat, gmat, lval_replicate, div_div, mul_comm]
  -- the derivative of the approximate primitive
  have hder (t : ℝ) : HasDerivAt (prim a p J κ r)
      (∑ σ, κ σ * (der a p (J σ) ((t - 0) / r) / r)) t :=
    HasDerivAt.fun_sum fun σ _ => (hasDerivAt_scaled a p (J σ) 0 r t).const_mul (κ σ)
  set f' : ℝ → ℝ := fun t => ∑ σ, κ σ * (der a p (J σ) ((t - 0) / r) / r) with hf'
  have cf' : Continuous f' := by
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul (Continuous.div_const ?_ _)
    have : Continuous (der a p (J σ)) := (Polynomial.continuous_aeval _).div_const _
    exact this.comp (by fun_prop)
  set Q := primErr k n p g ρ.e (k + E.length) (w.getD 0 0) r m μ K (x / y) B with hQ
  have bound : ∀ t ∈ Ioc (0 : ℝ) r, ‖F t - f' t‖ ≤ Q := by
    intro t ht
    have ht0 := ht.1
    have tk : 0 < t ^ k := pow_pos ht0 k
    have hX0 : 0 < (t - 0) / r := by rw [sub_zero]; exact div_pos ht.1 hr0
    have hX : |(t - 0) / r| ≤ 1 := by
      rw [abs_of_pos hX0, sub_zero]; exact (div_le_one hr0).mpr ht.2
    have hB0 : 0 ≤ B * t ^ k ∨ (w.getD 0 0) = 0 := by
      rcases Nat.eq_zero_or_pos (w.getD 0 0) with h | h
      · exact .inr h
      · refine .inl (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he t ht i₀)) ?_)
        exact_mod_cast h
    -- the error of the solution
    have s1 : |∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * (Y t j - mix a p P κ r t j)| ≤
        x / y * (w.getD 0 0 : ℝ) * B := by
      calc _ ≤ ∑ j : Fin w.length, |gmat E [l] t i₀ j| / t ^ k *
              ((w.getD j 0 : ℝ) * (B * t ^ k)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
            rw [abs_mul, spl, abs_div, abs_of_pos tk]
            exact mul_le_mul_of_nonneg_left (he t ht j) (by positivity)
        _ = (∑ j : Fin w.length, |gmat E [l] t i₀ j| * (w.getD j 0 : ℝ)) * B := by
            rw [sum_mul]; refine sum_congr rfl fun j _ => ?_; field_simp
        _ ≤ _ := by
            have h5 := (key t ⟨ht.1.le, ht.2⟩).2 i₀
            by_cases hB : 0 ≤ B
            · exact mul_le_mul_of_nonneg_right h5 hB
            · have hw0 : ∀ j : Fin w.length, (w.getD j 0 : ℝ) = 0 := by
                intro j
                by_contra hne
                have hj : (0 : ℝ) < (w.getD j 0 : ℝ) :=
                  lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
                have := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (he t ht j)) hj
                exact hB (nonneg_of_mul_nonneg_left this tk)
              have := hw0 i₀
              rw [sum_eq_zero fun j _ => by rw [hw0 j, mul_zero]]
              simp only [i₀] at this
              rw [this]; simp
    -- the residual
    have hD1 : g * |val b 0 D ((t - 0) / r)| = m ^ (k + E.length) * (t ^ k * |lval E t|) := by
      have h' : (matchOne b g (m : ℤ) 0 H m D (List.replicate k 0 ++ E) &&
        matchRows b g (List.replicate k 0 ++ E).length 0 H m [ρ] [l]) = true := h2
      rw [Bool.and_eq_true] at h'
      have h6 := matchOne_sound hm h'.1 ((t - 0) / r)
      have ht' : (((0 : ℤ) : ℝ) + H * ((t - 0) / r)) / m = t := by
        rw [hrdef]; field_simp; simp
      rw [ht', Int.cast_natCast, lval_replicate, List.length_append, List.length_replicate] at h6
      have h7 := congrArg abs (mul_left_cancel₀ hm'.ne' h6)
      rwa [abs_mul, abs_mul, abs_mul, abs_of_pos hg', abs_of_pos tk,
        abs_of_pos (pow_pos hm' _)] at h7
    have hD2 : m ^ (k + E.length) * (t ^ k * μ) / g ≤ |val b 0 D ((t - 0) / r)| := by
      rw [div_le_iff₀ hg', mul_comm (|_|), hD1]
      have := lowE t ht
      gcongr
    have hD3 : 0 < |val b 0 D ((t - 0) / r)| := lt_of_lt_of_le (by positivity) hD2
    have one (σ : Fin S) : |der a p (J σ) ((t - 0) / r) / r -
        ∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * fn a p (P σ) 0 r t j| ≤
        n * 2 ^ ρ.e / 2 ^ p * g / (r * m ^ (k + E.length) * μ) / r ^ k := by
      have h7 := row_sound (p := p) (hP σ) (h1 σ) hX
      have e1 : val a p ρ.f ((t - 0) / r) = 0 := by simp [val, poly, hf]
      have e2 (j : Fin w.length) : val b 0 (ρ.terms.getD j nil) ((t - 0) / r) =
          gmat (List.replicate k 0 ++ E) [l] t i₀ j * (r * val b 0 D ((t - 0) / r)) := by
        have h8 := mat_eq hm hg hH h2 t i₀ j
        rw [Int.cast_zero, zero_div] at h8
        rw [← h8, mat, div_mul_cancel₀ _ (mul_ne_zero hr0.ne' (abs_pos.mp hD3))]
        rfl
      rw [e1, sub_zero] at h7
      have e3 : val b 0 D ((t - 0) / r) * der a p (J σ) ((t - 0) / r) -
          ∑ j : Fin w.length, val b 0 (ρ.terms.getD j nil) ((t - 0) / r) *
            val a p ((P σ).getD j nil) ((t - 0) / r) =
          (r * val b 0 D ((t - 0) / r)) * (der a p (J σ) ((t - 0) / r) / r -
            ∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * fn a p (P σ) 0 r t j) := by
        rw [mul_sub, mul_sum]
        congr 1
        · field_simp
        · refine sum_congr rfl fun j _ => ?_
          rw [e2, fn]; ring
      rw [e3, abs_mul, abs_mul, abs_of_pos hr0, abs_of_pos hX0, mul_comm,
        ← le_div_iff₀ (mul_pos hr0 hD3)] at h7
      refine h7.trans ?_
      calc (n : ℝ) * 2 ^ ρ.e / 2 ^ p * ((t - 0) / r) ^ k / (r * |val b 0 D ((t - 0) / r)|)
          ≤ n * 2 ^ ρ.e / 2 ^ p * ((t - 0) / r) ^ k /
            (r * (m ^ (k + E.length) * (t ^ k * μ) / g)) := by gcongr
        _ = _ := by rw [sub_zero, div_pow]; field_simp
    set B₁ : ℝ := n * 2 ^ ρ.e / 2 ^ p * g / (r * m ^ (k + E.length) * μ) / r ^ k with hB₁
    have hB₁0 : 0 ≤ B₁ := by positivity
    have s2 : |∑ σ, κ σ * (der a p (J σ) ((t - 0) / r) / r -
        ∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * fn a p (P σ) 0 r t j)| ≤ K * B₁ :=
      calc _ ≤ ∑ σ, |κ σ| * B₁ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (one σ) (abs_nonneg _))
        _ = (∑ σ, |κ σ|) * B₁ := (sum_mul _ _ _).symm
        _ ≤ K * B₁ := mul_le_mul_of_nonneg_right hκ hB₁0
    have e4 : F t - f' t =
        ∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * (Y t j - mix a p P κ r t j) -
        ∑ σ, κ σ * (der a p (J σ) ((t - 0) / r) / r -
          ∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * fn a p (P σ) 0 r t j) := by
      have e5 : ∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * mix a p P κ r t j =
          ∑ σ, κ σ * ∑ j, gmat (List.replicate k 0 ++ E) [l] t i₀ j * fn a p (P σ) 0 r t j := by
        simp only [mix, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun σ _ => sum_congr rfl fun j _ => by ring
      simp only [hF, hf', mul_sub, sum_sub_distrib, e5]
      ring
    rw [Real.norm_eq_abs, e4]
    refine (abs_sub _ _).trans ((add_le_add s1 s2).trans (le_of_eq ?_))
    rw [hQ, primErr, hB₁]; ring
  -- integrability
  have cF : ContinuousOn F (Ioc 0 r) := by
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ ?_
    · refine (continuous_lval_start _).continuousOn.div (continuous_lval_start _).continuousOn fun t ht => ?_
      rw [lval_replicate]
      exact mul_ne_zero (pow_pos ht.1 k).ne' (abs_pos.mp (hμ0.trans_le (lowE t ht)))
    · exact continuousOn_pi.mp hY j
  have if' : IntegrableOn f' (Ioc 0 r) :=
    (cf'.integrableOn_Icc (a := 0) (b := r)).mono_set Ioc_subset_Icc_self
  have iD : IntegrableOn (fun t => F t - f' t) (Ioc 0 r) :=
    Integrable.of_bound ((cF.sub cf'.continuousOn).aestronglyMeasurable measurableSet_Ioc) Q
      (ae_restrict_of_forall_mem measurableSet_Ioc bound)
  have iF : IntegrableOn F (Ioc 0 r) := by
    refine (iD.add if').congr (ae_of_all _ fun t => ?_)
    simp
  refine ⟨iF, ?_⟩
  have e6 : ∑ σ, κ σ * (val a p (J σ) 1 - val a p (J σ) 0) = ∫ t in Ioc 0 r, f' t := by
    rw [← intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hder t) (cf'.intervalIntegrable _ _), prim, prim, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [sub_zero, sub_zero, div_self hr0.ne', zero_div, mul_sub]
  rw [e6, ← integral_sub iF if', ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (by simp) bound).trans (le_of_eq ?_)
  rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr0.le]

end
end QED.Quadrature.Residual
end
