/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradePart
public import QED.FourLoop.Passage.RowLegFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Slope bounds from graded checks on ordinary legs

The product uses polynomial quotients. The differential equation is needed
only after contraction, at points where the common divisor does not vanish.
-/

public section

namespace QED.FourLoop.GroupV.LegsGraded

open Polynomial Finset QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB QED.FourLoop.GroupV.LegsB.Ratio

noncomputable section

/-- A polynomial with a checked coefficient sum obeys that bound on the unit interval. -/
theorem Graded.value {n e b : ℕ} {g : ℤ[X]} {x : ℝ} (h : Graded n e b g) (hx : |x| ≤ 1) :
    |aeval x g| ≤ b := by
  have hd : g.natDegree < n + 1 := by
    by_contra hn
    have hg : g = 0 := leadingCoeff_eq_zero.mp (h.1.2 g.natDegree (by omega))
    simp [hg] at hn
  rw [aeval_eq_sum_range' hd, sum_range_succ, h.1.2 n le_rfl, zero_smul, add_zero]
  have hb : (∑ k ∈ range n, |(g.coeff k : ℝ)|) ≤ b := by
    have ht : (↑(∑ k ∈ range n, (g.coeff k).natAbs) : ℝ) ≤ b := by exact_mod_cast h.2
    simpa using ht
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans hb)
  rw [zsmul_eq_mul, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

/-- Evaluate the two polynomial identities with the actual grade of this column. -/
theorem Certified.point {s : Spec} {f p m : ℤ[X]} {b : ℕ} {x : ℝ}
    (h : Certified s f p m b) (hf : f ≠ 0) (hx : |x| ≤ 1) :
    aeval x p = aeval x (quotient f p) * aeval x f ∧
    ∃ d : ℝ, |d| ≤ b ∧
      s.Q * aeval x (derivative (quotient f p)) * aeval x f + s.R * aeval x m =
        d * aeval x f := by
  obtain ⟨Z, g, he, _, hg, hid⟩ := h
  rw [quotient_eq hf he]
  refine ⟨by rw [he, map_mul], aeval x g, hg.value hx, ?_⟩
  have he' := congrArg (aeval x) hid
  simpa only [map_add, map_mul, eq_intCast, map_intCast, Int.cast_natCast,
    map_natCast] using he'

variable {ι : Type*} [Fintype ι]

/-- In a regular chart the derivative of the normalized product is bounded by the dot
product of the grades and component bounds divided by the radius and the scale. -/
theorem derivative_bound {s : Spec} {f : ℤ[X]} {p m : ι → ℤ[X]} {z : ℝ → ℝ} {t : ℝ}
    {G : ℝ → ι → ℝ} {G' A : ι → ℝ} {b : ι → ℕ} {scale : ℝ}
    (hf : f ≠ 0) (hR : 0 < (s.R : ℝ)) (hs : 0 < scale)
    (h : ∀ i, Certified s f (p i) (m i) (b i))
    (hz : HasDerivAt z (s.Q / (s.R : ℝ)) t) (hx : |z t| ≤ 1)
    (hn : aeval (z t) f ≠ 0) (hG : HasDerivAt G G' t)
    (ha : Contract p m (z t) (G t) G') (hA : ∀ i, |G t i| ≤ A i) :
    ∃ d, HasDerivAt (product f p z G scale) d t ∧
      |d| ≤ (∑ i, (b i : ℝ) * A i) / (s.R * scale) := by
  have hp := fun i => (h i).point hf hx
  choose d hd he using fun i => (hp i).2
  refine ⟨(∑ i, d i * G t i) / s.R / scale, ?_, ?_⟩
  · refine HasDerivAt.div_const (HasDerivAt.congr_deriv
      (HasDerivAt.fun_sum (u := univ) fun i _ =>
        ((((quotient f (p i)).hasDerivAt_aeval (z t)).comp t hz).mul
          (hasDerivAt_pi.1 hG i))) ?_) scale
    apply mul_right_cancel₀ hn
    apply mul_right_cancel₀ hR.ne'
    simp only [Function.comp_apply]
    rw [mul_right_comm ((∑ i, d i * G t i) / s.R) (aeval _ f) (s.R : ℝ),
      div_mul_cancel₀ _ hR.ne',
      sum_mul, sum_mul, sum_mul]
    unfold Contract at ha
    have step (i : ι) :
        (aeval (z t) (derivative (quotient f (p i))) * (s.Q / (s.R : ℝ)) * G t i +
          aeval (z t) (quotient f (p i)) * G' i) * aeval (z t) f * s.R =
        d i * G t i * aeval (z t) f +
          s.R * (aeval (z t) (p i) * G' i - aeval (z t) (m i) * G t i) := by
      rw [(hp i).1]
      field_simp
      linear_combination G t i * he i
    simp_rw [step]
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ha, sub_self, mul_zero, add_zero]
  · rw [div_div, abs_div, abs_of_pos (mul_pos hR hs)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hR hs).le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hd i) (hA i) (abs_nonneg _) (by positivity)

variable {N : ℕ} {S : List Col} {L : LegData} {e a : ℕ}
  {f : ℤ[X]} {F F' : ℤ} {t : ℝ} {G : ℝ → Fin N → ℝ} {G' B : Fin N → ℝ} {b : ℕ → ℕ}

/-- The checked ranges together give the graded slope bound in the original variable. -/
theorem slope_of_range (P : ℕ) (hQ : 0 < L.Q) (hR : 0 < L.R) (hf : f ≠ 0)
    (h : RangeOk L (spec L e a F F') f b 0 N S)
    (hx : |L.z t| ≤ 1) (hn : aeval (L.z t) f ≠ 0) (hg : HasDerivAt G G' t)
    (ha : Contract (products L S) (sums L S) (L.z t) (G t) G')
    (hb : ∀ i, |G t i| ≤ B i) :
    ∃ d, HasDerivAt (product f (products L S) L.z G (2 ^ P * L.Q ^ L.D)) d t ∧
      |d| ≤ (∑ i : Fin N, (b i : ℝ) * B i) / (L.R * (2 ^ P * L.Q ^ L.D)) := by
  have hR' : 0 < (L.R : ℝ) := by exact_mod_cast hR
  refine derivative_bound (s := spec L e a F F') (b := fun i : Fin N => b i)
    hf hR' (by positivity) ?_ (hasDerivAt_z L t) hx hn hg ha hb
  intro i
  simpa only [zero_add, products, sums] using h.2 i (by rw [h.1]; exact i.isLt)

/-- The fast Boolean test implies the normalized graded slope bound at every regular
point satisfying the contracted equation and the component bounds. -/
theorem slope_of_check {U : ITree Vals} {m₁ m₂ A D : ℕ}
    (P : ℕ) (hlen : S.length = N) (hQ : 0 < L.Q) (hR : 0 < L.R)
    (hpre : Prepared L U) (hv : L.v ≤ L.w) (hT : L.M ≤ 2 ^ L.T)
    (hm : sumTest S m₁ m₂ = true)
    (hw : Width (spec L e a F F') f (pBound L m₁) (rBound L m₁ m₂) A D)
    (hs : Room (spec L e a F F')) (ht : LegsGraded.part U S L e a F F' b 0 = true)
    (hx : |L.z t| ≤ 1) (hn : aeval (L.z t) f ≠ 0) (hg : HasDerivAt G G' t)
    (ha : Contract (products L S) (sums L S) (L.z t) (G t) G')
    (hb : ∀ i, |G t i| ≤ B i) :
    ∃ d, HasDerivAt (product f (products L S) L.z G (2 ^ P * L.Q ^ L.D)) d t ∧
      |d| ≤ (∑ i : Fin N, (b i : ℝ) * B i) / (L.R * (2 ^ P * L.Q ^ L.D)) :=
  slope_of_range P hQ hR hw.positive
    ⟨hlen, part_sound hpre hv hT hm hw hs ht⟩ hx hn hg ha hb

/-- The integer dot product counts the same terms as the sum over the function indices. -/
theorem bill_eq (b A : ℕ → ℕ) (n : ℕ) :
    bill b A n = ∑ i : Fin n, b i * A i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => b i * A i) n]
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

/-- A checked integer budget bounds the slope times the full chart length. -/
theorem slope_budget (P : ℕ) {cap price : ℕ} {A : ℕ → ℕ}
    (hQ : 0 < L.Q) (hR : 0 < L.R) (hf : f ≠ 0) (hc : 0 < cap) (hp : 0 < price)
    (h : RangeOk L (spec L e a F F') f b 0 N S)
    (ht : price * (2 * bill b A N) < cap * (2 ^ P * L.Q ^ L.D) * L.Q)
    (hx : |L.z t| ≤ 1) (hn : aeval (L.z t) f ≠ 0) (hg : HasDerivAt G G' t)
    (ha : Contract (products L S) (sums L S) (L.z t) (G t) G')
    (hb : ∀ i, |G t i| ≤ (A i : ℝ) / cap) :
    ∃ d, HasDerivAt (product f (products L S) L.z G (2 ^ P * L.Q ^ L.D)) d t ∧
      |d| * (2 * L.R / (L.Q : ℝ)) < 1 / (price : ℝ) := by
  obtain ⟨d, hd, hk⟩ := slope_of_range P hQ hR hf h hx hn hg ha hb
  refine ⟨d, hd, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk (by positivity)) ?_⟩
  simp_rw [← mul_div_assoc, ← sum_div]
  have he : (∑ i : Fin N, (b i : ℝ) * (A i : ℝ)) = bill b A N := by
    rw [bill_eq]
    push_cast
    rfl
  rw [he]
  have hm : (price : ℝ) * (2 * bill b A N) < cap * (2 ^ P * (L.Q : ℝ) ^ L.D) * L.Q := by
    exact_mod_cast ht
  field_simp
  convert hm using 1 <;> ring

end

end QED.FourLoop.GroupV.LegsGraded
