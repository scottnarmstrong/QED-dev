/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.GradeSlope
public import QED.FourLoop.Passage.RowSingularPoints
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transport over the zeros of the divisor

The normalized product uses the polynomial quotients and is differentiable
through the zeros. The derivative estimate extends over any finite exceptional set.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded

open Polynomial QED.FourLoop.Passage QED.FourLoop.Passage.Leg
open QED.FourLoop.GroupV.LegsB QED.FourLoop.GroupV.LegsB.Ratio

noncomputable section

/-- The point corresponding to local coordinate minus one. -/
def left (L : LegData) : ℝ := ((L.C : ℝ) - L.R) / L.Q

/-- The point corresponding to local coordinate one. -/
def right (L : LegData) : ℝ := ((L.C : ℝ) + L.R) / L.Q

variable {N : ℕ} {S : List Col} {L : LegData} {e a : ℕ} {b : ℕ → ℕ}
  {f : ℤ[X]} {F F' : ℤ} {G G' : ℝ → Fin N → ℝ}

private theorem length_chart (hQ : 0 < L.Q) (hR : 0 < L.R) :
    left L < right L ∧ right L - left L = 2 * L.R / (L.Q : ℝ) ∧
    ∀ t ∈ Set.Ioo (left L) (right L), |L.z t| ≤ 1 := by
  have hq : 0 < (L.Q : ℝ) := by exact_mod_cast hQ
  have hr : 0 < (L.R : ℝ) := by exact_mod_cast hR
  unfold left right
  refine ⟨(div_lt_div_iff_of_pos_right hq).mpr (by linarith), ?_, ?_⟩
  · ring
  · rintro t ⟨ht, ht'⟩
    rw [div_lt_iff₀ hq] at ht
    rw [lt_div_iff₀ hq] at ht'
    rw [LegData.z, abs_le, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor <;> linarith

private theorem finite_zeros (hQ : 0 < L.Q) (hR : 0 < L.R) (hf : f ≠ 0) :
    {t : ℝ | aeval (L.z t) f = 0}.Finite := by
  have inj : Function.Injective L.z := by
    intro x y h
    have hq : (L.Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hr : (L.R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    rw [LegData.z, LegData.z, div_left_inj' hr, sub_left_inj] at h
    exact mul_left_cancel₀ hq h
  exact ((f.rootSet_finite ℝ).preimage inj.injOn).subset fun _ hz =>
    (mem_rootSet_of_ne hf).mpr hz

/-- The absolute difference of the endpoint values is bounded by the graded slope times
the chart length when the contracted equation holds outside a finite exceptional set. -/
theorem transport (P : ℕ) {B : Fin N → ℝ} {E : Set ℝ}
    (hQ : 0 < L.Q) (hR : 0 < L.R) (hf : f ≠ 0)
    (h : RangeOk L (spec L e a F F') f b 0 N S) (hE : E.Finite)
    (hg : ∀ t ∈ Set.Icc (left L) (right L), HasDerivAt G (G' t) t)
    (ha : ∀ t ∈ Set.Ioo (left L) (right L), t ∉ E → aeval (L.z t) f ≠ 0 →
      Contract (products L S) (sums L S) (L.z t) (G t) (G' t))
    (hb : ∀ t ∈ Set.Ioo (left L) (right L), t ∉ E → ∀ i, |G t i| ≤ B i) :
    |product f (products L S) L.z G (2 ^ P * L.Q ^ L.D) (right L) -
      product f (products L S) L.z G (2 ^ P * L.Q ^ L.D) (left L)| ≤
      (∑ i : Fin N, (b i : ℝ) * B i) / (L.R * (2 ^ P * L.Q ^ L.D)) *
        (2 * L.R / (L.Q : ℝ)) := by
  let y := product f (products L S) L.z G (2 ^ P * L.Q ^ L.D)
  have hd (t : ℝ) (ht : t ∈ Set.Icc (left L) (right L)) :
      HasDerivAt y (deriv y t) t := by
    apply DifferentiableAt.hasDerivAt
    exact (HasDerivAt.div_const (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((((quotient f (products L S i)).hasDerivAt_aeval (L.z t)).comp t
        (hasDerivAt_z L t)).mul (hasDerivAt_pi.mp (hg t ht) i)))
      (2 ^ P * (L.Q : ℝ) ^ L.D)).differentiableAt
  obtain ⟨hl, hdif, hz⟩ := length_chart hQ hR
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope y (deriv y) hl
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  let K := (∑ i : Fin N, (b i : ℝ) * B i) / (L.R * (2 ^ P * L.Q ^ L.D))
  have hk : |deriv y t| ≤ K := by
    refine abs_le_of_hasDerivAt_off_finite isOpen_Ioo (hE.union (finite_zeros hQ hR hf))
      (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
      (continuousOn_const (c := K)) ?_ ht
    intro x hx hx'
    have hu : x ∉ E := fun h => hx' (Or.inl h)
    have hn : aeval (L.z x) f ≠ 0 := fun h => hx' (Or.inr h)
    obtain ⟨d, hd', hbound⟩ := slope_of_range P hQ hR hf h (hz x hx) hn
      (hg x (Set.Ioo_subset_Icc_self hx)) (ha x hx hu hn) (hb x hx hu)
    rw [(hd x (Set.Ioo_subset_Icc_self hx)).unique hd']
    exact hbound
  rw [he, abs_div, abs_of_pos (sub_pos.mpr hl)] at hk
  rw [← hdif]
  exact (div_le_iff₀ (sub_pos.mpr hl)).mp hk

/-- With integer envelopes the endpoint difference is at most the exact rational charge. -/
theorem transport_bill (P : ℕ) {A : ℕ → ℕ} {cap : ℕ} {E : Set ℝ}
    (hQ : 0 < L.Q) (hR : 0 < L.R) (hf : f ≠ 0) (hc : 0 < cap)
    (h : RangeOk L (spec L e a F F') f b 0 N S) (hE : E.Finite)
    (hg : ∀ t ∈ Set.Icc (left L) (right L), HasDerivAt G (G' t) t)
    (ha : ∀ t ∈ Set.Ioo (left L) (right L), t ∉ E → aeval (L.z t) f ≠ 0 →
      Contract (products L S) (sums L S) (L.z t) (G t) (G' t))
    (hb : ∀ t ∈ Set.Ioo (left L) (right L), t ∉ E → ∀ i, |G t i| ≤ (A i : ℝ) / cap) :
    |product f (products L S) L.z G (2 ^ P * L.Q ^ L.D) (right L) -
      product f (products L S) L.z G (2 ^ P * L.Q ^ L.D) (left L)| ≤
      2 * (bill b A N : ℝ) / (cap * (2 ^ P * L.Q ^ L.D) * L.Q) := by
  refine (transport P hQ hR hf h hE hg ha hb).trans_eq ?_
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  rw [bill_eq]
  push_cast
  field_simp

end

end QED.FourLoop.GroupV.LegsGraded
