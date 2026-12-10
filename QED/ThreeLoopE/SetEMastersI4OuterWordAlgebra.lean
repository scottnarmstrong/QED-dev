/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterWord
public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic
import QED.ThreeLoopE.SetEMastersI4P1OuterHPLRate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Set (e), master I₄: the algebra of the reciprocal and ray words

The product is the usual shuffle. The zero expansion is either the
prescribed logarithmic monomial or zero. This also supplies uniqueness
when two primitives have the same derivative and zero expansion.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopE

variable {α : Type*} [DecidableEq α]

theorem i4_outer_eq_of_deriv_of_expansion {f g d : ℝ → ℝ} {P : Polynomial ℝ}
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (d x) x)
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (d x) x)
    (hf0 : I4OuterLogExpansion (𝓝[>] 0) f P)
    (hg0 : I4OuterLogExpansion (𝓝[>] 0) g P) :
    EqOn f g (Ioo 0 1) := by
  have he := i4_outer_log_expansion_sub hf0 hg0
  rw [sub_self, ← map_zero C] at he
  intro x hx
  have h := eq_of_hasDerivAt_zero_of_tendsto_right (F := fun u => f u - g u)
    zero_lt_one (fun u hu => by
      have hh := ((hf u hu).sub (hg u hu)).congr_deriv (sub_self _)
      exact hh.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
    (i4_outer_log_expansion_tendsto he) x hx
  exact sub_eq_zero.mp h

theorem i4_outer_eq_of_deriv_of_constant_coeff {f g d : ℝ → ℝ} {P Q : Polynomial ℝ}
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (d x) x)
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (d x) x)
    (hf0 : I4OuterLogExpansion (𝓝[>] 0) f P)
    (hg0 : I4OuterLogExpansion (𝓝[>] 0) g Q)
    (hcoeff : P.coeff 0 = Q.coeff 0) :
    EqOn f g (Ioo 0 1) := by
  intro x hx
  let F : ℝ → ℝ := f - g
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt F 0 t :=
    ((hf t ht).sub (hg t ht)).congr_deriv (sub_self _)
  have he : Tendsto F (𝓝[>] 0) (𝓝 (F x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact ((IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo) isPreconnected_Ioo
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv) ht hx).symm
  have h := i4_outer_finite_part_eq tendsto_log_nhdsGT_zero he
    (i4_outer_log_expansion_sub hf0 hg0)
  rw [coeff_sub, hcoeff, sub_self] at h
  exact sub_eq_zero.mp h

section Calculus

variable {K : α → ℝ → ℝ} {z : α}
variable (hz : ∀ t, K z t = t⁻¹)
variable (hc : ∀ a, ContinuousOn (K a) (Ioo 0 1))
variable (hb : ∀ a ≠ z, ∀ b : ℝ, b < 1 →
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) b, |K a t| ≤ M)

include hz hc hb

theorem i4_outer_word_expansion_zero (w : List α) :
    I4OuterLogExpansion (𝓝[>] 0) (i4OuterWord K z w)
      (if I4OuterWordZeros z w then C ((w.length.factorial : ℝ)⁻¹) * X ^ w.length else 0) := by
  by_cases hw : I4OuterWordZeros z w
  · rw [ite_eq_left hw]
    refine i4_outer_log_expansion_congr
      (i4_outer_log_expansion_mul_const (i4_outer_log_expansion_pow
        (i4_outer_log_expansion_log (𝓝[>] 0)) w.length)
        ((w.length.factorial : ℝ)⁻¹)) ?_
    exact Eventually.of_forall fun x => by rw [i4_outer_word_of_zeros hw]; ring
  · rw [ite_eq_right hw]
    obtain ⟨C, hC, h⟩ := i4_outer_word_bound_zero hz hc hb hw
      (show (1 / 2 : ℝ) < 1 by norm_num)
    intro n
    simp only [eval_zero, sub_zero]
    have hL := ((i4_tendsto_rpow_mul_log_pow (1 / 2) (by norm_num) n).abs).const_mul C
    rw [abs_zero, mul_zero] at hL
    refine squeeze_zero_norm' ?_ hL
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg ht.1.le _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h t ht) (abs_nonneg _)

private theorem i4_outer_sum_cons_deriv (a : α) (L : List (List α)) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun t => (L.map fun w => i4OuterWord K z (a :: w) t).sum)
      (K a x * (L.map fun w => i4OuterWord K z w x).sum) x := by
  induction L with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((i4_hasDerivAt_outer_word_cons hz hc hb a w hx).add ih).congr_deriv (by ring)

omit hz hc hb [DecidableEq α] in
private theorem i4_outer_zeros_shuffle_iff {u v w : List α} (hw : w ∈ shuffle u v) :
    I4OuterWordZeros z w ↔ I4OuterWordZeros z u ∧ I4OuterWordZeros z v := by
  have hp := perm_of_mem_shuffle hw
  simp only [I4OuterWordZeros]
  constructor
  · intro h
    exact ⟨fun a ha => h a (hp.mem_iff.2 (List.mem_append_left _ ha)),
      fun a ha => h a (hp.mem_iff.2 (List.mem_append_right _ ha))⟩
  · rintro ⟨hu, hv⟩ a ha
    exact (List.mem_append.mp (hp.mem_iff.1 ha)).elim (hu a) (hv a)

omit hz hc hb in
private theorem i4_outer_allzero_limit_one {w : List α} (hw : I4OuterWordZeros z w)
    (hne : w ≠ []) : Tendsto (i4OuterWord K z w) (𝓝[<] 1) (𝓝 0) := by
  rw [show i4OuterWord K z w = fun x => log x ^ w.length / (w.length.factorial : ℝ)
    from funext (i4_outer_word_of_zeros hw)]
  have h : Tendsto log (𝓝[<] 1) (𝓝 0) := by
    simpa using (continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  simpa [zero_pow (List.length_pos_iff.2 hne).ne'] using
    (h.pow w.length).div_const (w.length.factorial : ℝ)

private theorem i4_outer_word_mul_nonzero {u v : List α}
    (h : ¬(I4OuterWordZeros z u ∧ I4OuterWordZeros z v)) :
    Tendsto (fun x => i4OuterWord K z u x * i4OuterWord K z v x) (𝓝[>] 0) (𝓝 0) := by
  have hU := i4_outer_word_expansion_zero hz hc hb u
  have hV := i4_outer_word_expansion_zero hz hc hb v
  have hp := i4_outer_log_expansion_mul hU hV
  by_cases hu : I4OuterWordZeros z u
  · have hv : ¬I4OuterWordZeros z v := fun hv => h ⟨hu, hv⟩
    rw [ite_eq_right hv, mul_zero, ← map_zero C] at hp
    exact i4_outer_log_expansion_tendsto hp
  · rw [ite_eq_right hu, zero_mul, ← map_zero C] at hp
    exact i4_outer_log_expansion_tendsto hp

private theorem i4_outer_word_shuffle_aux :
    ∀ (u v : List α) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
    i4OuterWord K z u x * i4OuterWord K z v x =
      ((shuffle u v).map fun w => i4OuterWord K z w x).sum
  | [], v, x, _ => by simp [i4OuterWord]
  | a :: u, [], x, _ => by simp [i4OuterWord]
  | a :: u, b :: v, x, hx => by
    let W := shuffle (a :: u) (b :: v)
    let S : ℝ → ℝ := fun y => (W.map fun w => i4OuterWord K z w y).sum
    let F : ℝ → ℝ := fun y => i4OuterWord K z (a :: u) y * i4OuterWord K z (b :: v) y
    have hs : S = fun y =>
        (((shuffle u (b :: v)).map (a :: ·)).map fun w => i4OuterWord K z w y).sum +
          (((shuffle (a :: u) v).map (b :: ·)).map fun w => i4OuterWord K z w y).sum := by
      funext y
      simp only [S, W, shuffle_cons_cons, List.map_append, List.sum_append]
    have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => F y - S y) 0 y := by
      intro y hy
      have hF := (i4_hasDerivAt_outer_word_cons hz hc hb a u hy).mul
        (i4_hasDerivAt_outer_word_cons hz hc hb b v hy)
      have hS := (i4_outer_sum_cons_deriv hz hc hb a (shuffle u (b :: v)) hy).add
        (i4_outer_sum_cons_deriv hz hc hb b (shuffle (a :: u) v) hy)
      rw [hs]
      refine (((hF.sub hS).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => ?_))
      · rw [← i4_outer_word_shuffle_aux u (b :: v) y hy,
          ← i4_outer_word_shuffle_aux (a :: u) v y hy]
        ring
      · simp only [F, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, List.map_map]
        rfl
    change F x = S x
    by_cases h : I4OuterWordZeros z (a :: u) ∧ I4OuterWordZeros z (b :: v)
    · have hF : Tendsto F (𝓝[<] 1) (𝓝 0) := by
        simpa only [mul_zero] using
          (i4_outer_allzero_limit_one (K := K) h.1 (List.cons_ne_nil _ _)).mul
            (i4_outer_allzero_limit_one (K := K) h.2 (List.cons_ne_nil _ _))
      have hS : Tendsto S (𝓝[<] 1) (𝓝 0) := by
        have H (w : List α) (hw : w ∈ W) : Tendsto (i4OuterWord K z w) (𝓝[<] 1) (𝓝 0) := by
          refine i4_outer_allzero_limit_one ((i4_outer_zeros_shuffle_iff hw).2 h) ?_
          intro hy
          have := length_of_mem_shuffle hw
          simp [hy] at this
        simpa using tendsto_list_sum W H
      exact sub_eq_zero.mp (eq_of_hasDerivAt_zero_of_tendsto_left zero_lt_one hd
        (by simpa only [sub_zero] using hF.sub hS) x hx)
    · have hF : Tendsto F (𝓝[>] 0) (𝓝 0) := i4_outer_word_mul_nonzero hz hc hb h
      have hS : Tendsto S (𝓝[>] 0) (𝓝 0) := by
        have H (w : List α) (hw : w ∈ W) : Tendsto (i4OuterWord K z w) (𝓝[>] 0) (𝓝 0) :=
          i4_outer_word_tendsto_zero hz hc hb fun hZ => h ((i4_outer_zeros_shuffle_iff hw).1 hZ)
        simpa using tendsto_list_sum W H
      exact sub_eq_zero.mp (eq_of_hasDerivAt_zero_of_tendsto_right zero_lt_one hd
        (by simpa only [sub_zero] using hF.sub hS) x hx)
termination_by u v => u.length + v.length

theorem i4_outer_word_shuffle (u v : List α) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i4OuterWord K z u x * i4OuterWord K z v x =
      ((shuffle u v).map fun w => i4OuterWord K z w x).sum :=
  i4_outer_word_shuffle_aux hz hc hb u v x hx

end Calculus

end QED.ThreeLoopE

end
