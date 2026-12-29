/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.IntegralRows

/-!
# Certificate Identity

The exact identity for a checked table and its limit as the dimension approaches four.
-/

@[expose] public section

open Finset Filter Topology QED.Algebra.CompactCert
open scoped Asymptotics
namespace QED.FourLoop.GroupV.Relations

/-! ### 1. The certificate as an identity -/
/-- **The identity.** For any values `V` whatever: the sum of all rows times their multipliers is
the part that was cut off above the order 4. -/
theorem cert_eq {T : Tr} (hR : Right T) (V : ℕ → ℂ) {e : ℂ} (he : e ≠ 0) :
    ∑ c ∈ range NC, ∑ r ∈ range 32, mu T c r e * rowSum T V e c r =
      -e ^ 5 * ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g = true), (p.sc T : ℂ) * zd ((dat T
          p.c).v.sel p.r) 15 * V (p.lab T) := by
  have he0 : ∀ v : ℕ, -e * lam v e = (∑ k ∈ range 16, (zE true v k : ℂ) * e ^ ((k : ℤ) - 11)) - e ^
      5 * zd v 15 := by
    intro v
    rw [sum_range_succ', zE_0, Int.cast_zero, zero_mul, add_zero, lam, sum_range_succ, mul_add,
        mul_sum]
    have h1 : -e * ((zd v 15 : ℂ) * e ^ (((15 : ℕ) : ℤ) - 11)) = - (e ^ 5 * zd v 15) := by
      have : e ^ (((15 : ℕ) : ℤ) - 11) = e ^ 4 := by
        rw [show (((15 : ℕ) : ℤ) - 11) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
      rw [this]; ring
    rw [h1, sub_eq_add_neg]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [zE_s, show ((k + 1 : ℕ) : ℤ) - 11 = 1 + ((k : ℤ) - 11) by push_cast; ring, zpow_add₀ he,
        zpow_one]; push_cast; ring
  have hp : ∀ p : Pl, mu T p.c p.r e * ((p.sc T : ℂ) * (if segE T p.c p.g = true then -e else 1) * V
      (p.lab T)) =
      (∑ k ∈ range 16, ((p.sc T * p.z T k : ℤ) : ℂ) * e ^ ((k : ℤ) - 11) * V (p.lab T)) -
        if segE T p.c p.g = true then e ^ 5 * ((p.sc T : ℂ) * zd ((dat T p.c).v.sel p.r) 15 * V
            (p.lab T)) else 0 := by
    intro p
    have h2 : ∑ k ∈ range 16, ((p.sc T * p.z T k : ℤ) : ℂ) * e ^ ((k : ℤ) - 11) * V (p.lab T) =
        (p.sc T : ℂ) * V (p.lab T) * ∑ k ∈ range 16, (p.z T k : ℂ) * e ^ ((k : ℤ) - 11) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [h2]
    unfold Pl.z mu
    generalize (dat T p.c).v.sel p.r = v
    by_cases hE : segE T p.c p.g = true
    · rw [hE, ite_eq_left rfl, ite_eq_left rfl]
      linear_combination (p.sc T : ℂ) * V (p.lab T) * he0 v
    · rw [ite_eq_right hE, ite_eq_right hE, Bool.not_eq_true] at *
      rw [hE, sum_congr rfl fun k _ => by rw [zE_f], lam]; ring
  have h3 : ∑ c ∈ range NC, ∑ r ∈ range 32, mu T c r e * rowSum T V e c r =
      ∑ p ∈ allPl T, mu T p.c p.r e * ((p.sc T : ℂ) * (if segE T p.c p.g = true then -e else 1) * V
          (p.lab T)) := by
    rw [← sum_product', ← sum_fiberwise_of_maps_to (s := allPl T) (t := range NC ×ˢ range 32) (g :=
        fun p => (p.c, p.r))]
    · refine sum_congr rfl fun x _ => ?_
      rw [rowSum, mul_sum]
      have : (allPl T).filter (fun p => p.c = x.1 ∧ p.r = x.2) = (allPl T).filter (fun p => (p.c,
          p.r) = x) :=
        filter_congr fun p _ => by rw [Prod.ext_iff]
      rw [this]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨-, rfl⟩ := mem_filter.1 hp; rfl
    · intro p hp
      have := mem_allPl.1 hp
      exact mem_product.2 ⟨mem_range.2 this.1, mem_range.2 this.2.2.1⟩
  rw [h3, sum_congr rfl fun p _ => hp p, sum_sub_distrib, ← sum_filter, neg_mul, ← mul_sum]
  rw [sub_eq_neg_self.2 ?_]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  rw [← sum_fiberwise_of_maps_to (s := allPl T) (t := (allPl T).image (Pl.lab T)) (g := Pl.lab T)
      fun p hp => mem_image_of_mem _ hp]
  refine sum_eq_zero fun L _ => ?_
  have h4 := hR L k (mem_range.1 hk)
  have h5 : ∑ p ∈ (allPl T).filter (fun p => p.lab T = L), ((p.sc T * p.z T k : ℤ) : ℂ) * e ^ ((k :
      ℤ) - 11) * V (p.lab T) =
      ((∑ p ∈ (allPl T).filter (fun p => p.lab T = L), p.sc T * p.z T k : ℤ) : ℂ) * (e ^ ((k : ℤ) -
          11) * V L) := by
    rw [Int.cast_sum, Finset.sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.1 hp).2]; ring
  rw [h5, h4, Int.cast_zero, zero_mul]
/-- **The limit.** Let `l` be a filter along which `d → 4`, `d ≠ 4`. If all values are
`O((d-4)^(-4))`, and all rows outside
of the finite set `C` have the value zero, then the sum of the rows in `C` times their
multipliers tends to zero. -/
theorem cert_tendsto {T : Tr} (hR : Right T) {l : Filter ℝ} (hl : Tendsto (fun d : ℝ => d) l (𝓝[≠]
    4)) (V : ℝ → ℕ → ℂ)
    (hV : ∀ p ∈ allPl T, (fun d => V d (p.lab T)) =O[l] fun d => ((d : ℂ) - 4) ^ (-4 : ℤ))
    (C : Finset (ℕ × ℕ)) (hC : ∀ x ∈ C, x.1 < NC ∧ x.2 < 32)
    (h0 : ∀ c < NC, ∀ r < 32, (c, r) ∉ C → ∀ᶠ d in l, rowSum T (V d) ((d : ℂ) - 4) c r = 0) :
    Tendsto (fun d : ℝ => ∑ x ∈ C, mu T x.1 x.2 ((d : ℂ) - 4) * rowSum T (V d) ((d : ℂ) - 4) x.1
        x.2) l (𝓝 0) := by
  have hne : ∀ᶠ d in l, d ≠ 4 := (tendsto_nhdsWithin_iff.1 hl).2
  have h4 : Tendsto (fun d : ℝ => (d : ℂ) - 4) l (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 4).comp (tendsto_nhdsWithin_iff.1 hl).1
    simpa using this.sub_const (4 : ℂ)
  have hall : ∀ᶠ d in l, ∀ x ∈ range NC ×ˢ range 32, x ∉ C → rowSum T (V d) ((d : ℂ) - 4) x.1 x.2 =
      0 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    by_cases hxC : x ∈ C
    · exact Eventually.of_forall fun d h => absurd hxC h
    · exact (h0 x.1 (mem_range.1 h1) x.2 (mem_range.1 h2) hxC).mono fun d hd _ => hd
  have heq : (fun d : ℝ => ∑ x ∈ C, mu T x.1 x.2 ((d : ℂ) - 4) * rowSum T (V d) ((d : ℂ) - 4) x.1
      x.2) =ᶠ[l]
      fun d => -((d : ℂ) - 4) ^ 5 * ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g = true), (p.sc T
          : ℂ) * zd ((dat T p.c).v.sel p.r) 15 * V d (p.lab T) := by
    filter_upwards [hne, hall] with d hd hd2
    have he : (d : ℂ) - 4 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hd
    rw [← cert_eq hR (V d) he, ← sum_product']
    refine sum_subset (fun x hx => mem_product.2 ⟨mem_range.2 (hC x hx).1, mem_range.2 (hC x hx).2⟩)
        fun x hx hxC => ?_
    rw [hd2 x hx hxC, mul_zero]
  refine Tendsto.congr' heq.symm ?_
  have hO : (fun d : ℝ => -((d : ℂ) - 4) ^ 5 * ∑ p ∈ (allPl T).filter (fun p => segE T p.c p.g =
      true), (p.sc T : ℂ) * zd ((dat T p.c).v.sel p.r) 15 * V d (p.lab T)) =O[l]
      fun d => ((d : ℂ) - 4) ^ 5 * ((d : ℂ) - 4) ^ (-4 : ℤ) := by
    refine ((Asymptotics.isBigO_refl _ _).neg_left).mul (Asymptotics.IsBigO.fun_sum fun p hp => ?_)
    exact (hV p (mem_filter.1 hp).1).const_mul_left _
  have hO2 : (fun d : ℝ => ((d : ℂ) - 4) ^ 5 * ((d : ℂ) - 4) ^ (-4 : ℤ)) =ᶠ[l] fun d => (d : ℂ) - 4
      := by
    filter_upwards [hne] with d hd
    have he : (d : ℂ) - 4 ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hd
    rw [← zpow_natCast, ← zpow_add₀ he]; norm_num
  exact (hO.congr' (EventuallyEq.refl _ _) hO2).trans_tendsto h4

end QED.FourLoop.GroupV.Relations
