/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracWord

/-!
# The value of an inner photon

The inner photon has the loop momentum `j` alone, with the photon line `i'` and the line `i` of the
propagators, and the rest of the word does not contain this momentum.

* `mean_value`: the values satisfy the rules `Mean` for the directions of this momentum;
* `value_inner_one`: the photon around `S(k)`, which gives `-d M`;
* `value_inner_two`: the photon around `S(k) z S(k)`, which gives a multiple of `z`.
-/

@[expose] public section

open QED.DimReg.FormalTrace Set
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.Frac

variable {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {j : Fin L} {d M : ℝ}

/-- The momentum `v` does not contain the loop momentum `j`. -/
def Off (j : Fin L) (v : Fin (L + 1) → ℤ) : Prop := v j.castSucc = 0

/-- The momentum `k` is the loop momentum `j` up to the sign. -/
structure Only (j : Fin L) (k : Fin (L + 1) → ℤ) : Prop where
  off : ∀ a ≠ j.castSucc, k a = 0
  one : k j.castSucc * k j.castSucc = 1

theorem intCast_free (n : ℤ) : (n : Fld L) ∈ Free u m j :=
  intCast_mem (Free u m j) n

theorem dotV_free {v w : Fin (L + 1) → ℤ} (hv : Off j v) (hw : Off j w) :
    dotV v w ∈ Free u m j := by
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ => ?_
  by_cases ha : a = j.castSucc
  · rw [ha, hv, Int.cast_zero, zero_mul, zero_mul]; exact Subalgebra.zero_mem _
  by_cases hb : b = j.castSucc
  · rw [hb, hw, Int.cast_zero, mul_zero, zero_mul]; exact Subalgebra.zero_mem _
  · exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (intCast_free _) (intCast_free _))
      (dot_free ha hb)

theorem Only.dotV_eq {k : Fin (L + 1) → ℤ} (hk : Only j k) (v : Fin (L + 1) → ℤ) :
    dotV k v = ∑ b, (k j.castSucc : Fld L) * (v b : Fld L) * dot j.castSucc b := by
  rw [dotV, Finset.sum_eq_single j.castSucc (fun a _ ha => by simp [hk.off a ha]) (by simp)]

theorem Only.sq {k : Fin (L + 1) → ℤ} (hk : Only j k) :
    dotV k k = dot j.castSucc j.castSucc := by
  rw [hk.dotV_eq, Finset.sum_eq_single j.castSucc (fun a _ ha => by simp [hk.off a ha]) (by simp),
    ← Int.cast_mul, hk.one, Int.cast_one, one_mul]

/-- The value with a factor, as an additive map. -/
noncomputable def valueMul (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (d : ℝ) (y : Fld L) :
    Fld L →+ ℂ := (value u m d).toAddMonoidHom.comp (AddMonoidHom.mulLeft y)

theorem valueMul_apply (y x : Fld L) : valueMul u m d y x = value u m d (y * x) := rfl

/-- **The values satisfy the rules for the mean** over the directions of the momentum `k`. -/
theorem mean_value (hu : Shell u m) (hd : Irr d) (hd0 : d ≠ 0) (hd1 : d ≠ 1)
    {k : Fin (L + 1) → ℤ} (hk : Only j k) {x h : Fld L} (hx : x ∈ Free u m j)
    (hh : h ∈ Rad u m j) :
    Mean (Free u m j).toSubring (algebraMap ℝ (Fld L) d) dotV (Off j) k (valueMul u m d (x * h))
      (valueMul u m d (x * (algebraMap ℝ _ d⁻¹ * dot j.castSucc j.castSucc * h))) where
  closed := ⟨Subalgebra.algebraMap_mem _ d, fun v w hv hw => dotV_free hv hw⟩
  comm := dotV_comm
  one v hv c hc := by
    rw [valueMul_apply, hk.dotV_eq, Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = j.castSucc
    · rw [hb, hv]; simp
    · rw [← value_odd hu hd (x := x * c * (k j.castSucc * v b : Fld L)) (Subalgebra.mul_mem _
        (Subalgebra.mul_mem _ hx hc) (Subalgebra.mul_mem _ (intCast_free _) (intCast_free _)))
          hh hd1 hb]
      congr 1
      ring
  two v w hv hw c hc := by
    have hk2 : (k j.castSucc : Fld L) * k j.castSucc = 1 := by
      rw [← Int.cast_mul, hk.one, Int.cast_one]
    have hdd : algebraMap ℝ (Fld L) d⁻¹ * algebraMap ℝ (Fld L) d = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hd0, map_one]
    have e1 : x * h * (dotV k v * (dotV k w * c)) = ∑ a, ∑ b, x * c * algebraMap ℝ (Fld L) d⁻¹ *
        (v a * w b : Fld L) * (algebraMap ℝ _ d * (dot j.castSucc a * dot j.castSucc b * h)) := by
      rw [hk.dotV_eq, hk.dotV_eq]
      calc _ = x * h * c * ((∑ a, (k j.castSucc : Fld L) * (v a : Fld L) * dot j.castSucc a) *
            ∑ b, (k j.castSucc : Fld L) * (w b : Fld L) * dot j.castSucc b) := by ring
        _ = _ := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          linear_combination x * h * c * (v a : Fld L) * w b * dot j.castSucc a *
            dot j.castSucc b * (hk2 - hdd)
    have e2 : x * (algebraMap ℝ _ d⁻¹ * dot j.castSucc j.castSucc * h) * (dotV v w * c) =
        ∑ a, ∑ b, x * c * algebraMap ℝ (Fld L) d⁻¹ * (v a * w b : Fld L) *
          (dot a b * dot j.castSucc j.castSucc * h) := by
      rw [dotV, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [valueMul_apply, valueMul_apply, e1, e2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : a = j.castSucc
    · rw [ha, hv]; simp
    by_cases hb : b = j.castSucc
    · rw [hb, hw]; simp
    exact value_mean hu hd (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hx hc)
      (Subalgebra.algebraMap_mem _ _)) (Subalgebra.mul_mem _ (intCast_free _) (intCast_free _)))
        hh ha hb
  sq c hc := by
    have hdd : algebraMap ℝ (Fld L) d⁻¹ * algebraMap ℝ (Fld L) d = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hd0, map_one]
    rw [valueMul_apply, valueMul_apply, hk.sq]
    congr 1
    linear_combination -(x * h * dot j.castSucc j.castSucc * c) * hdd

/-! ### The inner photon -/

theorem denom_free {s : List (Factor (Fin (L + 1) → ℤ))}
    (hs : ∀ v, .prop v ∈ s → (lineV M v)⁻¹ ∈ Free u m j) : (denom M s)⁻¹ ∈ Free u m j := by
  induction s with
  | nil => simp [denom]
  | cons z s ih =>
    have ih := ih fun v hv => hs v (List.mem_cons_of_mem _ hv)
    rcases z with z | v
    · simpa [denom] using ih
    · have h1 := Subalgebra.mul_mem _ (hs v (by simp)) ih
      rwa [← mul_inv] at h1

section Inner

variable (hu : Shell u m) (hd : Irr d) (hd0 : d ≠ 0) (hd1 : d ≠ 1) {i i' : Fin N}
  (T : Tad u m j i i') (hM : m i = M ^ 2) {k : Fin (L + 1) → ℤ} (hk : Only j k) {x : Fld L}
  (hx : x ∈ Free u m j) {a c : List (Factor (Fin (L + 1) → ℤ))} (ha : HasF (Off j) a)
  (hc : HasF (Off j) c) {q : ℕ}

include T hM hk in
/-- The line of the inner propagator. -/
theorem lineV_only : lineV M k = line u m i := by
  rw [lineV, hk.sq, T.mass, hM, map_pow]

include hu hd hd0 hd1 T hM hk hx ha hc

/-- **The inner photon around one propagator.** -/
theorem value_inner_one (hs : ∀ v, .prop v ∈ a ++ c → (lineV M v)⁻¹ ∈ Free u m j)
    (hp : PairedF (a ++ c)) (hq : countF q (a ++ c) = 0) :
    value u m d (x * (line u m i')⁻¹ *
        wordQ d M (a ++ .site (.idx q) :: .prop k :: .site (.idx q) :: c)) =
      value u m d (x * (algebraMap ℝ _ (-(d * M)) * ((line u m i')⁻¹ * (line u m i)⁻¹)) *
        wordQ d M (a ++ c)) := by
  have hD : denom M (a ++ .site (.idx q) :: .prop k :: .site (.idx q) :: c) =
      line u m i * denom M (a ++ c) := by
    simp only [denom, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      lineV_only T hM hk]
    ring
  have h := (mean_value hu hd hd0 hd1 hk (Subalgebra.mul_mem _ hx (denom_free hs))
    (Subalgebra.mul_mem _ (inv_rad (m := m) T.alone') (inv_rad (m := m) T.alone))).inner_one
      (M := algebraMap ℝ _ M) (Subalgebra.algebraMap_mem _ M) ha hc hp hq
  rw [valueMul_apply, valueMul_apply] at h
  rw [wordQ, wordQ, hD, mul_inv]
  refine (congrArg _ ?_).trans (h.trans (congrArg _ ?_))
  · ring
  · rw [map_neg, map_mul]; ring

/-- **The inner photon around two propagators** with the letter `z` between them. -/
theorem value_inner_two (hs : ∀ v, .prop v ∈ a ++ c → (lineV M v)⁻¹ ∈ Free u m j)
    {z : Letter (Fin (L + 1) → ℤ)} (hz : Has (Off j) [z]) (hp : PairedF (a ++ .site z :: c))
    (hq : countF q (a ++ .site z :: c) = 0) :
    value u m d (x * (line u m i')⁻¹ * wordQ d M
        (a ++ .site (.idx q) :: .prop k :: .site z :: .prop k :: .site (.idx q) :: c)) =
      value u m d (x * (algebraMap ℝ _ ((d - 2) * M ^ 2) *
          ((line u m i')⁻¹ * (line u m i)⁻¹ ^ 2) +
        algebraMap ℝ _ ((d - 2) ^ 2 / d) * (line u m i)⁻¹ ^ 2) *
          wordQ d M (a ++ .site z :: c)) := by
  have hD : denom M (a ++ .site (.idx q) :: .prop k :: .site z :: .prop k :: .site (.idx q) :: c) =
      line u m i ^ 2 * denom M (a ++ c) := by
    simp only [denom, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      lineV_only T hM hk]
    ring
  have hD' : denom M (a ++ .site z :: c) = denom M (a ++ c) := by
    simp only [denom, List.map_append, List.map_cons, List.prod_append, List.prod_cons, one_mul]
  have h0 : line u m i' ≠ 0 := line_ne_zero hu.on i'
  have h := (mean_value hu hd hd0 hd1 hk (Subalgebra.mul_mem _ hx (denom_free hs))
    (Subalgebra.mul_mem _ (inv_rad (m := m) T.alone')
      (Subalgebra.pow_mem _ (inv_rad (m := m) T.alone) 2))).inner_two
        (M := algebraMap ℝ _ M) (Subalgebra.algebraMap_mem _ M) ha hc hz hp hq
  rw [valueMul_apply, valueMul_apply, valueMul_apply, ← map_add] at h
  rw [wordQ, wordQ, hD, hD', mul_inv]
  refine (congrArg _ ?_).trans (h.trans (congrArg _ ?_))
  · ring
  · rw [← T.sq, div_eq_mul_inv]
    simp only [map_mul, map_pow, map_sub, map_ofNat]
    field_simp

end Inner

end QED.DimReg.Frac

end
