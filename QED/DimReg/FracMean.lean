/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracMove

/-!
# Means over the directions of one loop momentum

`j` is a loop momentum. `Free u m j` contains the functions without `j`, and `Rad u m j` those of
`k j · k j` alone. For `x` in `Free` and `h` in `Rad`:

* `value_euler`: the relation of integration by parts for the radius;
* `value_odd`: the mean of `k j · k a` is `0`;
* `value_mean`: the mean of `(k j · k a) (k j · k b)` is `(k j · k j) (k a · k b) / d`;
* `value_photon`, `value_two`: the relations between tadpoles with one massive line.
-/

@[expose] public section

open Matrix Set QED.DimReg.LineCone QED.DimReg.GaussForm
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.Frac

variable {L N : ℕ} (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (j : Fin L) {d : ℝ}

/-- The functions that do not contain the loop momentum `j`. -/
noncomputable def Free : Subalgebra ℝ (Fld L) := Algebra.adjoin ℝ
  ({x | ∃ a b, a ≠ j.castSucc ∧ b ≠ j.castSucc ∧ x = dot a b} ∪
    {x | ∃ i, u i j.castSucc = 0 ∧ x = (line u m i)⁻¹})

/-- The functions of the square of the loop momentum `j`. -/
noncomputable def Rad : Subalgebra ℝ (Fld L) := Algebra.adjoin ℝ
  ({dot j.castSucc j.castSucc} ∪
    {x | ∃ i, (∀ a ≠ j.castSucc, u i a = 0) ∧ x = (line u m i)⁻¹})

variable {u m j}

theorem dot_free {a b : Fin (L + 1)} (ha : a ≠ j.castSucc) (hb : b ≠ j.castSucc) :
    dot a b ∈ Free u m j := Algebra.subset_adjoin (.inl ⟨a, b, ha, hb, rfl⟩)

theorem inv_free {i : Fin N} (hi : u i j.castSucc = 0) : (line u m i)⁻¹ ∈ Free u m j :=
  Algebra.subset_adjoin (.inr ⟨i, hi, rfl⟩)

theorem line_free {i : Fin N} (hi : u i j.castSucc = 0) : line u m i ∈ Free u m j := by
  rw [line_eq]
  refine Subalgebra.add_mem _ (Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ => ?_)
    (Subalgebra.algebraMap_mem _ _)
  by_cases ha : a = j.castSucc
  · simp [ha, hi]
  by_cases hb : b = j.castSucc
  · simp [hb, hi]
  · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (dot_free ha hb)

theorem sq_rad : dot j.castSucc j.castSucc ∈ Rad u m j := Algebra.subset_adjoin (.inl rfl)

theorem inv_rad {i : Fin N} (hi : ∀ a ≠ j.castSucc, u i a = 0) : (line u m i)⁻¹ ∈ Rad u m j :=
  Algebra.subset_adjoin (.inr ⟨i, hi, rfl⟩)

/-- A line that contains only the loop momentum `j`. -/
theorem line_rad {i : Fin N} (hi : ∀ a ≠ j.castSucc, u i a = 0) : line u m i =
    algebraMap ℝ (Fld L) (u i j.castSucc ^ 2) * dot j.castSucc j.castSucc +
      algebraMap ℝ (Fld L) (m i) := by
  rw [line_eq, Finset.sum_eq_single j.castSucc (fun a _ ha => by simp [hi a ha]) (by simp),
    Finset.sum_eq_single j.castSucc (fun a _ ha => by simp [hi a ha]) (by simp), sq]

theorem free_le (h : OnShell u m) : Free u m j ≤ reg u m univ := by
  refine Algebra.adjoin_le ?_
  rintro x (⟨a, b, -, -, rfl⟩ | ⟨i, -, rfl⟩)
  · exact dot_mem a b
  · exact line_inv_mem h (mem_univ i)

theorem rad_le (h : OnShell u m) : Rad u m j ≤ reg u m univ := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | ⟨i, -, rfl⟩)
  · exact dot_mem _ _
  · exact line_inv_mem h (mem_univ i)

theorem deriv_inv (D : Derivation ℝ (Fld L) (Fld L)) (x : Fld L) :
    D x⁻¹ = -(x⁻¹ ^ 2 * D x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]

theorem shift_free (a : Fin (L + 1)) {x : Fld L} (hx : x ∈ Free u m j) : shift j a x = 0 := by
  have hd {b c : Fin (L + 1)} (hb : b ≠ j.castSucc) (hc : c ≠ j.castSucc) :
      shift j a (dot b c) = 0 := by rw [shift_dot, ite_eq_right hb, ite_eq_right hc, add_zero]
  refine Algebra.adjoin_induction (p := fun x _ => shift j a x = 0) ?_ (fun r => ?_)
    (fun x y _ _ hx hy => ?_) (fun x y _ _ hx hy => ?_) hx
  · rintro x (⟨b, c, hb, hc, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hd hb hc
    · suffices h0 : shift j a (line u m i) = 0 by rw [deriv_inv, h0, mul_zero, neg_zero]
      rw [line_eq, map_add, Derivation.map_algebraMap, add_zero, map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hb : b = j.castSucc
      · simp [hb, hi]
      by_cases hc : c = j.castSucc
      · simp [hc, hi]
      · rw [← Algebra.smul_def, Derivation.map_smul, hd hb hc, smul_zero]
  · exact Derivation.map_algebraMap _ r
  · rw [map_add, hx, hy, add_zero]
  · rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

/-- **The derivative of a radial function.** -/
theorem exists_radial {h : Fld L} (hh : h ∈ Rad u m j) : ∃ h' ∈ Rad u m j, ∀ a,
    shift j a h = 2 * dot a j.castSucc * h' := by
  have hs (a : Fin (L + 1)) : shift j a (dot j.castSucc j.castSucc) = 2 * dot a j.castSucc := by
    rw [shift_dot, ite_eq_left rfl, ite_eq_left rfl, dot_comm j.castSucc a, two_mul]
  refine Algebra.adjoin_induction (p := fun h _ => ∃ h' ∈ Rad u m j, ∀ a,
    shift j a h = 2 * dot a j.castSucc * h') ?_ (fun r => ?_)
    (fun x y _ _ => ?_) (fun x y hx hy => ?_) hh
  · rintro x (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨1, Subalgebra.one_mem _, fun a => by rw [hs, mul_one]⟩
    · refine ⟨-(algebraMap ℝ (Fld L) (u i j.castSucc ^ 2) * (line u m i)⁻¹ ^ 2),
        Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.pow_mem _ (inv_rad hi) 2)), fun a => ?_⟩
      rw [deriv_inv]
      conv_lhs => enter [1, 2]; rw [line_rad hi]
      rw [map_add, Derivation.map_algebraMap, add_zero, ← Algebra.smul_def, Derivation.map_smul,
        hs, Algebra.smul_def]
      ring
  · exact ⟨0, Subalgebra.zero_mem _, fun a => by rw [Derivation.map_algebraMap, mul_zero]⟩
  · rintro ⟨x', h1, h2⟩ ⟨y', h3, h4⟩
    exact ⟨x' + y', Subalgebra.add_mem _ h1 h3, fun a => by rw [map_add, h2, h4]; ring⟩
  · rintro ⟨x', h1, h2⟩ ⟨y', h3, h4⟩
    exact ⟨x * y' + y * x', Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx h3)
      (Subalgebra.mul_mem _ hy h1), fun a => by
        rw [Derivation.leibniz, h2, h4, smul_eq_mul, smul_eq_mul]; ring⟩

section Mean

variable (hu : Shell u m) (hd : Irr d) {x h h' : Fld L} (hx : x ∈ Free u m j)
  (hh : h ∈ Rad u m j)

include hu hd

/-- Integration by parts for the momentum `j` itself. -/
theorem value_self {y : Fld L} (hy : y ∈ reg u m univ) :
    value u m d (algebraMap ℝ _ d * y + shift j j.castSucc y) = 0 := by
  have h1 := value_shift hu hd j j.castSucc hy
  rw [ite_eq_left rfl] at h1
  rw [map_add, h1, ← Algebra.smul_def, map_smul, add_neg_cancel]

/-- Integration by parts for another momentum. -/
theorem value_other {a : Fin (L + 1)} (ha : a ≠ j.castSucc) {y : Fld L}
    (hy : y ∈ reg u m univ) : value u m d (shift j a y) = 0 := by
  rw [value_shift hu hd j a hy, ite_eq_right ha, zero_smul, neg_zero]

include hx hh

/-- **The Euler relation**, if `h'` is the derivative of `h`. -/
theorem value_euler (hh' : ∀ a, shift j a h = 2 * dot a j.castSucc * h') :
    value u m d (x * (algebraMap ℝ _ d * h + 2 * dot j.castSucc j.castSucc * h')) = 0 := by
  have h1 := value_self (j := j) hu hd (Subalgebra.mul_mem _ (free_le hu.on hx) (rad_le hu.on hh))
  rw [Derivation.leibniz, shift_free _ hx, hh', smul_zero, add_zero, smul_eq_mul] at h1
  rw [← h1]
  congr 1
  ring

/-- **The mean of one factor `k j`** is zero. -/
theorem value_odd (h1 : d ≠ 1) {a : Fin (L + 1)} (ha : a ≠ j.castSucc) :
    value u m d (x * (dot j.castSucc a * h)) = 0 := by
  obtain ⟨h', h2, hh'⟩ := exists_radial hh
  have hxr := free_le hu.on hx
  have hr := rad_le hu.on hh
  have e1 := value_self (j := j) hu hd (Subalgebra.mul_mem _ hxr
    (Subalgebra.mul_mem _ (dot_mem j.castSucc a) hr))
  have e2 := value_other (j := j) hu hd ha (Subalgebra.mul_mem _ hxr
    (Subalgebra.mul_mem _ (dot_mem j.castSucc j.castSucc) hr))
  simp only [Derivation.leibniz, shift_free _ hx, hh', add_zero, smul_eq_mul, shift_dot,
    ite_true, ite_eq_right ha] at e1 e2
  have e3 : (d - 1) • value u m d (x * (dot j.castSucc a * h)) = 0 := by
    rw [← map_smul, ← sub_eq_zero.2 (e1.trans e2.symm), ← map_sub]
    congr 1
    rw [Algebra.smul_def, map_sub, map_one, dot_comm a j.castSucc]
    ring
  exact (smul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 h1)

/-- **The mean of two factors `k j`.** -/
theorem value_mean {a b : Fin (L + 1)} (ha : a ≠ j.castSucc) (hb : b ≠ j.castSucc) :
    value u m d (x * (algebraMap ℝ _ d * (dot j.castSucc a * dot j.castSucc b * h))) =
      value u m d (x * (dot a b * dot j.castSucc j.castSucc * h)) := by
  obtain ⟨h', h2, hh'⟩ := exists_radial hh
  have hxr := free_le hu.on hx
  have hr := rad_le hu.on hh
  have e1 := value_self (j := j) hu hd (Subalgebra.mul_mem _ hxr (Subalgebra.mul_mem _
    (Subalgebra.mul_mem _ (dot_mem j.castSucc a) (dot_mem j.castSucc b)) hr))
  have e2 := value_other (j := j) hu hd ha (Subalgebra.mul_mem _ hxr (Subalgebra.mul_mem _
    (Subalgebra.mul_mem _ (dot_mem j.castSucc b) (dot_mem j.castSucc j.castSucc)) hr))
  simp only [Derivation.leibniz, shift_free _ hx, hh', add_zero, smul_eq_mul, shift_dot,
    ite_true, ite_eq_right ha, ite_eq_right hb] at e1 e2
  rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero.2 (e1.trans e2.symm), ← map_sub]
  congr 1
  rw [dot_comm a j.castSucc]
  ring

end Mean

/-! ### Tadpoles -/

section Tadpole

variable {x : Fld L} {i i' : Fin N}

theorem inv_radial (hi : ∀ a ≠ j.castSucc, u i a = 0) (hi' : u i j.castSucc ^ 2 = 1)
    (a : Fin (L + 1)) : shift j a (line u m i)⁻¹ =
      2 * dot a j.castSucc * -(line u m i)⁻¹ ^ 2 := by
  rw [deriv_inv]
  conv_lhs => enter [1, 2]; rw [line_rad hi, hi', map_one, one_mul]
  rw [map_add, Derivation.map_algebraMap, add_zero, shift_dot, ite_eq_left rfl, ite_eq_left rfl,
    dot_comm j.castSucc a]
  ring

/-- The two lines of the self-energy: the photon `i'` and the massive line `i`, both with the
momentum `j` alone. -/
structure Tad (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (j : Fin L) (i i' : Fin N) : Prop where
  alone : ∀ a ≠ j.castSucc, u i a = 0
  one : u i j.castSucc ^ 2 = 1
  alone' : ∀ a ≠ j.castSucc, u i' a = 0
  one' : u i' j.castSucc ^ 2 = 1
  zero : m i' = 0

variable (hu : Shell u m) (hd : Irr d) (hx : x ∈ Free u m j) (T : Tad u m j i i')

theorem Tad.sq (T : Tad u m j i i') : line u m i' = dot j.castSucc j.castSucc := by
  rw [line_rad T.alone', T.one', T.zero, map_one, map_zero, one_mul, add_zero]

theorem Tad.mass (T : Tad u m j i i') :
    line u m i = dot j.castSucc j.castSucc + algebraMap ℝ _ (m i) := by
  rw [line_rad T.alone, T.one, map_one, one_mul]

include hu hd hx T

/-- **The tadpole of power 3** by the one of power 2. -/
theorem value_two : value u m d (x * (algebraMap ℝ _ (d - 4) * (line u m i)⁻¹ ^ 2)) =
    -value u m d (x * (algebraMap ℝ _ (4 * m i) * (line u m i)⁻¹ ^ 3)) := by
  have h0 := line_ne_zero hu.on i
  have h1 := value_euler hu hd hx (Subalgebra.pow_mem _ (inv_rad (m := m) T.alone) 2)
    (h' := -2 * (line u m i)⁻¹ ^ 3) fun a => by
      rw [Derivation.leibniz_pow, inv_radial T.alone T.one]
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring
  rw [← sub_eq_zero, sub_neg_eq_add, ← map_add, ← h1]
  congr 1
  have h2 : dot j.castSucc j.castSucc = line u m i - algebraMap ℝ _ (m i) := by
    rw [T.mass, add_sub_cancel_right]
  rw [h2]
  simp only [map_sub, map_mul, map_ofNat]
  field_simp
  ring

/-- **The photon with one massive line** by the tadpole of power 2. -/
theorem value_photon : value u m d (x * (algebraMap ℝ _ (d - 2) *
    ((line u m i')⁻¹ * (line u m i)⁻¹))) =
      value u m d (x * (2 * (line u m i)⁻¹ ^ 2)) := by
  have h0 := line_ne_zero hu.on i
  have h0' := line_ne_zero hu.on i'
  have h1 := value_euler hu hd hx (Subalgebra.mul_mem _ (inv_rad (m := m) T.alone')
    (inv_rad (m := m) T.alone)) (h' := -(line u m i')⁻¹ ^ 2 * (line u m i)⁻¹ -
      (line u m i')⁻¹ * (line u m i)⁻¹ ^ 2) fun a => by
        rw [Derivation.leibniz, inv_radial T.alone T.one, inv_radial T.alone' T.one']
        simp only [smul_eq_mul]
        ring
  rw [← sub_eq_zero, ← map_sub, ← h1, ← T.sq]
  congr 1
  simp only [map_sub, map_ofNat]
  field_simp
  ring

end Tadpole

end QED.DimReg.Frac

end
