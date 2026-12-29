/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.OtherFive.JointExpansion
public import QED.FourLoop.GroupV.OtherFive.JointBounds

/-!
# Endpoint rates for arbitrary lists of path functions

All rates used by the leg tests have integer numerators over 16.
Each underlying integral can have a sharper rate with its own denominator.
-/

open Filter Topology QED.DimReg.GaussCert
open QED.FourLoop.Ends (IsLim theta)
open QED.FourLoop.Passage (SizesAtZero SizesAtInfinity)

@[expose] public section

namespace QED.FourLoop.GroupV.OtherFive

/-- The statement for one function at zero. A function with a pole has `c = false`. -/
structure ZeroRate (f : ℝ → ℝ) (c : Bool) (p : ℤ) : Prop where
  pos : c = true → 0 ≤ p
  val : ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    |f t - if c then f 0 else 0| ≤ C * t ^ ((p : ℝ) / 16)
  der : ∀ k : ℕ, k ≠ 0 → ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    |theta^[k] f t| ≤ C * t ^ ((p : ℝ) / 16)

/-- The statement for one function at infinity. A negative `q` permits growth
when the constant to subtract is zero. -/
structure InfinityRate (f : ℝ → ℝ) (v : ℝ) (known : Option ℚ) (q : ℤ) : Prop where
  eq : ∀ a, known = some a → v = a
  pos : known ≠ some 0 → 0 ≤ q
  val : ∃ C, ∀ t : ℝ, 8 < t → |f t - v| ≤ C * t ^ (-((q : ℝ) / 16))
  der : ∀ k : ℕ, k ≠ 0 → ∃ C, ∀ t : ℝ, 8 < t →
    |theta^[k] f t| ≤ C * t ^ (-((q : ℝ) / 16))

/-- Assemble all values and the first five Euler derivatives at zero. -/
noncomputable def sizesAtZero {n : ℕ} {G : ℝ → Fin n → ℝ} {c : Fin n → Bool} {p : Fin n → ℤ}
    (h : ∀ i, ZeroRate (fun t => G t i) (c i) (p i)) : SizesAtZero G where
  c := c
  p := p
  p' := p
  pos i := (h i).pos
  val i := by
    obtain ⟨C, hC⟩ := (h i).val
    exact ⟨C, (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono hC⟩
  der i k hk _ := by
    obtain ⟨C, hC⟩ := (h i).der k (by omega)
    exact ⟨C, (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono hC⟩

/-- Assemble the constants and the first four Euler derivatives at infinity. -/
noncomputable def sizesAtInfinity {n : ℕ} {G : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {known : Fin n → Option ℚ} {q : Fin n → ℤ}
    (h : ∀ i, InfinityRate (fun t => G t i) (v i) (known i) (q i)) : SizesAtInfinity G where
  v := v
  known := known
  eq i := (h i).eq
  q := q
  q' := q
  pos i := (h i).pos
  val i := by
    obtain ⟨C, hC⟩ := (h i).val
    exact ⟨C, (eventually_gt_atTop 8).mono hC⟩
  der i k hk _ := by
    obtain ⟨C, hC⟩ := (h i).der k (by omega)
    exact ⟨C, (eventually_gt_atTop 8).mono hC⟩

/-- Constants with an unknown value can have interval enclosures in the row tests. -/
theorem infinityRate_const {f : ℝ → ℝ} {v : ℝ} {a : Option ℚ} {q : ℤ}
    (h : ∀ t : ℝ, 0 < t → f t = v) (ha : ∀ r, a = some r → v = r) (hq : 0 ≤ q) :
    InfinityRate f v a q := by
  refine ⟨ha, fun _ => hq, ⟨0, fun t ht => ?_⟩, fun k hk => ⟨0, fun t ht => ?_⟩⟩
  · rw [h t (by linarith), sub_self, abs_zero, zero_mul]
  · have eq : Set.EqOn f (fun _ => v) (Set.Ioi 0) := fun x hx => h x hx
    rw [theta_congr eq k (show 0 < t by linarith)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have aux (n : ℕ) : theta^[n + 1] (fun _ => v) = fun _ => 0 := by
      induction n with
      | zero => ext; simp [theta]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        ext
        simp [theta]
    rw [aux, abs_zero, zero_mul]

/-- Lower the exponent on the interval from zero to one. -/
private theorem small_scale {x B t r p : ℝ} (s : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ≤ r) (h : |x| ≤ B * t ^ r) : |s * x| ≤ |s| * |B| * t ^ p := by
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
  exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le hp)
    (Real.rpow_nonneg ht.1.le _) (abs_nonneg _)

/-- Lower the decay rate to the right of eight. -/
private theorem large_scale {x B t r q : ℝ} (s : ℝ) (ht : 8 < t)
    (hq : q ≤ r) (h : |x| ≤ B * t ^ (-r)) : |s * x| ≤ |s| * |B| * t ^ (-q) := by
  rw [abs_mul, mul_assoc]
  have h1 : 1 ≤ t := by linarith
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
  exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hq))
    (Real.rpow_nonneg (zero_le_one.trans h1) _) (abs_nonneg _)

namespace Expansion

variable {n : ℕ} {D : Family n} {i : Fin n} {P : Prob} {K κ : ℕ} {F : ℝ → ℝ}
  {p q : ℤ} {r : ℝ} (x : Expansion (D.side i) P K κ)

include x

/-- Convergent functions get the normalized rate after subtracting their value. -/
theorem zeroRate (hF : ∀ t : ℝ, 0 ≤ t → IsLim P K κ F t)
    (hp : 0 ≤ p) (hr : (p : ℝ) / 16 ≤ r)
    (val : ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |F t - F 0| ≤ C * t ^ r)
    (der : ∀ k : ℕ, k ≠ 0 → ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |theta^[k] F t| ≤ C * t ^ r) :
    ZeroRate (fun t => D.value t i) true p := by
  refine ⟨fun _ => hp, ?_, fun k hk => ?_⟩
  · obtain ⟨C, h⟩ := val
    refine ⟨|(D.den i : ℝ)⁻¹| * |C|, fun t ht => ?_⟩
    rw [ite_eq_left rfl, x.value_eq ht.1.le (hF t ht.1.le), x.value_eq le_rfl (hF 0 le_rfl),
      ← mul_sub]
    exact small_scale _ ht hr (h t ht)
  · obtain ⟨C, h⟩ := der k hk
    refine ⟨|(D.den i : ℝ)⁻¹| * |C|, fun t ht => ?_⟩
    rw [x.theta_eq (fun t h => hF t h.le) k ht.1]
    exact small_scale _ ht hr (h t ht)

/-- For the edge functions one bounds the term of order zero as well. -/
theorem edgeRate (hF : ∀ t : ℝ, 0 < t → IsLim P K κ F t) (hr : (p : ℝ) / 16 ≤ r)
    (der : ∀ k : ℕ, ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, |theta^[k] F t| ≤ C * t ^ r) :
    ZeroRate (fun t => D.value t i) false p := by
  have h (k : ℕ) : ∃ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |theta^[k] (fun t => D.value t i) t| ≤ C * t ^ ((p : ℝ) / 16) := by
    obtain ⟨C, h⟩ := der k
    refine ⟨|(D.den i : ℝ)⁻¹| * |C|, fun t ht => ?_⟩
    rw [x.theta_eq hF k ht.1]
    exact small_scale _ ht hr (h t ht)
  exact ⟨by simp, by simpa using h 0, fun k _ => h k⟩

/-- Decay or growth at infinity transfers to all normalized derivatives. -/
theorem infinityRate (hF : ∀ t : ℝ, 0 < t → IsLim P K κ F t) (hr : (q : ℝ) / 16 ≤ r)
    (der : ∀ k : ℕ, ∃ C, ∀ t : ℝ, 8 < t → |theta^[k] F t| ≤ C * t ^ (-r)) :
    InfinityRate (fun t => D.value t i) 0 (some 0) q := by
  have h (k : ℕ) : ∃ C, ∀ t : ℝ, 8 < t →
      |theta^[k] (fun t => D.value t i) t| ≤ C * t ^ (-((q : ℝ) / 16)) := by
    obtain ⟨C, h⟩ := der k
    refine ⟨|(D.den i : ℝ)⁻¹| * |C|, fun t ht => ?_⟩
    rw [x.theta_eq hF k (by linarith)]
    exact large_scale _ ht hr (h t ht)
  exact ⟨by simp, by simp, by simpa using h 0, fun k _ => h k⟩

end Expansion

end QED.FourLoop.GroupV.OtherFive
