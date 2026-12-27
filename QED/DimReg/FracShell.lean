/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracMove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One loop on the mass shell

One loop momentum `r` occurs only in `r²` and `r·p`, where `p` is the external momentum with
`p² = -1`. The other factor `x` of the integrand does not contain `r`.

* `OnlyShell j h`: the function `h` depends on `r` only through `r²` and `r·p`;
* `value_onShell`: **the mean of `r` is along `p`**: `r·a` can be replaced by `-(r·p) (a·p)`;
* `value_inv_sq`, `value_shell_one`, `value_shell_two`, `value_shell_three`: the relations between
  the values of `1 / r²`, `1 / D`, `1 / D²`, `1 / (r² D)` and `1 / (r² D²)`, where
  `D = r² + 2 r·p`.

All follow from integration by parts.
-/

@[expose] public section

open Set
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.Frac

variable {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} {m : Fin N → ℝ} {d : ℝ}

/-- The loop momentum `j` does not occur in `x`. -/
def NoLoop (j : Fin L) (x : Fld L) : Prop := ∀ a, shift j a x = 0

/-- The loop momentum `j` occurs in `h` only through its square and its product with the external
momentum. -/
def OnlyShell (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (j : Fin L) (h : Fld L) : Prop :=
  h ∈ reg u m univ ∧ ∃ h₁ ∈ reg u m univ, ∃ h₂ ∈ reg u m univ, ∀ a, shift j a h =
    2 * dot a j.castSucc * h₁ + dot a (Fin.last L) * h₂

section Rules

variable {j : Fin L} {x h k : Fld L}

theorem NoLoop.mul {y : Fld L} (hx : NoLoop j x) (hy : NoLoop j y) :
    NoLoop j (x * y) := fun a => by
  rw [Derivation.leibniz, hx, hy]; simp

theorem last_ne (j : Fin L) : Fin.last L ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'

theorem shift_sq (j : Fin L) (a : Fin (L + 1)) :
    shift j a (dot j.castSucc j.castSucc) = 2 * dot a j.castSucc := by
  rw [shift_dot]; simp [dot_comm j.castSucc a]; ring

theorem shift_ext (j : Fin L) (a : Fin (L + 1)) :
    shift j a (dot j.castSucc (Fin.last L)) = dot a (Fin.last L) := by
  rw [shift_dot]; simp [last_ne j]

theorem noLoop_dot {a b : Fin (L + 1)} (ha : a ≠ j.castSucc) (hb : b ≠ j.castSucc) :
    NoLoop j (dot a b) := fun c => by rw [shift_dot]; simp [ha, hb]

theorem onlyShell_sq (j : Fin L) : OnlyShell u m j (dot j.castSucc j.castSucc) :=
  ⟨dot_mem _ _, 1, one_mem _, 0, zero_mem _, fun a => by rw [shift_sq]; ring⟩

theorem onlyShell_ext (j : Fin L) : OnlyShell u m j (dot j.castSucc (Fin.last L)) :=
  ⟨dot_mem _ _, 0, zero_mem _, 1, one_mem _, fun a => by rw [shift_ext]; ring⟩

theorem OnlyShell.mul (hh : OnlyShell u m j h) (hk : OnlyShell u m j k) :
    OnlyShell u m j (h * k) := by
  obtain ⟨h0, h₁, m₁, h₂, m₂, e⟩ := hh
  obtain ⟨k0, k₁, n₁, k₂, n₂, f⟩ := hk
  refine ⟨mul_mem h0 k0, h * k₁ + k * h₁, add_mem (mul_mem h0 n₁) (mul_mem k0 m₁),
    h * k₂ + k * h₂, add_mem (mul_mem h0 n₂) (mul_mem k0 m₂), fun a => ?_⟩
  rw [Derivation.leibniz, e, f, smul_eq_mul, smul_eq_mul]
  ring

theorem OnlyShell.add (hh : OnlyShell u m j h) (hk : OnlyShell u m j k) :
    OnlyShell u m j (h + k) := by
  obtain ⟨h0, h₁, m₁, h₂, m₂, e⟩ := hh
  obtain ⟨k0, k₁, n₁, k₂, n₂, f⟩ := hk
  refine ⟨add_mem h0 k0, h₁ + k₁, add_mem m₁ n₁, h₂ + k₂, add_mem m₂ n₂, fun a => ?_⟩
  rw [map_add, e, f]
  ring

theorem onlyShell_real (c : ℝ) : OnlyShell u m j (algebraMap ℝ (Fld L) c) :=
  ⟨algebraMap_mem _ _, 0, zero_mem _, 0, zero_mem _, fun a => by simp⟩

theorem OnlyShell.inv (hh : OnlyShell u m j h) (h0 : h ≠ 0) (hi : h⁻¹ ∈ reg u m univ) :
    OnlyShell u m j h⁻¹ := by
  obtain ⟨-, h₁, m₁, h₂, m₂, e⟩ := hh
  refine ⟨hi, -(h⁻¹ * h⁻¹ * h₁), neg_mem (mul_mem (mul_mem hi hi) m₁), -(h⁻¹ * h⁻¹ * h₂),
    neg_mem (mul_mem (mul_mem hi hi) m₂), fun a => ?_⟩
  have h1 : shift j a (h * h⁻¹) = 0 := by rw [mul_inv_cancel₀ h0]; simp
  rw [Derivation.leibniz, e, smul_eq_mul, smul_eq_mul] at h1
  field_simp
  field_simp at h1
  linear_combination h1

variable (hs : Shell u m) (hd : Irr d) (hx : NoLoop j x) (hxm : x ∈ reg u m univ)

include hs hd hx hxm

/-- Integration by parts with a factor that does not contain the loop momentum. -/
theorem value_parts (a : Fin (L + 1)) (hh : h ∈ reg u m univ) :
    value u m d (x * shift j a h) = -((if a = j.castSucc then d else 0 : ℝ) •
      value u m d (x * h)) := by
  rw [← value_shift hs hd j a (mul_mem hxm hh), Derivation.leibniz, hx a]
  simp

theorem value_parts_ne {a : Fin (L + 1)} (ha : a ≠ j.castSucc) (hh : h ∈ reg u m univ) :
    value u m d (x * shift j a h) = 0 := by
  rw [value_parts hs hd hx hxm a hh, ite_eq_right ha]; simp

/-- The part of a momentum that is orthogonal to the external momentum has the mean zero. -/
theorem value_orthogonal (hd2 : d ≠ 2) {a : Fin (L + 1)} (ha : a ≠ j.castSucc)
    (hh : OnlyShell u m j h) : value u m d (x * ((dot j.castSucc a +
      dot a (Fin.last L) * dot j.castSucc (Fin.last L)) * h)) = 0 := by
  set s : Fld L := dot j.castSucc a + dot a (Fin.last L) * dot j.castSucc (Fin.last L) with hsd
  have hsm : s ∈ reg u m univ := add_mem (dot_mem _ _) (mul_mem (dot_mem _ _) (dot_mem _ _))
  have hap : NoLoop j (dot a (Fin.last L)) := noLoop_dot ha (last_ne j)
  have hxa : NoLoop j (x * dot a (Fin.last L)) := hx.mul hap
  have hxam : x * dot a (Fin.last L) ∈ reg u m univ := mul_mem hxm (dot_mem _ _)
  have hds (c : Fin (L + 1)) : shift j c s =
      dot c a + dot a (Fin.last L) * dot c (Fin.last L) := by
    rw [hsd, map_add, Derivation.leibniz, hap c, shift_ext, shift_dot]
    simp [ha]
  -- the derivative with respect to the product with the external momentum
  have key {h h₁ h₂ : Fld L} (h0 : h ∈ reg u m univ) (e : ∀ a, shift j a h =
      2 * dot a j.castSucc * h₁ + dot a (Fin.last L) * h₂) :
      value u m d (x * (s * h₂)) = 0 := by
    have hq : dot j.castSucc (Fin.last L) * h ∈ reg u m univ := mul_mem (dot_mem _ _) h0
    have e1 := value_parts_ne hs hd hx hxm ha hq
    have e2 := value_parts_ne hs hd hxa hxam (last_ne j) hq
    have e3 := value_parts_ne hs hd hx hxm (last_ne j) (mul_mem hsm h0)
    have h3 : x * (s * h₂) = x * shift j a (dot j.castSucc (Fin.last L) * h) +
        x * dot a (Fin.last L) * shift j (Fin.last L) (dot j.castSucc (Fin.last L) * h) -
          x * shift j (Fin.last L) (s * h) := by
      simp only [Derivation.leibniz, smul_eq_mul, shift_ext, e, hds, dot_last,
        dot_comm (Fin.last L) a, dot_comm (Fin.last L) j.castSucc, dot_comm a j.castSucc]
      rw [hsd]
      ring
    rw [h3, map_sub, map_add, e1, e2, e3]
    simp
  obtain ⟨h0, h₁, m₁, h₂, m₂, e⟩ := hh
  have hq : dot j.castSucc j.castSucc * h ∈ reg u m univ := mul_mem (dot_mem _ _) h0
  have e1 := value_parts_ne hs hd hx hxm ha hq
  have e2 := value_parts_ne hs hd hxa hxam (last_ne j) hq
  have e3 := value_parts hs hd hx hxm j.castSucc (mul_mem hsm h0)
  rw [ite_eq_left rfl] at e3
  have e4 := key (h := dot j.castSucc (Fin.last L) * h)
    (h₁ := dot j.castSucc (Fin.last L) * h₁) (h₂ := h + dot j.castSucc (Fin.last L) * h₂)
    (mul_mem (dot_mem _ _) h0) fun a => by
      rw [Derivation.leibniz, shift_ext, e, smul_eq_mul, smul_eq_mul]; ring
  have h3 : x * shift j a (dot j.castSucc j.castSucc * h) +
      x * dot a (Fin.last L) * shift j (Fin.last L) (dot j.castSucc j.castSucc * h) -
        x * shift j j.castSucc (s * h) =
      (2 : ℝ) • (x * (s * h)) - x * (s * (h + dot j.castSucc (Fin.last L) * h₂)) := by
    simp only [Derivation.leibniz, smul_eq_mul, shift_sq, e, hds, dot_last, Algebra.smul_def,
      dot_comm (Fin.last L) j.castSucc, dot_comm a j.castSucc]
    rw [hsd, map_ofNat]
    ring
  have h4 := congrArg (value u m d) h3
  rw [map_sub, map_add, e1, e2, e3, map_sub, map_smul, e4, Complex.real_smul,
    Complex.real_smul] at h4
  have h5 : ((d - 2 : ℝ) : ℂ) * value u m d (x * (s * h)) = 0 := by
    push_cast at h4 ⊢
    linear_combination h4
  exact (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast sub_ne_zero.2 hd2)

/-- **The mean of the loop momentum is along the external momentum.** -/
theorem value_onShell (hd2 : d ≠ 2) {a : Fin (L + 1)} (ha : a ≠ j.castSucc)
    (hh : OnlyShell u m j h) : value u m d (x * (dot j.castSucc a * h)) =
      value u m d (x * (dot (Fin.last L) a * (-dot j.castSucc (Fin.last L) * h))) := by
  rw [← sub_eq_zero, ← map_sub, ← value_orthogonal hs hd hx hxm hd2 ha hh,
    dot_comm (Fin.last L) a]
  congr 1
  ring

omit hs hd hx hxm in
theorem shift_inv (a : Fin (L + 1)) (y : Fld L) :
    shift j a y⁻¹ = -(y⁻¹ * y⁻¹ * shift j a y) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]; ring

/-- **The value without a scale vanishes.** -/
theorem value_inv_sq (hd2 : d ≠ 2) (h0 : dot j.castSucc j.castSucc ≠ (0 : Fld L))
    (hi : (dot j.castSucc j.castSucc : Fld L)⁻¹ ∈ reg u m univ) :
    value u m d (x * (dot j.castSucc j.castSucc)⁻¹) = 0 := by
  have e := value_parts hs hd hx hxm j.castSucc hi
  have h1 : x * shift j j.castSucc (dot j.castSucc j.castSucc : Fld L)⁻¹ =
      -(2 : ℝ) • (x * (dot j.castSucc j.castSucc)⁻¹) := by
    rw [shift_inv, shift_sq, Algebra.smul_def, map_neg, map_ofNat]
    field_simp
  rw [ite_eq_left rfl, h1, map_smul, Complex.real_smul, Complex.real_smul] at e
  have h5 : ((d - 2 : ℝ) : ℂ) * value u m d (x * (dot j.castSucc j.castSucc)⁻¹) = 0 := by
    push_cast at e ⊢
    linear_combination e
  exact (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast sub_ne_zero.2 hd2)

/-- The value of `1 / r⁴` vanishes too. -/
theorem value_inv_sq_two (hd4 : d ≠ 4) (h0 : dot j.castSucc j.castSucc ≠ (0 : Fld L))
    (hi : (dot j.castSucc j.castSucc : Fld L)⁻¹ ∈ reg u m univ) :
    value u m d (x * ((dot j.castSucc j.castSucc)⁻¹ * (dot j.castSucc j.castSucc)⁻¹)) = 0 := by
  have e := value_parts hs hd hx hxm j.castSucc (mul_mem hi hi)
  have h1 : x * shift j j.castSucc ((dot j.castSucc j.castSucc : Fld L)⁻¹ *
      (dot j.castSucc j.castSucc)⁻¹) =
      -(4 : ℝ) • (x * ((dot j.castSucc j.castSucc)⁻¹ * (dot j.castSucc j.castSucc)⁻¹)) := by
    rw [Derivation.leibniz, shift_inv, shift_sq, smul_eq_mul, Algebra.smul_def, map_neg,
      map_ofNat]
    field_simp
    ring
  rw [ite_eq_left rfl, h1, map_smul, Complex.real_smul, Complex.real_smul] at e
  have h5 : ((d - 4 : ℝ) : ℂ) * value u m d (x * ((dot j.castSucc j.castSucc)⁻¹ *
      (dot j.castSucc j.castSucc)⁻¹)) = 0 := by
    push_cast at e ⊢
    linear_combination e
  exact (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast sub_ne_zero.2 hd4)

omit hs hd hx hxm in
/-- The line of the electron with the momentum `p + r`. -/
theorem shift_shellLine {D : Fld L}
    (hD : D = dot j.castSucc j.castSucc + 2 * dot j.castSucc (Fin.last L)) :
    shift j j.castSucc D = D + dot j.castSucc j.castSucc ∧
      shift j (Fin.last L) D = D - dot j.castSucc j.castSucc - 2 := by
  have h2 (a) : shift j a (2 : Fld L) = 0 := by
    rw [← map_ofNat (algebraMap ℝ (Fld L)) 2]; exact Derivation.map_algebraMap _ _
  constructor
  · rw [hD, map_add, Derivation.leibniz, shift_sq, shift_ext, h2, smul_eq_mul, smul_zero]
    ring
  · rw [hD, map_add, Derivation.leibniz, shift_sq, shift_ext, h2, smul_eq_mul, smul_zero,
      dot_last, dot_comm (Fin.last L) j.castSucc]
    ring

section Line

variable {D : Fld L} (hD : D = dot j.castSucc j.castSucc + 2 * dot j.castSucc (Fin.last L))
  (hD0 : D ≠ 0) (hDi : D⁻¹ ∈ reg u m univ)
include hD hD0 hDi

/-- The tadpole with the power `2`. -/
theorem value_shell_two : 2 * value u m d (x * (D⁻¹ * D⁻¹)) =
    -(d - 2) * value u m d (x * D⁻¹) := by
  have e1 := value_parts hs hd hx hxm j.castSucc hDi
  have e2 := value_parts_ne hs hd hx hxm (last_ne j) hDi
  rw [ite_eq_left rfl] at e1
  have h1 : x * shift j j.castSucc D⁻¹ + x * shift j (Fin.last L) D⁻¹ =
      (2 : ℝ) • (x * (D⁻¹ * D⁻¹)) - (2 : ℝ) • (x * D⁻¹) := by
    rw [shift_inv, shift_inv, (shift_shellLine hD).1, (shift_shellLine hD).2, Algebra.smul_def,
      Algebra.smul_def, map_ofNat]
    field_simp
    ring
  have h2 := congrArg (value u m d) h1
  rw [map_add, e1, e2, map_sub, map_smul, map_smul] at h2
  simp only [Complex.real_smul] at h2
  push_cast at h2
  linear_combination -h2

variable (h0 : dot j.castSucc j.castSucc ≠ (0 : Fld L))
  (hi : (dot j.castSucc j.castSucc : Fld L)⁻¹ ∈ reg u m univ)
include h0 hi

/-- The product of the photon and one electron. -/
theorem value_shell_one : (d - 3) * value u m d (x * ((dot j.castSucc j.castSucc)⁻¹ * D⁻¹)) =
    value u m d (x * (D⁻¹ * D⁻¹)) := by
  have e1 := value_parts hs hd hx hxm j.castSucc (mul_mem hi hDi)
  rw [ite_eq_left rfl] at e1
  have h1 : x * shift j j.castSucc ((dot j.castSucc j.castSucc)⁻¹ * D⁻¹) =
      -(3 : ℝ) • (x * ((dot j.castSucc j.castSucc)⁻¹ * D⁻¹)) - x * (D⁻¹ * D⁻¹) := by
    rw [Derivation.leibniz, shift_inv, shift_inv, (shift_shellLine hD).1, shift_sq,
      smul_eq_mul, smul_eq_mul, Algebra.smul_def, map_neg, map_ofNat]
    field_simp
    ring
  rw [h1, map_sub, map_smul] at e1
  simp only [Complex.real_smul] at e1
  push_cast at e1
  linear_combination e1

/-- The product of the photon and the square of the electron. -/
theorem value_shell_three (hd4 : d ≠ 4) :
    2 * value u m d (x * ((dot j.castSucc j.castSucc)⁻¹ * (D⁻¹ * D⁻¹))) =
      -value u m d (x * (D⁻¹ * D⁻¹)) := by
  have e1 := value_parts_ne hs hd hx hxm (last_ne j) (mul_mem hi hDi)
  have e2 := value_inv_sq_two hs hd hx hxm hd4 h0 hi
  have h1 : x * shift j (Fin.last L) ((dot j.castSucc j.castSucc)⁻¹ * D⁻¹) =
      (2 : ℝ) • (x * ((dot j.castSucc j.castSucc)⁻¹ * (D⁻¹ * D⁻¹))) + x * (D⁻¹ * D⁻¹) -
        x * ((dot j.castSucc j.castSucc)⁻¹ * (dot j.castSucc j.castSucc)⁻¹) := by
    rw [Derivation.leibniz, shift_inv, shift_inv, (shift_shellLine hD).2, shift_sq,
      smul_eq_mul, smul_eq_mul, Algebra.smul_def, map_ofNat, dot_comm (Fin.last L) j.castSucc,
      show 2 * dot j.castSucc (Fin.last L) = D - dot j.castSucc j.castSucc by rw [hD]; ring]
    field_simp
    ring
  rw [h1, map_sub, map_add, map_smul, e2] at e1
  simp only [Complex.real_smul] at e1
  push_cast at e1
  linear_combination e1

end Line

end Rules

end QED.DimReg.Frac

end
