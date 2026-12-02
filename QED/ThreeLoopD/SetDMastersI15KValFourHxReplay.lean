/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI15KValFourHxCoefficients
public import QED.ThreeLoopD.SetDMastersI15KValFourHxMoments

/-!
# Replay of the signed slice as a polynomial in harmonic functions

The factor 1 - u clears the two moving offsets from the primitive.
Evaluation of the compact signed shuffle power then uses only products of
harmonic functions and rational polynomial operations.
-/

public section

open Real Set QED.Polylog.HPL

namespace QED.ThreeLoopD

/-- The factor clearing the moving offsets in the signed primitive. -/
def i15Hx4OneSubPoly : I15Hx4Polynomial :=
  i15Hx4PolyAdd (i15Hx4PolyRat 1) (i15Hx4PolyScale (-1) i15Hx4PolyU)

@[simp] theorem i15Hx4OneSubPoly_value (u : ℝ) :
    i15Hx4PolyValue u i15Hx4OneSubPoly = 1 - u := by
  simp [i15Hx4OneSubPoly, sub_eq_add_neg]

private def i15Hx4PrimFactor : I15Hx4Letter → I15Hx4Polynomial
  | .zero => i15Hx4OneSubPoly
  | .one => []
  | .pos => i15Hx4PolyRat 1
  | .neg => i15Hx4PolyScale (-1) i15Hx4PolyU

private def i15Hx4PrimPoly : List I15Hx4Letter → I15Hx4Polynomial
  | [] => i15Hx4OneSubPoly
  | a :: w =>
    let p := i15Hx4PolyScale (-1) (i15Hx4PrimPoly w)
    if a = .one then p
    else i15Hx4PolyAdd (i15Hx4PolyMul (i15Hx4PrimFactor a)
      (i15Hx4EndpointPoly (a :: w))) p

private theorem i15Hx4PrimFactor_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : I15Hx4Letter) (ha : a ≠ .one) :
    i15Hx4PolyValue u (i15Hx4PrimFactor a) = (1 - u) * (1 + i15Hx4Offset u a) := by
  have hn := (sub_pos.2 hu.2).ne'
  cases a with
  | one => exact (ha rfl).elim
  | zero => simp [i15Hx4PrimFactor, i15Hx4Offset]
  | pos =>
    simp only [i15Hx4PrimFactor, i15Hx4PolyValue_rat, Rat.cast_one, i15Hx4Offset]
    field_simp [hn]
    ring
  | neg =>
    simp only [i15Hx4PrimFactor, i15Hx4PolyValue_scale, i15Hx4PolyValue_u, Rat.cast_neg,
      Rat.cast_one, neg_one_mul, i15Hx4Offset]
    field_simp [hn]
    ring

private theorem i15Hx4PrimPoly_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (w : List I15Hx4Letter) :
    i15Hx4PolyValue u (i15Hx4PrimPoly w) = (1 - u) * i15Hx4PrimOne u w := by
  induction w with
  | nil => simp [i15Hx4PrimPoly, i15Hx4PrimOne]
  | cons a w ih =>
    by_cases ha : a = .one
    · simp [i15Hx4PrimPoly, i15Hx4PrimOne, ha, ih]
    · simp only [i15Hx4PrimPoly, i15Hx4PrimOne, ite_eq_right ha, i15Hx4PolyValue_add,
        i15Hx4PolyValue_mul hu, i15Hx4PolyValue_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul, ih]
      rw [i15Hx4PrimFactor_value hu a ha, i15Hx4EndpointPoly_correct hu _ (by simpa using ha)]
      ring

private def i15Hx4LogPowerPoly (n : ℕ) : I15Hx4Polynomial :=
  i15Hx4PolyScale ((-1 : ℚ) ^ n * (n.factorial : ℚ))
    (i15Hx4PolyHpl (List.replicate n .zero))

private theorem i15Hx4LogPowerPoly_value (u : ℝ) (n : ℕ) :
    i15Hx4PolyValue u (i15Hx4LogPowerPoly n) = (-log u) ^ n := by
  have hz : AllZero (List.replicate n Letter.zero) := by
    intro a ha
    exact (List.eq_of_mem_replicate ha)
  simp only [i15Hx4LogPowerPoly, i15Hx4PolyValue_scale, i15Hx4PolyValue_hpl,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
    hpl_of_allZero hz, List.length_replicate]
  rw [show (-log u) ^ n = (-1 : ℝ) ^ n * log u ^ n by rw [← mul_pow, neg_one_mul]]
  field_simp [Nat.factorial_ne_zero n]

/-- The weighted sum of primitive polynomials for a fixed prefix and remaining length. -/
def i15Hx4MomentPoly (m : ℚ) : ℕ → List I15Hx4Letter → I15Hx4Polynomial
  | 0, p => i15Hx4PrimPoly p
  | n + 1, p =>
    i15Hx4PolyAdd
      (i15Hx4PolyAdd (i15Hx4MomentPoly m n (p ++ [.zero]))
        (i15Hx4MomentPoly m n (p ++ [.one])))
      (i15Hx4PolyAdd (i15Hx4PolyScale m (i15Hx4MomentPoly m n (p ++ [.pos])))
        (i15Hx4PolyScale m (i15Hx4MomentPoly m n (p ++ [.neg]))))

private theorem i15Hx4MomentPoly_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (m : ℚ)
    (n : ℕ) (p : List I15Hx4Letter) :
    i15Hx4PolyValue u (i15Hx4MomentPoly m n p) =
      (1 - u) * i15Hx4Moment m n (fun w => i15Hx4PrimOne u (p ++ w)) := by
  induction n generalizing p with
  | zero => simpa only [i15Hx4MomentPoly, i15Hx4Moment, List.append_nil] using
      i15Hx4PrimPoly_value hu p
  | succ n ih =>
    simp only [i15Hx4MomentPoly, i15Hx4PolyValue_add, i15Hx4PolyValue_scale, ih,
      i15Hx4Moment_cons, List.append_assoc, List.singleton_append]
    ring

/-- The multiplicity-weighted contribution of one word length to the fourth slice power. -/
def i15Hx4SlicePowerTerm (m : ℚ) (n k : ℕ) (c : ℚ) : I15Hx4Polynomial :=
  i15Hx4PolyScale c (i15Hx4PolyMul (i15Hx4LogPowerPoly k) (i15Hx4MomentPoly m n []))

private theorem i15Hx4SlicePowerTerm_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (m : ℚ) (n k : ℕ) (c : ℚ) :
    i15Hx4PolyValue u (i15Hx4SlicePowerTerm m n k c) =
      (c : ℝ) * ((-log u) ^ k * ((1 - u) * i15Hx4Moment m n (i15Hx4PrimOne u))) := by
  simp only [i15Hx4SlicePowerTerm, i15Hx4PolyValue_scale, i15Hx4PolyValue_mul hu,
    i15Hx4LogPowerPoly_value, i15Hx4MomentPoly_value hu, List.nil_append]

/-- Polynomial for the primitive of a fourth shuffle power, with cleared denominator. -/
@[expose] def i15Hx4SlicePowerPoly (m : ℚ) : I15Hx4Polynomial :=
  i15Hx4PolyAdd (i15Hx4SlicePowerTerm m 0 4 1)
    (i15Hx4PolyAdd (i15Hx4SlicePowerTerm m 1 3 4)
      (i15Hx4PolyAdd (i15Hx4SlicePowerTerm m 2 2 12)
        (i15Hx4PolyAdd (i15Hx4SlicePowerTerm m 3 1 24) (i15Hx4SlicePowerTerm m 4 0 24))))

private theorem i15Hx4SlicePowerPoly_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (m : ℚ) :
    i15Hx4PolyValue u (i15Hx4SlicePowerPoly m) =
      (1 - u) * i15Hx4Eval (fun w _ => i15Hx4PrimOne u w)
        (i15Hx4Power (i15Hx4Linear u m) 4) 1 := by
  simp only [i15Hx4SlicePowerPoly, i15Hx4PolyValue_add, i15Hx4SlicePowerTerm_value hu,
    i15Hx4Fourth_moments]
  norm_num
  ring

/-- The polynomial for the signed slice after multiplication by 24 times u times (1 - u). -/
@[expose] def i15Hx4SlicePoly : I15Hx4Polynomial :=
  i15Hx4PolyAdd (i15Hx4PolyMul (i15Hx4PolyMul i15Hx4OneSubPoly i15Hx4OneSubPoly)
    (i15Hx4SlicePowerPoly (-2))) (i15Hx4PolyScale (-1) (i15Hx4SlicePowerPoly 0))

/-- The rational polynomial evaluates to the cleared signed slice. -/
theorem i15Hx4SlicePoly_value {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    i15Hx4PolyValue u i15Hx4SlicePoly = 24 * u * (1 - u) * i15HxPhi41 u := by
  simp only [i15Hx4SlicePoly, i15Hx4PolyValue_add, i15Hx4PolyValue_mul hu,
    i15Hx4OneSubPoly_value, i15Hx4PolyValue_scale, Rat.cast_neg, Rat.cast_one, neg_one_mul,
    i15Hx4SlicePowerPoly_value hu]
  norm_num [i15HxPhi41]
  field_simp [hu.1.ne']
  ring

end QED.ThreeLoopD
