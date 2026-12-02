/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinSlice
public import QED.DimReg.ThreeLoopFaceFTC

/-!
# Boundary of a differentiated Mellin integral

Each coordinate at exponent one can be integrated by the fundamental theorem of calculus.
After removing the derivative in that coordinate, the remaining derivative word is evaluated
on the boundary point. The prefix compatibility of the coordinate embeddings identifies
these successive faces.
-/

@[expose] public section

open Complex MeasureTheory Set

namespace QED.DimReg.ThreeLoop

open QED.DimReg

variable {N M : ℕ}

private theorem mellinWeightIter_snoc_one (ν : Fin M → ℂ) (x : Fin M → ℝ) (t : ℝ) :
    mellinWeightIter (Fin.snoc ν 1) (Fin.snoc x t) = mellinWeightIter ν x := by
  simp only [mellinWeightIter, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    sub_self, cpow_zero, mul_one]

/-- Integrating one derivative in an unweighted coordinate evaluates the preceding derivative
on the zero face, with a minus sign. -/
theorem integral_mellinWeight_powFamily_last
    (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (z : ℂ)
    (w : List (Fin N)) (f : Fin (M + 1) ↪ Fin N) (ν : Fin M → ℂ)
    (hp : ∀ x ∈ posOrthant M, ∀ t : ℝ, 0 ≤ t →
      0 < MvPolynomial.eval (mellinZeroExtend f (Fin.snoc x t)) P)
    (hc : ∀ w' ∈ [w, w ++ [f (Fin.last M)]],
      IntegrableOn (fun x => mellinWeightIter (Fin.snoc ν 1) x *
        powFamily P a w' z (mellinZeroExtend f x)) (posOrthant (M + 1))) :
    (∫ x in posOrthant (M + 1), mellinWeightIter (Fin.snoc ν 1) x *
        powFamily P a (w ++ [f (Fin.last M)]) z (mellinZeroExtend f x)) =
      -∫ x in posOrthant M, mellinWeightIter ν x *
        powFamily P a w z (mellinZeroExtend (Fin.castSuccEmb.trans f) x) := by
  apply Eq.trans (integral_posOrthant_deriv_last (Φ := fun x => _ * _) (Φ' := fun x => _ * _)
    ?_ (hc w (by simp)) (hc (w ++ [f (Fin.last M)]) (by simp))).2
  rotate_left
  · intro x hx t ht
    have H := hasDerivAt_powFamily (P := P) (a := a) w z (f (Fin.last M)) (hp x hx t ht)
    rw [mellinZeroExtend_apply, Fin.snoc_last] at H
    simp_rw [mellinZeroExtend_snoc f x] at H
    simpa only [mellinWeightIter_snoc_one] using H.const_mul (mellinWeightIter ν x)
  · congr 1
    apply setIntegral_congr_fun (measurableSet_posOrthant _)
    intro x _
    simp only [mellinWeightIter_snoc_one, mellinZeroExtend_snoc_zero]

/-- The excluded derivatives remain on the active face. All others are integrated in the
order prescribed by the coordinate embeddings. -/
theorem integral_mellinWeight_powFamily_faces
    (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ) (z : ℂ) (K : ℕ)
    (f : (k : ℕ) → Fin (M + k) ↪ Fin N) (ν : (k : ℕ) → Fin (M + k) → ℂ)
    (w : ℕ → List (Fin N))
    (hf : ∀ k < K, f k = Fin.castSuccEmb.trans (f (k + 1)))
    (hν : ∀ k < K, ν (k + 1) = Fin.snoc (ν k) 1)
    (hw : ∀ k < K, w (k + 1) = w k ++ [f (k + 1) (Fin.last (M + k))])
    (hp : ∀ k < K, ∀ x ∈ posOrthant (M + k), ∀ t : ℝ, 0 ≤ t →
      0 < MvPolynomial.eval (mellinZeroExtend (f (k + 1)) (Fin.snoc x t)) P)
    (hc : ∀ k < K, ∀ w' ∈ [w k, w (k + 1)],
      IntegrableOn (fun x => mellinWeightIter (ν (k + 1)) x *
        powFamily P a w' z (mellinZeroExtend (f (k + 1)) x)) (posOrthant (M + k + 1))) :
    (∫ x in posOrthant (M + K), mellinWeightIter (ν K) x *
      powFamily P a (w K) z (mellinZeroExtend (f K) x)) =
      (-1 : ℂ) ^ K * ∫ x in posOrthant M, mellinWeightIter (ν 0) x *
        powFamily P a (w 0) z (mellinZeroExtend (f 0) x) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hk : k < k + 1 := Nat.lt_succ_self k
    have he := integral_mellinWeight_powFamily_last (M := M + k) P a z (w k) (f (k + 1)) (ν k)
      (hp k hk) (by
        intro w' hw'
        rw [← hν k hk]
        exact hc k hk w' (by rwa [hw k hk]))
    rw [← hν k hk, ← hw k hk, ← hf k hk] at he
    change (∫ x in posOrthant (M + k + 1), _) = _
    rw [he, ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      (fun j hj => hν j (Nat.lt_succ_of_lt hj)) (fun j hj => hw j (Nat.lt_succ_of_lt hj))
      (fun j hj => hp j (Nat.lt_succ_of_lt hj)) (fun j hj => hc j (Nat.lt_succ_of_lt hj)),
      pow_succ]
    ring

end QED.DimReg.ThreeLoop
