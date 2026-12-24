/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetELabelNum
import all QED.ThreeLoopE.SetEGaussBound
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.Ring

/-!
# The numerator of a combination of labels: the check for long numerators

`nChkT` is `nChk` of `SetELabelNum` with a balanced sum of the terms of the numerator. `nPoly` adds
them one after the other, which is quadratic in their number. Soundness is `nChkT_sound`.
-/

public section

namespace QED.ThreeLoopE.LabelNum

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel SetEGauss
open SetEF3h (hVal hRun_sound hVal_mono hVal_mul)

@[expose] section Run

/-- Minus the terms of a numerator. -/
noncomputable def nTerms (tab : List (ℕ × ℤ)) (T : List (List ℤ × List (ℕ × ℕ))) : List DomPoly :=
  T.map fun t => eMul (fun _ => true) (nMon tab (nFlat t.2)) (eCo (-1) 0 t.1)

/-- **The check**: `s` times the numerator of the labels is the numerator `T`. -/
noncomputable def nChkT (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : List ℤ → ℤ) (ν : List ℤ)
    (labels : LinComb) (B : List DomPoly) (tab : List (ℕ × ℤ)) (s : ℤ)
    (T : List (List ℤ × List (ℕ × ℕ))) : Bool :=
  eMatOk ν labels && (eDensOk (eDens L e fun _ => 0) nVs && (nOk tab T &&
    ((List.range 9).all (fun v => eSmall (B.getD v [])) &&
      (eExpand (eDens L e fun _ => 0) true 0 nVs (eMat sg ν labels)).any fun R => eSmall R &&
        (nMean nVs R).any fun Q => eSmall Q && (nSub B nVs Q).any fun Z => eSmall Z &&
          (addE (eShift (fun _ => true) 0 s Z) (tree 40 (nTerms tab T))).isEmpty)))

end Run

theorem eVal_nTerms (tab : List (ℕ × ℤ)) (T : List (List ℤ × List (ℕ × ℕ))) :
    eVal (tree 40 (nTerms tab T)) = eVal (nPoly tab T) := by
  rw [eVal_tree]
  induction T with
  | nil => rfl
  | cons t T ih => rw [nTerms, List.map_cons, List.map_cons, List.sum_cons, nPoly, eVal_addE, ← ih,
      nTerms]

/-- **Soundness of the check.** -/
theorem nChkT_sound {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {sg : List ℤ → ℤ} {ν : List ℤ}
    {labels : LinComb} {B : List DomPoly} {tab : List (ℕ × ℤ)} {s : ℤ}
    {T : List (List ℤ × List (ℕ × ℕ))} (h : nChkT L e sg ν labels B tab s T = true)
    {x z : Fin 10 → ℂ} (h9 : x 9 = z 9)
    (hx : ∀ v : Fin 9, x v.castSucc = hVal z (eVal (B.getD v []))) :
    s * aeval x (labels.map fun t => C (sg t.1) * gDim t.2 * gOpPow L e (gPow ν t.1)).sum =
      (T.map fun t => ThmR.evC t.1 (z 9) * (t.2.map fun p =>
        (((tab.getD p.1 (0, 0)).2 : ℂ) * z (Fin.ofNat 10 (tab.getD p.1 (0, 0)).1)) ^ p.2).prod).sum
      := by
  simp only [nChkT, Bool.and_eq_true, Option.any_eq_true, List.isEmpty_iff] at h
  obtain ⟨hT, hD, hN, hB, R, hR, sR, Q, hQ, sQ, Z, hZ, sZ, h⟩ := h
  have hB' : ∀ v < 9, eSmall (B.getD v []) = true := fun v hv =>
    List.all_eq_true.1 hB v (List.mem_range.2 hv)
  have h1 := eExpand_sound L e (ω := fun _ => 0) (fun _ => by norm_num) sg hT hD hR
  have h2 := sub_eq_zero.1 (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun m hm =>
    Nat.not_lt_zero (m 10 + 0) (Nat.le_of_ble_eq_true (h1 m hm))))
  have h3 : ∀ P, eFor (eRec (fun _ => 0) P) = P := fun P => by
    have : eFor.comp (eRec fun _ => 0) = AlgHom.id ℤ _ := algHom_ext fun x => by
      rw [AlgHom.comp_apply, eRec, aeval_X, map_mul, eFor_X, map_pow, eFor, aeval_X,
        show (10 : Fin 11) = Fin.last 10 from rfl, Fin.snoc_last, one_pow, mul_one]; rfl
    exact DFunLike.congr_fun this P
  have h4 : aeval x (labels.map fun t => C (sg t.1) * gDim t.2 * gOpPow L e (gPow ν t.1)).sum =
      hVal z (eVal Z) := by
    rw [← nSub_sound hB' h9 hx sQ hZ, ← gE_gScal, ← h3 (gScal L e sg (gPow ν) labels), h2,
      nMean_sound sR hQ]; rfl
  have h5 := congrArg (hVal z) (eVal_addE (eShift (fun _ => true) 0 s Z) (tree 40 (nTerms tab T)))
  rw [h, eVal_nil, map_zero, map_add, eShift_exact rfl (eSmall_spec sZ), eMono_zero, mul_one,
    map_mul, map_intCast, eVal_nTerms, nPoly_val z tab T hN] at h5
  rw [h4]
  exact (eq_neg_of_add_eq_zero_left h5.symm).trans (neg_neg _)

end QED.ThreeLoopE.LabelNum
