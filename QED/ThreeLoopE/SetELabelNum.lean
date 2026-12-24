/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hNum
public import QED.ThreeLoopE.SetEThmRDefs
import all QED.ThreeLoopE.SetEGaussBound
import all QED.ThreeLoopE.SetEF3hNum
import QED.ChainProof.SetDDomPolySound
import Mathlib.Tactic.Ring

/-!
# The numerator of a combination of labels as a polynomial in atoms

`nChk` expands the labels, takes the Gaussian mean with symbolic `d` (`nMean`), substitutes a table
of block variables (`nSub`), and compares the result with a numerator given as a list of terms
`(coefficients in d, powers of atoms)`, the form of `ThmR.Term.num`. Soundness is `nChk_sound`.
-/

public section

namespace QED.ThreeLoopE.LabelNum

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.ChainProof.SetDModel SetEGauss
open SetEF3h (hVal hRun_sound hVal_mono hVal_mul)

@[expose] section Run

/-- The Gaussian mean, nothing dropped. -/
noncomputable def nMean (vs : List (ℕ × ℕ)) (p : DomPoly) : Option DomPoly :=
  eRun (fun _ v p => eAct (fun _ => true) (eOps.getD v ([], [])) p) (fun _ p => eSmall p)
    (fun _ _ => true) 300 vs 0 (eForget p)

/-- The substitution of the table `B` for the first nine variables. -/
noncomputable def nSub (B : List DomPoly) (vs : List (ℕ × ℕ)) (p : DomPoly) : Option DomPoly :=
  eRun (fun _ v p => eMul (fun _ => true) (B.getD v []) p) (fun _ p => eSmall p)
    (fun _ _ => true) 300 vs 0 (eForget p)

/-- A product of atoms: the atom `j` is `c` times the variable `v`, where `(v, c) = tab j`. -/
noncomputable def nMon (tab : List (ℕ × ℤ)) : List ℕ → DomPoly
  | [] => [(0, 1)]
  | j :: l => eShift (fun _ => true) (domVar (tab.getD j (0, 0)).1) (tab.getD j (0, 0)).2
      (nMon tab l)

/-- All partial products are small. -/
noncomputable def nMonOk (tab : List (ℕ × ℤ)) : List ℕ → Bool
  | [] => true
  | j :: l => Nat.blt (tab.getD j (0, 0)).1 9 && (eSmall (nMon tab l) && nMonOk tab l)

/-- The factors of a monomial. -/
def nFlat (m : List (ℕ × ℕ)) : List ℕ := m.flatMap fun p => List.replicate p.2 p.1

/-- Minus a numerator. -/
noncomputable def nPoly (tab : List (ℕ × ℤ)) : List (List ℤ × List (ℕ × ℕ)) → DomPoly
  | [] => []
  | t :: T => addE (eMul (fun _ => true) (nMon tab (nFlat t.2)) (eCo (-1) 0 t.1)) (nPoly tab T)

/-- The monomials of a numerator are small. -/
noncomputable def nOk (tab : List (ℕ × ℤ)) (T : List (List ℤ × List (ℕ × ℕ))) : Bool :=
  T.all fun t => Nat.ble t.1.length 16 && (eSmall (eCo (-1) 0 t.1) &&
    (eSmall (nMon tab (nFlat t.2)) && nMonOk tab (nFlat t.2)))

/-- The order of the variables. -/
def nVs : List (ℕ × ℕ) := [(8, 0), (7, 0), (5, 0), (2, 0), (6, 0), (4, 0), (3, 0), (1, 0), (0, 0)]

/-- **The check**: `s` times the numerator of the labels is the numerator `T`. -/
noncomputable def nChk (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : List ℤ → ℤ) (ν : List ℤ)
    (labels : LinComb) (B : List DomPoly) (tab : List (ℕ × ℤ)) (s : ℤ)
    (T : List (List ℤ × List (ℕ × ℕ))) : Bool :=
  eMatOk ν labels && (eDensOk (eDens L e fun _ => 0) nVs && (nOk tab T &&
    ((List.range 9).all (fun v => eSmall (B.getD v [])) &&
      (eExpand (eDens L e fun _ => 0) true 0 nVs (eMat sg ν labels)).any fun R => eSmall R &&
        (nMean nVs R).any fun Q => eSmall Q && (nSub B nVs Q).any fun Z => eSmall Z &&
          (addE (eShift (fun _ => true) 0 s Z) (nPoly tab T)).isEmpty)))

end Run

theorem nMean_sound {R Q : DomPoly} (hR : eSmall R = true) (h : nMean nVs R = some Q) :
    gE (eFor (eVal R)) = eFor (eVal Q) := by
  refine sub_eq_zero.1 (hRun_sound (val := AddMonoidHom.id _) (Ev := gE.toAddMonoidHom) (S := ⊥)
    (A := fun v => (gLet (Fin.ofNat 10 v)).toAddMonoidHom) (fun c j => gE_d c j)
    (fun v hv b hb => ?_) (fun v y hy => ?_) (fun v _ P => gE_X_mul _ P) (by decide) hR h)
  · obtain ⟨h1, h2⟩ := eOps_small v hv
    have h3 := eAct_val (keep := fun _ => true) (S := ⊥) (fun _ _ hm => by cases hm)
      (eSmall_spec hb) h1 h2
    rw [AddSubgroup.mem_bot, sub_eq_zero] at h3
    refine sub_eq_zero.2 ((gLet_op hv _).trans ?_)
    rw [h3]; rfl
  · rw [(AddSubgroup.mem_bot.1 hy : y = 0), map_zero]; exact zero_mem _

theorem nSub_sound {B : List DomPoly} (hB : ∀ v < 9, eSmall (B.getD v []) = true)
    {x z : Fin 10 → ℂ} (h9 : x 9 = z 9)
    (hx : ∀ v : Fin 9, x v.castSucc = hVal z (eVal (B.getD v []))) {R Q : DomPoly}
    (hR : eSmall R = true) (h : nSub B nVs R = some Q) : hVal x (eVal R) = hVal z (eVal Q) := by
  refine sub_eq_zero.1 (hRun_sound (val := (aeval z : _ →ₐ[ℤ] ℂ).toRingHom.toAddMonoidHom)
    (Ev := (aeval x : _ →ₐ[ℤ] ℂ).toRingHom.toAddMonoidHom) (S := ⊥)
    (A := fun v => AddMonoidHom.mulLeft (hVal z (eVal (B.getD v [])))) (fun c j => by simp [h9])
    (fun v hv b hb => sub_eq_zero.2 (hVal_mul (hB v hv) hb).symm) (fun v y hy => ?_)
    (fun v hv P => ?_) (by decide) hR h)
  · rw [(AddSubgroup.mem_bot.1 hy : y = 0), map_zero]; exact zero_mem _
  · change aeval x (X _ * P) = hVal z _ * aeval x P
    rw [map_mul, aeval_X, ← hx ⟨v, hv⟩]
    congr 2; exact Fin.ext (Nat.mod_eq_of_lt (by omega))

theorem hVal_X (z : Fin 10 → ℂ) (v : Fin 10) : hVal z (X v.castSucc) = z v := by
  rw [hVal, AlgHom.comp_apply, eFor_X, aeval_X]

theorem hVal_dimP (z : Fin 10 → ℂ) (p : Poly) : hVal z (eDimP p) = ThmR.evC p (z 9) := by
  induction p with
  | nil => exact map_zero _
  | cons a p ih =>
    have h : eDimP (a :: p) = (a : ERing) + X (Fin.castSucc 9) * eDimP p := rfl
    rw [h, map_add, map_mul, hVal_X, ih, map_intCast]; rfl

theorem nMon_val (z : Fin 10 → ℂ) (tab : List (ℕ × ℤ)) : ∀ l, nMonOk tab l = true →
    hVal z (eVal (nMon tab l)) =
      (l.map fun j => ((tab.getD j (0, 0)).2 : ℂ) * z (Fin.ofNat 10 (tab.getD j (0, 0)).1)).prod
  | [], _ => by simp [nMon, eMono_zero]
  | j :: l, h => by
    simp only [nMonOk, Bool.and_eq_true] at h
    have hv : (tab.getD j (0, 0)).1 < 9 := Nat.le_of_ble_eq_true h.1
    have h1 : ∀ v < 9, domSmall (domVar v) = true := by decide +kernel
    have h2 : (⟨(tab.getD j (0, 0)).1, by omega⟩ : Fin 11) =
        (Fin.ofNat 10 (tab.getD j (0, 0)).1).castSucc :=
      Fin.ext (Nat.mod_eq_of_lt (show (tab.getD j (0, 0)).1 < 10 by omega)).symm
    rw [nMon, eShift_exact (h1 _ hv) (eSmall_spec h.2.1), map_mul, map_mul, map_intCast,
      nMon_val z tab l h.2.2, List.map_cons, List.prod_cons, ← hVal_X z, ← h2, ← eMono_var]

theorem nFlat_prod (f : ℕ → ℂ) (m : List (ℕ × ℕ)) :
    ((nFlat m).map f).prod = (m.map fun p => f p.1 ^ p.2).prod := by
  induction m with
  | nil => rfl
  | cons p m ih => simpa [nFlat] using congrArg (f p.1 ^ p.2 * ·) ih

theorem nPoly_val (z : Fin 10 → ℂ) (tab : List (ℕ × ℤ)) : ∀ T, nOk tab T = true →
    hVal z (eVal (nPoly tab T)) = -(T.map fun t => ThmR.evC t.1 (z 9) * (t.2.map fun p =>
      (((tab.getD p.1 (0, 0)).2 : ℂ) * z (Fin.ofNat 10 (tab.getD p.1 (0, 0)).1)) ^ p.2).prod).sum
  | [], _ => by simp [nPoly]
  | t :: T, h => by
    simp only [nOk, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    have h6 := eVal_eCo (sg := -1) (p := t.1) (j := 0)
      (by rw [zero_add]; exact Nat.le_of_ble_eq_true h1)
    rw [zero_mul, pow_zero, mul_one] at h6
    rw [nPoly, eVal_addE, map_add, hVal_mul h3 h2, h6, map_mul, hVal_dimP, nMon_val z tab _ h4,
      nPoly_val z tab T h5, List.map_cons, List.sum_cons, neg_add, nFlat_prod]
    simp [mul_comm]

/-- **Soundness of the check.** -/
theorem nChk_sound {L : Fin 9 → Fin 3 → ℤ} {e : Fin 9 → ℤ} {sg : List ℤ → ℤ} {ν : List ℤ}
    {labels : LinComb} {B : List DomPoly} {tab : List (ℕ × ℤ)} {s : ℤ}
    {T : List (List ℤ × List (ℕ × ℕ))} (h : nChk L e sg ν labels B tab s T = true)
    {x z : Fin 10 → ℂ} (h9 : x 9 = z 9)
    (hx : ∀ v : Fin 9, x v.castSucc = hVal z (eVal (B.getD v []))) :
    s * aeval x (labels.map fun t => C (sg t.1) * gDim t.2 * gOpPow L e (gPow ν t.1)).sum =
      (T.map fun t => ThmR.evC t.1 (z 9) * (t.2.map fun p =>
        (((tab.getD p.1 (0, 0)).2 : ℂ) * z (Fin.ofNat 10 (tab.getD p.1 (0, 0)).1)) ^ p.2).prod).sum
      := by
  simp only [nChk, Bool.and_eq_true, Option.any_eq_true, List.isEmpty_iff] at h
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
  have h5 := congrArg (hVal z) (eVal_addE (eShift (fun _ => true) 0 s Z) (nPoly tab T))
  rw [h, eVal_nil, map_zero, map_add, eShift_exact rfl (eSmall_spec sZ), eMono_zero, mul_one,
    map_mul, map_intCast, nPoly_val z tab T hN] at h5
  rw [h4]
  exact (eq_neg_of_add_eq_zero_left h5.symm).trans (neg_neg _)

end QED.ThreeLoopE.LabelNum
