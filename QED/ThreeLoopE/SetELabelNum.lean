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

/-- A monomial in the atoms: the atom `j` is `c` times the variable `v`, where `(v, c) = tab j`. -/
def nMon (tab : List (ℕ × ℤ)) : List (ℕ × ℕ) → DomPoly
  | [] => [(0, 1)]
  | p :: m => (nMon tab m).map fun t =>
      (t.1 + p.2 * domVar (tab.getD p.1 (0, 0)).1, t.2 * (tab.getD p.1 (0, 0)).2 ^ p.2)

/-- A numerator, multiplied by `s`. -/
noncomputable def nPoly (s : ℤ) (tab : List (ℕ × ℤ)) : List (List ℤ × List (ℕ × ℕ)) → DomPoly
  | [] => []
  | t :: T => addE (eMul (fun _ => true) (nMon tab t.2) (eCo s 0 t.1)) (nPoly s tab T)

/-- The monomials of a numerator are small. -/
noncomputable def nOk (s : ℤ) (tab : List (ℕ × ℤ)) (T : List (List ℤ × List (ℕ × ℕ))) : Bool :=
  T.all fun t => Nat.ble t.1.length 16 && (eSmall (eCo s 0 t.1) && (eSmall (nMon tab t.2) &&
    t.2.all fun p => Nat.blt (tab.getD p.1 (0, 0)).1 9 && Nat.blt p.2 16))

/-- The order of the variables. -/
def nVs : List (ℕ × ℕ) := [(8, 0), (7, 0), (5, 0), (2, 0), (6, 0), (4, 0), (3, 0), (1, 0), (0, 0)]

/-- **The check**: `s` times the numerator of the labels is the numerator `T`. -/
noncomputable def nChk (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : List ℤ → ℤ) (ν : List ℤ)
    (labels : LinComb) (B : List DomPoly) (tab : List (ℕ × ℤ)) (s : ℤ)
    (T : List (List ℤ × List (ℕ × ℕ))) : Bool :=
  eMatOk ν labels && (eDensOk (eDens L e fun _ => 0) nVs && (nOk (-1) tab T &&
    ((List.range 9).all (fun v => eSmall (B.getD v [])) &&
      (eExpand (eDens L e fun _ => 0) true 0 nVs (eMat sg ν labels)).any fun R => eSmall R &&
        (nMean nVs R).any fun Q => eSmall Q && (nSub B nVs Q).any fun Z => eSmall Z &&
          (addE (eShift (fun _ => true) 0 s Z) (nPoly (-1) tab T)).isEmpty)))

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

end QED.ThreeLoopE.LabelNum
