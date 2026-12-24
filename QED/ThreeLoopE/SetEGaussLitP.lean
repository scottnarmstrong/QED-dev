/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEGaussLit
import all QED.ThreeLoopE.SetEGaussBound
import all QED.ThreeLoopE.SetEGaussTop
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Literals of Theorem R with atoms that are sums of variables

A supplement to `QED.ThreeLoopE.SetEGaussLit` for numerators in which a few monomials contain atoms
that are sums of the variables of the Gaussian mean. `mOKP` is the check of one part, with a second
table for these atoms, and `lit_soundP` is the soundness. `mrgT` merges sorted parts of a numerator,
so that a numerator in another order is compared by its rows.
-/

public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector SetEF3h QED.ChainProof.SetDModel

@[expose] section Run

/-- The product of `q` with the power `n` of `D`. -/
noncomputable def pPow (D : DomPoly) : ℕ → DomPoly → Option DomPoly
  | 0, q => some q
  | n + 1, q => bif eSmall D && eSmall q then pPow D n (eMul (fun _ => true) D q) else none

/-- The product of `q` with a monomial in atoms, where `tab` gives the atoms as polynomials. -/
noncomputable def pMon (tab : List (ℕ × DomPoly)) (q : DomPoly) : List (ℕ × ℕ) → Option DomPoly
  | [] => some q
  | p :: m => match pMon tab q m, tab.lookup p.1 with
    | some r, some D => pPow D p.2 r
    | _, _ => none

/-- One row of a numerator, with the second table for the rows that `lRow` does not read. -/
noncomputable def pRow (tab : List (ℕ × ℕ × ℤ)) (tabP : List (ℕ × DomPoly))
    (m : List ℤ × List (ℕ × ℕ)) : Option DomPoly :=
  match lRow tab m with
  | some q => some q
  | none => bif Nat.ble m.1.length 16 then pMon tabP (eCo 1 0 m.1) m.2 else none

/-- The mean of the part `R` of the integrand, times `z`, is the part `n` of the numerator. -/
noncomputable def mOKP (us : List (ℕ × ℕ)) (tab : List (ℕ × ℕ × ℤ)) (tabP : List (ℕ × DomPoly))
    (z : ℤ) (R : DomPoly) (n : NumL) : Bool :=
  eIdealOk [] us && (eSmall R && (n.all (fun m => (pRow tab tabP m).isSome) &&
    match eMean [] us R with
    | some Q => eSmall Q && (addE (tree 40 (n.map fun m => (pRow tab tabP m).getD []))
        (eShift (fun _ => true) 0 (-z) Q)).isEmpty
    | none => false))

/-- Rows with keys. -/
abbrev KNum := List (ℕ × List ℤ × List (ℕ × ℕ))

/-- The rows with their packed monomials. -/
def keys (tab : List (ℕ × ℕ × ℤ)) (n : NumL) : KNum :=
  n.map fun m => (((lMon tab m.2).getD (0, 0)).1, m)

/-- Merge two lists of rows by the keys. -/
def mrg : KNum → KNum → KNum
  | [], b => b
  | r :: a, b => ins r (mrg a) b
where
  /-- Insert `r` and continue with `f`. -/
  ins (r : ℕ × List ℤ × List (ℕ × ℕ)) (f : KNum → KNum) : KNum → KNum
    | [] => r :: f []
    | s :: b => bif Nat.ble r.1 s.1 then r :: f (s :: b) else s :: ins r f b

/-- Merge neighbours. -/
def mrgP : List KNum → List KNum
  | a :: b :: l => mrg a b :: mrgP l
  | l => l

/-- Merge a list of lists in `n` rounds. -/
def mrgT : ℕ → List KNum → KNum
  | 0, l => l.flatten
  | n + 1, l => mrgT n (mrgP l)

end Run

variable {x : Fin 10 → ℂ} {A : ℕ → ℂ} {tab : List (ℕ × ℕ × ℤ)} {tabP : List (ℕ × DomPoly)}

theorem hVal_var {v : ℕ} (hv : v < 9) : hVal x (eMono (domVar v)) = x (Fin.ofNat 10 v) := by
  have h : lMon [(0, v, 1)] [(0, 1)] = some (domVar v, 1) := by
    revert v; decide
  have := lMon_val (x := x) (A := fun _ => x (Fin.ofNat 10 v)) (tab := [(0, v, 1)])
    (fun a t hat => by
      have : t = (v, 1) := by
        by_cases ha : a = 0
        · subst ha; simpa using hat.symm
        · simp [List.lookup, beq_eq_false_iff_ne.2 ha] at hat
      rw [this]; simp) h
  simpa using this.symm

theorem pPow_val {D : DomPoly} : ∀ {n : ℕ} {q r : DomPoly}, pPow D n q = some r →
    hVal x (eVal r) = hVal x (eVal D) ^ n * hVal x (eVal q)
  | 0, q, r, h => by rw [← Option.some.inj h, pow_zero, one_mul]
  | n + 1, q, r, h => by
    simp only [pPow, Bool.cond_eq_ite, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h⟩ := h
    have h3 := eMul_val (keep := fun _ => true) (S := ⊥) (fun _ _ h => by cases h)
      (eSmall_spec h1) (eSmall_spec h2)
    rw [pPow_val h, ← sub_eq_zero.1 (AddSubgroup.mem_bot.1 h3), map_mul]; ring

theorem pMon_val (hB : ∀ a D, tabP.lookup a = some D → A a = hVal x (eVal D)) {q : DomPoly} :
    ∀ {m : List (ℕ × ℕ)} {r : DomPoly}, pMon tabP q m = some r →
      hVal x (eVal r) = hVal x (eVal q) * (m.map fun p => A p.1 ^ p.2).prod
  | [], r, h => by rw [← Option.some.inj h]; simp
  | p :: m, r, h => by
    rw [pMon] at h
    split at h
    · rename_i r' D h1 h2
      rw [pPow_val h, pMon_val hB h1, List.map_cons, List.prod_cons, hB _ _ h2]; ring
    · cases h

theorem pRow_val (hA : ∀ a t, tab.lookup a = some t → A a = t.2 * x (Fin.ofNat 10 t.1))
    (hB : ∀ a D, tabP.lookup a = some D → A a = hVal x (eVal D))
    {m : List ℤ × List (ℕ × ℕ)} {q : DomPoly} (h : pRow tab tabP m = some q) :
    ThmR.evC m.1 (x 9) * (m.2.map fun p => A p.1 ^ p.2).prod = hVal x (eVal q) := by
  rw [pRow] at h
  split at h
  · rename_i r hr
    rw [← Option.some.inj h, lRow_val hA hr]
  · simp only [Bool.cond_eq_ite, Option.ite_none_right_eq_some, Nat.ble_eq] at h
    have h3 := eVal_eCo (sg := 1) (p := m.1) (j := 0) (by omega)
    rw [zero_mul] at h3
    rw [pMon_val hB h.2, h3]
    simp [hVal_eDimP]

/-- **Soundness of the check of one part.** -/
theorem mOKP_sound (hA : ∀ a t, tab.lookup a = some t → A a = t.2 * x (Fin.ofNat 10 t.1))
    (hB : ∀ a D, tabP.lookup a = some D → A a = hVal x (eVal D))
    {us : List (ℕ × ℕ)} {z : ℤ} {R : DomPoly} {n : NumL} (h : mOKP us tab tabP z R n = true) :
    z * aeval x (gE (eFor (eVal R))) = lVal A (x 9) n := by
  simp only [mOKP, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  split at h4
  · rename_i Q hQ
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h4
    have h5 := eMean_sound h1 h2 hQ
    rw [show eIdl [] = ⊥ by simp [eIdl], Ideal.mem_bot, sub_eq_zero] at h5
    have h6 := congrArg (hVal x) ((eVal_addE _ _).symm.trans (congrArg eVal h4.2))
    rw [eShift_exact rfl (eSmall_spec h4.1), eVal_tree, eMono_zero] at h6
    have h7 : hVal x ((n.map fun m => (pRow tab tabP m).getD []).map eVal).sum =
        lVal A (x 9) n := by
      rw [map_list_sum, List.map_map, List.map_map, lVal]
      refine congrArg _ (List.map_congr_left fun m hm => ?_)
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (h3 m hm)
      rw [pRow_val hA hB hq, Function.comp_apply, Function.comp_apply, hq]; rfl
    rw [h5, ← h7]
    simp only [map_add, map_mul, Int.cast_neg, map_neg, map_intCast, map_one, eVal_nil,
      map_zero] at h6
    change (z : ℂ) * hVal x (eVal Q) = _
    linear_combination -h6
  · cases h4

/-! ### The order of the rows -/

variable {d : ℂ}

theorem lVal_append (a b : NumL) : lVal A d (a ++ b) = lVal A d a + lVal A d b := by simp [lVal]

theorem lVal_mrg : ∀ a b : KNum, lVal A d ((mrg a b).map Prod.snd) =
    lVal A d (a.map Prod.snd) + lVal A d (b.map Prod.snd)
  | [], b => by simp [mrg, lVal]
  | r :: a, b => by
    have hc : ∀ (s : ℕ × List ℤ × List (ℕ × ℕ)) (l : KNum), lVal A d ((s :: l).map Prod.snd) =
        lVal A d [s.2] + lVal A d (l.map Prod.snd) := fun s l => by simp [lVal]
    rw [mrg]
    induction b with
    | nil => rw [mrg.ins, hc, lVal_mrg a, hc]; ring
    | cons s b ih =>
      rw [mrg.ins, Bool.cond_eq_ite]
      split_ifs
      · rw [hc, lVal_mrg a, hc r]; ring
      · rw [hc, ih, hc s b]; ring

theorem lVal_mrgP : ∀ l : List KNum, ((mrgP l).map fun a => lVal A d (a.map Prod.snd)).sum =
    (l.map fun a => lVal A d (a.map Prod.snd)).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by simp [mrgP, lVal_mrg, lVal_mrgP l, add_assoc]

/-- The merge of the parts has the sum of their values. -/
theorem lVal_mrgT (tab : List (ℕ × ℕ × ℤ)) (n : ℕ) (l : List NumL) :
    lVal A d ((mrgT n (l.map (keys tab))).map Prod.snd) = (l.map (lVal A d)).sum := by
  have h : ∀ (n : ℕ) (l : List KNum), lVal A d ((mrgT n l).map Prod.snd) =
      (l.map fun a => lVal A d (a.map Prod.snd)).sum := fun n => by
    induction n with
    | zero =>
      intro l
      induction l with
      | nil => simp [mrgT, lVal]
      | cons a l ih =>
        rw [mrgT] at ih ⊢
        rw [List.flatten_cons, List.map_append, lVal_append, ih, List.map_cons, List.sum_cons]
    | succ n ih => exact fun l => by rw [mrgT, ih, lVal_mrgP]
  rw [h, List.map_map]
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  simp [keys, Function.comp_def]

variable {D : List DomPoly} {P : Fin 9 → MvPolynomial (Fin 10) ℤ} {sg : List ℤ → ℤ} {ν : List ℤ}
  {T : LinComb}

/-- **The Gaussian mean of the labels is the sum of the parts**, at any point `x`, where the parts
can be checked in any way. -/
theorem lit_soundP (hP : ∀ i : Fin 9, eVal (D.getD i []) = eRec (fun _ => 0) (P i))
    {vs : List (ℕ × ℕ)} {z : ℤ} {J : ℕ} {R : DomPoly} {Rs : List (DomPoly × NumL)}
    (hR : Rs.flatMap Prod.fst = R) (hJ : lDeg J T R = true)
    (hE : ∀ j < J, eOK D sg ν T vs R j = true)
    (hM : ∀ p ∈ Rs, z * aeval x (gE (eFor (eVal p.1))) = lVal A (x 9) p.2) :
    z * aeval x (gE (gScalP P sg (gPow ν) T)) = (Rs.map fun p => lVal A (x 9) p.2).sum := by
  simp only [lDeg, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at hJ
  have h1 : gScalP P sg (gPow ν) T = eFor (eVal R) := by
    rw [gScalP_pow P sg ν hJ.1, eVal_parts hJ.2, map_sum]
    exact Finset.sum_congr rfl fun j hj => eOK_sound hP (hE j (Finset.mem_range.1 hj))
  rw [h1, ← hR]
  clear hR h1 hJ hE
  have h0 (p q : DomPoly) : eVal (p ++ q) = eVal p + eVal q := by
    induction p with
    | nil => simp
    | cons t p ih => rw [List.cons_append, eVal_cons, ih, eVal_cons, add_assoc]
  induction Rs with
  | nil => simp
  | cons p Rs ih =>
    rw [List.flatMap_cons, h0, map_add, map_add, map_add, mul_add, hM p List.mem_cons_self,
      ih fun q hq => hM q (List.mem_cons_of_mem _ hq), List.map_cons, List.sum_cons]

end QED.ThreeLoopE.SetEGauss
