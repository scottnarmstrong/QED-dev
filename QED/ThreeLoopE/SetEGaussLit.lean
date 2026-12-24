/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hNum
public import QED.ThreeLoopE.SetEGaussShiftRun
public import QED.ThreeLoopE.SetEThmRDefs
import all QED.ThreeLoopE.SetEGaussBound
import all QED.ThreeLoopE.SetEGaussTop
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Gaussian mean of lifted labels as a literal of Theorem R, for every dimension

For a table of labels `T`, lifted to the powers `ν` on the lines `L`, `e`, this file compares `z`
times the Gaussian mean with a numerator literal of `ThmR.Data`. The dimension stays a variable. The
integrand is given in parts, and the numerator is the join of the parts for their means:

* `eOK` checks the expansion of the labels with the power `j` of `d` against the parts;
* `mOK` checks the mean of one part against its part of the numerator.

`lit_sound` is the soundness for any lines, powers, signs and labels.
-/

public section

namespace QED.ThreeLoopE.SetEGauss

open MvPolynomial QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector SetEF3h QED.ChainProof.SetDModel

@[expose] section Run

/-- Numerators of `ThmR.Data`. -/
abbrev NumL := List (List ℤ × List (ℕ × ℕ))

/-- The packed monomial and the factor of a monomial in the atoms; `(a, v, z)` in the table means
that the atom `a` is `z` times the variable `v`. -/
def lMon (tab : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ) → Option (ℕ × ℤ)
  | [] => some (0, 1)
  | p :: m => match lMon tab m, tab.lookup p.1 with
    | some k, some t => bif Nat.blt p.2 16 && (Nat.blt t.1 9 && domSmall k.1) then
        some (p.2 * domVar t.1 + k.1, t.2 ^ p.2 * k.2) else none
    | _, _ => none

/-- One row of a numerator. -/
noncomputable def lRow (tab : List (ℕ × ℕ × ℤ)) (m : List ℤ × List (ℕ × ℕ)) : Option DomPoly :=
  match lMon tab m.2 with
  | some k => bif Nat.ble m.1.length 16 && domSmall k.1 then
      some (eShift (fun _ => true) k.1 k.2 (eCo 1 0 m.1)) else none
  | none => none

/-- The mean of the part `R` of the integrand, times `z`, is the part `n` of the numerator. -/
noncomputable def mOK (us : List (ℕ × ℕ)) (tab : List (ℕ × ℕ × ℤ)) (z : ℤ) (R : DomPoly)
    (n : NumL) : Bool :=
  eIdealOk [] us && (eSmall R && (n.all (fun m => (lRow tab m).isSome) &&
    match eMean [] us R with
    | some Q => eSmall Q &&
        (addE (tree 40 (n.map fun m => (lRow tab m).getD [])) (eShift (fun _ => true) 0 (-z) Q)).isEmpty
    | none => false))

/-- The coefficients of `d ^ j` in the labels. -/
def lPow (j : ℕ) (T : LinComb) : LinComb :=
  (T.map fun t => (t.1, List.replicate j 0 ++ [t.2.getD j 0])).filter fun t => !intIsZero (t.2.getD j 0)

/-- The powers of `d` in the integrand and in the labels are below `J`. -/
def lDeg (J : ℕ) (T : LinComb) (R : DomPoly) : Bool :=
  T.all (fun t => Nat.ble t.2.length J) && R.all fun t => Nat.blt (domDigit 9 t.1) J

/-- The labels with the power `j` of `d` have the integrand `R` with this power, where `D` is
the table of the nine denominators. -/
noncomputable def eOK (D : List DomPoly) (sg : List ℤ → ℤ) (ν : List ℤ) (T : LinComb)
    (vs : List (ℕ × ℕ)) (R : DomPoly) (j : ℕ) : Bool :=
  eMatOk ν (lPow j T) && (eDensOk D vs &&
    match eExpand D true 0 vs (eMat sg ν (lPow j T)) with
    | some X => (addE X (tree 40 ((R.filter fun t => Nat.beq (domDigit 9 t.1) j).map
        fun t => [(t.1, Int.neg t.2)]))).isEmpty
    | none => false)

/-- The value of a numerator. -/
noncomputable def lVal (A : ℕ → ℂ) (d : ℂ) (n : NumL) : ℂ :=
  (n.map fun m => ThmR.evC m.1 d * (m.2.map fun p => A p.1 ^ p.2).prod).sum

/-- The sum over the labels, in the variables of `gPt`. -/
noncomputable def lNum (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) (sg : List ℤ → ℤ) (ν : List ℤ)
    (T : LinComb) : MvPolynomial (Fin 10) ℤ :=
  (T.map fun t => C (sg t.1) * gDim t.2 * gOpPow L e (gPow ν t.1)).sum

end Run

variable {x : Fin 10 → ℂ} {A : ℕ → ℂ} {tab : List (ℕ × ℕ × ℤ)}

theorem lMon_val (hA : ∀ a t, tab.lookup a = some t → A a = t.2 * x (Fin.ofNat 10 t.1)) :
    ∀ {m : List (ℕ × ℕ)} {k : ℕ × ℤ}, lMon tab m = some k →
      (m.map fun p => A p.1 ^ p.2).prod = k.2 * hVal x (eMono k.1)
  | [], k, h => by
    rw [← Option.some.inj h, eMono_zero, map_one]; simp
  | p :: m, k, h => by
    rw [lMon] at h
    split at h
    · rename_i k' t h1 h2
      simp only [Bool.cond_eq_ite, Option.ite_none_right_eq_some, Option.some.injEq,
        Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨h3, h4, h5⟩, rfl⟩ := h
      have hs : ∀ v < 9, ∀ n < 16, domSmall (n * domVar v) = true ∧
          ∀ y < 10, domDigit y (n * domVar v) = if y = v then n else 0 := by decide +kernel
      obtain ⟨s1, s2⟩ := hs t.1 h4 p.2 h3
      have e : hVal x (eMono (p.2 * domVar t.1)) = x (Fin.ofNat 10 t.1) ^ p.2 := by
        rw [hVal_mono, Finset.prod_eq_single (Fin.ofNat 10 t.1)]
        · have hf : ((Fin.ofNat 10 t.1 : Fin 10) : ℕ) = t.1 := Nat.mod_eq_of_lt (by omega)
          rw [s2 _ (Fin.isLt _), ite_eq_left hf]
        · intro y _ hy
          rw [s2 _ y.isLt, ite_eq_right fun h => hy (Fin.ext ?_), pow_zero]
          rw [h]; exact (Nat.mod_eq_of_lt (by omega)).symm
        · simp
      rw [List.map_cons, List.prod_cons, lMon_val hA h1, hA _ _ h2, eMono_add s1 h5, map_mul, e]
      push_cast; ring
    · cases h

theorem hVal_eDimP (p : Poly) : hVal x (eDimP p) = ThmR.evC p (x 9) := by
  induction p with
  | nil => simp [eDimP, ThmR.evC]
  | cons a p ih =>
    have h9 : hVal x (X 9) = x 9 := by
      rw [hVal, AlgHom.comp_apply, show (9 : Fin 11) = Fin.castSucc 9 from rfl, eFor_X, aeval_X]
    have h : eDimP (a :: p) = (a : ERing) + X 9 * eDimP p := rfl
    rw [h, map_add, map_mul, ih, h9, map_intCast, ThmR.evC]

theorem eCo_small {p : Poly} (hp : p.length ≤ 16) : ∀ t ∈ eCo 1 0 p, domSmall t.1 = true := by
  intro t ht
  have h := eCo_mem (sg := 1) (p := p) (j := 0) (by omega)
  rw [zero_mul] at h
  obtain ⟨i, hi, h⟩ := h t ht
  rw [h]; exact small_d i hi

theorem lRow_val (hA : ∀ a t, tab.lookup a = some t → A a = t.2 * x (Fin.ofNat 10 t.1))
    {m : List ℤ × List (ℕ × ℕ)} {q : DomPoly} (h : lRow tab m = some q) :
    ThmR.evC m.1 (x 9) * (m.2.map fun p => A p.1 ^ p.2).prod = hVal x (eVal q) := by
  rw [lRow] at h
  split at h
  · rename_i k hk
    simp only [Bool.cond_eq_ite, Option.ite_none_right_eq_some, Option.some.injEq,
      Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, rfl⟩ := h
    have h3 := eVal_eCo (sg := 1) (p := m.1) (j := 0) (by omega)
    rw [zero_mul] at h3
    rw [eShift_exact h2 (eCo_small h1), h3, lMon_val hA hk]
    simp only [map_mul, map_intCast, hVal_eDimP, pow_zero, Int.cast_one, one_mul]
    ring
  · cases h

/-- **Soundness of the check of one part.** -/
theorem mOK_sound (hA : ∀ a t, tab.lookup a = some t → A a = t.2 * x (Fin.ofNat 10 t.1))
    {us : List (ℕ × ℕ)} {z : ℤ} {R : DomPoly} {n : NumL} (h : mOK us tab z R n = true) :
    z * aeval x (gE (eFor (eVal R))) = lVal A (x 9) n := by
  simp only [mOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  split at h4
  · rename_i Q hQ
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h4
    have h5 := eMean_sound h1 h2 hQ
    rw [show eIdl [] = ⊥ by simp [eIdl], Ideal.mem_bot, sub_eq_zero] at h5
    have h6 := congrArg (hVal x) ((eVal_addE _ _).symm.trans (congrArg eVal h4.2))
    rw [eShift_exact rfl (eSmall_spec h4.1), eVal_tree, eMono_zero] at h6
    have h7 : hVal x ((n.map fun m => (lRow tab m).getD []).map eVal).sum = lVal A (x 9) n := by
      rw [map_list_sum, List.map_map, List.map_map, lVal]
      refine congrArg _ (List.map_congr_left fun m hm => ?_)
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (h3 m hm)
      rw [lRow_val hA hq, Function.comp_apply, Function.comp_apply, hq]; rfl
    rw [h5, ← h7]
    simp only [map_add, map_mul, Int.cast_neg, map_neg, map_intCast, map_one, eVal_nil, map_zero] at h6
    change (z : ℂ) * hVal x (eVal Q) = _
    linear_combination -h6
  · cases h4

/-! ### The expansion -/

theorem gDim_pow (j : ℕ) (a : ℤ) : gDim (List.replicate j 0 ++ [a]) = C a * X 9 ^ j := by
  induction j with
  | zero => simp [gDim]
  | succ j ih =>
    have h : gDim (List.replicate (j + 1) 0 ++ [a]) =
        C 0 + X 9 * gDim (List.replicate j 0 ++ [a]) := rfl
    rw [h, ih, C_0]; ring

theorem gDim_sum : ∀ (J : ℕ) (p : Poly), p.length ≤ J →
    gDim p = ∑ j ∈ Finset.range J, C (p.getD j 0) * X 9 ^ j
  | J, [], _ => by simp [gDim]
  | 0, a :: p, h => by simp at h
  | J + 1, a :: p, h => by
    have h' : gDim (a :: p) = C a + X 9 * gDim p := rfl
    rw [h', gDim_sum J p (by simpa using h), Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by ring)

theorem gScalP_pow (P : Fin 9 → MvPolynomial (Fin 10) ℤ) (sg : List ℤ → ℤ) (ν : List ℤ) {J : ℕ} :
    ∀ {T : LinComb}, (∀ t ∈ T, t.2.length ≤ J) → gScalP P sg (gPow ν) T =
      ∑ j ∈ Finset.range J, gScalP P sg (gPow ν) (lPow j T)
  | [], _ => by simp [gScalP, lPow]
  | t :: T, h => by
    have ih := gScalP_pow P sg ν (T := T) fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h1 : gScalP P sg (gPow ν) (t :: T) = C (sg t.1) * gDim t.2 * (∏ i, P i ^ gPow ν t.1 i) +
      gScalP P sg (gPow ν) T := by simp [gScalP]
    rw [h1, ih, gDim_sum J t.2 (h t List.mem_cons_self), Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : (List.replicate j 0 ++ [t.2.getD j 0]).getD j 0 = t.2.getD j 0 := by simp [List.getD]
    simp only [lPow, List.map_cons, List.filter_cons, h2]
    split_ifs with h3
    · rw [← gDim_pow]; simp [gScalP]
    · have h4 : t.2.getD j 0 = 0 := eq_zero_of_intIsZero (by simpa using h3)
      rw [h4]; simp

theorem eVal_neg (l : DomPoly) : ((l.map fun t => [(t.1, Int.neg t.2)]).map eVal).sum = -eVal l := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h : ((Int.neg t.2 : ℤ) : ERing) = -(t.2 : ERing) := Int.cast_neg _
    simp only [List.map_cons, List.sum_cons, ih, eVal_cons, eVal_nil, h]; ring

theorem eVal_parts {J : ℕ} : ∀ {R : DomPoly}, (∀ t ∈ R, domDigit 9 t.1 < J) → eVal R =
    ∑ j ∈ Finset.range J, eVal (R.filter fun t => Nat.beq (domDigit 9 t.1) j)
  | [], _ => by simp
  | t :: R, h => by
    have ih := eVal_parts (R := R) fun u hu => h u (List.mem_cons_of_mem _ hu)
    have h1 (j : ℕ) : eVal ((t :: R).filter fun t => Nat.beq (domDigit 9 t.1) j) =
        (if domDigit 9 t.1 = j then (t.2 : ERing) * eMono t.1 else 0) +
          eVal (R.filter fun t => Nat.beq (domDigit 9 t.1) j) := by
      rw [List.filter_cons]
      by_cases hj : domDigit 9 t.1 = j
      · rw [ite_eq_left (hj ▸ Nat.beq_refl _), ite_eq_left hj, eVal_cons]
      · rw [ite_eq_right fun h => hj (Nat.eq_of_beq_eq_true h), ite_eq_right hj, zero_add]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range,
      h t List.mem_cons_self, ite_true, eVal_cons, ih]

variable {D : List DomPoly} {P : Fin 9 → MvPolynomial (Fin 10) ℤ} {sg : List ℤ → ℤ} {ν : List ℤ}
  {T : LinComb}

/-- **Soundness of the check of the expansion**, for one power of `d`. -/
theorem eOK_sound (hP : ∀ i : Fin 9, eVal (D.getD i []) = eRec (fun _ => 0) (P i))
    {vs : List (ℕ × ℕ)} {R : DomPoly} {j : ℕ} (h : eOK D sg ν T vs R j = true) :
    gScalP P sg (gPow ν) (lPow j T) =
      eFor (eVal (R.filter fun t => Nat.beq (domDigit 9 t.1) j)) := by
  simp only [eOK, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  split at h3
  · rename_i X hX
    have h6 := (eVal_addE _ _).symm.trans (congrArg eVal (List.isEmpty_iff.1 h3))
    rw [eVal_tree, eVal_neg, eVal_nil, ← sub_eq_add_neg, sub_eq_zero] at h6
    rw [← h6, eExpand_table hP sg h1 h2 hX]
  · cases h3

/-- **The Gaussian mean of the labels is the literal**, at any point `x`. `Rs` are the parts of the
integrand with the parts of the numerator, and `P` are the denominators. -/
theorem lit_sound (hP : ∀ i : Fin 9, eVal (D.getD i []) = eRec (fun _ => 0) (P i))
    (hA : ∀ a t, tab.lookup a = some t → A a = t.2 * x (Fin.ofNat 10 t.1))
    {us vs : List (ℕ × ℕ)} {z : ℤ} {J : ℕ} {R : DomPoly} {n : NumL} {Rs : List (DomPoly × NumL)}
    (hR : Rs.flatMap Prod.fst = R) (hn : Rs.flatMap Prod.snd = n) (hJ : lDeg J T R = true)
    (hE : ∀ j < J, eOK D sg ν T vs R j = true) (hM : ∀ p ∈ Rs, mOK us tab z p.1 p.2 = true) :
    z * aeval x (gE (gScalP P sg (gPow ν) T)) = lVal A (x 9) n := by
  simp only [lDeg, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at hJ
  have h1 : gScalP P sg (gPow ν) T = eFor (eVal R) := by
    rw [gScalP_pow P sg ν hJ.1, eVal_parts hJ.2, map_sum]
    exact Finset.sum_congr rfl fun j hj => eOK_sound hP (hE j (Finset.mem_range.1 hj))
  rw [h1, ← hR, ← hn]
  clear hR hn h1 hJ hE
  have h0 (p q : DomPoly) : eVal (p ++ q) = eVal p + eVal q := by
    induction p with
    | nil => simp
    | cons t p ih => rw [List.cons_append, eVal_cons, ih, eVal_cons, add_assoc]
  induction Rs with
  | nil => simp [lVal]
  | cons p Rs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h0, map_add, map_add, map_add, mul_add,
      mOK_sound hA (hM p List.mem_cons_self), ih fun q hq => hM q (List.mem_cons_of_mem _ hq)]
    simp [lVal]

/-- The integrand of the labels on the lines `L`, `e`, with the table `eDens`. -/
theorem gE_gScalP (L : Fin 9 → Fin 3 → ℤ) (e : Fin 9 → ℤ) :
    (∀ i : Fin 9, eVal ((eDens L e fun _ => 0).getD i []) = eRec (fun _ => 0) (gDen L e i)) ∧
      gE (gScalP (gDen L e) sg (gPow ν) T) = lNum L e sg ν T :=
  ⟨fun i => eDens_getD L e (fun _ => by norm_num) i, gE_gScal L e sg (gPow ν) T⟩

end QED.ThreeLoopE.SetEGauss
