/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Transport
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Group IV(c): mirror images and the three families

* `sum_mirror`: two places of the inner photon that are mirror images have the same value;
* `sum_family`: the values of a place on the union and in a family are equal;
* `bareU_eq_bareAt`: **the eight diagrams and the two counterterms on the union are five diagrams
  with weights and the two counterterms in the three families.**
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.FourLoop.SetThree.Num (Dims)

namespace QED.DimReg.FormalTrace

variable {V : Type*}

instance [DecidableEq V] : DecidableEq (Letter V)
  | .vec v, .vec w => decidable_of_iff (v = w) (by simp)
  | .idx q, .idx r => decidable_of_iff (q = r) (by simp)
  | .vec _, .idx _ => isFalse (by simp)
  | .idx _, .vec _ => isFalse (by simp)

instance [DecidableEq V] : DecidableEq (Factor V)
  | .site y, .site z => decidable_of_iff (y = z) (by simp)
  | .prop v, .prop w => decidable_of_iff (v = w) (by simp)
  | .site _, .prop _ => isFalse (by simp)
  | .prop _, .site _ => isFalse (by simp)

/-- The names of the indices of a word. -/
def names (w : List (Factor V)) : List ℕ :=
  w.filterMap fun | .site (.idx q) => some q | _ => none

theorem countF_eq_count (q : ℕ) (w : List (Factor V)) : countF q w = (names w).count q := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with (v | r) | v
    · rw [countF_vec, ih]; rfl
    · change countF q ([.site (.idx r)] ++ w) = (r :: names w).count q
      rw [countF_append, ih, List.count_cons, add_comm]
      refine congrArg _ ?_
      by_cases h : r = q <;> simp [countF, h]
    · rw [countF_prop, ih]; rfl

theorem matchedF_of_names {l w : List (Factor V)} (h : ∀ q ∈ names l ++ names w,
    (names l).count q ≤ 1 ∧ ((names l).count q + (names w).count q = 0 ∨
      (names l).count q + (names w).count q = 2)) : MatchedF l w := fun q => by
  rw [countF_eq_count, countF_eq_count]
  by_cases hq : q ∈ names l ++ names w
  · exact h q hq
  · rw [List.mem_append, not_or] at hq
    rw [List.count_eq_zero.2 hq.1, List.count_eq_zero.2 hq.2]
    exact ⟨Nat.zero_le _, .inl rfl⟩

end QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopC

variable {M d : ℝ}

/-- One of the eight products of a term of the open line. -/
def entry (l : Mom) (b : Term) (i : Fin 8) : List (Factor Mom) × Term :=
  (full l [b]).getD i.val ([], ⟨0, [], []⟩)

theorem full_eq (l : Mom) (b : Term) : full l [b] = List.ofFn (entry l b) := rfl

theorem sum_full (f : List (Factor Mom) × Term → ℂ) (l : Mom) (b : Term) :
    ((full l [b]).map f).sum = ∑ i, f (entry l b i) := by
  rw [full_eq, List.map_ofFn, List.sum_ofFn]
  rfl

theorem sum_full_cons (f : List (Factor Mom) × Term → ℂ) (l : Mom) (b : Term) (L : List Term) :
    ((full l (b :: L)).map f).sum = ((full l [b]).map f).sum + ((full l L).map f).sum := by
  simp only [full]
  induction loops l with
  | nil => simp
  | cons a A ih =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.sum_append] at ih ⊢
    linear_combination ih

theorem sum_full_list (f : List (Factor Mom) × Term → ℂ) (l : Mom) (L : List Term) :
    ((full l L).map f).sum = (L.map fun b => ((full l [b]).map f).sum).sum := by
  induction L with
  | nil => simp [full, List.flatMap_eq_nil_iff.2]
  | cons b L ih => rw [sum_full_cons, ih, List.map_cons, List.sum_cons]

/-! ### Mirror images -/

/-- The names of the outer photons after the reflection of the line. -/
def nameM : Equiv.Perm ℕ := Equiv.swap 0 2 * Equiv.swap 3 4

/-- The product `τ'` is the mirror image of `τ`: both words are read backwards, `k₁` and `k₃` are
exchanged, and the indices have other names. -/
def IsMirror (n : ℕ) (τ τ' : List (Factor Mom) × Term) : Prop :=
  τ.2.coef = τ'.2.coef ∧
    ((τ'.1.map (Factor.name nameM)).reverse.rotate n = τ.1.map (Factor.on (reorder swapK)) ∧
      (τ'.2.word.map (Factor.name nameM)).reverse.rotate 4 =
        τ.2.word.map (Factor.on (reorder swapK))) ∧
    ((∀ a ∈ τ.2.den, a < 13) ∧ (∀ a ∈ τ'.2.den, a < 13) ∧
      ∀ i : Fin 13, τ.2.den.count i.val = τ'.2.den.count (swapLines i).val) ∧
    ∀ q ∈ names (τ.1.map (Factor.on (reorder swapK))) ++
        names (τ.2.word.map (Factor.on (reorder swapK))),
      (names (τ.1.map (Factor.on (reorder swapK)))).count q ≤ 1 ∧
        ((names (τ.1.map (Factor.on (reorder swapK)))).count q +
          (names (τ.2.word.map (Factor.on (reorder swapK)))).count q = 0 ∨
          (names (τ.1.map (Factor.on (reorder swapK)))).count q +
            (names (τ.2.word.map (Factor.on (reorder swapK)))).count q = 2)

instance (n : ℕ) (τ τ' : List (Factor Mom) × Term) : Decidable (IsMirror n τ τ') :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem valueU_mirror (hM : 0 < M) (hd : d ∈ Dims) {n : ℕ} {τ τ' : List (Factor Mom) × Term}
    (h : IsMirror n τ τ') : valueU d M τ = valueU d M τ' := by
  obtain ⟨h1, ⟨h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := h
  rw [valueU_moved hM hd τ h5 h4 h6, valueU_eq_valueW hM hd h5, valueW, valueW, h1,
    twoWord_mirror _ dotV_comm _ _ nameM.injective (matchedF_of_names h7) ⟨n, h2⟩ ⟨4, h3⟩]

/-- The order of the eight products after the reflection. -/
def orderM : Equiv.Perm (Fin 8) := Equiv.swap 0 2 * Equiv.swap 1 3

/-- **Mirror images have the same value.** -/
theorem sum_mirror (hM : 0 < M) (hd : d ∈ Dims) {b b' : Term}
    (h : ∀ i, IsMirror (if i.val < 6 then 1 else 5) (entry lU b i) (entry lU b' (orderM i))) :
    ((full lU [b]).map (valueU d M)).sum = ((full lU [b']).map (valueU d M)).sum := by
  rw [sum_full, sum_full,
    ← Equiv.sum_comp orderM fun i => valueU d M (entry lU b' i)]
  exact Finset.sum_congr rfl fun i _ => valueU_mirror hM hd (h i)

/-! ### The families -/

/-- The product `τ` of the family `F` is the product `τ'` of the union. -/
def IsTwin (F : Fin 3) (f : Fin 11 → Fin 13) (τ τ' : List (Factor Mom) × Term) : Prop :=
  (τ.2.coef = τ'.2.coef ∧ τ.2.den = τ'.2.den ∧ τ.1.map (Factor.on (reorder swapR)) = τ'.1 ∧
      τ.2.word.map (Factor.on (reorder swapR)) = τ'.2.word) ∧
    (∀ a ∈ τ'.2.den, a < 13) ∧ (∀ a ∈ τ.2.den, ∃ i, (f i).val = a) ∧
      (∀ i : Fin 11, (renumbered F τ.2.den).count i.val = τ.2.den.count (f i).val) ∧
        ∀ b : Fin 14, 11 ≤ b.val → (renumbered F τ.2.den).count b.val = 0

instance (F : Fin 3) (f : Fin 11 → Fin 13) (τ τ' : List (Factor Mom) × Term) :
    Decidable (IsTwin F f τ τ') := inferInstanceAs (Decidable (_ ∧ _))

/-- The lines of the three families in the union. -/
def linesF : Fin 3 → Fin 11 ↪ Fin 13 := ![lines5, lines6, lines7]

theorem valueF_twin (hM : 0 < M) (hd : d ∈ Dims) {F : Fin 3} {τ τ' : List (Factor Mom) × Term}
    (h : IsTwin F (linesF F) τ τ') : valueF F d M τ = valueU d M τ' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  rw [valueU_eq_valueW hM hd h5, ← h1, ← h2, ← h3, ← h4]
  fin_cases F
  · exact valueF_five hM hd τ h6 h7 h8
  · exact valueF_six hM hd τ h6 h7 h8
  · exact valueF_seven hM hd τ h6 h7 h8

/-- **The values in a family** are those on the union. -/
theorem sum_family (hM : 0 < M) (hd : d ∈ Dims) (F : Fin 3) {b b' : Term}
    (h : ∀ i, IsTwin F (linesF F) (entry lF b i) (entry lU b' i)) :
    ((full lF [b]).map (valueF F d M)).sum = ((full lU [b']).map (valueU d M)).sum := by
  rw [sum_full, sum_full]
  exact Finset.sum_congr rfl fun i _ => valueF_twin hM hd (h i)

/-- **The eight diagrams and the two counterterms** in the three families. -/
theorem bareU_eq_bareAt (hM : 0 < M) (hd : d ∈ Dims) : bareU d M = bareAt d M := by
  have m0 := sum_mirror (b := chord rU 7) (b' := chord rU 0) hM hd (by decide +kernel)
  have m1 := sum_mirror (b := chord rU 5) (b' := chord rU 1) hM hd (by decide +kernel)
  have m3 := sum_mirror (b := chord rU 6) (b' := chord rU 3) hM hd (by decide +kernel)
  have f0 := sum_family (b := chord rF 0) (b' := chord rU 0) hM hd 1 (by decide +kernel)
  have f1 := sum_family (b := chord rF 1) (b' := chord rU 1) hM hd 0 (by decide +kernel)
  have f2 := sum_family (b := chord rF 2) (b' := chord rU 2) hM hd 0 (by decide +kernel)
  have f3 := sum_family (b := chord rF 3) (b' := chord rU 3) hM hd 2 (by decide +kernel)
  have f4 := sum_family (b := chord rF 4) (b' := chord rU 4) hM hd 2 (by decide +kernel)
  have t := sum_family (b := treeTerm [6]) (b' := treeTerm [6]) hM hd 1 (by decide +kernel)
  have a1 := sum_family (b := (massTerms [6]).getD 0 (treeTerm []))
    (b' := (massTerms [6]).getD 0 (treeTerm [])) hM hd 1 (by decide +kernel)
  have a3 := sum_family (b := (massTerms [6]).getD 1 (treeTerm []))
    (b' := (massTerms [6]).getD 1 (treeTerm [])) hM hd 1 (by decide +kernel)
  have e (f : List (Factor Mom) × Term → ℂ) (l : Mom) : ((full l (massTerms [6])).map f).sum =
      ((full l [(massTerms [6]).getD 0 (treeTerm [])]).map f).sum +
        ((full l [(massTerms [6]).getD 1 (treeTerm [])]).map f).sum := sum_full_cons f l _ _
  have c : ((full lU (List.ofFn (chord rU))).map (valueU d M)).sum =
      ∑ i, ((full lU [chord rU i]).map (valueU d M)).sum := by
    rw [sum_full_list, List.map_ofFn, List.sum_ofFn]
    rfl
  simp only [bareU, bareAt]
  rw [c, e, e, f0, f1, f2, f3, f4, t, a1, a3, Fin.sum_univ_eight, m0, m1, m3]
  ring

end QED.FourLoop.LoopC

end
