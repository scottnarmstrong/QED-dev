/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRChk
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tree covers the space

A decision tree of integer linear forms. At a leaf the forms of the path give nonnegative
coordinates on a simplex spanned by rays of one cone. So a bound that holds on all these simplices
holds everywhere (`tree_sound`).
-/

public section

open Finset

namespace QED.ThreeLoopE.ThmR

/-- The value of a linear form. -/
@[expose] noncomputable def lf : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: h, x => a * x 0 + lf h fun i => x (i + 1)

theorem lf_cadd (a : List ℤ) : ∀ (b : List ℤ) (x : ℕ → ℝ), lf (cadd a b) x = lf a x + lf b x := by
  induction a with
  | nil => intro b x; simp [cadd, lf]
  | cons a m ih =>
    intro b x
    cases b with
    | nil => simp [cadd, lf]
    | cons b v => simp only [cadd, lf, ih]; push_cast; ring

theorem lf_smul (c : ℤ) (a : List ℤ) : ∀ x : ℕ → ℝ, lf (a.map fun y => c * y) x = c * lf a x := by
  induction a with
  | nil => intro x; simp [lf]
  | cons a m ih => intro x; simp only [List.map_cons, lf, ih]; push_cast; ring

theorem lf_zero {a : List ℤ} (h : a.all (fun y => y == 0) = true) : ∀ x : ℕ → ℝ, lf a x = 0 := by
  induction a with
  | nil => intro x; rfl
  | cons a m ih =>
    intro x
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [lf, ih h.2, eq_of_beq h.1]

theorem lf_unit (c : ℤ) (i : ℕ) : ∀ x : ℕ → ℝ, lf (List.replicate i 0 ++ [c]) x = c * x i := by
  induction i with
  | zero => intro x; simp [lf]
  | succ i ih => intro x; simp [List.replicate_succ, lf, ih]

theorem lf_comb {path : List (List ℤ)} {x : ℕ → ℝ} (h : ∀ f ∈ path, 0 ≤ lf f x)
    (l : List (ℕ × ℕ)) : 0 ≤ lf (comb path l) x := by
  induction l with
  | nil => simp [comb, lf]
  | cons p l ih =>
    have e : comb path (p :: l) =
      cadd ((path.getD p.1 []).map fun x => (p.2 : ℤ) * x) (comb path l) := rfl
    have h1 : 0 ≤ lf (path.getD p.1 []) x := by
      rw [List.getD]
      cases hk : path[p.1]? with
      | none => simp [lf]
      | some f => exact h f (List.mem_of_getElem? hk)
    rw [e, lf_cadd, lf_smul]
    push_cast; positivity

theorem addOuter_spec (D : List ℤ) (x : ℕ → ℝ) (M : List (List ℤ)) : ∀ v : List ℤ,
    (addOuter v D M).length = M.length ∧ ∀ i < M.length,
      lf ((addOuter v D M).getD i []) x = v.getD i 0 * lf D x + lf (M.getD i []) x := by
  induction M with
  | nil => intro v; cases v <;> simp [addOuter]
  | cons r M ih =>
    intro v
    cases v with
    | nil => simp [addOuter]
    | cons a v =>
      refine ⟨by simp [addOuter, (ih v).1], fun i hi => ?_⟩
      cases i with
      | zero => simp only [addOuter, List.getD_cons_zero, lf_cadd, lf_smul]
      | succ i => simpa [addOuter] using (ih v).2 i (by simpa using hi)

theorem outer_spec (x : ℕ → ℝ) (M : List (List ℤ)) (V : List (List ℤ)) :
    ∀ Ds : List (List ℤ), V.length = Ds.length → (outer V Ds M).length = M.length ∧
      ∀ i < M.length, lf ((outer V Ds M).getD i []) x =
        (∑ j ∈ range V.length, ((V.getD j []).getD i 0 : ℝ) * lf (Ds.getD j []) x) +
          lf (M.getD i []) x := by
  induction V with
  | nil => intro Ds _; cases Ds <;> simp [outer]
  | cons v V ih =>
    intro Ds h
    cases Ds with
    | nil => simp at h
    | cons D Ds =>
      obtain ⟨h1, h2⟩ := ih Ds (by simpa using h)
      obtain ⟨h3, h4⟩ := addOuter_spec D x (outer V Ds M) v
      refine ⟨h3.trans h1, fun i hi => ?_⟩
      rw [outer, h4 i (h1 ▸ hi), h2 i hi, List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem isDiag_spec {De : ℤ} (x : ℕ → ℝ) (M : List (List ℤ)) : ∀ k, isDiag De k M = true →
    ∀ i < M.length, lf (M.getD i []) x = De * x (k + i) := by
  induction M with
  | nil => intro k _ i hi; simp at hi
  | cons r M ih =>
    intro k h i hi
    simp only [isDiag, Bool.and_eq_true] at h
    cases i with
    | zero =>
      have := lf_zero h.1 x
      rw [lf_cadd, lf_unit] at this
      push_cast at this
      simp only [List.getD_cons_zero, add_zero]
      linear_combination this
    | succ i =>
      rw [List.getD_cons_succ, ih (k + 1) h.2 i (by simpa using hi)]
      congr 2; ring

/-- **Covering.** A bound `Q K` on all simplices spanned by rays of the cones holds everywhere. -/
theorem tree_sound {n : ℕ} {R : List (List ℤ)} {C : List (List ℕ)} {Q : ℝ → (ℕ → ℝ) → Prop}
    (mono : ∀ K L x, K ≤ L → Q K x → Q L x)
    (H : ∀ c < C.length, ∀ sx : Fin n → ℕ, (∀ j, sx j ∈ C.getD c []) → ∃ K, 0 ≤ K ∧
      ∀ (s : Fin n → ℝ) (x : ℕ → ℝ), (∀ j, 0 ≤ s j) →
        (∀ i : Fin n, x i = ∑ j, s j * (R.getD (sx j) []).getD i 0) → Q K x) (T : Tree) :
    ∀ path, treeOK n R C path T = true →
      ∃ K, 0 ≤ K ∧ ∀ x : ℕ → ℝ, (∀ f ∈ path, 0 ≤ lf f x) → Q K x := by
  induction T with
  | leaf c sx De co =>
    intro path h
    simp only [treeOK, leafOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have hs : ∀ j : Fin n, (j : ℕ) < sx.length := fun j => h2 ▸ j.2
    obtain ⟨K, h0, HK⟩ := H c h5 (fun j => sx.getD j 0) fun j => by
      have e : sx.getD j 0 = sx[(j : ℕ)]'(hs j) := by
        rw [List.getD, List.getElem?_eq_getElem (hs j)]; rfl
      rw [e]
      simpa using List.all_eq_true.1 h4 _ (List.getElem_mem (hs j))
    refine ⟨K, h0, fun x hx => HK (fun j => lf ((co.map (comb path)).getD j []) x / De) x
      (fun j => ?_) fun i => ?_⟩
    · refine div_nonneg ?_ (Nat.cast_nonneg _)
      rw [List.getD, List.getElem?_map]
      cases co[(j : ℕ)]? with
      | none => simp [lf]
      | some l => exact lf_comb hx l
    · have hDe : (De : ℝ) ≠ 0 := by exact_mod_cast h1
      obtain ⟨o1, o2⟩ := outer_spec x (List.replicate n []) (sx.map fun i => R.getD i [])
        (co.map (comb path)) (by simp [h2, h3])
      have hi : (i : ℕ) < (List.replicate n ([] : List ℤ)).length := by simp
      have e1 := isDiag_spec x _ 0 h6 i (o1 ▸ hi)
      have e3 : lf ((List.replicate n []).getD i []) x = 0 := by
        rw [List.getD, List.getElem?_replicate]; split_ifs <;> simp [lf]
      rw [o2 i hi, e3, add_zero, zero_add, List.length_map, h2, sum_range] at e1
      rw [← mul_right_inj' hDe]
      push_cast at e1
      rw [← e1, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have e2 : (sx.map fun i => R.getD i []).getD j [] = R.getD (sx.getD j 0) [] := by
        simp [List.getD, List.getElem?_eq_getElem (hs j)]
      rw [e2]; field_simp
  | node h p q ihp ihq =>
    intro path hT
    simp only [treeOK, Bool.and_eq_true] at hT
    obtain ⟨K, hK, H1⟩ := ihp _ hT.1
    obtain ⟨L, hL, H2⟩ := ihq _ hT.2
    refine ⟨K + L, by positivity, fun x hx => ?_⟩
    rcases le_total 0 (lf h x) with h0 | h0
    · refine mono K _ x (by linarith) (H1 x ?_)
      simpa using ⟨h0, hx⟩
    · refine mono L _ x (by linarith) (H2 x ?_)
      have e : lf (h.map fun y => -y) x = -lf h x := by
        simpa [neg_one_mul] using lf_smul (-1) h x
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by rw [e]; linarith, hx⟩

end QED.ThreeLoopE.ThmR
