/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetPoleVal

/-!
# The order of the monomials of a facet family

The rows of a facet family do not depend on the order of its monomials (`FacetFamily.reorder`), and
neither does the check of a table of pole orders (`stepOk_perm`).
-/

@[expose] public section

open QED.DimReg.Sector QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-- `(y, s)` is a combination with nonnegative coefficients of the points `(a, 1)`, for the
exponents `a` of `G`. -/
def InCone (G : NPoly) (y : Fin N → ℝ) (s : ℝ) : Prop :=
  ∃ t : Fin G.length → ℝ, (∀ j, 0 ≤ t j) ∧
    (∀ i : Fin N, y i = ∑ j, t j * ((G.get j).1.getD i 0 : ℝ)) ∧ s = ∑ j, t j

theorem inCone_cons {a : List ℕ × ℕ} {G : NPoly} {y : Fin N → ℝ} {s : ℝ} :
    InCone (a :: G) y s ↔
      ∃ t : ℝ, 0 ≤ t ∧ InCone G (fun i => y i - t * (a.1.getD i 0 : ℝ)) (s - t) := by
  constructor
  · rintro ⟨t, h0, h1, h2⟩
    refine ⟨t 0, h0 0, fun j => t j.succ, fun j => h0 _, fun i => ?_, ?_⟩
    · have h3 : y i = t 0 * (a.1.getD i 0 : ℝ) +
          ∑ j : Fin G.length, t j.succ * ((G.get j).1.getD i 0 : ℝ) :=
        (h1 i).trans (Fin.sum_univ_succ _)
      beta_reduce
      rw [h3, add_sub_cancel_left]
    · have h3 : s = t 0 + ∑ j : Fin G.length, t j.succ := h2.trans (Fin.sum_univ_succ _)
      rw [h3, add_sub_cancel_left]
  · rintro ⟨r, h0, t, h1, h2, h3⟩
    refine ⟨Fin.cons r t, fun j => ?_, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact h0
      · exact h1 j
    · have h4 := h2 i
      refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      change y i = r * (a.1.getD i 0 : ℝ) + ∑ j, t j * ((G.get j).1.getD i 0 : ℝ)
      rw [← h4]
      ring
    · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      change s = r + ∑ j, t j
      rw [← h3]
      ring

theorem InCone.perm {G G' : NPoly} (h : G.Perm G') {y : Fin N → ℝ} {s : ℝ} (hG : InCone G y s) :
    InCone G' y s := by
  induction h generalizing y s with
  | nil => exact hG
  | cons a _ ih =>
    obtain ⟨t, h0, h1⟩ := inCone_cons.1 hG
    exact inCone_cons.2 ⟨t, h0, ih h1⟩
  | swap a b G =>
    obtain ⟨t, h0, h1⟩ := inCone_cons.1 hG
    obtain ⟨r, h2, h3⟩ := inCone_cons.1 h1
    refine inCone_cons.2 ⟨r, h2, inCone_cons.2 ⟨t, h0, ?_⟩⟩
    convert h3 using 1
    · funext i; ring
    · ring
  | trans _ _ ih ih' => exact ih' (ih hG)

/-- **The same family with its monomials in another order.** -/
def FacetFamily.reorder (F : FacetFamily N) (G : NPoly) (h : F.G.Perm G) : FacetFamily N where
  G := G
  U := F.U
  w := F.w
  one_le_w := F.one_le_w
  h := F.h
  one_le_h := F.one_le_h
  Lp := F.Lp
  ne_nil := fun h0 => F.ne_nil (List.Perm.eq_nil (h0 ▸ h))
  coeff_pos := fun t ht => F.coeff_pos t (h.mem_iff.2 ht)
  deg := fun t ht => F.deg t (h.mem_iff.2 ht)
  valid := fun u hu t ht => F.valid u hu t (h.mem_iff.2 ht)
  zero_row := F.zero_row
  slope := F.slope
  complete := fun y s hy => InCone.perm h (F.complete y s hy)

/-- The check of a table entry does not depend on the order of the exponents. -/
theorem stepOk_perm {U : List (List ℤ)} {D : List ℤ → Bool} {A B : List (List ℕ)}
    (h : A.Perm B) (P : List ℤ → Option (ℕ × ℕ)) (v : List ℤ) (p k : ℕ) :
    stepOk N U D A P v p k = stepOk N U D B P v p k := by
  have h1 (f : List ℕ → Bool) : A.all f = B.all f := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h' a ha => h' a (h.mem_iff.2 ha), fun h' a ha => h' a (h.mem_iff.1 ha)⟩
  unfold stepOk
  simp only [h1]

end QED.DimReg.LineCont
end
