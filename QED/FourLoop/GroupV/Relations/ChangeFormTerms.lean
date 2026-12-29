/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.ChangeForms

/-!
# Change Form Terms

Conversion of checked packed form terms to the list used by a change of variables.
-/

@[expose] public section

open QED.DimReg.GaussCert
namespace QED.FourLoop.GroupV.Relations.ChangeProof

/-- Forms the ordinary term list, including the constant and parameter terms. -/
def formTerms (c : ℕ × ℕ) (f : List Ft) : List (ℕ × ℤ) :=
  (0, 128 - (c.2 : ℤ)) :: (1, (c.2 : ℤ) - 128) :: f.map Ft.gs

/-- Reads the form of a variable from the decoded change. -/
theorem chg_form {p : PC} {a : ℕ} (ha : a < 14) :
    p.chg.form a = ((p.ec.getD a (128, 128)).1 - (128 : ℤ),
      formTerms (p.ec.getD a (128, 128)) (p.fs.getD a [])) := by
  simp [PC.chg, Chg.form, formTerms, List.getD_eq_getElem?_getD, ha]

/-- Every term in a valid form decodes from one of the allowed keys. -/
theorem valid_gs {lo m : ℕ} {f : List Ft} (h : ValidForm lo m f) {t : Ft} (ht : t ∈ f) :
    t.gs.1 < 16 := by
  obtain ⟨i, hi⟩ := h.keys t ht
  have he := congrArg Prod.fst (term_gs t hi)
  change t.gs.1 = (if i.val = 0 then 0 else i.val + 1) at he
  rw [he]
  have := i.isLt
  split <;> omega

/-- Every decoded term index is in range. -/
theorem formTerm_index {lo m : ℕ} {f : List Ft} (h : ValidForm lo m f) (c : ℕ × ℕ) :
    ∀ u ∈ formTerms c f, u.1 < 16 := by
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · change (0 : ℕ) < 16; decide
  rcases List.mem_cons.1 hu with rfl | hu
  · change (1 : ℕ) < 16; decide
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
  exact valid_gs h ht

end QED.FourLoop.GroupV.Relations.ChangeProof
