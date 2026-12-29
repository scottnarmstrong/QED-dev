/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.MoveExpansion

/-!
# Moving direct factors into the target label

If a form is exactly one target variable it need not be expanded. This lemma compares
the formal polynomials of the old and shortened lists, with multiplicity. The line and
change-of-variables hypotheses are checked by the ordinary certificate in both cases.
-/

public section

namespace QED.FourLoop.GroupV.Relations.Records

open MoveTestProof

/-- A singleton positive unit coefficient denotes the corresponding variable. -/
theorem directForm (b : Fin 14) :
    formPoly [.p (keyI (b.val + 1)) 0] = MvPolynomial.X b := by
  have h : stepKey (.p (keyI (b.val + 1)) 0) = unitKey (b.val + 1) := by
    exact (step_aligned (u := .p (keyI (b.val + 1)) 0) (i := b.val + 1) rfl).1
  rw [formPoly, List.map_singleton, List.sum_singleton, h, keyPoly_var b.isLt]
  simp [Ft.kc]

/-- Equality of the two expansions after moving the variables in ds to the base label.
The two maps may differ. Only the remaining numerator forms have to agree. -/
theorem factorLines {M N : Mv} {f₀ : ℕ} (hM : M.ok f₀ = true) (hN : N.ok f₀ = true)
    (is ds js : List ℕ) (b : ℕ → Fin 14) (hp : is.Perm (ds ++ js))
    (hi : ∀ i ∈ is, i < 14) (hl : is.length ≤ 6)
    (hd : ∀ i ∈ ds, M.fs.getD i [] = [.p (keyI ((b i).val + 1)) 0])
    (hj : ∀ i ∈ js, M.fs.getD i [] = N.fs.getD i []) :
    wordSum (expT M.fs is) keyPoly =
      (ds.map fun i => MvPolynomial.X (b i)).prod * wordSum (expT N.fs js) keyPoly := by
  have hi' : ∀ i ∈ js, i < 14 := fun i h =>
    hi i (hp.mem_iff.mpr (List.mem_append_right _ h))
  have hl' : js.length ≤ 6 := by
    rw [hp.length_eq, List.length_append] at hl
    omega
  rw [(expT_correct hM is hi hl).2.2, (expT_correct hN js hi' hl').2.2,
    (hp.map (fun i => formPoly (M.fs.getD i []))).prod_eq, List.map_append, List.prod_append]
  congr 1
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i h
    rw [hd i h, directForm]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro i h
    rw [hj i h]

end QED.FourLoop.GroupV.Relations.Records
