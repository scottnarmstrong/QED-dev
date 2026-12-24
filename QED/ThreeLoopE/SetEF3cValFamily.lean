/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetPoly
public import QED.ThreeLoopE.SetEMastersPhysicalFace
public import QED.ThreeLoopE.SetECertF3cFamily

/-!
# The family `f3c` over the six lines of `I₆` and of `I₇`

* `f3cLP` is the Lee–Pomeransky polynomial `U + F` of the nine propagators of `f3c` (generated
  offline from the propagators; its relation to the family is the checked identity
  `f3cTerms_ibp`, which is all that is used).
* `SetESixLine.family` is the line family of certified six-line data.
* `f3cJet6`, `f3cJet7` are the families of `f3cLP` with numerators, over the lines
  `D₁ D₃ D₅ D₆ D₇ D₈` of `I₆` and `D₂ D₄ D₅ D₆ D₇ D₈` of `I₇`, in the order of the parameters
  of `i6SixLine` and `i7SixLine`.
* `f3cTerms i j` are the terms of the relation `f3c.template i j`.
-/

@[expose] public section

open QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.F3cJet
open QED.ThreeLoopE.SetECert

namespace QED.ThreeLoopE

/-- The Lee–Pomeransky polynomial of the nine propagators of `f3c`. -/
def f3cLP : ZPoly :=
  [([1, 1, 1, 0, 0, 0, 0, 0, 0], 1), ([1, 1, 0, 0, 0, 1, 0, 0, 0], 1),
    ([1, 1, 0, 0, 0, 0, 1, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 0, 1, 0], 1),
    ([1, 0, 1, 0, 1, 0, 0, 0, 0], 1), ([1, 0, 1, 0, 0, 1, 0, 0, 0], 1),
    ([1, 0, 1, 0, 0, 0, 1, 0, 0], 1), ([1, 0, 1, 0, 0, 0, 0, 0, 1], 1),
    ([1, 0, 0, 0, 1, 1, 0, 0, 0], 1), ([1, 0, 0, 0, 1, 0, 1, 0, 0], 1),
    ([1, 0, 0, 0, 1, 0, 0, 1, 0], 1), ([1, 0, 0, 0, 0, 1, 0, 1, 0], 1),
    ([1, 0, 0, 0, 0, 1, 0, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 1, 1, 0], 1),
    ([1, 0, 0, 0, 0, 0, 1, 0, 1], 1), ([1, 0, 0, 0, 0, 0, 0, 1, 1], 1),
    ([0, 1, 1, 1, 0, 0, 0, 0, 0], 1), ([0, 1, 1, 0, 1, 0, 0, 0, 0], 1),
    ([0, 1, 1, 0, 0, 1, 0, 0, 0], 1), ([0, 1, 1, 0, 0, 0, 0, 0, 1], 1),
    ([0, 1, 0, 1, 0, 1, 0, 0, 0], 1), ([0, 1, 0, 1, 0, 0, 1, 0, 0], 1),
    ([0, 1, 0, 1, 0, 0, 0, 1, 0], 1), ([0, 1, 0, 0, 1, 1, 0, 0, 0], 1),
    ([0, 1, 0, 0, 1, 0, 1, 0, 0], 1), ([0, 1, 0, 0, 1, 0, 0, 1, 0], 1),
    ([0, 1, 0, 0, 0, 1, 1, 0, 0], 1), ([0, 1, 0, 0, 0, 1, 0, 1, 0], 1),
    ([0, 1, 0, 0, 0, 1, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 1, 0, 1], 1),
    ([0, 1, 0, 0, 0, 0, 0, 1, 1], 1), ([0, 0, 1, 1, 1, 0, 0, 0, 0], 1),
    ([0, 0, 1, 1, 0, 1, 0, 0, 0], 1), ([0, 0, 1, 1, 0, 0, 1, 0, 0], 1),
    ([0, 0, 1, 1, 0, 0, 0, 0, 1], 1), ([0, 0, 1, 0, 1, 0, 1, 0, 0], 1),
    ([0, 0, 1, 0, 0, 1, 1, 0, 0], 1), ([0, 0, 1, 0, 0, 0, 1, 0, 1], 1),
    ([0, 0, 0, 1, 1, 1, 0, 0, 0], 1), ([0, 0, 0, 1, 1, 0, 1, 0, 0], 1),
    ([0, 0, 0, 1, 1, 0, 0, 1, 0], 1), ([0, 0, 0, 1, 0, 1, 0, 1, 0], 1),
    ([0, 0, 0, 1, 0, 1, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 1, 1, 0], 1),
    ([0, 0, 0, 1, 0, 0, 1, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 0, 1, 1], 1),
    ([0, 0, 0, 0, 1, 1, 1, 0, 0], 1), ([0, 0, 0, 0, 1, 0, 1, 1, 0], 1),
    ([0, 0, 0, 0, 0, 1, 1, 1, 0], 1), ([0, 0, 0, 0, 0, 1, 1, 0, 1], 1),
    ([0, 0, 0, 0, 0, 0, 1, 1, 1], 1), ([1, 1, 0, 0, 0, 2, 0, 0, 0], 1),
    ([1, 1, 0, 0, 0, 1, 1, 0, 0], 2), ([1, 1, 0, 0, 0, 1, 0, 1, 0], 2),
    ([1, 1, 0, 0, 0, 0, 2, 0, 0], 1), ([1, 1, 0, 0, 0, 0, 1, 1, 0], 2),
    ([1, 1, 0, 0, 0, 0, 0, 2, 0], 1), ([1, 0, 1, 0, 2, 0, 0, 0, 0], 1),
    ([1, 0, 1, 0, 1, 1, 0, 0, 0], 2), ([1, 0, 1, 0, 1, 0, 1, 0, 0], 2),
    ([1, 0, 1, 0, 0, 2, 0, 0, 0], 1), ([1, 0, 1, 0, 0, 1, 1, 0, 0], 2),
    ([1, 0, 1, 0, 0, 0, 2, 0, 0], 1), ([1, 0, 0, 0, 2, 1, 0, 0, 0], 1),
    ([1, 0, 0, 0, 2, 0, 1, 0, 0], 1), ([1, 0, 0, 0, 2, 0, 0, 1, 0], 1),
    ([1, 0, 0, 0, 1, 2, 0, 0, 0], 1), ([1, 0, 0, 0, 1, 1, 1, 0, 0], 2),
    ([1, 0, 0, 0, 1, 1, 0, 1, 0], 2), ([1, 0, 0, 0, 1, 0, 2, 0, 0], 1),
    ([1, 0, 0, 0, 1, 0, 1, 1, 0], 2), ([1, 0, 0, 0, 1, 0, 0, 2, 0], 1),
    ([1, 0, 0, 0, 0, 2, 0, 1, 0], 1), ([1, 0, 0, 0, 0, 2, 0, 0, 1], 1),
    ([1, 0, 0, 0, 0, 1, 1, 1, 0], 2), ([1, 0, 0, 0, 0, 1, 1, 0, 1], 2),
    ([1, 0, 0, 0, 0, 1, 0, 2, 0], 1), ([1, 0, 0, 0, 0, 1, 0, 1, 1], 2),
    ([1, 0, 0, 0, 0, 0, 2, 1, 0], 1), ([1, 0, 0, 0, 0, 0, 2, 0, 1], 1),
    ([1, 0, 0, 0, 0, 0, 1, 2, 0], 1), ([1, 0, 0, 0, 0, 0, 1, 1, 1], 2),
    ([1, 0, 0, 0, 0, 0, 0, 2, 1], 1), ([0, 1, 1, 2, 0, 0, 0, 0, 0], 1),
    ([0, 1, 1, 1, 1, 0, 0, 0, 0], 2), ([0, 1, 1, 1, 0, 1, 0, 0, 0], 2),
    ([0, 1, 1, 0, 2, 0, 0, 0, 0], 1), ([0, 1, 1, 0, 1, 1, 0, 0, 0], 2),
    ([0, 1, 1, 0, 0, 2, 0, 0, 0], 1), ([0, 1, 0, 2, 0, 1, 0, 0, 0], 1),
    ([0, 1, 0, 2, 0, 0, 1, 0, 0], 1), ([0, 1, 0, 2, 0, 0, 0, 1, 0], 1),
    ([0, 1, 0, 1, 1, 1, 0, 0, 0], 2), ([0, 1, 0, 1, 1, 0, 1, 0, 0], 2),
    ([0, 1, 0, 1, 1, 0, 0, 1, 0], 2), ([0, 1, 0, 1, 0, 2, 0, 0, 0], 1),
    ([0, 1, 0, 1, 0, 1, 1, 0, 0], 2), ([0, 1, 0, 1, 0, 1, 0, 1, 0], 2),
    ([0, 1, 0, 1, 0, 0, 2, 0, 0], 1), ([0, 1, 0, 1, 0, 0, 1, 1, 0], 2),
    ([0, 1, 0, 1, 0, 0, 0, 2, 0], 1), ([0, 1, 0, 0, 2, 1, 0, 0, 0], 1),
    ([0, 1, 0, 0, 2, 0, 1, 0, 0], 1), ([0, 1, 0, 0, 2, 0, 0, 1, 0], 1),
    ([0, 1, 0, 0, 1, 2, 0, 0, 0], 1), ([0, 1, 0, 0, 1, 1, 1, 0, 0], 2),
    ([0, 1, 0, 0, 1, 1, 0, 1, 0], 2), ([0, 1, 0, 0, 1, 0, 2, 0, 0], 1),
    ([0, 1, 0, 0, 1, 0, 1, 1, 0], 2), ([0, 1, 0, 0, 1, 0, 0, 2, 0], 1),
    ([0, 1, 0, 0, 0, 2, 1, 0, 0], 1), ([0, 1, 0, 0, 0, 2, 0, 1, 0], 1),
    ([0, 1, 0, 0, 0, 2, 0, 0, 1], 1), ([0, 1, 0, 0, 0, 1, 2, 0, 0], 1),
    ([0, 1, 0, 0, 0, 1, 1, 1, 0], 2), ([0, 1, 0, 0, 0, 1, 1, 0, 1], 2),
    ([0, 1, 0, 0, 0, 1, 0, 2, 0], 1), ([0, 1, 0, 0, 0, 1, 0, 1, 1], 2),
    ([0, 1, 0, 0, 0, 0, 2, 0, 1], 1), ([0, 1, 0, 0, 0, 0, 1, 1, 1], 2),
    ([0, 1, 0, 0, 0, 0, 0, 2, 1], 1), ([0, 0, 1, 2, 1, 0, 0, 0, 0], 1),
    ([0, 0, 1, 2, 0, 1, 0, 0, 0], 1), ([0, 0, 1, 2, 0, 0, 1, 0, 0], 1),
    ([0, 0, 1, 2, 0, 0, 0, 0, 1], 1), ([0, 0, 1, 1, 2, 0, 0, 0, 0], 1),
    ([0, 0, 1, 1, 1, 1, 0, 0, 0], 2), ([0, 0, 1, 1, 1, 0, 1, 0, 0], 2),
    ([0, 0, 1, 1, 0, 2, 0, 0, 0], 1), ([0, 0, 1, 1, 0, 1, 1, 0, 0], 2),
    ([0, 0, 1, 1, 0, 0, 2, 0, 0], 1), ([0, 0, 1, 1, 0, 0, 1, 0, 1], -2),
    ([0, 0, 1, 0, 2, 0, 1, 0, 0], 1), ([0, 0, 1, 0, 1, 1, 1, 0, 0], 2),
    ([0, 0, 1, 0, 1, 0, 2, 0, 0], 1), ([0, 0, 1, 0, 0, 2, 1, 0, 0], 1),
    ([0, 0, 1, 0, 0, 1, 2, 0, 0], 1), ([0, 0, 1, 0, 0, 0, 2, 0, 1], 1),
    ([0, 0, 0, 2, 1, 1, 0, 0, 0], 1), ([0, 0, 0, 2, 1, 0, 1, 0, 0], 1),
    ([0, 0, 0, 2, 1, 0, 0, 1, 0], 1), ([0, 0, 0, 2, 0, 1, 0, 1, 0], 1),
    ([0, 0, 0, 2, 0, 1, 0, 0, 1], 1), ([0, 0, 0, 2, 0, 0, 1, 1, 0], 1),
    ([0, 0, 0, 2, 0, 0, 1, 0, 1], 1), ([0, 0, 0, 2, 0, 0, 0, 1, 1], 1),
    ([0, 0, 0, 1, 2, 1, 0, 0, 0], 1), ([0, 0, 0, 1, 2, 0, 1, 0, 0], 1),
    ([0, 0, 0, 1, 2, 0, 0, 1, 0], 1), ([0, 0, 0, 1, 1, 2, 0, 0, 0], 1),
    ([0, 0, 0, 1, 1, 1, 1, 0, 0], 2), ([0, 0, 0, 1, 1, 1, 0, 1, 0], 2),
    ([0, 0, 0, 1, 1, 0, 2, 0, 0], 1), ([0, 0, 0, 1, 1, 0, 1, 1, 0], 4),
    ([0, 0, 0, 1, 1, 0, 0, 2, 0], 1), ([0, 0, 0, 1, 0, 2, 0, 1, 0], 1),
    ([0, 0, 0, 1, 0, 2, 0, 0, 1], 1), ([0, 0, 0, 1, 0, 1, 1, 1, 0], 2),
    ([0, 0, 0, 1, 0, 1, 1, 0, 1], 2), ([0, 0, 0, 1, 0, 1, 0, 2, 0], 1),
    ([0, 0, 0, 1, 0, 1, 0, 1, 1], 2), ([0, 0, 0, 1, 0, 0, 2, 1, 0], 1),
    ([0, 0, 0, 1, 0, 0, 2, 0, 1], 1), ([0, 0, 0, 1, 0, 0, 1, 2, 0], 1),
    ([0, 0, 0, 1, 0, 0, 1, 1, 1], 2), ([0, 0, 0, 1, 0, 0, 0, 2, 1], 1),
    ([0, 0, 0, 0, 2, 1, 1, 0, 0], 1), ([0, 0, 0, 0, 2, 0, 1, 1, 0], 1),
    ([0, 0, 0, 0, 1, 2, 1, 0, 0], 1), ([0, 0, 0, 0, 1, 1, 2, 0, 0], 1),
    ([0, 0, 0, 0, 1, 1, 1, 1, 0], 2), ([0, 0, 0, 0, 1, 0, 2, 1, 0], 1),
    ([0, 0, 0, 0, 1, 0, 1, 2, 0], 1), ([0, 0, 0, 0, 0, 2, 1, 1, 0], 1),
    ([0, 0, 0, 0, 0, 2, 1, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 2, 1, 0], 1),
    ([0, 0, 0, 0, 0, 1, 2, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 1, 2, 0], 1),
    ([0, 0, 0, 0, 0, 1, 1, 1, 1], 2), ([0, 0, 0, 0, 0, 0, 2, 1, 1], 1),
    ([0, 0, 0, 0, 0, 0, 1, 2, 1], 1)]

/-! ### The line family of six-line data -/

/-- The line family of certified six-line data whose polynomial has degree at most `4`. -/
noncomputable def SetESixLine.family (M : SetESixLine) (hw : ∀ i, 1 ≤ M.w i)
    (hd : ∀ t ∈ M.G, ∑ k : Fin 6, t.1.getD k 0 ≤ 4) : LineFamily 6 := TreeFamily.toLineFamily {
  S := M.sector
  w := M.w
  one_le_w := hw
  h := M.h
  one_le_h := M.one_le_h
  Lp := 4
  G' i x := ZPoly.eval (ZPoly.diff i (ZPoly.ofN M.G)) x
  pos _ hx := M.eval_pos hx
  deriv b x _ := by
    have h := ZPoly.hasDerivAt_eval_update (ZPoly.ofN M.G) x b
    simp only [ZPoly.eval_ofN] at h
    exact h
  R i := ZPoly.toML (jetRaise i (ZPoly.ofN M.G))
  raise i x := by rw [ZPoly.polyEval_toML, jetRaise_eval]
  raise_spec i := jetRaise_spec (ZPoly.ofN M.G) 4 (fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hd u hu) i
  line T := (M.box_check T).2 }

noncomputable instance (M : SetESixLine) (hw : ∀ i, 1 ≤ M.w i)
    (hd : ∀ t ∈ M.G, ∑ k : Fin 6, t.1.getD k 0 ≤ 4) : (M.family hw hd).Tree := ⟨_, rfl⟩

/-- The line family of `I₆`. -/
noncomputable def f3cLine6 : LineFamily 6 :=
  i6SixLine.family (by decide +kernel) (by decide +kernel)

/-- The line family of `I₇`. -/
noncomputable def f3cLine7 : LineFamily 6 :=
  i7SixLine.family (by decide +kernel) (by decide +kernel)

noncomputable instance : f3cLine6.Tree := inferInstanceAs (i6SixLine.family _ _).Tree

noncomputable instance : f3cLine7.Tree := inferInstanceAs (i7SixLine.family _ _).Tree

/-! ### The faces -/

/-- The lines `D₁ D₃ D₅ D₆ D₇ D₈` of `I₆` among the propagators of `f3c`. -/
def f3cEmb6 : Fin 6 ↪ Fin 9 := ⟨![3, 5, 7, 0, 1, 2], by decide⟩

/-- The lines `D₂ D₄ D₅ D₆ D₇ D₈` of `I₇` among the propagators of `f3c`. -/
def f3cEmb7 : Fin 6 ↪ Fin 9 := ⟨![4, 6, 7, 0, 1, 2], by decide⟩

theorem f3cLP_deg : ∀ t ∈ f3cLP, ∑ k : Fin 9, t.1.getD k 0 ≤ 4 := by decide +kernel

/-- The family `f3c` with numerators over the lines of `I₆`. -/
noncomputable def f3cJet6 : JetFamily 6 9 where
  F := f3cLine6
  g := f3cEmb6
  P := jetPoly 9 f3cLP
  face x := jetPoly_face f3cEmb6 f3cLP i6SixLine.G (by decide +kernel) x
  deg := jetPoly_deg f3cLP 4 f3cLP_deg

/-- The family `f3c` with numerators over the lines of `I₇`. -/
noncomputable def f3cJet7 : JetFamily 6 9 where
  F := f3cLine7
  g := f3cEmb7
  P := jetPoly 9 f3cLP
  face x := jetPoly_face f3cEmb7 f3cLP i7SixLine.G (by decide +kernel) x
  deg := jetPoly_deg f3cLP 4 f3cLP_deg

/-! ### The integration-by-parts relations -/

/-- The terms of the relation `f3c.template i j`. -/
def f3cTerms (i j : ℕ) : List (JetTerm 9) :=
  (if i = j then [(none : JetTerm 9)] else []) ++
  (List.finRange 9).flatMap fun (a : Fin 9) => (List.range 4).flatMap fun w =>
    let g := get2 (f3c.quad.getD a []) i w + get2 (f3c.quad.getD a []) w i
    if g = 0 then [] else
      let s := f3c.spOf j w
      (if -(g * s.2) = 0 then [] else [(some (-(g * s.2), a, none) : JetTerm 9)]) ++
        (List.finRange 9).flatMap fun (b : Fin 9) =>
          if -(g * s.1.getD b 0) = 0 then []
          else [(some (-(g * s.1.getD b 0), a, some b) : JetTerm 9)]

/-- A term as a term of the certificate checker. -/
def f3cTerm : JetTerm 9 → Term
  | none => ⟨[], 0, 2, 0, 0⟩
  | some (c, a, some b) => ⟨Family.shiftVec 9 a b, 0, 0, a, c⟩
  | some (c, a, none) => ⟨Family.shiftVec 9 a 9, 0, 0, a, c⟩

theorem f3cTerms_template : ∀ i < 3, ∀ j < 4,
    f3c.template i j = (f3cTerms i j).map f3cTerm := by
  have h : ∀ i < 3, ∀ j < 4,
      termsEq (f3c.template i j) ((f3cTerms i j).map f3cTerm) = true := by
    decide +kernel
  exact fun i hi j hj => eq_of_termsEq (h i hi j hj)

/-- The zero test for the relation `(i, j)`. -/
def f3cIbpOk (i j : ℕ) : Bool :=
  ZPoly.isZeroB ((f3cTerms i j).flatMap fun t => t.zpoly 2 4 f3cLP)

private theorem f3cIbpOk_all :
    ((List.range 3).all fun i => (List.range 4).all fun j => f3cIbpOk i j) = true := by
  decide +kernel

/-- **The identity between `f3cLP` and its derivatives** behind the twelve relations. -/
theorem f3cTerms_ibp {i j : ℕ} (hi : i < 3) (hj : j < 4) :
    ((f3cTerms i j).map fun t => t.poly 2 4 (jetPoly 9 f3cLP)).sum = 0 := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 f3cIbpOk_all i (List.mem_range.2 hi)) j
    (List.mem_range.2 hj)
  unfold f3cIbpOk at h
  exact jetPoly_ibp 2 4 f3cLP _ h

end QED.ThreeLoopE
